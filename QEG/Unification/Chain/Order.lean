module

public import QEG.Unification.Chain.JointDensity
public import QEG.PaperI.OrderOfChanges

/-!
# The regularity of the joint response, from the order of changes

With the character `t²`, the reading of the orders and the regularity `C²` at the vacuum are equivalent; `order_regular` is the direction that the chain uses.

**Starting points**: `orderWorld` and `order_determined` of Paper I (clause (c): a response is described by what it records at each finite order of change; `QEG.PaperI.OrderOfChanges`), and the
refinement character `t²` of the joint response (`refine_sq`).

The response on the jets is a sum of contributions. Its contribution of first order is its differential at the flat source-free vacuum, when it has one; the rest is `remainder`. The rest is read by its
finite orders, as Paper I reads the symbol of the response. `order_regular`: then the response is `C²` at the vacuum. There is no contribution without a finite order, such as `|f²|` or `|f|^{1/2}|R|^{3/4}`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open QEG.PaperI

open Classical in
/-- the response without its contribution of first order -/
noncomputable def remainder {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : V → ℝ) (j : V) : ℂ :=
  ((φ j - if ContDiffAt ℝ 1 φ 0 then fderiv ℝ φ 0 j else 0 : ℝ) : ℂ)

/-- **The response is regular at the vacuum.** -/
theorem order_regular {N : ℕ} {φ : Jets N → ℝ} (h : OrderDetermined (remainder φ)) (h2 : ∀ t, 0 < t → ∀ j, φ (wt t j) = t ^ 2 * φ j) : ContDiffAt ℝ 2 φ 0 := by
  classical
  let P : Jets N →L[ℝ] ℝ := if ContDiffAt ℝ 1 φ 0 then fderiv ℝ φ 0 else 0
  have hK : ∀ j, remainder φ j = ((φ j - P j : ℝ) : ℂ) := fun j => by
    unfold remainder; simp only [P]; split_ifs <;> simp
  have hφ : ∀ j, φ j = (remainder φ j).re + P j := fun j => by rw [hK, Complex.ofReal_re]; ring
  have back : ∀ {N' : WithTop ℕ∞}, ContDiffAt ℝ N' (remainder φ) 0 → ContDiffAt ℝ N' φ 0 := fun {N'} hc => by
    have : φ = fun j => (remainder φ j).re + P j := funext hφ
    rw [this]
    exact (Complex.reCLM.contDiff.contDiffAt.comp 0 hc).add P.contDiff.contDiffAt
  have h0 : φ 0 = 0 := by
    have e : wt (N := N) 2 0 = 0 := by unfold wt; ext <;> simp
    have := h2 2 (by norm_num) 0
    rw [e] at this; linarith
  by_cases hK2 : ContDiffAt ℝ 2 (remainder φ) 0
  · exact back hK2
  exfalso
  apply hK2
  have hc : ∀ {c : ℝ}, c ≠ 0 → ∀ {M : ℕ}, ContDiffAt ℝ M (fun k => c • remainder φ k) 0 → M < 2 ∧ (fun k => iteratedFDeriv ℝ M (fun k => c • remainder φ k) 0 fun _ => k) = fun _ => 0 := by
    intro c hc M hM
    have hM' := (contDiffAt_smul_iff (remainder φ) hc).1 hM
    have hlt : M < 2 := by
      by_contra hge
      exact hK2 (hM'.of_le (by exact_mod_cast not_lt.1 hge))
    refine ⟨hlt, funext fun k => ?_⟩
    interval_cases M
    · rw [iteratedFDeriv_zero_apply, hK, h0]; simp
    · have h1 : ContDiffAt ℝ 1 φ 0 := back hM'
      have hP : P = fderiv ℝ φ 0 := ite_eq_left h1
      have hd : HasFDerivAt (remainder φ) (0 : Jets N →L[ℝ] ℂ) 0 := by
        have e : remainder φ = fun j => ((φ j - P j : ℝ) : ℂ) := funext hK
        rw [e]
        have h3 : HasFDerivAt (fun j => φ j - P j) (fderiv ℝ φ 0 - P) 0 := ((h1.differentiableAt one_ne_zero).hasFDerivAt).sub P.hasFDerivAt
        have h5 : HasFDerivAt (fun j => ((φ j - P j : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ 0 - P)) 0 := Complex.ofRealCLM.hasFDerivAt.comp (0 : Jets N) h3
        rwa [hP, sub_self, ContinuousLinearMap.comp_zero, ← hP] at h5
      rw [iteratedFDeriv_one_apply]
      have h4 : HasFDerivAt (fun k => c • remainder φ k) (c • (0 : Jets N →L[ℝ] ℂ)) 0 := hd.const_smul c
      rw [h4.fderiv]; simp
  have hdesc : ∀ i, (orderWorld Unit (remainder φ)).desc i (1 : ℝ) = (orderWorld Unit (remainder φ)).desc i (2 : ℝ) := by
    intro i; funext M
    simp only [orderWorld]
    by_cases h1 : ContDiffAt ℝ M (fun k => (1 : ℝ) • remainder φ k) 0
    · have h3 : ContDiffAt ℝ M (fun k => (2 : ℝ) • remainder φ k) 0 := (contDiffAt_smul_iff _ two_ne_zero).2 ((contDiffAt_smul_iff _ one_ne_zero).1 h1)
      rw [ite_eq_left h1, ite_eq_left h3, (hc one_ne_zero h1).2, (hc two_ne_zero h3).2]
    · have h3 : ¬ ContDiffAt ℝ M (fun k => (2 : ℝ) • remainder φ k) 0 := fun h3 => h1 ((contDiffAt_smul_iff _ one_ne_zero).2 ((contDiffAt_smul_iff _ two_ne_zero).1 h3))
      rw [ite_eq_right h1, ite_eq_right h3]
  have hz : remainder φ = fun _ => 0 := by
    funext j
    have hre := h (j, true) 1 2 (hdesc _)
    simp only [orderWorld, ite_true] at hre
    have h5 : (remainder φ j).re = 0 := by
      have : (remainder φ j).re = 2 * (remainder φ j).re := by simpa using hre
      linarith
    refine Complex.ext h5 ?_
    rw [hK]; simp
  rw [hz]; exact contDiffAt_const

end QEG.Unification.Chain
