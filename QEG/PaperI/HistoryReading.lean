module

public import QEG.PaperI.PoleContent
public import QEG.PaperI.FirstCause
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# The propagating block is nontrivial (derivation proposed for Paper I, l. 2178)

The premise «on an unmarked primitive propagating block» of Theorem «Minimal spectral closure», derived
by contradiction. If the Hessian symbol vanished on the block, the history equation of the block would
impose no condition: every smooth curve would be a history. A history is read by what is recorded of
it at a stage, its data to some finite order there, and the later value is the quantity. Two histories,
one identically zero and one that departs from zero only after the stage, would carry the same record
and differ later: a difference produced by no change, which the postulate excludes.

The count of Cauchy data (`free_le_generated`, `OneChain.poleRead`) cannot exclude the zero symbol:
`Sym` excludes the zero polynomial, and `histDim 0` is the rank of an infinite-dimensional span, which
Mathlib sets to `0`; no step may rely on `histDim` at the zero polynomial.

* `histWorld`: the reading of the histories of a symbol `Φ` by their `N`-jet at the stage `s = 0`.
* `no_free_history`: with the postulate, the zero symbol (no history equation) is excluded.
* `linear_hist_unique`: the histories of a symbol of degree one are fixed by their Cauchy data, so the
  reading of an actual propagating block satisfies the postulate (`hist_single_of_deg_le_one`).
-/

@[expose] public section

open Polynomial Filter Topology

namespace QEG.PaperI

open PoleContent

/-- **The reading of the histories of a block.** Presentations: the histories of the symbol `Φ`.
Description: what is recorded of a history at the stage `s = 0`, its derivatives up to order `N`.
Quantity: its value at every later `s`. -/
noncomputable def histWorld (Bearer : Type) (Φ : ℝ[X]) (N : ℕ) : World where
  B := Bearer
  ι := ℝ
  X _ := {u : ℝ → ℝ // IsHist Φ u}
  D _ := Fin (N + 1) → ℝ
  desc _ u := fun i => iteratedDeriv i u.1 0
  O s u := u.1 s

theorem isHist_zero {u : ℝ → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) : IsHist 0 u := by
  refine ⟨hu, fun s => ?_⟩
  simp [histPoly]

/-- **A block with no history equation is excluded by the postulate.** -/
theorem no_free_history {Bearer : Type} {N : ℕ} (h : (histWorld Bearer 0 N).SingleSubstrate) : False := by
  set v : ℝ → ℝ := fun s => Real.smoothTransition (s - 1 / 2)
  have hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hev : v =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    exact Real.smoothTransition.zero_of_nonpos (by simp only [Set.mem_Iio] at hs; linarith)
  have hd : (histWorld Bearer 0 N).desc (2 : ℝ) ⟨v, isHist_zero hv⟩ =
      (histWorld Bearer 0 N).desc (2 : ℝ) ⟨fun _ => 0, isHist_zero hz⟩ := by
    funext i
    simp only [histWorld]
    rw [hev.iteratedDeriv_eq]
  have := World.no_uncaused_difference h (2 : ℝ) hd
  simp only [histWorld, v] at this
  rw [Real.smoothTransition.one_of_one_le (by norm_num)] at this
  exact one_ne_zero this

/-- The history equation of a symbol of degree one, `a(X − z)`: `u'' = −z u`. -/
theorem hist_linear {a z : ℝ} (ha : a ≠ 0) {u : ℝ → ℝ} (hu : IsHist (C a * (X - C z)) u) (s : ℝ) :
    iteratedDeriv 2 u s = -z * u s := by
  obtain ⟨-, he⟩ := hu
  have hp : histPoly (C a * (X - C z)) = C (-a) * X ^ 2 + C (-(a * z)) := by
    simp only [histPoly, mul_comp, C_comp, sub_comp, X_comp]
    simp only [map_neg, map_mul]; ring
  have hdeg : (histPoly (C a * (X - C z))).natDegree = 2 := by
    rw [hp]; compute_degree!
  have e := he s
  rw [hdeg, hp] at e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_C_mul, coeff_X_pow,
    coeff_C] at e
  norm_num at e
  have : a * iteratedDeriv 2 u s = a * (-z * u s) := by linarith
  exact mul_left_cancel₀ ha this

/-- **The histories of a symbol of degree one are fixed by their Cauchy data** (uniqueness for the
first-order system `(u, u')' = (u', −z u)`). -/
theorem linear_hist_unique {a z : ℝ} (ha : a ≠ 0) {u w : ℝ → ℝ} (hu : IsHist (C a * (X - C z)) u)
    (hw : IsHist (C a * (X - C z)) w) (h0 : u 0 = w 0) (h1 : deriv u 0 = deriv w 0) : u = w := by
  have hdiff : ∀ {f : ℝ → ℝ}, IsHist (C a * (X - C z)) f → ∀ t,
      HasDerivAt (fun t => (f t, deriv f t)) (deriv f t, -z * f t) t := by
    intro f hf t
    have hs := hf.1
    have h1 : HasDerivAt f (deriv f t) t := (hs.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.1 hs).2
    have h2 : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      (hd.differentiable (by simp)).differentiableAt.hasDerivAt
    have e : deriv (deriv f) t = -z * f t := by
      rw [← hist_linear ha hf t, iteratedDeriv_succ, iteratedDeriv_one]
    rw [e] at h2
    exact h1.prodMk h2
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-z • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL : ∀ p : ℝ × ℝ, L p = (p.2, -z * p.1) := fun p => by simp [L]
  have heq := ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (t₀ := 0)
    (f := fun t => (u t, deriv u t)) (g := fun t => (w t, deriv w t))
    (fun _ => L.lipschitz.lipschitzOnWith)
    (fun t => ⟨by rw [hL]; exact hdiff hu t, trivial⟩)
    (fun t => ⟨by rw [hL]; exact hdiff hw t, trivial⟩)
    (by simp [h0, h1])
  funext t
  exact congrArg Prod.fst (congrFun heq t)

/-- **The reading of an actual block satisfies the postulate**: for a nonzero symbol of degree at most
one, the Cauchy data recorded at the stage fix the history. -/
theorem hist_determined_of_deg_le_one {Bearer : Type} {Φ : ℝ[X]} (hΦ : Φ ≠ 0) (hd : Φ.natDegree ≤ 1)
    (s : ℝ) (x y : {u : ℝ → ℝ // IsHist Φ u}) (hxy : (histWorld Bearer Φ 1).desc s x = (histWorld Bearer Φ 1).desc s y) :
    (histWorld Bearer Φ 1).O s x = (histWorld Bearer Φ 1).O s y := by
  have h0 : x.1 0 = y.1 0 := by simpa [histWorld] using congrFun hxy 0
  have h1 : deriv x.1 0 = deriv y.1 0 := by simpa [histWorld, iteratedDeriv_one] using congrFun hxy 1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h | h
  · -- a nonzero constant: the only history is zero
    obtain ⟨c, rfl⟩ : ∃ c, Φ = C c := ⟨_, eq_C_of_natDegree_eq_zero h⟩
    have hc : c ≠ 0 := fun h0 => hΦ (by simp [h0])
    have hz : ∀ u : {u : ℝ → ℝ // IsHist (C c) u}, ∀ t, u.1 t = 0 := by
      intro u t
      have e := u.2.2 t
      have hp : histPoly (C c) = C c := by simp [histPoly]
      rw [hp] at e
      simpa [hc] using e
    simp only [histWorld, hz x s, hz y s]
  · obtain ⟨a, z, ha, rfl⟩ : ∃ a z : ℝ, a ≠ 0 ∧ Φ = C a * (X - C z) := by
      have hl : Φ.leadingCoeff = Φ.coeff 1 := by rw [leadingCoeff, h]
      have h1 : Φ.coeff 1 ≠ 0 := hl ▸ leadingCoeff_ne_zero.2 hΦ
      refine ⟨Φ.coeff 1, -(Φ.coeff 0) / Φ.coeff 1, h1, ?_⟩
      conv_lhs => rw [as_sum_range' Φ 2 (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
      simp only [pow_zero, mul_one, pow_one]
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h1]
      simp; ring
    simp only [histWorld]
    rw [linear_hist_unique ha x.2 y.2 h0 h1]

end QEG.PaperI
