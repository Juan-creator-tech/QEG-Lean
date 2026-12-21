module

public import Mathlib

/-!
# Paper I, Lemma «Relabelling-invariant analytic tensor symbol»: every Taylor term is invariant

* `taylor_term_invariant`: if a smooth symbol `K` satisfies `K(L k) = T(K(k))` for continuous linear
  maps `L` (the relabelling on covectors) and `T` (its action on the target), then every homogeneous
  Taylor term `K_N(k) = (1/N!) D^N K(0)(k, …, k)` satisfies the same relation,
  `K_N(L k) = T(K_N(k))`. In particular an analytic germ invariant under the relabellings and
  annihilating the gauge has every Taylor term with the same properties (the non-homogeneous case of
  the lemma, beyond `TaylorSymbol.taylor_terms`).
-/

@[expose] public section

namespace QEG.PaperI

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The homogeneous Taylor term of degree `N` at `0`. -/
noncomputable def taylorTerm (K : V → Y) (N : ℕ) (k : V) : Y :=
  ((N.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ N K 0 (fun _ => k)

/-- **Every Taylor term inherits a linear covariance of the symbol.** -/
theorem taylor_term_invariant (K : V → Y) (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    (L : V →L[ℝ] V) (T : Y →L[ℝ] Y) (hcov : ∀ k, K (L k) = T (K k)) (N : ℕ) (k : V) :
    taylorTerm K N (L k) = T (taylorTerm K N k) := by
  have hfun : K ∘ L = T ∘ K := funext hcov
  have h1 := L.iteratedFDeriv_comp_right (f := K) hK 0 (i := N) (by exact_mod_cast le_top)
  have h2 := T.iteratedFDeriv_comp_left (f := K) (hK.contDiffAt (x := 0)) (i := N)
    (by exact_mod_cast le_top)
  rw [hfun, h2] at h1
  have e := congrArg (fun F => F (fun _ => k)) h1
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at e
  simp only [taylorTerm, map_smul, e]

end QEG.PaperI
