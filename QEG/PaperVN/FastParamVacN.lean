module

public import QEG.PaperVN.FastParamN

/-!
# The vacuum vectors at complex block parameters (Paper V, Supplement, Lemma S1.44, step «Dependence on the block
parameters», ninth part)

On the vacuum of the reference masses `μ₀`, the vertex with complex amplitudes `α + iβ` is, after the rescaling
`z = σ(μ₀) g` to the standard Gaussian, the vertex with amplitudes `σ(μ₀)(α + iβ)`; its cell variances are at most
`T² 𝔳(min μ₀)` when `|α_j| ≤ T` (`cellVarG_sig_le`). The `L²` bound `vacS_L2` then gives the vacuum constant of the
family at complex parameters (`vacP_L2`), and the three vacuum vectors `ψ`, `φ`, `v₀` are bounded by it
(`vacP_bounds`), with `φ ⟂ |0⟩`.
-/

@[expose] public section

namespace QEG.PaperVN.FastParamVac

open MeasureTheory Complex QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite
  QEG.PaperVN.FastCell QEG.PaperVN.FastMult QEG.PaperVN.FastPoly QEG.PaperVN.FastComplex
  QEG.PaperVN.FastComplexBound QEG.PaperVN.FastFeshbach QEG.PaperVN.FastComplexS QEG.PaperVN.FastComplexVac
  QEG.PaperVN.FastStd QEG.PaperVN.FastParam QEG.Unification.Chain QEG.PaperVN.FastSecond
  QEG.PaperVN.EtaRemainder QEG.PaperVN.FastVertex

/-- **Rescaling the amplitudes**: on rescaled standard coordinates the vertex with amplitudes `α + iβ` is the vertex
with amplitudes `σ(α + iβ)`. -/
theorem vertS_sc (μτ μS : ℝ) (u : Fin 3 → ℂ) (α β : Fin 42 → ℝ) (w : Fin 6 → ℂ) (g : Fin 42 → ℝ) :
    vertS u α β w (sc μτ μS g) =
      vertS u (fun j => α j * sig μτ μS j) (fun j => β j * sig μτ μS j) w g := by
  have h : ∀ γ' : Fin 42 → ℝ, amp γ' (sc μτ μS g) = amp (fun j => γ' j * sig μτ μS j) g := by
    intro γ'; funext j; simp only [amp, sc]; ring
  unfold vertS xiS
  simp only [h]

/-- **The cell variances of rescaled amplitudes.** If `|t_j| ≤ T`, the cell variances of `σ t` are at most
`T² 𝔳(min μ)`. -/
theorem cellVarG_sig_le {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) {T : ℝ} (t : Fin 42 → ℝ) (ht : ∀ j, |t j| ≤ T)
    (i : Fin 6) :
    (cellVarG (fun j => t j * sig μτ μS j) i : ℝ) ≤ T ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) := by
  have hc := cellVar_le hμ i
  have hT : 0 ≤ T := le_trans (abs_nonneg _) (ht 0)
  rw [cellVarG_coe]
  have hcv : (cellVar μτ μS i : ℝ) = 1 / 8 * ∑ k : Fin 7, (sig μτ μS (fastIndex.symm (k, i))) ^ 2 := by
    unfold cellVar sig
    rw [NNReal.coe_mul, NNReal.coe_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.sq_sqrt (NNReal.coe_nonneg _)]
  have hle : 1 / 8 * ∑ k : Fin 7, (t (fastIndex.symm (k, i)) * sig μτ μS (fastIndex.symm (k, i))) ^ 2 ≤
      T ^ 2 * (1 / 8 * ∑ k : Fin 7, (sig μτ μS (fastIndex.symm (k, i))) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : (t (fastIndex.symm (k, i))) ^ 2 ≤ T ^ 2 := by
      have := ht (fastIndex.symm (k, i))
      exact sq_le_sq' (by linarith [neg_abs_le (t (fastIndex.symm (k, i)))])
        (le_trans (le_abs_self _) this)
    have h2 := sq_nonneg (sig μτ μS (fastIndex.symm (k, i)))
    rw [mul_pow]; nlinarith
  rw [← hcv] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg T))

/-- **The `L²` bound of the vertex at complex parameters on the reference vacuum.** -/
theorem vacP_L2 (hχ : ChiSq6) {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) {g ε δ T : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT1 : T ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ≤ 1)
    (u : Fin 3 → ℂ)
    (h0 : |(u 0).re| ≤ 9 * g) (h1 : |(u 1).re| ≤ 6 * g) (h2 : |(u 2).re| ≤ g)
    (i0 : |(u 0).im| ≤ 9 * ε) (i1 : |(u 1).im| ≤ 6 * ε) (i2 : |(u 2).im| ≤ ε)
    (α β : Fin 42 → ℝ) (hα : ∀ j, |α j| ≤ T) (hβ : ∀ j, |β j| ≤ δ * α j)
    {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) :
    ∫ z, ‖vertS u α β w z‖ ^ 2 ∂vac μτ μS ≤
      (18 * (g + ε)) ^ 2 * 64 * ((1 + δ) ^ 7 *
        (5760 * (T ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS)) ^ 4 +
          24 * (T ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS)) ^ 2 + 1 / 16) + 11520 * δ) := by
  set w0 := T ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS)
  have hw0 : 0 ≤ w0 := mul_nonneg (sq_nonneg _) (QEG.PaperVN.PoleCells.fastVar_nonneg _)
  have hsig : ∀ j, 0 ≤ sig μτ μS j := fun j => Real.sqrt_nonneg _
  have hβ' : ∀ j, |β j * sig μτ μS j| ≤ δ * (α j * sig μτ μS j) := by
    intro j; rw [abs_mul, abs_of_nonneg (hsig j)]
    have := mul_le_mul_of_nonneg_right (hβ j) (hsig j); linarith
  have hV := vacS_L2 hχ hg hε hδ hδ1 hw0 hT1 u h0 h1 h2 i0 i1 i2 _ _ hβ'
    (fun i => cellVarG_sig_le hμ α hα i) hw
  rw [vac_eq_map, integral_map (mpSc μτ μS).measurable.aemeasurable
    ((vertS_measurable u α β w).norm.pow_const 2).aestronglyMeasurable]
  simp only [vertS_sc]
  exact hV.2

variable {m0τ m0S : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ m0S)) (hb0 : b 0 = vacOne m0τ m0S)
  (hr : Rec b)

include hb0 hr in
/-- **The vacuum vectors at complex block parameters**: if the integral of `|V(p, z)|²` over the reference vacuum is
at most `A²`, then `‖ψ‖, ‖φ‖, |v₀| ≤ A` and `φ ⟂ |0⟩`. -/
theorem vacP_bounds (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) {A : ℝ}
    (hI : ∫ y, ‖vertP m0τ m0S p z y‖ ^ 2 ∂vac m0τ m0S ≤ A ^ 2) (hA : 0 ≤ A) :
    ‖psiP b hb0 hr p z‖ ≤ A ∧ ‖phiP b hb0 hr p z‖ ≤ A ∧ ‖v0P b hb0 hr p z‖ ≤ A ∧
      phiP b hb0 hr p z 0 = 0 := by
  have hVA : ‖VlP b hb0 hr p z‖ ≤ A := by
    refine abs_le_of_sq_le_sq' ?_ hA |>.2
    unfold VlP
    rw [norm_sq_toLp]; exact hI
  have hone : ‖vacOne m0τ m0S‖ = 1 := by rw [← hb0]; exact b.orthonormal.1 0
  obtain ⟨hp, hpo⟩ := proj_unit hone (VlP b hb0 hr p z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold psiP
    rw [LinearIsometryEquiv.norm_map]
    refine abs_le_of_sq_le_sq' ?_ hA |>.2
    rw [norm_sq_toLp]; simpa using hI
  · unfold phiP; rw [LinearIsometryEquiv.norm_map]; exact hp.trans hVA
  · calc ‖v0P b hb0 hr p z‖ ≤ ‖vacOne m0τ m0S‖ * ‖VlP b hb0 hr p z‖ := norm_inner_le_norm _ _
      _ ≤ A := by rw [hone, one_mul]; exact hVA
  · unfold phiP; rw [b.repr_apply_apply, hb0]; exact hpo

end QEG.PaperVN.FastParamVac
