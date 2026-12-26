module

public import Mathlib

/-!
# Paper III, Supplementary Propositions S11.3 (constitutive polarity) and S11.1 (residual-symmetry Schur reduction)

* `legendre_dual`: for `K > 0`, `sup_u (⟨J,u⟩ − ½⟨u,Ku⟩) = ½⟨J,K⁻¹J⟩`, attained at `u = K⁻¹J`.
* `constitutive_polarity`: under `K ↦ gK`, `g > 0`, the storage scales by `g` and the dual source functional by
  `g⁻¹`; at amplitude level `g^{1/2}` and `g^{−1/2}`.
* `schur_compression_pos`: the scalar `D_λ = ⟨v, C v⟩` of a positive closure on a unit vector is positive (the
  commutant being scalar on an absolutely irreducible block is Schur's lemma over `ℝ`, cited; for the shear block
  `Sym²₀` it is `QEG.Std.commutant_sym_traceless`).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

theorem legendre_dual {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) (hK : K.PosDef) (J : n → ℝ) :
    IsGreatest (Set.range fun u : n → ℝ => J ⬝ᵥ u - 1 / 2 * (u ⬝ᵥ (K *ᵥ u))) (1 / 2 * (J ⬝ᵥ (K⁻¹ *ᵥ J))) := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).1 hK.isUnit
  set w := K⁻¹ *ᵥ J with hw
  have hKw : K *ᵥ w = J := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hs : Kᵀ = K := hK.1.isSymm
  have hsym : ∀ x y : n → ℝ, x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have key : ∀ u, J ⬝ᵥ u - 1 / 2 * (u ⬝ᵥ (K *ᵥ u)) = 1 / 2 * (J ⬝ᵥ w) - 1 / 2 * ((u - w) ⬝ᵥ (K *ᵥ (u - w))) := by
    intro u
    have e1 : (u - w) ⬝ᵥ (K *ᵥ (u - w)) = u ⬝ᵥ (K *ᵥ u) - 2 * (u ⬝ᵥ J) + w ⬝ᵥ J := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hKw, hsym w u, hKw]; ring
    rw [e1, dotProduct_comm u J, dotProduct_comm w J]; ring
  refine ⟨⟨w, ?_⟩, ?_⟩
  · show J ⬝ᵥ w - 1 / 2 * (w ⬝ᵥ (K *ᵥ w)) = 1 / 2 * (J ⬝ᵥ w)
    rw [hKw, dotProduct_comm w J]; ring
  · rintro _ ⟨u, rfl⟩
    show J ⬝ᵥ u - 1 / 2 * (u ⬝ᵥ (K *ᵥ u)) ≤ 1 / 2 * (J ⬝ᵥ w)
    rw [key]
    have := hK.posSemidef.dotProduct_mulVec_nonneg (u - w)
    simp only [star_trivial] at this
    linarith

/-- **Constitutive polarity** (S11.3): under `K ↦ gK`, `g > 0`, the stored energy acquires `g` and the dual source
functional `g⁻¹`; the amplitudes, positive square roots, acquire `√g` and `√g⁻¹ = g^{−1/2}`. -/
theorem constitutive_polarity {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) (hK : K.PosDef) {g : ℝ}
    (hg : 0 < g) (u J : n → ℝ) :
    1 / 2 * (u ⬝ᵥ ((g • K) *ᵥ u)) = g * (1 / 2 * (u ⬝ᵥ (K *ᵥ u))) ∧
      1 / 2 * (J ⬝ᵥ ((g • K)⁻¹ *ᵥ J)) = g⁻¹ * (1 / 2 * (J ⬝ᵥ (K⁻¹ *ᵥ J))) ∧
      (∀ E Es : ℝ, 0 ≤ E → 0 ≤ Es → Real.sqrt (g * E) = Real.sqrt g * Real.sqrt E ∧
        Real.sqrt (g⁻¹ * Es) = (Real.sqrt g)⁻¹ * Real.sqrt Es) := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).1 hK.isUnit
  have hinv : (g • K)⁻¹ = g⁻¹ • K⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hg.ne', one_smul, Matrix.nonsing_inv_mul _ hdet]
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  · rw [hinv, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  · intro E Es _ _
    exact ⟨Real.sqrt_mul hg.le E, by rw [Real.sqrt_mul (inv_nonneg.2 hg.le), Real.sqrt_inv]⟩

/-- **The compressed scalar is positive** (S11.1): for a positive closure `C` and a unit vector `v`, `⟨v, C v⟩ > 0`;
that the compression to an absolutely irreducible block is the scalar `⟨v, C v⟩` is Schur's lemma over `ℝ` (cited;
for the shear block, `QEG.Std.commutant_sym_traceless`). -/
theorem schur_compression_pos {n : Type*} [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) (hC : C.PosDef)
    (v : n → ℝ) (hv : v ≠ 0) (D : ℝ) (hD : v ⬝ᵥ (C *ᵥ v) = D) : 0 < D := by
  have := hC.dotProduct_mulVec_pos hv
  simp only [star_trivial] at this
  rwa [hD] at this

end QEG.PaperIII
