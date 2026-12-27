module

public import Mathlib

/-!
# Paper III, Supplement Lemma S17.2 and Lemma 10.22: isotropic comparisons of `Sym²(ℝ³)`

* `isotropic_split`: for `S = sI + S₀` with `tr S₀ = 0`,
  `B_{a,b}(S,S) = a (tr S)² + b tr(S²) = 3(3a + b)s² + b tr(S₀²)`; hence `B_{a,b}` is positive definite
  iff `b > 0` and `3a + b > 0` (`isotropic_posdef`); the classification of invariant forms as `B_{a,b}`
  is Schur's lemma on `ℝI ⊕ Sym²₀` (CITED);
* `angular_moduli`: for `(a,b) = (1/15, 2/15)`, `2μ = b = 2/15`, `K = a + b/3 = 1/9`, ratio `3/5`;
* `hs_ratio`, `dewitt_volume`: the exclusions of Lemma 10.22: the Hilbert–Schmidt form gives
  `‖S_ph‖²/‖S_E‖² = (1/2)/(1/3) = 3/2`, and the DeWitt comparison of `S_E = I/3` is `−1/6`.
-/

@[expose] public section

namespace QEG.PaperIII

open Matrix

theorem isotropic_split (a b s : ℝ) (S0 : Matrix (Fin 3) (Fin 3) ℝ) (h0 : S0.trace = 0) :
    let S := s • (1 : Matrix (Fin 3) (Fin 3) ℝ) + S0
    a * S.trace ^ 2 + b * (S * S).trace = 3 * (3 * a + b) * s ^ 2 + b * (S0 * S0).trace := by
  intro S
  have htr : S.trace = 3 * s := by
    simp only [S, trace_add, trace_smul, trace_one, h0, Fintype.card_fin, smul_eq_mul]; ring
  have hsq : (S * S).trace = 3 * s ^ 2 + (S0 * S0).trace := by
    simp only [S, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      trace_add, trace_smul, trace_one, h0, Fintype.card_fin, smul_eq_mul]
    ring
  rw [htr, hsq]; ring

theorem isotropic_posdef (a b : ℝ) :
    (∀ s : ℝ, ∀ t : ℝ, (s ≠ 0 ∨ t ≠ 0) → 0 < 3 * (3 * a + b) * s ^ 2 + b * t ^ 2) ↔
      0 < b ∧ 0 < 3 * a + b := by
  constructor
  · intro h
    have h1 := h 0 1 (Or.inr one_ne_zero)
    have h2 := h 1 0 (Or.inl one_ne_zero)
    constructor <;> nlinarith
  · rintro ⟨hb, hab⟩ s t hst
    rcases hst with hs | ht
    · have : 0 < s ^ 2 := by positivity
      nlinarith [sq_nonneg t]
    · have : 0 < t ^ 2 := by positivity
      nlinarith [sq_nonneg s]

theorem angular_moduli :
    (2 : ℝ) * (1 / 15) = 2 / 15 ∧ (1 : ℝ) / 15 + (2 / 15) / 3 = 1 / 9 ∧ ((1 : ℝ) / 15) / (1 / 9) = 3 / 5 := by
  norm_num

theorem hs_ratio :
    let Sph : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0]
    let SE : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 3, 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3]
    (Sph * Sph).trace / (SE * SE).trace = 3 / 2 := by
  intro Sph SE
  simp [Sph, SE, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; norm_num

theorem dewitt_volume :
    let SE : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 3, 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3]
    (SE * SE).trace - 1 / 2 * SE.trace ^ 2 = -1 / 6 := by
  intro SE
  simp [SE, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; norm_num

end QEG.PaperIII

namespace QEG.PaperIII

open Matrix

/-- Lemma 10.23: a rotation `R_φ` of the transverse plane acts on the TT basis
`ε₊ = diag(1,−1)`, `ε× = offdiag(1,1)` by the angle `2φ` (transverse weight two). -/
theorem tt_weight_two (φ : ℝ) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]
    let ep : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let ex : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    R * ep * Rᵀ = Real.cos (2 * φ) • ep + Real.sin (2 * φ) • ex ∧
      R * ex * Rᵀ = -Real.sin (2 * φ) • ep + Real.cos (2 * φ) • ex := by
  intro R ep ex
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq φ
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [R, ep, ex, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> nlinarith [h]

/-- Lemma 10.23: the simple shear `γ e₁ ⊗ e₂` is the strain `(γ/2) ε×` plus the rotation `(γ/2) J_E`;
a traceless gradient `λ ε× + ω J_E` has `det = −(λ² − ω²)`. -/
theorem simple_shear (γ l ω : ℝ) :
    !![0, γ; 0, 0] = (γ / 2) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) + (γ / 2) • !![0, 1; -1, 0] ∧
      (l • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) + ω • !![0, 1; -1, 0]).det = -(l ^ 2 - ω ^ 2) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [Matrix.det_fin_two]; ring

/-- Lemma 10.24: with `∫T^{ij} = 0` (von Laue), the integrated trace `∫T^{00} − Σᵢ∫T^{ii}` is the rest
energy; the conformal variation `δG = 2εG` gives `−(2c)⁻¹ T^{μν} 2ε G_{μν} = −(ε/c) T^μ_μ`. -/
theorem trace_rest_energy (E : ℝ) (Tii : Fin 3 → ℝ) (hvl : ∀ i, Tii i = 0) :
    E - ∑ i, Tii i = E := by simp [hvl]

theorem conformal_coupling (c ε trT : ℝ) (hc : c ≠ 0) : -(1 / (2 * c)) * (2 * ε * trT) = -(ε / c) * trT := by
  field_simp

/-- Lemma 10.25: the conformal chart `S = εI₃` has `C(I₃) = 1` and would give `C(S_ph)/C(I₃) = 1/15`,
a factor `9` below `3/5`; the change `q = 3ε` maps `k ↦ 9k`, `J ↦ 3J` and leaves `J²/k` unchanged. -/
theorem conformal_chart :
    ((3 : ℝ) ^ 2 + 2 * 3) / 15 = 1 ∧ ((1 : ℝ) / 15) / 1 * 9 = 3 / 5 ∧
      ∀ J k : ℝ, k ≠ 0 → (3 * J) ^ 2 / (9 * k) = J ^ 2 / k := by
  refine ⟨by norm_num, by norm_num, fun J k hk => by field_simp; ring⟩

end QEG.PaperIII
