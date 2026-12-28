module

public import Mathlib

/-!
# Paper IV, §12: Unruh temperature and horizon entropy (algebraic parts)

Theorem 12.9 (Unruh) and Proposition 12.10 (Wald entropy, Clausius relation). The quantum-field
inputs (Bogoliubov coefficients, Bisognano–Wichmann, the Iyer–Wald Noether charge, Jacobson's
argument) are cited; the identities that turn them into the stated formulas are proved here.
-/

@[expose] public section

open Real Matrix

namespace QEG.PaperIV.HorizonThermo

/-- **Unruh identities**: with `ϑ_U = ħa/(2πc)`, the Bose exponent `ħω/ϑ_U` is the Rindler
exponent `2πcω/a`, so the Rindler occupations `(e^{2πcω/a} − 1)⁻¹` are the Bose occupations at
`ϑ_U`; and `ħω/2 = πϑ_U(cω)`. -/
theorem unruh_identities {ħ c a ω : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) :
    let ϑU := fun a : ℝ => ħ * a / (2 * π * c)
    ħ * ω / ϑU a = 2 * π * c * ω / a ∧
      (Real.exp (ħ * ω / ϑU a) - 1)⁻¹ = (Real.exp (2 * π * c * ω / a) - 1)⁻¹ ∧
      ħ * ω / 2 = π * ϑU (c * ω) := by
  intro ϑU
  have h1 : ħ * ω / ϑU a = 2 * π * c * ω / a := by
    simp only [ϑU]; field_simp
  refine ⟨h1, by rw [h1], ?_⟩
  simp only [ϑU]; field_simp

/-- The cell case: `ω_cell = c/L` gives `a_* = cω_cell = c²/L`. -/
theorem cell_acceleration {c L : ℝ} (hL : L ≠ 0) : c * (c / L) = c ^ 2 / L := by
  field_simp

/-- **Riemann derivative of the curvature scalar, contracted with a binormal**: for a symmetric
inverse metric `g` and an antisymmetric `ε`, `Σ ½(g^{ac}g^{bd} − g^{ad}g^{bc})ε_{ab}ε_{cd}`
equals `Σ g^{ac}g^{bd}ε_{ab}ε_{cd} = ε_{ab}ε^{ab}`. -/
theorem wald_contraction {n : Type*} [Fintype n] (g ε : Matrix n n ℝ) (hg : gᵀ = g)
    (hε : εᵀ = -ε) :
    ∑ a, ∑ b, ∑ c, ∑ d, (1 / 2 : ℝ) * (g a c * g b d - g a d * g b c) * ε a b * ε c d =
      ∑ a, ∑ b, ∑ c, ∑ d, g a c * g b d * ε a b * ε c d := by
  have hanti : ∀ c d, ε d c = -ε c d := fun c d => by
    have := congrFun (congrFun hε c) d; simpa [transpose_apply] using this
  have hswap : ∑ a, ∑ b, ∑ c, ∑ d, g a d * g b c * ε a b * ε c d =
      -∑ a, ∑ b, ∑ c, ∑ d, g a c * g b d * ε a b * ε c d := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hanti c d]; ring
  have e : ∀ a b c d, (1 / 2 : ℝ) * (g a c * g b d - g a d * g b c) * ε a b * ε c d =
      (1 / 2 : ℝ) * (g a c * g b d * ε a b * ε c d) - (1 / 2 : ℝ) * (g a d * g b c * ε a b * ε c d) :=
    fun a b c d => by ring
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
  ring

/-- The unit binormal of a bifurcation surface in the carrier frame `diag(1, −1, −1, −1)`,
`ε = e⁰ ∧ e¹`, has `ε_{ab}ε^{ab} = −2`. -/
theorem binormal_norm :
    let g : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]
    let ε : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    ∑ a, ∑ b, ∑ c, ∑ d, g a c * g b d * ε a b * ε c d = -2 := by
  intro g ε
  simp [g, ε, Fin.sum_univ_four, diagonal_apply]
  norm_num

/-- **Wald entropy density**: the Noether-charge entropy `S = −2π ∮ (∂L/∂R_{abcd})ε_{ab}ε_{cd}`
of `L = (c³/16πħG)R` (in units of the action quantum), with the contraction `−2`, is
`c³/(4ħG)` per unit area; times `k_B` it is `k_B/(4ℓ_QG²)` with `ℓ_QG² = ħG/c³`. -/
theorem wald_density {k ħ G c : ℝ} (hħ : ħ ≠ 0) (hG : G ≠ 0) (hc : c ≠ 0) :
    -2 * π * (c ^ 3 / (16 * π * ħ * G)) * (-2) = c ^ 3 / (4 * ħ * G) ∧
      k * c ^ 3 / (4 * ħ * G) = k / (4 * (ħ * G / c ^ 3)) := by
  constructor <;> field_simp <;> ring

/-- **Clausius coefficient**: with `ϑ_U = ħa/(2πc)` and entropy density `η = c³/(4ħG)`, the
Clausius relation fixes the coupling of the Raychaudhuri focusing term to the energy flux,
`2π/(ħη) = 8πG/c³`, the coefficient of `8πG/c⁴` in the `x⁰ = ct` chart: the same `G`. -/
theorem clausius_coefficient {ħ G c : ℝ} (hħ : ħ ≠ 0) (hG : G ≠ 0) (hc : c ≠ 0) :
    2 * π / (ħ * (c ^ 3 / (4 * ħ * G))) = 8 * π * G / c ^ 3 := by
  field_simp; ring

/-- **Entropy density in the thermal coupling** (Cor. 12.11): with `G = k_B c²α²ℛ`,
`k_B c³/(4ħG) = c/(4ħα²ℛ)`. -/
theorem entropy_density_coupling {k ħ c α R : ℝ} (hk : k ≠ 0) (hħ : ħ ≠ 0) (hc : c ≠ 0)
    (hα : α ≠ 0) (hR : R ≠ 0) :
    k * c ^ 3 / (4 * ħ * (k * c ^ 2 * α ^ 2 * R)) = c / (4 * ħ * α ^ 2 * R) := by
  field_simp

/-- **Schwarzschild surface gravity** (Thm 12.12): with `R_s = 2GM/c²`,
`c²/(2R_s) = c⁴/(4GM)`. -/
theorem surface_gravity {G M c : ℝ} (hG : G ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0) :
    c ^ 2 / (2 * (2 * G * M / c ^ 2)) = c ^ 4 / (4 * G * M) := by
  field_simp; ring

end QEG.PaperIV.HorizonThermo
