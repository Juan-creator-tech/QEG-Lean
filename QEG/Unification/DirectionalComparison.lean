module

public import Mathlib
public import QEG.PaperIII.ExchangeGram

@[expose] public section

/-!
# Gravity and electromagnetism: shear and volume readings of one comparison

The directional record comparison of a spatial strain `S` is
`C(S) = ∑ S_ij S_kl M_ijkl` with the isotropic fourth moment
`M_ijkl = (δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk) / 15` of the unit directions.

* `comparison_eq`: `C(S) = ((tr S)² + 2 tr S²) / 15` for symmetric `S`.
* `comparison_moduli`: `C(S) = 2 μ |S^TF|² + K (tr S)²` with `μ = 1/15`, `K = 1/9`.
* `three_fifths`: `μ / K = 3/5`; equivalently the comparison obeys the Cauchy relation
  `λ = μ` of a central-force elastic medium.
* `static_reciprocity`: for the transverse unit shear `S_ph = diag(½, -½, 0)` and the volume
  strain `S_E = I/3`, the Coulomb stiffness `κ C(S_ph)` and the Newton compliance
  `(κ C(S_E))⁻¹` have product `3/5` for every value of the single modulus `κ ≠ 0`.

That `M` is the mean of `n_i n_j n_k n_l` over the unit sphere, and `C(S)` the mean square of
the null record `n ↦ ⟨n, S n⟩`, is proved in `SphereMoment` (`sphere_moment`,
`comparison_sphere`).
-/

namespace QEG.Unification

open Matrix

/-- Isotropic fourth moment of the unit directions in three dimensions. -/
noncomputable def moment4 (i j k l : Fin 3) : ℝ :=
  ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
   (if i = k then 1 else 0) * (if j = l then 1 else 0) +
   (if i = l then 1 else 0) * (if j = k then 1 else 0)) / 15

/-- Directional record comparison. -/
noncomputable def comparison (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, S i j * S k l * moment4 i j k l

theorem comparison_eq (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) :
    comparison S = ((trace S) ^ 2 + 2 * trace (S * S)) / 15 := by
  have h01 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS 0) 1
  have h02 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS 0) 2
  have h12 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS 1) 2
  have hSS : trace (S * S) = ∑ i, ∑ k, S i k * S k i := by
    simp [trace, Matrix.mul_apply]
  rw [hSS]
  simp only [comparison, moment4, trace, diag, Fin.sum_univ_three]
  simp
  rw [h01, h02, h12]
  ring

/-- Trace-free part. -/
noncomputable def traceFree (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  S - (trace S / 3) • 1

theorem comparison_moduli (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) :
    comparison S = 2 * (1 / 15) * trace (traceFree S * traceFree S) + (1 / 9) * (trace S) ^ 2 := by
  rw [comparison_eq S hS]
  simp only [traceFree, trace, diag, Matrix.mul_apply, Fin.sum_univ_three]
  simp
  ring

theorem three_fifths : ((1 : ℝ) / 15) / (1 / 9) = 3 / 5 := by
  first
  | exact QEG.PaperIII.shape_moment
  | apply QEG.PaperIII.shape_moment <;> assumption

/-- Transverse unit shear. -/
noncomputable def Sph : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 0, 0; 0, -1 / 2, 0; 0, 0, 0]

/-- Unit volume strain. -/
noncomputable def SE : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • 1

theorem comparison_Sph : comparison Sph = 1 / 15 := by
  rw [comparison_eq _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [Sph])]
  simp [Sph, trace, Fin.sum_univ_three]
  norm_num

theorem comparison_SE : comparison SE = 1 / 9 := by
  rw [comparison_eq _ (by simp [SE])]
  simp [SE, trace]
  norm_num

/-- **Static modal reciprocity.** -/
theorem static_reciprocity {κ : ℝ} (hκ : κ ≠ 0) :
    (κ * comparison SE)⁻¹ * (κ * comparison Sph) = 3 / 5 := by
  rw [comparison_SE, comparison_Sph]
  field_simp
  norm_num

end QEG.Unification
