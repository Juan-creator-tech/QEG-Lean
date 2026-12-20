module

public import Mathlib
public import QEG.Unification.DirectionalComparison
public import QEG.Unification.SphereMoment

/-!
# The static readings of one modulus (Section 7)

The comparison is quadratic in the prescribed strain (`comparison_smul`), so the energy of a
prescribed datum along a strain direction has a unique stiffness, `κ C(S)` (`stiffness_reading`,
`stiffness_sphere`). The Coulomb stiffness is the stiffness of the unit transverse shear and the
Newton compliance the inverse of the stiffness of the unit volume strain; then `K_e = κ/15`,
`𝒢 = 9/κ` and `𝒢 K_e = 3/5` (`static_readings`).
-/

@[expose] public section

namespace QEG.Unification

open Matrix

/-- The comparison is quadratic in the prescribed strain. -/
theorem comparison_smul (q : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    comparison (q • S) = q ^ 2 * comparison S := by
  simp only [comparison, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The stiffness of a prescribed strain direction.** The energy of the prescribed datum `q` along
the strain `S`, read from the record comparison with the modulus `κ`, is quadratic in `q`; its
coefficient is `κ C(S)`, and it is the only number with this property. -/
theorem stiffness_reading (κ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (K : ℝ) :
    (∀ q : ℝ, κ * comparison (q • S) = K * q ^ 2) ↔ K = κ * comparison S := by
  constructor
  · intro h
    have := h 1
    rw [one_smul, one_pow, mul_one] at this
    exact this.symm
  · rintro rfl q
    rw [comparison_smul]; ring

/-- **The static readings** (Section 7). The Coulomb stiffness `K_e` is the coefficient of the
energy of a prescribed transverse flux, the unit shear `S_ph`, quadratic in the prescribed datum;
the Newton compliance `𝒢` is the inverse of the stiffness of the unit volume strain `S_E` (a rest
energy read as an inverse residue). Both are readings of the same record comparison, the mean
square of the null record over the unit directions (`comparison_sphere`). Then
`K_e = κ/15`, `𝒢 = 9/κ` and `𝒢 K_e = 3/5`: the modulus cancels. -/
theorem static_readings {κ : ℝ} (hκ : κ ≠ 0) (Ke KE G : ℝ)
    (hKe : ∀ q : ℝ, κ * comparison (q • Sph) = Ke * q ^ 2)
    (hKE : ∀ q : ℝ, κ * comparison (q • SE) = KE * q ^ 2) (hG : G * KE = 1) :
    Ke = κ / 15 ∧ G = 9 / κ ∧ G * Ke = 3 / 5 := by
  have h1 := (stiffness_reading κ Sph Ke).mp hKe
  have h2 := (stiffness_reading κ SE KE).mp hKE
  rw [comparison_Sph] at h1
  rw [comparison_SE] at h2
  subst h1 h2
  have hG' : G = 9 / κ := by field_simp at hG ⊢; linarith
  refine ⟨by ring, hG', ?_⟩
  rw [hG']; field_simp; norm_num

/-- The readings computed directly from the sphere: the stiffness of a strain is `κ` times the mean
square of its null record over the unit directions. -/
theorem stiffness_sphere (κ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ) :
    κ * comparison (q • S) =
      (κ * ((∫ n, (∑ i, ∑ j, S i j * co i n * co j n) ^ 2 ∂σ) / σu)) * q ^ 2 := by
  rw [comparison_smul, comparison_sphere]; ring

end QEG.Unification
