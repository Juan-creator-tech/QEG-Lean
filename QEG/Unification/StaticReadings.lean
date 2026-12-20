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

/-- **Every unit shear reads `1/15`.** A symmetric traceless strain with `tr S² = 1/2` (the transverse
twist of a unit charge, `S_ph` or any rotation of it) has comparison `1/15`; the reading does not
depend on the representative. -/
theorem comparison_unit_shear (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) (htr : trace S = 0)
    (hsq : trace (S * S) = 1 / 2) : comparison S = 1 / 15 := by
  rw [comparison_eq S hS, htr, hsq]; norm_num

/-- **Every unit volume change reads `1/9`.** A symmetric strain with no trace-free part and unit
trace (the relative volume change of a unit rest energy, `S_E`) has comparison `1/9`. -/
theorem comparison_unit_volume (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S)
    (hiso : traceFree S = 0) (htr : trace S = 1) : comparison S = 1 / 9 := by
  rw [comparison_moduli S hS, hiso, htr]; simp

theorem Sph_unit_shear : Sphᵀ = Sph ∧ trace Sph = 0 ∧ trace (Sph * Sph) = 1 / 2 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Sph], ?_, ?_⟩
  · simp [Sph, trace, Fin.sum_univ_three]; norm_num
  · simp [Sph, trace, Fin.sum_univ_three]; norm_num

theorem SE_unit_volume : SEᵀ = SE ∧ traceFree SE = 0 ∧ trace SE = 1 := by
  refine ⟨by simp [SE], ?_, ?_⟩
  · simp [traceFree, SE, trace]
  · simp [SE, trace]

/-- **The static readings, for any unit shear and any unit volume change** (Section 7). The Coulomb
stiffness is the coefficient of the energy of a prescribed unit transverse shear and the Newton
compliance the inverse of the stiffness of a prescribed unit volume change; neither depends on the
representative strain, and `K_e = κ/15`, `𝒢 = 9/κ`, `𝒢 K_e = 3/5`. -/
theorem static_readings_intrinsic {κ : ℝ} (hκ : κ ≠ 0) (Ssh Svol : Matrix (Fin 3) (Fin 3) ℝ)
    (hsh : Sshᵀ = Ssh ∧ trace Ssh = 0 ∧ trace (Ssh * Ssh) = 1 / 2)
    (hvol : Svolᵀ = Svol ∧ traceFree Svol = 0 ∧ trace Svol = 1) (Ke KE G : ℝ)
    (hKe : ∀ q : ℝ, κ * comparison (q • Ssh) = Ke * q ^ 2)
    (hKE : ∀ q : ℝ, κ * comparison (q • Svol) = KE * q ^ 2) (hG : G * KE = 1) :
    Ke = κ / 15 ∧ G = 9 / κ ∧ G * Ke = 3 / 5 := by
  have h1 := (stiffness_reading κ Ssh Ke).mp hKe
  have h2 := (stiffness_reading κ Svol KE).mp hKE
  rw [comparison_unit_shear Ssh hsh.1 hsh.2.1 hsh.2.2] at h1
  rw [comparison_unit_volume Svol hvol.1 hvol.2.1 hvol.2.2] at h2
  subst h1 h2
  have hG' : G = 9 / κ := by field_simp at hG ⊢; linarith
  refine ⟨by ring, hG', ?_⟩
  rw [hG']; field_simp; norm_num

end QEG.Unification
