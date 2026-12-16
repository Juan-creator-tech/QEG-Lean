module

public import Mathlib

@[expose] public section

/-!
# Quantum gravity, tanda 2: each tensor mode obeys the classical equation exactly

A tensor mode of frequency `ω` is a pair `q, p` with `q p - p q = iħ` and quadratic
Hamiltonian `H = ½ (p² + ω² q²)`. With the Heisenberg derivative `D X = (i/ħ)(H X - X H)`:

* `heis_q`, `heis_p`: `D q = p` and `D p = -ω² q`, exactly the classical Hamilton
  equations of the mode.
* `expectation_classical`: in every state (any linear functional on the algebra) the
  expectation values follow the classical equations. Hence coherent states of high
  occupation carry the classical (linearized Einstein) field, with the same `ħ` and the
  same action: tensor quanta and classical waves are two regimes of one sector.
-/

namespace QEG.Gravity

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The Hamiltonian of one mode. -/
noncomputable def modeH (ω : ℝ) (q p : R) : R :=
  (1 / 2 : ℂ) • (p * p + ((ω ^ 2 : ℝ) : ℂ) • (q * q))

/-- The Heisenberg derivative. -/
noncomputable def heisD (ħ ω : ℝ) (q p X : R) : R :=
  (Complex.I / (ħ : ℂ)) • (modeH ω q p * X - X * modeH ω q p)

theorem pp_q (c : ℂ) {q p : R} (h : p * q = q * p - c • 1) :
    p * p * q = q * p * p - (2 * c) • p := by
  calc p * p * q = p * (p * q) := mul_assoc _ _ _
    _ = p * (q * p - c • 1) := by rw [h]
    _ = p * q * p - c • p := by rw [mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
    _ = (q * p - c • 1) * p - c • p := by rw [h]
    _ = q * p * p - (2 * c) • p := by
      rw [sub_mul, smul_mul_assoc, one_mul, two_mul, add_smul]; abel

theorem qq_p (c : ℂ) {q p : R} (h : p * q = q * p - c • 1) :
    q * q * p = p * q * q + (2 * c) • q := by
  have h' : q * p = p * q + c • 1 := by rw [h]; abel
  calc q * q * p = q * (q * p) := mul_assoc _ _ _
    _ = q * (p * q + c • 1) := by rw [h']
    _ = q * p * q + c • q := by rw [mul_add, mul_smul_comm, mul_one, ← mul_assoc]
    _ = (p * q + c • 1) * q + c • q := by rw [h']
    _ = p * q * q + (2 * c) • q := by
      rw [add_mul, smul_mul_assoc, one_mul, two_mul, add_smul]; abel

theorem heis_q (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) :
    heisD ħ ω q p q = p := by
  have h : p * q = q * p - (Complex.I * (ħ : ℂ)) • 1 := by rw [← hcomm]; abel
  have e1 := pp_q _ h
  unfold heisD modeH
  have hq : (p * p + ((ω ^ 2 : ℝ) : ℂ) • (q * q)) * q - q * (p * p + ((ω ^ 2 : ℝ) : ℂ) • (q * q)) =
      -(2 * (Complex.I * (ħ : ℂ))) • p := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e1, mul_assoc q q q, ← mul_assoc q p p]
    rw [neg_smul]; abel
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hq, smul_smul, smul_smul]
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have : Complex.I / (ħ : ℂ) * (1 / 2 : ℂ) * -(2 * (Complex.I * (ħ : ℂ))) = 1 := by
    field_simp; rw [Complex.I_sq]; ring
  rw [this, one_smul]

theorem heis_p (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) :
    heisD ħ ω q p p = -(((ω ^ 2 : ℝ) : ℂ) • q) := by
  have h : p * q = q * p - (Complex.I * (ħ : ℂ)) • 1 := by rw [← hcomm]; abel
  have e2 := qq_p _ h
  unfold heisD modeH
  have hp : (p * p + ((ω ^ 2 : ℝ) : ℂ) • (q * q)) * p - p * (p * p + ((ω ^ 2 : ℝ) : ℂ) • (q * q)) =
      (((ω ^ 2 : ℝ) : ℂ) * (2 * (Complex.I * (ħ : ℂ)))) • q := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e2, mul_assoc p p p, ← mul_assoc p q q,
      smul_add, smul_smul]
    abel
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hp, smul_smul, smul_smul]
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have : Complex.I / (ħ : ℂ) * (1 / 2 : ℂ) * (((ω ^ 2 : ℝ) : ℂ) * (2 * (Complex.I * (ħ : ℂ)))) =
      -((ω ^ 2 : ℝ) : ℂ) := by
    field_simp; rw [Complex.I_sq]; ring
  rw [this, neg_smul]

/-- **Expectation values follow the classical equations** in every state. -/
theorem expectation_classical (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) (φ : R →ₗ[ℂ] ℂ) :
    φ (heisD ħ ω q p q) = φ p ∧ φ (heisD ħ ω q p p) = -((ω ^ 2 : ℝ) : ℂ) * φ q := by
  refine ⟨by rw [heis_q ħ ω hħ hcomm], ?_⟩
  rw [heis_p ħ ω hħ hcomm, map_neg, map_smul, smul_eq_mul, neg_mul]

end QEG.Gravity
