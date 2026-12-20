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

/-- **The Heisenberg derivative acts on the labels as the classical generator** (Theorem
*Quantum evolution*, check on the generators). For a linear observable `φ(a, b) = a q + b p` of one
mode, `D φ(a, b) = φ(-ω² b, a)`: the quantum derivative of a linear observable is the linear
observable of the classically transported label, `(a, b) ↦ (-ω² b, a)`, the generator of the
classical flow `ḃ = a`, `ȧ = -ω² b` on the labels. -/
theorem heis_linear (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) (a b : ℂ) :
    heisD ħ ω q p (a • q + b • p) = (-(((ω ^ 2 : ℝ) : ℂ)) * b) • q + a • p := by
  have hlin : heisD ħ ω q p (a • q + b • p) = a • heisD ħ ω q p q + b • heisD ħ ω q p p := by
    unfold heisD
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_comm a,
      smul_comm b]
    abel
  rw [hlin, heis_q ħ ω hħ hcomm, heis_p ħ ω hħ hcomm, smul_neg, smul_smul, neg_mul, neg_smul,
    mul_comm b]
  abel

/-- The Hamiltonian of finitely many modes, `H₂ = ∑ᵢ ½ (pᵢ² + ωᵢ² qᵢ²)`. -/
noncomputable def modesH {ι : Type*} [Fintype ι] (ω : ι → ℝ) (q p : ι → R) : R :=
  ∑ i, modeH (ω i) (q i) (p i)

/-- The Heisenberg derivative of the many-mode Hamiltonian. -/
noncomputable def heisDs {ι : Type*} [Fintype ι] (ħ : ℝ) (ω : ι → ℝ) (q p : ι → R) (X : R) : R :=
  (Complex.I / (ħ : ℂ)) • (modesH ω q p * X - X * modesH ω q p)

theorem modeH_comm {ω : ℝ} {q p X : R} (hq : q * X = X * q) (hp : p * X = X * p) :
    modeH ω q p * X = X * modeH ω q p := by
  have h1 : p * p * X = X * (p * p) := by rw [mul_assoc, hp, ← mul_assoc, hp, mul_assoc]
  have h2 : q * q * X = X * (q * q) := by rw [mul_assoc, hq, ← mul_assoc, hq, mul_assoc]
  unfold modeH
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2]

/-- **The quantum evolution of the tensor sector on the generators** (Theorem *Quantum
evolution*). For finitely many modes with `[qᵢ, pⱼ] = iħ δᵢⱼ`, `[qᵢ, qⱼ] = [pᵢ, pⱼ] = 0`, the
Heisenberg derivative of `H₂ = ∑ᵢ ½ (pᵢ² + ωᵢ² qᵢ²)` acts on a linear observable
`φ(a, b) = ∑ᵢ (aᵢ qᵢ + bᵢ pᵢ)` as the classical generator on the labels:
`D φ(a, b) = ∑ᵢ ((-ωᵢ² bᵢ) qᵢ + aᵢ pᵢ)`. -/
theorem heis_linear_modes {ι : Type*} [Fintype ι] [DecidableEq ι] (ħ : ℝ) (hħ : ħ ≠ 0)
    (ω : ι → ℝ) {q p : ι → R}
    (hqp : ∀ i j, q i * p j - p j * q i = (if i = j then Complex.I * (ħ : ℂ) else 0) • 1)
    (hqq : ∀ i j, q i * q j = q j * q i) (hpp : ∀ i j, p i * p j = p j * p i)
    (a b : ι → ℂ) :
    heisDs ħ ω q p (∑ i, (a i • q i + b i • p i)) =
      ∑ i, ((-(((ω i ^ 2 : ℝ) : ℂ)) * b i) • q i + a i • p i) := by
  have hcomm : ∀ j X, (∀ i, q i * X = X * q i) → (∀ i, p i * X = X * p i) →
      modeH (ω j) (q j) (p j) * X = X * modeH (ω j) (q j) (p j) :=
    fun j X hq hp => modeH_comm (hq j) (hp j)
  -- the derivative splits over the modes
  have hsplit : ∀ X, heisDs ħ ω q p X = ∑ j, heisD ħ (ω j) (q j) (p j) X := by
    intro X
    simp only [heisDs, heisD, modesH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
  -- off-diagonal modes commute with the generators of another mode
  have hoff : ∀ j i, j ≠ i → heisD ħ (ω j) (q j) (p j) (a i • q i + b i • p i) = 0 := by
    intro j i hji
    have hq1 : q j * q i = q i * q j := hqq j i
    have hp1 : p j * q i = q i * p j := by
      have := hqp i j; rw [if_neg (Ne.symm hji), zero_smul, sub_eq_zero] at this; exact this.symm
    have hq2 : q j * p i = p i * q j := by
      have := hqp j i; rw [if_neg hji, zero_smul, sub_eq_zero] at this; exact this
    have hp2 : p j * p i = p i * p j := hpp j i
    have c1 : modeH (ω j) (q j) (p j) * q i = q i * modeH (ω j) (q j) (p j) := by
      apply modeH_comm
      · exact hq1
      · exact hp1
    have c2 : modeH (ω j) (q j) (p j) * p i = p i * modeH (ω j) (q j) (p j) := by
      apply modeH_comm
      · exact hq2
      · exact hp2
    unfold heisD
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, c1, c2]
    simp
  have hdiag : ∀ i, heisD ħ (ω i) (q i) (p i) (a i • q i + b i • p i) =
      (-(((ω i ^ 2 : ℝ) : ℂ)) * b i) • q i + a i • p i := by
    intro i
    have h := hqp i i
    rw [if_pos rfl] at h
    exact heis_linear ħ (ω i) hħ h (a i) (b i)
  rw [hsplit]
  have hlin : ∀ j, heisD ħ (ω j) (q j) (p j) (∑ i, (a i • q i + b i • p i)) =
      ∑ i, heisD ħ (ω j) (q j) (p j) (a i • q i + b i • p i) := by
    intro j
    simp only [heisD, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  simp_rw [hlin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => hoff j i hji) (by simp), hdiag]

end QEG.Gravity
