module

public import QEG.Helicity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# QEG, Paper I, Section 8.3: orbit action and oscillator levels

* `orbit_action`: on the closed orbit of the Hamiltonian flow, the canonical action
  `J_γ = (2π)⁻¹ ∮ p dq` equals `E/ω`, so it scales quadratically with the amplitude
  (`orbit_action_scaling`).
* `ladder_hamiltonian`: in any complex algebra with `[Q, P] = iħ`, the ladder
  operators `a = √(mω/2ħ) Q + i (2mωħ)^{-1/2} P`, `a† = √(mω/2ħ) Q - i (2mωħ)^{-1/2} P`
  give `P²/2m + mω²Q²/2 = ħω (a†a + ½)`.
* `circular_number`, `circular_ccr`: the circular combinations
  `a± = (a₁ ∓ i a₂)/√2` satisfy the canonical relations and
  `a₊†a₊ + a₋†a₋ = a₁†a₁ + a₂†a₂`, so `Ĥ = ħω(N₊ + N₋ + 1)` (Eq. 8.4).
* `circular_rotation`: a rotation of the polarization plane by `φ` multiplies `a±`
  by `e^{∓iφ}`: the two circular quanta carry opposite helicity.
-/

namespace QEG.Fock

open Real intervalIntegral QEG.Helicity

/-! ## The canonical action of the closed orbit -/

/-- The canonical action `(2π)⁻¹ ∫ p · q̇ dt` over one period of the flow, with
`q̇ = p/m` (`flow_hamilton`). -/
noncomputable def orbitAction (m ω : ℝ) (x : Z) : ℝ :=
  (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π / ω),
    (flow m ω x t 2 * (flow m ω x t 2 / m) + flow m ω x t 3 * (flow m ω x t 3 / m))

/-- **`J_γ = E/ω`.** -/
theorem orbit_action (m ω : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) (x : Z) :
    orbitAction m ω x = H m ω x / ω := by
  set A := (x 2 ^ 2 + x 3 ^ 2) / m
  set B := m * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
  set C := -(2 * ω * (x 0 * x 2 + x 1 * x 3))
  let F : ℝ → ℝ := fun u => A * cos u ^ 2 + B * sin u ^ 2 + C * (sin u * cos u)
  have hpt : ∀ t, flow m ω x t 2 * (flow m ω x t 2 / m) + flow m ω x t 3 * (flow m ω x t 3 / m)
      = F (ω * t) := by
    intro t
    simp only [flow, Jf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, F, A, B, C]
    simp
    field_simp
    try ring
  have hint : ∫ t in (0 : ℝ)..(2 * π / ω), F (ω * t) = ω⁻¹ * ∫ u in (0 : ℝ)..(2 * π), F u := by
    rw [intervalIntegral.integral_comp_mul_left F hω]
    simp only [mul_zero, smul_eq_mul]
    congr 2
    try field_simp
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 (2 * π) :=
    fun f hf => hf.intervalIntegrable _ _
  have hF : ∫ u in (0 : ℝ)..(2 * π), F u = A * π + B * π := by
    simp only [F]
    rw [intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
    simp
    try ring
  unfold orbitAction
  simp only [hpt]
  rw [hint, hF]
  simp only [H, A, B]
  field_simp
  try ring

/-- The orbit action scales quadratically with the amplitude. -/
theorem orbit_action_scaling (m ω : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) (x : Z) (lam : ℝ) :
    orbitAction m ω (lam • x) = lam ^ 2 * orbitAction m ω x := by
  rw [orbit_action m ω hm hω, orbit_action m ω hm hω]
  simp [H]
  ring

/-! ## Ladder operators -/

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **Oscillator levels.** If `[Q, P] = iħ` and the real constants `α, β` are
`α² = mω/2ħ`, `β² = 1/(2mωħ)`, `αβ = 1/(2ħ)`, then with `a = αQ + iβP`,
`a† = αQ - iβP`: `P²/2m + mω²Q²/2 = ħω (a†a + ½)`. -/
theorem ladder_hamiltonian (m ω ħ α β : ℂ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hω : ω ≠ 0)
    (hα : α ^ 2 = m * ω / (2 * ħ)) (hβ : β ^ 2 = 1 / (2 * m * ω * ħ)) (hαβ : α * β = 1 / (2 * ħ))
    (Q P : R) (hQP : Q * P - P * Q = (Complex.I * ħ) • (1 : R)) :
    (1 / (2 * m)) • (P * P) + (m * ω ^ 2 / 2) • (Q * Q) =
      (ħ * ω) • ((α • Q - (Complex.I * β) • P) * (α • Q + (Complex.I * β) • P) +
        (1 / 2 : ℂ) • (1 : R)) := by
  have hexp : (α • Q - (Complex.I * β) • P) * (α • Q + (Complex.I * β) • P) =
      (α ^ 2) • (Q * Q) + (β ^ 2) • (P * P) + (Complex.I * (α * β)) • (Q * P - P * Q) := by
    simp only [sub_mul, mul_add, smul_mul_smul_comm, mul_sub, smul_sub]
    have hI : Complex.I * β * (Complex.I * β) = -(β ^ 2) := by
      rw [show Complex.I * β * (Complex.I * β) = Complex.I ^ 2 * β ^ 2 by ring, Complex.I_sq]; ring
    rw [hI]
    module
  rw [hexp, hQP, hα, hβ, hαβ, smul_smul]
  have hI2 : Complex.I * (1 / (2 * ħ)) * (Complex.I * ħ) = -(1 / 2) := by
    rw [show Complex.I * (1 / (2 * ħ)) * (Complex.I * ħ) = Complex.I ^ 2 * (ħ / (2 * ħ)) by ring,
      Complex.I_sq]
    field_simp
  rw [hI2]
  simp only [smul_add, smul_smul]
  have h1 : ħ * ω * (m * ω / (2 * ħ)) = m * ω ^ 2 / 2 := by field_simp
  have h2 : ħ * ω * (1 / (2 * m * ω * ħ)) = 1 / (2 * m) := by field_simp
  rw [h1, h2]
  module

/-- The circular combinations `a± = c (a₁ ∓ i a₂)` and `a±† = c (a₁† ± i a₂†)` with
`c² = 1/2`. -/
def circ (c : ℂ) (s : ℂ) (x y : R) : R := c • (x + (s * Complex.I) • y)

/-- **`a₊†a₊ + a₋†a₋ = a₁†a₁ + a₂†a₂`**, so `Ĥ = ħω (N₊ + N₋ + 1)`. -/
theorem circular_number (c : ℂ) (hc : c ^ 2 = 1 / 2) (a₁ a₂ b₁ b₂ : R) :
    circ c 1 b₁ b₂ * circ c (-1) a₁ a₂ + circ c (-1) b₁ b₂ * circ c 1 a₁ a₂ =
      b₁ * a₁ + b₂ * a₂ := by
  unfold circ
  simp only [smul_add, add_mul, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq, hc] <;> ring_nf

/-- **The circular quanta obey the canonical relations**: `[a±, a±†] = 1` and
`[a₊, a₋†] = 0`, given `[a_r, a_s†] = δ_{rs}` and `[a_r, a_s] = 0 = [a_r†, a_s†]`. -/
theorem circular_ccr (c : ℂ) (hc : c ^ 2 = 1 / 2) (a₁ a₂ b₁ b₂ : R)
    (h11 : a₁ * b₁ - b₁ * a₁ = 1) (h22 : a₂ * b₂ - b₂ * a₂ = 1)
    (h12 : a₁ * b₂ - b₂ * a₁ = 0) (h21 : a₂ * b₁ - b₁ * a₂ = 0) :
    circ c (-1) a₁ a₂ * circ c 1 b₁ b₂ - circ c 1 b₁ b₂ * circ c (-1) a₁ a₂ = 1 ∧
    circ c 1 a₁ a₂ * circ c (-1) b₁ b₂ - circ c (-1) b₁ b₂ * circ c 1 a₁ a₂ = 1 ∧
    circ c (-1) a₁ a₂ * circ c (-1) b₁ b₂ - circ c (-1) b₁ b₂ * circ c (-1) a₁ a₂ = 0 := by
  have hI : ∀ s t : ℂ, s * Complex.I * (t * Complex.I) = -(s * t) := by
    intro s t
    rw [show s * Complex.I * (t * Complex.I) = Complex.I ^ 2 * (s * t) by ring, Complex.I_sq]; ring
  have hcc : c * c = 1 / 2 := by rw [← hc]; ring
  have e11 : b₁ * a₁ = a₁ * b₁ - 1 := by rw [← h11]; abel
  have e22 : b₂ * a₂ = a₂ * b₂ - 1 := by rw [← h22]; abel
  have e12 : b₂ * a₁ = a₁ * b₂ := by rw [sub_eq_zero] at h12; exact h12.symm
  have e21 : b₁ * a₂ = a₂ * b₁ := by rw [sub_eq_zero] at h21; exact h21.symm
  have hb1 : b₁ * a₁ = a₁ * b₁ - 1 := e11
  unfold circ
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [smul_add, add_mul, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      e11, e22, e12, e21, mul_sub, sub_mul, smul_sub, mul_one, one_mul]
    match_scalars <;> ring_nf <;> simp [Complex.I_sq, hc] <;> ring_nf

/-- **Opposite helicities.** A rotation of the polarization plane by `φ`,
`(a₁, a₂) ↦ (cos φ a₁ - sin φ a₂, sin φ a₁ + cos φ a₂)`, multiplies `a±` by `e^{∓iφ}`. -/
theorem circular_rotation (c : ℂ) (φ : ℝ) (a₁ a₂ : R) :
    circ c (-1) ((Real.cos φ : ℂ) • a₁ - (Real.sin φ : ℂ) • a₂)
        ((Real.sin φ : ℂ) • a₁ + (Real.cos φ : ℂ) • a₂) =
      Complex.exp (-(φ * Complex.I)) • circ c (-1) a₁ a₂ ∧
    circ c 1 ((Real.cos φ : ℂ) • a₁ - (Real.sin φ : ℂ) • a₂)
        ((Real.sin φ : ℂ) • a₁ + (Real.cos φ : ℂ) • a₂) =
      Complex.exp (φ * Complex.I) • circ c 1 a₁ a₂ := by
  have he : Complex.exp (φ * Complex.I) = Real.cos φ + Real.sin φ * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he' : Complex.exp (-(φ * Complex.I)) = Real.cos φ - Real.sin φ * Complex.I := by
    rw [show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  unfold circ
  refine ⟨?_, ?_⟩
  · rw [he']
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf
  · rw [he]
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

end QEG.Fock
