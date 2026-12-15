module

public import Mathlib

@[expose] public section

/-!
# Curvature-squared terms: the quartic symbol and Gauss–Bonnet

About the flat carrier (`η = diag(1,-1,-1,-1)`), a plane wave of momentum `k` and symmetric
polarization `h` has linearized Riemann tensor (up to a factor)
`R_{μνρσ} = k_ν k_ρ h_{μσ} + k_μ k_σ h_{νρ} - k_μ k_ρ h_{νσ} - k_ν k_σ h_{μρ}`.
The second variations of `R²`, `R_{μν}R^{μν}` and `R_{μνρσ}R^{μνρσ}` have the quartic symbols
`QR2`, `QRic`, `QRiem`.

* `gauss_bonnet_symbol`: `QRiem - 4 QRic + QR2 = 0` for every `k` and every symmetric `h`;
* `quartic_symbol_zero_iff`: a combination `a R² + b R_{μν}R^{μν} + c R_{μνρσ}R^{μνρσ}` has
  vanishing quartic symbol if and only if it is a multiple of the Gauss–Bonnet combination
  `(a, b, c) = t (1, -4, 1)`.

A carrier Hessian whose symbol is quadratic in `k` (one simple pole) therefore admits no
curvature-squared term other than the Gauss–Bonnet density, a total divergence in four
dimensions.
-/

namespace QEG.Unification.GB

/-- The Minkowski signs. -/
def e : Fin 4 → ℝ := ![1, -1, -1, -1]

def riem (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (μ ν ρ σ : Fin 4) : ℝ :=
  k ν * k ρ * h μ σ + k μ * k σ * h ν ρ - k μ * k ρ * h ν σ - k ν * k σ * h μ ρ

def ric (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (ν σ : Fin 4) : ℝ :=
  ∑ μ, e μ * riem k h μ ν μ σ

def rsc (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ ν, e ν * ric k h ν ν

def QR2 (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ := rsc k h ^ 2

def QRic (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ ν, ∑ σ, e ν * e σ * ric k h ν σ ^ 2

def QRiem (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ ρ, ∑ σ, e μ * e ν * e ρ * e σ * riem k h μ ν ρ σ ^ 2

set_option maxHeartbeats 0 in
/-- **The Gauss–Bonnet combination has no quartic symbol.** -/
theorem gauss_bonnet_symbol (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (hh : ∀ i j, h i j = h j i) :
    QRiem k h - 4 * QRic k h + QR2 k h = 0 := by
  simp only [QRiem, QRic, QR2, rsc, ric, riem, Fin.sum_univ_four, e]
  simp only [hh 1 0, hh 2 0, hh 3 0, hh 2 1, hh 3 1, hh 3 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  ring

/-- First test configuration: `k = (1,0,0,0)`, `h_{11} = 1`. -/
def k0 : Fin 4 → ℝ := ![1, 0, 0, 0]
def h1 : Fin 4 → Fin 4 → ℝ := fun i j => if i = 1 ∧ j = 1 then 1 else 0
def h2 : Fin 4 → Fin 4 → ℝ := fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

theorem test1 : QR2 k0 h1 = 4 ∧ QRic k0 h1 = 2 ∧ QRiem k0 h1 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [QRiem, QRic, QR2, rsc, ric, riem, Fin.sum_univ_four, e, k0, h1] <;> norm_num

theorem test2 : QR2 k0 h2 = 0 ∧ QRic k0 h2 = 2 ∧ QRiem k0 h2 = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [QRiem, QRic, QR2, rsc, ric, riem, Fin.sum_univ_four, e, k0, h2] <;> norm_num

/-- **Only the Gauss–Bonnet combination has no quartic symbol.** -/
theorem quartic_symbol_zero_iff (a b c : ℝ) :
    (∀ k (h : Fin 4 → Fin 4 → ℝ), (∀ i j, h i j = h j i) →
        a * QR2 k h + b * QRic k h + c * QRiem k h = 0) ↔
      ∃ t : ℝ, a = t ∧ b = -4 * t ∧ c = t := by
  constructor
  · intro H
    have s1 : ∀ i j, h1 i j = h1 j i := by intro i j; unfold h1; fin_cases i <;> fin_cases j <;> simp
    have s2 : ∀ i j, h2 i j = h2 j i := by intro i j; unfold h2; fin_cases i <;> fin_cases j <;> simp
    have e1 := H k0 h1 s1
    have e2 := H k0 h2 s2
    obtain ⟨r1, c1, m1⟩ := test1
    obtain ⟨r2, c2, m2⟩ := test2
    rw [r1, c1, m1] at e1
    rw [r2, c2, m2] at e2
    exact ⟨c, by linarith, by linarith, rfl⟩
  · rintro ⟨t, ha, hb, hc⟩ k h hh
    rw [ha, hb, hc]
    linear_combination t * gauss_bonnet_symbol k h hh

theorem riem_smul (l : ℝ) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (μ ν ρ σ : Fin 4) :
    riem (l • k) h μ ν ρ σ = l ^ 2 * riem k h μ ν ρ σ := by
  simp only [riem, Pi.smul_apply, smul_eq_mul]; ring

theorem ric_smul (l : ℝ) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (ν σ : Fin 4) :
    ric (l • k) h ν σ = l ^ 2 * ric k h ν σ := by
  simp only [ric, riem_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem quartic_smul (a b c l : ℝ) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) :
    a * QR2 (l • k) h + b * QRic (l • k) h + c * QRiem (l • k) h
      = l ^ 4 * (a * QR2 k h + b * QRic k h + c * QRiem k h) := by
  have h1 : QR2 (l • k) h = l ^ 4 * QR2 k h := by
    simp only [QR2, rsc, ric_smul]
    rw [show ∑ ν, e ν * (l ^ 2 * ric k h ν ν) = l ^ 2 * ∑ ν, e ν * ric k h ν ν by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring]
    ring
  have h2 : QRic (l • k) h = l ^ 4 * QRic k h := by
    simp only [QRic, ric_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
  have h3 : QRiem (l • k) h = l ^ 4 * QRiem k h := by
    simp only [QRiem, riem_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [h1, h2, h3]; ring

/-- **Exclusion of curvature-squared terms by the one-pole symbol.** Suppose the symbol of
the second variation of `ζ R + a R² + b R_{μν}R^{μν} + c R_{μνρσ}R^{μνρσ}` at the flat carrier,
`ζ S₂ + (a QR2 + b QRic + c QRiem)`, equals a multiple `U S₂` of a symbol `S₂` quadratic in
`k` (the Fierz–Pauli symbol with one simple pole). Then `(a, b, c)` is a multiple of the
Gauss–Bonnet combination. -/
theorem curvature_squared_excluded (a b c ζ U : ℝ)
    (S₂ : (Fin 4 → ℝ) → (Fin 4 → Fin 4 → ℝ) → ℝ)
    (hS : ∀ (l : ℝ) k h, S₂ (l • k) h = l ^ 2 * S₂ k h)
    (H : ∀ k (h : Fin 4 → Fin 4 → ℝ), (∀ i j, h i j = h j i) →
      ζ * S₂ k h + (a * QR2 k h + b * QRic k h + c * QRiem k h) = U * S₂ k h) :
    ∃ t : ℝ, a = t ∧ b = -4 * t ∧ c = t := by
  rw [← quartic_symbol_zero_iff]
  intro k h hh
  have e1 := H k h hh
  have e2 := H ((2 : ℝ) • k) h hh
  rw [hS, quartic_smul] at e2
  set q := a * QR2 k h + b * QRic k h + c * QRiem k h
  nlinarith [e1, e2]

end QEG.Unification.GB
