module

public import QEG.Frames

/-!
# Lovelock's theorem at linear order

In momentum space, with `η = diag(1,-1,-1,-1)`, the most general symmetric tensor that is linear
in a symmetric `h` and quadratic in the momentum `k` is
`T = a k² h + b k k tr h + c (k (hk) + (hk) k) + d η (k h k) + e η k² tr h`.
It is identically divergence free and gauge invariant (`h ↦ h + kξ + ξk`) exactly when
`(a, b, c, d, e) = a (1, 1, -1, 1, -1)`: a multiple of the linearized Einstein tensor.
-/

@[expose] public section

namespace QEG.Foundations.Lovelock

open QEG.Foundations

/-- Diagonal of the carrier metric. -/
def eta (μ : Fin 4) : ℝ := if μ = t0 then 1 else -1

/-- `k²`. -/
def sq (κ : Fin 4 → ℝ) : ℝ := ∑ μ, eta μ * κ μ ^ 2

/-- `tr h`. -/
def tr (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, eta μ * h μ μ

/-- `(h k)_ν`. -/
def hk (h : Fin 4 → Fin 4 → ℝ) (κ : Fin 4 → ℝ) (ν : Fin 4) : ℝ := ∑ α, eta α * h ν α * κ α

/-- `k h k`. -/
def khk (h : Fin 4 → Fin 4 → ℝ) (κ : Fin 4 → ℝ) : ℝ := ∑ α, eta α * κ α * hk h κ α

/-- The general covariant ansatz. -/
def T (a b c d e : ℝ) (κ : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  a * sq κ * h μ ν + b * κ μ * κ ν * tr h + c * (κ μ * hk h κ ν + κ ν * hk h κ μ) +
    (if μ = ν then eta μ else 0) * (d * khk h κ + e * sq κ * tr h)

/-- Divergence `k^μ T_{μν}`. -/
def div (t : Fin 4 → Fin 4 → ℝ) (κ : Fin 4 → ℝ) (ν : Fin 4) : ℝ := ∑ μ, eta μ * κ μ * t μ ν

/-- Pure gauge perturbation `k ξ + ξ k`. -/
def gaugeH (κ ξ : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := κ μ * ξ ν + ξ μ * κ ν

/-- The test perturbation with a single symmetric pair of entries. -/
def unitH (i j : Fin 4) (μ ν : Fin 4) : ℝ :=
  if (μ = i ∧ ν = j) ∨ (μ = j ∧ ν = i) then 1 else 0

def e (i : Fin 4) (μ : Fin 4) : ℝ := if μ = i then 1 else 0

theorem lovelock_linear (a b c d e' : ℝ) :
    ((∀ κ h, (∀ μ ν, h μ ν = h ν μ) → ∀ ν, div (T a b c d e' κ h) κ ν = 0) ∧
      (∀ κ ξ μ ν, T a b c d e' κ (gaugeH κ ξ) μ ν = 0)) ↔
      (b = a ∧ c = -a ∧ d = a ∧ e' = -a) := by
  constructor
  · rintro ⟨hdiv, hgauge⟩
    have s11 : ∀ μ ν, unitH 1 1 μ ν = unitH 1 1 ν μ := by
      intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [unitH]
    have s01 : ∀ μ ν, unitH 0 1 μ ν = unitH 0 1 ν μ := by
      intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [unitH]
    have s00 : ∀ μ ν, unitH 0 0 μ ν = unitH 0 0 ν μ := by
      intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [unitH]
    have h1 := hdiv (e 0) (unitH 1 1) s11 0
    have h2 := hdiv (e 0) (unitH 0 1) s01 1
    have h3 := hdiv (e 0) (unitH 0 0) s00 0
    have h4 := hgauge (e 0) (e 0) 1 1
    have h5 := hgauge (e 0) (e 0) 0 0
    simp [div, T, sq, tr, hk, khk, unitH, gaugeH, e, eta, Fin.sum_univ_four] at h1 h2 h3 h4 h5
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨fun κ h hs ν => ?_, fun κ ξ μ ν => ?_⟩
    · have h10 := hs 1 0; have h20 := hs 2 0; have h30 := hs 3 0
      have h21 := hs 2 1; have h31 := hs 3 1; have h32 := hs 3 2
      fin_cases ν <;>
      simp [div, T, sq, tr, hk, khk, eta, Fin.sum_univ_four, h10, h20, h30, h21, h31, h32] <;>
      ring
    · fin_cases μ <;> fin_cases ν <;>
      simp [T, sq, tr, hk, khk, gaugeH, eta, Fin.sum_univ_four] <;> ring

end QEG.Foundations.Lovelock
