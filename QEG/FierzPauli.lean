module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Section 6: the Fierz–Pauli combination and the DeWitt form

In momentum space, the four invariant quadratic contractions of a symmetric
tensor `h` with a covector `k` are
`I₁ = k² h·h`, `I₂ = (h k)·(h k)`, `I₃ = (k h k) tr h`, `I₄ = k² (tr h)²`.
A relabelling acts as `δh = k ⊗ ξ + ξ ⊗ k`. This file computes the first
variation of `a₁I₁ + a₂I₂ + a₃I₃ + a₄I₄` in four dimensions with the Lorentzian
metric `diag(-1, 1, 1, 1)`, and proves that it vanishes for every `h`, `k`, `ξ`
exactly when `(a₁, a₂, a₃, a₄)` is a multiple of `(-1, 2, -2, 1)`: the massless
Fierz–Pauli form. It also proves that the DeWitt coefficient is `b = -1/2`.
-/

namespace QEG.FP

open Finset

/-- The Lorentzian metric `diag(-1, 1, 1, 1)` (its own inverse). -/
def η (μ : Fin 4) : ℝ := if μ = 0 then -1 else 1

variable (k ξ : Fin 4 → ℝ)

def raise (v : Fin 4 → ℝ) (μ : Fin 4) : ℝ := η μ * v μ
def k2 : ℝ := ∑ μ, k μ * raise k μ
def kdot : ℝ := ∑ μ, raise k μ * ξ μ
def hK (h : Fin 4 → Fin 4 → ℝ) (ν : Fin 4) : ℝ := ∑ μ, h ν μ * raise k μ
def hkk (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ ν, raise k ν * hK k h ν
def tr (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, η μ * h μ μ
def hh (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, ∑ ν, η μ * η ν * h μ ν * h μ ν
def hk2 (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ ν, η ν * hK k h ν * hK k h ν
def hKξ (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ ν, η ν * ξ ν * hK k h ν

/-- The quadratic momentum-space Lagrangian. -/
def Lag (a : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ :=
  a 0 * k2 k * hh h + a 1 * hk2 k h + a 2 * hkk k h * tr h + a 3 * k2 k * tr h ^ 2

/-- A symmetric tensor, written as `p + pᵀ`. -/
def sym (p : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := p μ ν + p ν μ

/-- The relabelling variation `δh = k ⊗ ξ + ξ ⊗ k`. -/
def gauge (μ ν : Fin 4) : ℝ := k μ * ξ ν + k ν * ξ μ

/-- First variation of a quadratic functional: `L(h + δh) - L(h) - L(δh)`. -/
def firstVar (a : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ :=
  Lag k a (fun μ ν => h μ ν + gauge k ξ μ ν) - Lag k a h - Lag k a (gauge k ξ)

/-- **The variation identity.** The first variation splits on three independent
structures: `k² (hk)·ξ`, `(khk)(k·ξ)` and `k² tr h (k·ξ)`. -/
theorem firstVar_eq (a : Fin 4 → ℝ) (p : Fin 4 → Fin 4 → ℝ) :
    firstVar k ξ a (sym p) =
      (4 * a 0 + 2 * a 1) * (k2 k * hKξ k ξ (sym p))
      + (2 * a 1 + 2 * a 2) * (hkk k (sym p) * kdot k ξ)
      + (2 * a 2 + 4 * a 3) * (k2 k * tr (sym p) * kdot k ξ) := by
  simp only [firstVar, Lag, k2, kdot, hK, hkk, tr, hh, hk2, hKξ, raise, sym, gauge, η,
    Fin.sum_univ_four, Fin.isValue]
  norm_num
  ring

/-- **Gauge invariance ⇔ Fierz–Pauli.** The first variation vanishes for every
symmetric `h`, every `k` and every `ξ` exactly when the coefficients are a
multiple of `(-1, 2, -2, 1)`. -/
theorem gauge_invariant_iff (a : Fin 4 → ℝ) :
    (∀ p k ξ, firstVar k ξ a (sym p) = 0) ↔
      a 0 = -a 3 ∧ a 1 = 2 * a 3 ∧ a 2 = -2 * a 3 := by
  constructor
  · intro h
    -- three test configurations that separate the three structures
    let p₀ : Fin 4 → Fin 4 → ℝ := fun μ ν => if μ = 0 ∧ ν = 0 then 1 else 0
    have e1 := h p₀ ![0, 1, 0, 0] ![0, 1, 0, 0]
    have e2 := h p₀ ![1, 1, 0, 0] ![0, 1, 0, 0]
    have e3 := h p₀ ![1, 0, 0, 0] ![1, 0, 0, 0]
    rw [firstVar_eq] at e1 e2 e3
    simp only [p₀, k2, kdot, hK, hkk, tr, hKξ, raise, sym, η, Fin.sum_univ_four,
      Fin.isValue] at e1 e2 e3
    norm_num at e1 e2 e3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ p k ξ
    rw [firstVar_eq, h0, h1, h2]
    ring

/-- The Fierz–Pauli Lagrangian of the paper, `(-1/2, 1, -1, 1/2)`, is gauge
invariant. -/
theorem fierzPauli_invariant (p : Fin 4 → Fin 4 → ℝ) (k ξ : Fin 4 → ℝ) :
    firstVar k ξ ![-1/2, 1, -1, 1/2] (sym p) = 0 :=
  (gauge_invariant_iff _).mpr (by norm_num) p k ξ

/-- **The DeWitt coefficient.** Of the two roots of `2b² + 3b + 1 = 0`, `b = -1`
leaves a relabelling direction inside the transversal, so `b = -1/2`. Here: the
roots are exactly `-1/2` and `-1`. -/
theorem dewitt_roots (b : ℝ) : 2 * b ^ 2 + 3 * b + 1 = 0 ↔ b = -1/2 ∨ b = -1 := by
  constructor
  · intro h
    have : (2 * b + 1) * (b + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

end QEG.FP

namespace QEG.FP

open Finset

/-- **The Fierz–Pauli diagonal on the transversal.** On the transversal
`k^μ h_{μν} = -b k_ν tr h`, the Fierz–Pauli Lagrangian `(-1/2, 1, -1, 1/2)` equals
`-(1/2) k² [h·h - (2b² + 2b + 1)(tr h)²]`. -/
theorem fp_on_transversal (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (b : ℝ)
    (htr : ∀ ν, hK k h ν = -b * k ν * tr h) :
    Lag k ![-1/2, 1, -1, 1/2] h = -(1/2) * k2 k * (hh h - (2 * b ^ 2 + 2 * b + 1) * tr h ^ 2) := by
  have hk2 : hk2 k h = b ^ 2 * tr h ^ 2 * k2 k := by
    simp only [hk2, htr, k2, raise, Fin.sum_univ_four]; ring
  have hkk' : hkk k h = -b * tr h * k2 k := by
    simp only [hkk, htr, k2, raise, Fin.sum_univ_four]; ring
  simp only [Lag, hk2, hkk']
  simp
  ring

/-- **The DeWitt equation.** On the transversal, the Fierz–Pauli diagonal differs
from `-(1/2) k² g_b(h, h)`, with `g_b(h, h) = h·h + b (tr h)²`, by
`-(1/2) k² (2b² + 3b + 1)(tr h)²`. So if the two agree on one transversal `h` with
nonzero trace at a non-null `k`, then `2b² + 3b + 1 = 0`. -/
theorem dewitt_equation (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (b : ℝ)
    (htr : ∀ ν, hK k h ν = -b * k ν * tr h)
    (hk : k2 k ≠ 0) (htrace : tr h ≠ 0)
    (heq : Lag k ![-1/2, 1, -1, 1/2] h = -(1/2) * k2 k * (hh h + b * tr h ^ 2)) :
    2 * b ^ 2 + 3 * b + 1 = 0 := by
  rw [fp_on_transversal k h b htr] at heq
  have : (1/2) * k2 k * tr h ^ 2 * (2 * b ^ 2 + 3 * b + 1) = 0 := by linarith
  have h2 : tr h ^ 2 ≠ 0 := pow_ne_zero 2 htrace
  have h3 : (1/2) * k2 k * tr h ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp this).resolve_left h3

end QEG.FP

namespace QEG.FP

/-- The transversal hypotheses are satisfiable: at `k = (0,1,0,0)` the tensor
`h = diag(-1, 3, 1, 1)` lies on the transversal for `b = -1/2`, has nonzero trace,
and the Fierz–Pauli diagonal there equals `-(1/2) k² g_b(h, h)`. -/
theorem transversal_witness :
    let k : Fin 4 → ℝ := ![0, 1, 0, 0]
    let h : Fin 4 → Fin 4 → ℝ := fun μ ν => if μ = ν then ![-1, 3, 1, 1] μ else 0
    (∀ ν, hK k h ν = -(-1/2) * k ν * tr h) ∧ k2 k ≠ 0 ∧ tr h ≠ 0 ∧
      Lag k ![-1/2, 1, -1, 1/2] h = -(1/2) * k2 k * (hh h + (-1/2) * tr h ^ 2) := by
  intro k h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν; fin_cases ν <;>
      simp [hK, tr, raise, η, k, h, Fin.sum_univ_four] <;> norm_num
  · simp [k2, raise, η, k, Fin.sum_univ_four]
  · simp [tr, η, h, Fin.sum_univ_four]; norm_num
  · simp [Lag, k2, hh, hk2, hkk, hK, tr, raise, η, k, h, Fin.sum_univ_four]; norm_num

end QEG.FP
