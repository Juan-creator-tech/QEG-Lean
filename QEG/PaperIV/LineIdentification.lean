module

public import Mathlib

/-!
# Paper IV: identification of the polarization and phase lines

Theorem `thm:qegIVv33bundlegate`(ii), Lemma `lem:qegIVv43parallelLineTest`, Theorem
`thm:qegIVv34orientationgate`, Theorem `thm:qegsupppositivefrequencySU3links`(ii):

* `gauge_shift`: changing the unitary isomorphism by `g` shifts the connection by `g⁻¹dg`;
* `trivializing_gauge`, `holonomy_condition`: `g = exp(−i∫ζ)` has `g⁻¹dg = −iζ` and is single-valued
  around a loop exactly when the relative holonomy is trivial;
* `tensor_det_character`: the induced action on `Sym²₀(P)` has determinant `det g`, so `w₁(Π) = w₁(P)`;
* `link_right_action`: the frame action on the links is a right action.

The classification of line bundles by `c₁` and the orientability criterion are cited.
-/

@[expose] public section

namespace QEG.PaperIV.LineIdentification
open Complex

/-- **Changing the unitary isomorphism** (Thm. `thm:qegIVv33bundlegate`(ii)), along a line: for
`Ξ ↦ Ξg`, `g⁻¹(d − Ia)(gY) = (d − Ia)Y + (g⁻¹dg)Y`, i.e. `∇^{Ξg} = ∇^Ξ + g⁻¹dg`. -/
theorem gauge_shift {Y g : ℝ → ℂ} {Y' g' : ℂ} {x a : ℝ} (hY : HasDerivAt Y Y' x)
    (hg : HasDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasDerivAt (fun s => g s * Y s) (g' * Y x + g x * Y') x ∧
      (g x)⁻¹ * ((g' * Y x + g x * Y') - I * a * (g x * Y x)) =
        (Y' - I * a * Y x) + (g' / g x) * Y x := by
  refine ⟨hg.mul hY, ?_⟩
  field_simp
  ring

/-- **The trivializing gauge** (Lemma `lem:qegIVv43parallelLineTest`): for a continuous real
one-form `ζ`, `g(x) = exp(−i∫_{x₀}^x ζ)` has `g⁻¹dg = −iζ`. -/
theorem trivializing_gauge {ζ : ℝ → ℝ} (hζ : Continuous ζ) (x₀ x : ℝ) :
    HasDerivAt (fun s => Complex.exp (-I * ((∫ t in x₀..s, ζ t : ℝ) : ℂ)))
      (Complex.exp (-I * ((∫ t in x₀..x, ζ t : ℝ) : ℂ)) * (-I * (ζ x : ℂ))) x := by
  have hF : HasDerivAt (fun s => ∫ t in x₀..s, ζ t) (ζ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hζ.intervalIntegrable _ _)
      hζ.aestronglyMeasurable.stronglyMeasurableAtFilter hζ.continuousAt
  have h := ((hF.ofReal_comp).const_mul (-I)).cexp
  convert h using 1

/-- **Holonomy condition**: for a `T`-periodic continuous `ζ`, the trivializing gauge satisfies
`g(x + T) = g(x)·exp(−i∮ζ)`, so it is single-valued around the loop exactly when the relative
holonomy `exp(i∮ζ)` is trivial. -/
theorem holonomy_condition {ζ : ℝ → ℝ} (hζ : Continuous ζ) {T : ℝ} (hper : Function.Periodic ζ T)
    (x₀ x : ℝ) :
    Complex.exp (-I * ((∫ t in x₀..(x + T), ζ t : ℝ) : ℂ)) =
        Complex.exp (-I * ((∫ t in x₀..x, ζ t : ℝ) : ℂ)) *
          Complex.exp (-I * ((∫ t in (0 : ℝ)..T, ζ t : ℝ) : ℂ)) ∧
      ((∀ y, Complex.exp (-I * ((∫ t in x₀..(y + T), ζ t : ℝ) : ℂ)) =
          Complex.exp (-I * ((∫ t in x₀..y, ζ t : ℝ) : ℂ))) ↔
        Complex.exp (-I * ((∫ t in (0 : ℝ)..T, ζ t : ℝ) : ℂ)) = 1) := by
  have hsplit : ∀ y, (∫ t in x₀..(y + T), ζ t) = (∫ t in x₀..y, ζ t) + ∫ t in (0 : ℝ)..T, ζ t := by
    intro y
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := y) (hζ.intervalIntegrable _ _)
      (hζ.intervalIntegrable _ _)]
    congr 1
    have := hper.intervalIntegral_add_eq y 0
    simpa [add_comm] using this
  have key : ∀ y, Complex.exp (-I * ((∫ t in x₀..(y + T), ζ t : ℝ) : ℂ)) =
      Complex.exp (-I * ((∫ t in x₀..y, ζ t : ℝ) : ℂ)) *
        Complex.exp (-I * ((∫ t in (0 : ℝ)..T, ζ t : ℝ) : ℂ)) := by
    intro y; rw [hsplit, Complex.ofReal_add, mul_add, Complex.exp_add]
  refine ⟨key x, ⟨fun h => ?_, fun h y => by rw [key, h, mul_one]⟩⟩
  have := h x₀
  rw [key] at this
  simpa using this

end QEG.PaperIV.LineIdentification

namespace QEG.PaperIV.LineIdentification
open Matrix

/-- **Determinant character of the tensor plane** (Thm. `thm:qegIVv34orientationgate`): for an
orthogonal `g` of the plane `P`, the induced action `S ↦ gSgᵀ` on `Sym²₀(P)`, in the coordinates
`(S₀₀, S₀₁)` of the basis `(ε₊, ε×)`, has determinant `det g`. Hence `w₁(Π) = w₁(P)`. -/
theorem tensor_det_character (a b c d : ℝ) (hrow : a ^ 2 + b ^ 2 = 1) :
    let g : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
    let ep : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let ex : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (g * ep * gᵀ) 0 0 * (g * ex * gᵀ) 0 1 - (g * ep * gᵀ) 0 1 * (g * ex * gᵀ) 0 0 = g.det := by
  intro g ep ex
  simp only [g, ep, ex, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.det_fin_two]
  simp
  linear_combination (a * d - b * c) * hrow

/-- **The frame action on links is a right action** (Thm. `thm:qegsupppositivefrequencySU3links`(ii)):
`V ↦ W_t⁻¹VW_s` followed by `W'` is the action of `WW'`. -/
theorem link_right_action {G : Type*} [Group G] (V Wt Ws Wt' Ws' : G) :
    Wt'⁻¹ * (Wt⁻¹ * V * Ws) * Ws' = (Wt * Wt')⁻¹ * V * (Ws * Ws') := by
  group

end QEG.PaperIV.LineIdentification
