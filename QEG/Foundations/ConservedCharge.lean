module

public import Mathlib

/-!
# Conserved charge in integral form

On a spacetime box `[a, b] ⊂ ℝ⁴` (coordinate `0` is time), a current `J` with vanishing
divergence that vanishes on the spatial faces has the same flux through the final slice
`x₀ = b₀` as through the initial slice `x₀ = a₀`. This is the integral form of the Noether
identity `∂_μ J^μ = 0`; applied to the symplectic current `ω^μ(φ₁, φ₂)` it is the independence
of the symplectic form of the Cauchy slice.
-/

@[expose] public section

open MeasureTheory Set

namespace QEG.Foundations

theorem conserved_charge (a b : Fin 4 → ℝ) (hle : a ≤ b)
    (J : Fin 4 → (Fin 4 → ℝ) → ℝ) (J' : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ)
    (Hc : ∀ i, ContinuousOn (J i) (Icc a b))
    (Hd : ∀ x ∈ Set.pi univ (fun i => Ioo (a i) (b i)), ∀ i, HasFDerivAt (J i) (J' i x) x)
    (Hdiv : ∀ x ∈ Icc a b, ∑ i, J' i x (Pi.single i 1) = 0)
    (Hside : ∀ i : Fin 4, i ≠ 0 → ∀ y : Fin 3 → ℝ,
      J i (Fin.insertNth i (b i) y) = 0 ∧ J i (Fin.insertNth i (a i) y) = 0) :
    (∫ y in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0), J 0 (Fin.insertNth 0 (b 0) y)) =
      ∫ y in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0), J 0 (Fin.insertNth 0 (a 0) y) := by
  have Hi : IntegrableOn (fun x => ∑ i, J' i x (Pi.single i 1)) (Icc a b) :=
    (integrableOn_zero).congr_fun (fun x hx => (Hdiv x hx).symm) measurableSet_Icc
  have key := integral_divergence_of_hasFDerivAt_off_countable' (n := 3) a b hle J J' ∅
    Set.countable_empty Hc (fun x hx i => Hd x hx.1 i) Hi
  have hzero : (∫ x in Icc a b, ∑ i, J' i x (Pi.single i 1)) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc Hdiv]; simp
  have hface : ∀ i : Fin 4, i ≠ 0 →
      ((∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i), J i (Fin.insertNth i (b i) y)) -
        ∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i), J i (Fin.insertNth i (a i) y))
        = 0 := by
    intro i hi
    simp [(Hside i hi _).1, (Hside i hi _).2]
  rw [hzero, Fin.sum_univ_four, hface 1 (by decide), hface 2 (by decide),
    hface 3 (by decide)] at key
  linarith

end QEG.Foundations
