module

public import Mathlib

/-!
# Paper IV, Supplemental Proposition S11.28 (i): stabilizers of an axis and invariant lines

The rotation group `O` of the primitive cube is realized as the signed permutation matrices of
determinant one (`rot σ s`, filtered by `det = 1`: 24 elements). For a rotation `R` the trace of
`S ↦ R S Rᵀ` on the principal-shape plane `𝒟` is `χ(R) = ⟨b₁, R b₁ Rᵀ⟩/2 + ⟨b₂, R b₂ Rᵀ⟩/6` in
the orthogonal basis `b₁ = diag(1,−1,0)`, `b₂ = diag(1,1,−2)`; we use `6χ`. The stabilizer of the
edge axis `e₃` has 8 elements and `Σ 6χ = 48` (trivial multiplicity `1`), and fixes `Q(e₃)`; the
stabilizer of the body diagonal has 6 elements and `Σ 6χ = 0` (multiplicity `0`).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.AxialStabilizer

/-- The signed permutation matrix `(rot σ s)ᵢⱼ = (−1)^{sᵢ} [j = σ i]`. -/
def rot (x : Equiv.Perm (Fin 3) × (Fin 3 → ZMod 2)) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if j = x.1 i then (if x.2 i = 0 then 1 else -1) else 0

/-- The rotations of the cube: signed permutations of determinant one. -/
def O : Finset (Equiv.Perm (Fin 3) × (Fin 3 → ZMod 2)) := Finset.univ.filter fun x => (rot x).det = 1

def b1 : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![1, -1, 0]
def b2 : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![1, 1, -2]
def frob (A B : Matrix (Fin 3) (Fin 3) ℤ) : ℤ := (Aᵀ * B).trace

/-- Six times the character of `𝒟`. -/
def chi6 (R : Matrix (Fin 3) (Fin 3) ℤ) : ℤ := 3 * frob b1 (R * b1 * Rᵀ) + frob b2 (R * b2 * Rᵀ)

/-- `O` has 24 elements, each orthogonal; `𝒟` is invariant (the conjugates of `b₁`, `b₂` are
traceless diagonal). -/
theorem group_facts :
    O.card = 24 ∧ ∀ x ∈ O, rot x * (rot x)ᵀ = 1 ∧
      (∀ b ∈ [b1, b2], (rot x * b * (rot x)ᵀ).trace = 0 ∧
        ∀ i j, i ≠ j → (rot x * b * (rot x)ᵀ) i j = 0) := by
  decide

/-- Edge axis: stabilizer of `±e₃` has order 8 and trivial multiplicity `(1/8)Σχ = 1`. -/
theorem edge_stabilizer :
    (O.filter fun x => rot x *ᵥ ![0, 0, 1] = ![0, 0, 1] ∨ rot x *ᵥ ![0, 0, 1] = ![0, 0, -1]).card = 8 ∧
    ∑ x ∈ O.filter (fun x => rot x *ᵥ ![0, 0, 1] = ![0, 0, 1] ∨ rot x *ᵥ ![0, 0, 1] = ![0, 0, -1]),
      chi6 (rot x) = 6 * 8 := by
  decide

/-- `Q(e₃) ∝ diag(−1,−1,2) = −b₂` is fixed by the edge stabilizer. -/
theorem edge_line_fixed :
    ∀ x ∈ O.filter (fun x => rot x *ᵥ ![0, 0, 1] = ![0, 0, 1] ∨ rot x *ᵥ ![0, 0, 1] = ![0, 0, -1]),
      rot x * b2 * (rot x)ᵀ = b2 := by
  decide

/-- Body diagonal: stabilizer of `±(1,1,1)` has order 6 and trivial multiplicity `0`. -/
theorem diagonal_stabilizer :
    (O.filter fun x => rot x *ᵥ ![1, 1, 1] = ![1, 1, 1] ∨ rot x *ᵥ ![1, 1, 1] = ![-1, -1, -1]).card = 6 ∧
    ∑ x ∈ O.filter (fun x => rot x *ᵥ ![1, 1, 1] = ![1, 1, 1] ∨ rot x *ᵥ ![1, 1, 1] = ![-1, -1, -1]),
      chi6 (rot x) = 0 := by
  decide

/-- The character of `𝒟` on `O`: `Σ (6χ)² = 36 · 24`, so `𝒟` is irreducible (`⟨χ,χ⟩ = 1`). -/
theorem shape_irreducible : ∑ x ∈ O, chi6 (rot x) ^ 2 = 36 * 24 := by decide

/-- Class sizes of `O`, separated by trace and by whether the rotation fixes a coordinate axis:
identity `1`, threefold (trace `0`) `8`, half-turns about edge axes `3`, fourfold (trace `1`) `6`,
half-turns about face diagonals `6`. -/
theorem class_sizes :
    (O.filter fun x => (rot x).trace = 3).card = 1 ∧
    (O.filter fun x => (rot x).trace = 0).card = 8 ∧
    (O.filter fun x => (rot x).trace = -1 ∧ ∃ i, x.1 i = i ∧ x.1 = 1).card = 3 ∧
    (O.filter fun x => (rot x).trace = 1).card = 6 ∧
    (O.filter fun x => (rot x).trace = -1 ∧ x.1 ≠ 1).card = 6 := by
  decide

/-- The character of `𝒟` on each class: `6χ = (12, −6, 12, 0, 0)`. -/
theorem shape_character :
    (∀ x ∈ O.filter (fun x => (rot x).trace = 3), chi6 (rot x) = (12 : ℤ)) ∧
    (∀ x ∈ O.filter (fun x => (rot x).trace = 0), chi6 (rot x) = (-6 : ℤ)) ∧
    (∀ x ∈ O.filter (fun x => (rot x).trace = -1 ∧ x.1 = 1), chi6 (rot x) = (12 : ℤ)) ∧
    (∀ x ∈ O.filter (fun x => (rot x).trace = 1), chi6 (rot x) = (0 : ℤ)) ∧
    (∀ x ∈ O.filter (fun x => (rot x).trace = -1 ∧ x.1 ≠ 1), chi6 (rot x) = (0 : ℤ)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end QEG.PaperIV.AxialStabilizer
