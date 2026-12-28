module

public import Mathlib
public import QEG.PaperIII.CubeSpectra

/-!
# Paper IV, Supplemental Theorem S11.14 (i): characters of the cubic group

The rotations of the primitive cube act on vertices by permutations and on oriented edges by signed
permutations (`RvC3 … ReC2d` for the class representatives `C₃(111)`, `C_{2z}`, `C_{4z}`,
`C₂'(110)`). They intertwine `d₀` and commute with `d₁ᵀd₁`, so they preserve the coexact
eigenspaces `Ran P₂` (`A_E = 2`, face eigenvectors 1–3) and `Ran P₃` (`A_E = 3`, face eigenvectors
4–5) of Paper III `CubeSpectra`. The traces on these eigenspaces and on the principal-shape plane
`𝒟` give `χ_{P₃} = χ_𝒟 = (2,−1,2,0,0)` and `χ_{P₂} = (3,0,−1,1,−1)`.
-/

@[expose] public section

open Matrix QEG.PaperIII.Cube

namespace QEG.PaperIV.CubeCharacters

/-- Vertex action of `C3`. -/
def RvC3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- Signed edge action of `C3`. -/
def ReC3 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Vertex action of `C2z`. -/
def RvC2z : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0]

/-- Signed edge action of `C2z`. -/
def ReC2z : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Vertex action of `C4z`. -/
def RvC4z : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 1, 0, 0]

/-- Signed edge action of `C4z`. -/
def ReC4z : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- Vertex action of `C2d`. -/
def RvC2d : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0]

/-- Signed edge action of `C2d`. -/
def ReC2d : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

/-- Action of `C3` on space. -/
def R3C3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- Action of `C2z` on space. -/
def R3C2z : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- Action of `C4z` on space. -/
def R3C4z : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- Action of `C2d` on space. -/
def R3C2d : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, -1]

/-- Coexact basis vectors `c_k = d₁ᵀ f_k`. -/
def cvec (k : Fin 6) : Fin 12 → ℤ := d1ᵀ *ᵥ faceVec k

/-- The principal-shape basis `diag(1,−1,0)`, `diag(1,1,−2)`. -/
def b1 : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![1, -1, 0]
def b2 : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![1, 1, -2]

/-- Frobenius pairing. -/
def frob (A B : Matrix (Fin 3) (Fin 3) ℤ) : ℤ := (Aᵀ * B).trace

theorem intertwine_d0 :
    ReC3 * d0 = d0 * RvC3 ∧ ReC2z * d0 = d0 * RvC2z ∧ ReC4z * d0 = d0 * RvC4z ∧
      ReC2d * d0 = d0 * RvC2d := by decide

theorem commute_laplacian :
    ReC3 * (d1ᵀ * d1) = (d1ᵀ * d1) * ReC3 ∧ ReC2z * (d1ᵀ * d1) = (d1ᵀ * d1) * ReC2z ∧
      ReC4z * (d1ᵀ * d1) = (d1ᵀ * d1) * ReC4z ∧ ReC2d * (d1ᵀ * d1) = (d1ᵀ * d1) * ReC2d := by
  decide

/-- Integer multiples of the orthogonal projectors onto `Ran P₂` (`8 P₂ = Σ_{k=1}^3 c_k c_kᵀ`)
and `Ran P₃` (`72 P₃ = 3 c₄c₄ᵀ + c₅c₅ᵀ`). -/
def Q2 : Matrix (Fin 12) (Fin 12) ℤ :=
  vecMulVec (cvec 1) (cvec 1) + vecMulVec (cvec 2) (cvec 2) + vecMulVec (cvec 3) (cvec 3)
def Q3 : Matrix (Fin 12) (Fin 12) ℤ := 3 • vecMulVec (cvec 4) (cvec 4) + vecMulVec (cvec 5) (cvec 5)

/-- They are (scaled) orthogonal projectors onto the eigenspaces `d₁ᵀd₁ = 4` and `= 6`
(`A_E = 2`, `3`), of ranks `3` and `2`. -/
theorem projectors :
    Q2 * Q2 = 8 • Q2 ∧ Q3 * Q3 = 72 • Q3 ∧ Q2ᵀ = Q2 ∧ Q3ᵀ = Q3 ∧ Q2 * Q3 = 0 ∧
      (d1ᵀ * d1) * Q2 = 4 • Q2 ∧ (d1ᵀ * d1) * Q3 = 6 • Q3 ∧ Q2.trace = 24 ∧ Q3.trace = 144 := by
  decide

/-- The rotations commute with both projectors. -/
theorem commute_projectors :
    ReC3 * Q2 = Q2 * ReC3 ∧ ReC2z * Q2 = Q2 * ReC2z ∧ ReC4z * Q2 = Q2 * ReC4z ∧
      ReC2d * Q2 = Q2 * ReC2d ∧ ReC3 * Q3 = Q3 * ReC3 ∧ ReC2z * Q3 = Q3 * ReC2z ∧
      ReC4z * Q3 = Q3 * ReC4z ∧ ReC2d * Q3 = Q3 * ReC2d := by
  decide

/-- Characters `tr(R P)`: on `Ran P₂` `(3, 0, −1, 1, −1)` and on `Ran P₃` `(2, −1, 2, 0, 0)`
on the classes `(E, 8C₃, 3C₂, 6C₄, 6C₂')`. -/
theorem coexact_characters :
    ((ReC3 * Q2).trace, (ReC2z * Q2).trace, (ReC4z * Q2).trace, (ReC2d * Q2).trace) =
        (8 * 0, 8 * (-1), 8 * 1, 8 * (-1)) ∧
      ((ReC3 * Q3).trace, (ReC2z * Q3).trace, (ReC4z * Q3).trace, (ReC2d * Q3).trace) =
        (72 * (-1), 72 * 2, 72 * 0, 72 * 0) := by
  decide

/-- Traces on the principal-shape plane `𝒟` under `S ↦ RSRᵀ`. -/
theorem shape_entries :
    (frob b1 (R3C3 * b1 * R3C3ᵀ), frob b2 (R3C3 * b2 * R3C3ᵀ)) = (-1, -3) ∧
    (frob b1 (R3C2z * b1 * R3C2zᵀ), frob b2 (R3C2z * b2 * R3C2zᵀ)) = (2, 6) ∧
    (frob b1 (R3C4z * b1 * R3C4zᵀ), frob b2 (R3C4z * b2 * R3C4zᵀ)) = (-2, 6) ∧
    (frob b1 (R3C2d * b1 * R3C2dᵀ), frob b2 (R3C2d * b2 * R3C2dᵀ)) = (-2, 6) ∧
    (frob b1 b1, frob b2 b2, frob b1 b2) = (2, 6, 0) := by
  decide

/-- Vertex coordinates `c(v) ∈ {±1}³`, with `v = x + 2y + 4z` in binary. -/
def vcoord : Fin 8 → Fin 3 → ℤ :=
  ![![-1, -1, -1], ![1, -1, -1], ![-1, 1, -1], ![1, 1, -1],
    ![-1, -1, 1], ![1, -1, 1], ![-1, 1, 1], ![1, 1, 1]]

/-- The vertex actions are the actions of the spatial rotations on the vertices, and the edge
actions are signed permutations (orthogonal integer matrices) intertwining `d₀`; these two facts
fix them uniquely from the rotation. -/
theorem actions_from_rotations :
    (∀ v w, RvC3 w v = 1 → R3C3 *ᵥ vcoord v = vcoord w) ∧
    (∀ v w, RvC2z w v = 1 → R3C2z *ᵥ vcoord v = vcoord w) ∧
    (∀ v w, RvC4z w v = 1 → R3C4z *ᵥ vcoord v = vcoord w) ∧
    (∀ v w, RvC2d w v = 1 → R3C2d *ᵥ vcoord v = vcoord w) ∧
    ReC3 * ReC3ᵀ = 1 ∧ ReC2z * ReC2zᵀ = 1 ∧ ReC4z * ReC4zᵀ = 1 ∧ ReC2d * ReC2dᵀ = 1 ∧
    RvC3 * RvC3ᵀ = 1 ∧ RvC2z * RvC2zᵀ = 1 ∧ RvC4z * RvC4zᵀ = 1 ∧ RvC2d * RvC2dᵀ = 1 := by
  decide

/-- Class sizes and orthogonality: with sizes `(1,8,3,6,6)` on `(E,8C₃,3C₂,6C₄,6C₂')`,
`⟨χ_𝒟,χ_𝒟⟩ = 1`, `⟨χ_{P₂},χ_{P₂}⟩ = 1`, `⟨χ_𝒟,χ_{P₂}⟩ = 0`. -/
theorem character_inner :
    (1 * 2 * 2 + 8 * (-1) * (-1) + 3 * 2 * 2 + 6 * 0 * 0 + 6 * 0 * 0 : ℤ) = 24 ∧
    (1 * 3 * 3 + 8 * 0 * 0 + 3 * (-1) * (-1) + 6 * 1 * 1 + 6 * (-1) * (-1) : ℤ) = 24 ∧
    (1 * 2 * 3 + 8 * (-1) * 0 + 3 * 2 * (-1) + 6 * 0 * 1 + 6 * 0 * (-1) : ℤ) = 0 := by
  norm_num

end QEG.PaperIV.CubeCharacters
