module

public import Mathlib
public import QEG.PaperIV.CubeCharacters
public import QEG.PaperIV.Supplement2
public import QEG.PaperIV.AxialStabilizer

/-!
# Paper IV, Supplemental Proposition S6.5: equality cases and the upper-shell resolvent

`director_weight` and `director_resolvent` (module `Supplement2`) give the weight formula, its bounds
and the resolvent value. This module adds the equality cases of the bounds (`n = ±eᵢ` and body
diagonals), the eigenvalue `A_E = ½ d₁ᵀd₁ = 3` on `Ran P₃` from the cube complex, and the
statically subtracted resolvent identity.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.DirectorShell

/-- Upper equality: `Σ nᵢ⁴ = 1` on the unit sphere iff `n` is a cube-edge axis `±eᵢ`. -/
theorem upper_iff (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4 = 1 ↔
      (n 1 = 0 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 1 = 0) := by
  constructor
  · intro h
    have hs : (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) ^ 2 = 1 := by rw [hn]; norm_num
    have hp : n 0 ^ 2 * n 1 ^ 2 + n 1 ^ 2 * n 2 ^ 2 + n 0 ^ 2 * n 2 ^ 2 = 0 := by nlinarith
    have a : n 0 ^ 2 * n 1 ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 1)),
        mul_nonneg (sq_nonneg (n 1)) (sq_nonneg (n 2)), mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 2))]
    have b : n 1 ^ 2 * n 2 ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 1)),
        mul_nonneg (sq_nonneg (n 1)) (sq_nonneg (n 2)), mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 2))]
    have c : n 0 ^ 2 * n 2 ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 1)),
        mul_nonneg (sq_nonneg (n 1)) (sq_nonneg (n 2)), mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 2))]
    simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero)] at a b c
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only [h1, h2] at hn ⊢ <;> nlinarith [hn]

/-- Lower equality: `Σ nᵢ⁴ = 1/3` on the unit sphere iff `n` is a body diagonal (`nᵢ² = 1/3`). -/
theorem lower_iff (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4 = 1 / 3 ↔
      n 0 ^ 2 = 1 / 3 ∧ n 1 ^ 2 = 1 / 3 ∧ n 2 ^ 2 = 1 / 3 := by
  constructor
  · intro h
    have key : (n 0 ^ 2 - 1 / 3) ^ 2 + (n 1 ^ 2 - 1 / 3) ^ 2 + (n 2 ^ 2 - 1 / 3) ^ 2 = 0 := by nlinarith
    have a := sq_nonneg (n 0 ^ 2 - 1 / 3); have b := sq_nonneg (n 1 ^ 2 - 1 / 3)
    have c := sq_nonneg (n 2 ^ 2 - 1 / 3)
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩; nlinarith

/-- Weight values at the equality cases: `1` on cube edges, `0` on body diagonals. -/
theorem weight_extremes :
    (3 / 2 * (1 : ℝ) - 1 / 2 = 1) ∧ (3 / 2 * (1 / 3 : ℝ) - 1 / 2 = 0) := by norm_num

/-- Isotropic mean: with `⟨nᵢ⁴⟩_{S²} = 1/5` (cited), the weight mean is `2/5`. -/
theorem isotropic_mean (m : ℝ) (hm : m = 1 / 5) : 3 / 2 * (3 * m) - 1 / 2 = 2 / 5 := by
  subst hm; norm_num

/-- `A_E = ½ d₁ᵀd₁` acts as `3` on `Ran P₃`: `d₁ᵀd₁ Q₃ = 2·(3 Q₃)`, from the cube complex. -/
theorem electric_on_P3 :
    (QEG.PaperIII.Cube.d1ᵀ * QEG.PaperIII.Cube.d1) * CubeCharacters.Q3 =
      2 • (3 • CubeCharacters.Q3) := by
  rw [CubeCharacters.projectors.2.2.2.2.2.2.1, smul_smul]; norm_num

/-- Statically subtracted resolvent on an eigenvector `A u = 3u`:
`α² ⟨u, ((1+αA)⁻¹ − 1) u⟩ = −3α³/(1+3α)`. -/
theorem subtracted_resolvent {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) (u : m → ℝ)
    (hu : u ⬝ᵥ u = 1) (hA : A *ᵥ u = (3 : ℝ) • u) {a : ℝ} (ha : 1 + 3 * a ≠ 0)
    (hinv : IsUnit (1 + a • A).det) :
    a ^ 2 * (u ⬝ᵥ ((1 + a • A)⁻¹ - 1) *ᵥ u) = -(3 * a ^ 3) / (1 + 3 * a) := by
  have h := QEG.PaperIV.director_resolvent A u hu hA ha hinv
  rw [sub_mulVec, dotProduct_sub, h, one_mulVec, hu]
  have ha' : 1 + a * 3 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- Incidence count of a direction: the number of cell directions it involves. -/
noncomputable def incCount (n : Fin 3 → ℝ) : ℕ := ∑ i, if n i = 0 then 0 else 1

/-- A unit direction involves exactly one cell direction (it is primitive, (P3)) iff it is a
cube-edge axis. -/
theorem primitive_iff_edge (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    incCount n = 1 ↔ (n 1 = 0 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 1 = 0) := by
  unfold incCount
  rw [Fin.sum_univ_three]
  by_cases h0 : n 0 = 0 <;> by_cases h1 : n 1 = 0 <;> by_cases h2 : n 2 = 0 <;>
    simp [h0, h1, h2] at hn ⊢

/-- Hence the director weight of a primitive (edge) axis is `1`: its quadrupolar datum lies
entirely in `𝒟`. -/
theorem primitive_weight (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hp : incCount n = 1) : 3 / 2 * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) - 1 / 2 = 1 := by
  rw [(upper_iff n hn).2 ((primitive_iff_edge n hn).1 hp)]; norm_num

open AxialStabilizer in
/-- The class representatives used for the coexact characters lie in the classes of
`AxialStabilizer.class_sizes`: `C₃` (trace `0`), `C_{2z}` (trace `−1`, axis), `C_{4z}` (trace `1`),
`C₂'` (trace `−1`, no coordinate axis). -/
theorem representatives_in_classes :
    (∃ x ∈ O.filter (fun x => (rot x).trace = 0), rot x = CubeCharacters.R3C3) ∧
    (∃ x ∈ O.filter (fun x => (rot x).trace = -1 ∧ x.1 = 1), rot x = CubeCharacters.R3C2z) ∧
    (∃ x ∈ O.filter (fun x => (rot x).trace = 1), rot x = CubeCharacters.R3C4z) ∧
    (∃ x ∈ O.filter (fun x => (rot x).trace = -1 ∧ x.1 ≠ 1), rot x = CubeCharacters.R3C2d) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end QEG.PaperIV.DirectorShell
