module

public import Mathlib
public import QEG.StandardResults
public import QEG.PaperI.HodgeReturn

/-!
# The internal charge is the only continuous fibre symmetry (Paper V, Thm 12.4 (v)); exact degeneracy

Under the spatial rotations fixing `u` the fibre `Sym²(ℝ^{1,3})` splits into two spin-zero lines (spanning `P₀`), the
spin-one mixed block `ℝ³` and the spin-two shear block `Sym²₀(ℝ³)`. A fibre isometry commuting with every rotation:

* acts on the spin-one block by a scalar (`spin_one_scalar`, from `PaperI.Hodge.scalar_of_commutes_SO`) and on the
  spin-two block by a scalar (`spin_two_scalar`, from `QEG.Std.commutant_sym_traceless`); an isometric scalar is `±1`
  (`isometric_scalar`);
* along a continuous one-parameter group the sign `±1` starting at `1` stays `1` (`sign_path_const`), so a
  one-parameter group of such isometries acts trivially outside `P₀`: it is a rotation of `P₀`.
* `isometry_preserves_Q`: every fibre isometry preserves `Q(X) = ⟨X, X⟩_*`, hence `c₄Q(X)²`, so the potential does
  not split the levels (exact degeneracy, Thm 12.4 (ii)).
The vanishing of the blocks between non-isomorphic isotypic components is Schur's lemma (CITED, row 75).
-/

@[expose] public section

namespace QEG.PaperVN.FibreCommutant

open Matrix

/-- Spin-one block: an operator on `ℝ³` commuting with every rotation is a scalar. -/
theorem spin_one_scalar (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, Mᵀ * M = 1 → M.det = 1 → A * M = M * A) :
    ∃ c : ℝ, A = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  QEG.PaperI.Hodge.scalar_of_commutes_SO (le_refl 3) A hA

/-- Spin-two block: an operator on `Sym²₀(ℝ³)` commuting with the conjugation by every rotation is a scalar. -/
theorem spin_two_scalar (T : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (hpres : ∀ h : Matrix (Fin 3) (Fin 3) ℝ, hᵀ = h → h.trace = 0 → (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ h : Matrix (Fin 3) (Fin 3) ℝ, hᵀ = h →
      h.trace = 0 → T (R * h * Rᵀ) = R * T h * Rᵀ) :
    ∃ c : ℝ, ∀ h : Matrix (Fin 3) (Fin 3) ℝ, hᵀ = h → h.trace = 0 → T h = c • h :=
  QEG.Std.commutant_sym_traceless 3 (le_refl 3) T hpres hcomm

/-- An isometric scalar on a nonzero space is `±1`. -/
theorem isometric_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} {x : E} (hx : x ≠ 0)
    (h : ‖c • x‖ = ‖x‖) : c = 1 ∨ c = -1 := by
  rw [norm_smul, Real.norm_eq_abs] at h
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have : |c| = 1 := by
    have := mul_right_cancel₀ hx'.ne' (h.trans (one_mul _).symm); exact this
  rcases abs_eq (zero_le_one) |>.mp this with h1 | h1 <;> [left; right] <;> exact h1

/-- **A continuous sign starting at `1` stays `1`**: a one-parameter group of fibre isometries acts by `+1` on the
spin-one and spin-two blocks. -/
theorem sign_path_const (s : ℝ → ℝ) (hs : Continuous s) (hpm : ∀ t, s t = 1 ∨ s t = -1) (h0 : s 0 = 1) :
    ∀ t, s t = 1 := by
  intro t
  by_contra hne
  have ht : s t = -1 := (hpm t).resolve_left hne
  -- intermediate value: `s` takes the value `0` between `0` and `t`
  have hmem : (0 : ℝ) ∈ Set.uIcc (s 0) (s t) := by rw [h0, ht]; simp [Set.mem_uIcc]
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (hs.continuousOn) hmem
  rcases hpm c with h | h <;> rw [h] at hc <;> norm_num at hc

/-- **Every fibre isometry preserves the record quadratic form and its square** (exact degeneracy of the levels
under the local potential `c₄Q(X)²`). -/
theorem isometry_preserves_Q {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E →ₗᵢ[ℝ] E) (c₄ : ℝ)
    (X : E) : c₄ * (inner ℝ (J X) (J X)) ^ 2 = c₄ * (inner ℝ X X) ^ 2 := by
  rw [J.inner_map_map]

/-- **The ten oscillators of a character are not split by any `O(10)`-invariant operator**: an operator on `ℝ¹⁰`
commuting with every rotation is a scalar (Thm 12.4 (ii), exact degeneracy of each level). -/
theorem fibre_level_scalar (A : Matrix (Fin 10) (Fin 10) ℝ)
    (hA : ∀ M : Matrix (Fin 10) (Fin 10) ℝ, Mᵀ * M = 1 → M.det = 1 → A * M = M * A) :
    ∃ c : ℝ, A = c • (1 : Matrix (Fin 10) (Fin 10) ℝ) :=
  QEG.PaperI.Hodge.scalar_of_commutes_SO (by norm_num) A hA

end QEG.PaperVN.FibreCommutant
