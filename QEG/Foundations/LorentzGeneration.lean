module

public import QEG.Foundations.LorentzGenerators

/-!
# Rotations and boosts generate the proper orthochronous Lorentz group

Every linear map that preserves the carrier pairing, keeps the time orientation and has
determinant one is a product of coordinate rotations and coordinate boosts.
-/

@[expose] public section

namespace QEG.Foundations

open QEG.Frames

abbrev V4 := Fin 4 → ℝ

/-- Coordinate rotations and coordinate boosts. -/
def generators : Set (Module.End ℝ V4) :=
  {g | (∃ i j : Fin 4, ∃ c s : ℝ, i ≠ t0 ∧ j ≠ t0 ∧ i ≠ j ∧ c ^ 2 + s ^ 2 = 1 ∧ g = rotL i j c s) ∨
    (∃ k : Fin 4, ∃ ch sh : ℝ, k ≠ t0 ∧ 0 < ch ∧ ch ^ 2 - sh ^ 2 = 1 ∧ g = bstL k ch sh)}

/-- Lorentz condition: the pairing is preserved and the determinant is one. -/
def IsProperLorentz (Λ : Module.End ℝ V4) : Prop :=
  (∀ x y, gpair (Λ x) (Λ y) = gpair x y) ∧ LinearMap.det Λ = 1

theorem e0_eq : e0 = Pi.single (0 : Fin 4) (1 : ℝ) := by
  ext i; simp [e0, Pi.single_apply]

/-- Last step: a proper Lorentz map fixing `e₀` and `e₁` is a rotation of the plane `(2, 3)`. -/
theorem fix01_rot (Λ : Module.End ℝ V4) (hΛ : IsProperLorentz Λ)
    (h0 : Λ (Pi.single 0 1) = Pi.single 0 1) (h1 : Λ (Pi.single 1 1) = Pi.single 1 1) :
    Λ ∈ Submonoid.closure generators := by
  obtain ⟨hG, hdet⟩ := hΛ
  set v := Λ (Pi.single 2 1) with hv
  set w := Λ (Pi.single 3 1) with hw
  have g := fun (a b : Fin 4) => hG (Pi.single a 1) (Pi.single b 1)
  have v0 : v 0 = 0 := by have := g 0 2; rw [h0] at this; simpa [gpair] using this
  have v1 : v 1 = 0 := by have := g 1 2; rw [h1] at this; simpa [gpair] using this
  have w0 : w 0 = 0 := by have := g 0 3; rw [h0] at this; simpa [gpair] using this
  have w1 : w 1 = 0 := by have := g 1 3; rw [h1] at this; simpa [gpair] using this
  have vv : v 2 ^ 2 + v 3 ^ 2 = 1 := by
    have := g 2 2; simp [gpair, ← hv, v0, v1] at this; linarith
  have ww : w 2 ^ 2 + w 3 ^ 2 = 1 := by
    have := g 3 3; simp [gpair, ← hw, w0, w1] at this; linarith
  have vw : v 2 * w 2 + v 3 * w 3 = 0 := by
    have := g 2 3; simp [gpair, ← hv, ← hw, v0, v1, w0, w1] at this; linarith
  have hM : LinearMap.toMatrix' Λ = 1 + colsU 2 3 * rowsV 2 3 (v 2) (w 2) (v 3) (w 3) := by
    ext a b
    simp only [LinearMap.toMatrix'_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      colsU, rowsV, Matrix.of_apply, Matrix.one_apply]
    fin_cases b
    · change Λ (Pi.single 0 1) a = _; rw [h0]; fin_cases a <;> simp
    · change Λ (Pi.single 1 1) a = _; rw [h1]; fin_cases a <;> simp
    · change v a = _; fin_cases a <;> simp [v0, v1]
    · change w a = _; fin_cases a <;> simp [w0, w1]
  have hd : v 2 * w 3 - w 2 * v 3 = 1 := by
    rw [← LinearMap.det_toMatrix', hM, det_plane 2 3 (by decide)] at hdet; exact hdet
  have hw2 : w 2 = -v 3 := by nlinarith [sq_nonneg (w 2 + v 3), sq_nonneg (w 3 - v 2)]
  have hw3 : w 3 = v 2 := by nlinarith [sq_nonneg (w 2 + v 3), sq_nonneg (w 3 - v 2)]
  have hΛr : Λ = rotL 2 3 (v 2) (v 3) := by
    apply LinearMap.toMatrix'.injective
    rw [hM, rot_matrix 2 3 (by decide), hw2, hw3]
  rw [hΛr]
  exact Submonoid.subset_closure (Or.inl ⟨2, 3, v 2, v 3, by decide, by decide, by decide, vv, rfl⟩)

/-- Peeling a rotation: its inverse is a rotation. -/
theorem peel_rot (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (Λ : Module.End ℝ V4)
    (h : rotL i j c s * Λ ∈ Submonoid.closure generators) :
    Λ ∈ Submonoid.closure generators := by
  have hinv : Λ = rotL i j c (-s) * (rotL i j c s * Λ) := by
    refine LinearMap.ext fun x => ?_; exact (rot_inv i j hij c s hcs (Λ x)).symm
  rw [hinv]
  refine Submonoid.mul_mem _ (Submonoid.subset_closure ?_) h
  exact Or.inl ⟨i, j, c, -s, hi, hj, hij, by linear_combination hcs, rfl⟩

/-- Peeling a boost: its inverse is a boost. -/
theorem peel_bst (k : Fin 4) (hk : k ≠ 0) (ch sh : ℝ) (hch : 0 < ch) (hb : ch ^ 2 - sh ^ 2 = 1)
    (Λ : Module.End ℝ V4) (h : bstL k ch sh * Λ ∈ Submonoid.closure generators) :
    Λ ∈ Submonoid.closure generators := by
  have hinv : Λ = bstL k ch (-sh) * (bstL k ch sh * Λ) := by
    refine LinearMap.ext fun x => ?_; exact (bst_inv k hk ch sh hb (Λ x)).symm
  rw [hinv]
  refine Submonoid.mul_mem _ (Submonoid.subset_closure ?_) h
  exact Or.inr ⟨k, ch, -sh, hk, hch, by linear_combination hb, rfl⟩

/-- Left multiplication by a rotation keeps the Lorentz condition. -/
theorem proper_rot (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (Λ : Module.End ℝ V4) (hΛ : IsProperLorentz Λ) :
    IsProperLorentz (rotL i j c s * Λ) := by
  refine ⟨fun x y => ?_, ?_⟩
  · change gpair (rot i j c s (Λ x)) (rot i j c s (Λ y)) = _
    rw [rot_preserves i j hi hj hij c s hcs, hΛ.1]
  · rw [Module.End.mul_eq_comp, LinearMap.det_comp, rot_det i j hij c s hcs, hΛ.2, one_mul]

/-- Left multiplication by a boost keeps the Lorentz condition. -/
theorem proper_bst (k : Fin 4) (hk : k ≠ 0) (ch sh : ℝ) (hb : ch ^ 2 - sh ^ 2 = 1)
    (Λ : Module.End ℝ V4) (hΛ : IsProperLorentz Λ) : IsProperLorentz (bstL k ch sh * Λ) := by
  refine ⟨fun x y => ?_, ?_⟩
  · change gpair (bst k ch sh (Λ x)) (bst k ch sh (Λ y)) = _
    rw [bst_preserves k hk ch sh hb, hΛ.1]
  · rw [Module.End.mul_eq_comp, LinearMap.det_comp, bst_det k hk ch sh hb, hΛ.2, one_mul]

/-- Middle step: a proper Lorentz map fixing `e₀` lies in the generated monoid. -/
theorem fix0_gen (Λ : Module.End ℝ V4) (hΛ : IsProperLorentz Λ)
    (h0 : Λ (Pi.single 0 1) = Pi.single 0 1) : Λ ∈ Submonoid.closure generators := by
  set u := Λ (Pi.single 1 1) with hu
  have u0 : u 0 = 0 := by
    have := hΛ.1 (Pi.single 0 1) (Pi.single 1 1); rw [h0] at this; simpa [gpair] using this
  have uu : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    have := hΛ.1 (Pi.single 1 1) (Pi.single 1 1); simp [gpair, ← hu, u0] at this; linarith
  obtain ⟨c, s, hcs, h1, h2⟩ := givens (u 1) (u 2)
  set r := Real.sqrt (u 1 ^ 2 + u 2 ^ 2) with hr
  have hr2 : r ^ 2 = u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨c', s', hcs', h1', h2'⟩ := givens r (u 3)
  have hq : Real.sqrt (r ^ 2 + u 3 ^ 2) = 1 := by
    rw [show r ^ 2 + u 3 ^ 2 = 1 by rw [hr2]; linarith, Real.sqrt_one]
  apply peel_rot 1 2 (by decide) (by decide) (by decide) c s hcs
  apply peel_rot 1 3 (by decide) (by decide) (by decide) c' s' hcs'
  apply fix01_rot
  · exact proper_rot 1 3 (by decide) (by decide) (by decide) c' s' hcs' _
      (proper_rot 1 2 (by decide) (by decide) (by decide) c s hcs _ hΛ)
  · change rot 1 3 c' s' (rot 1 2 c s (Λ (Pi.single 0 1))) = _
    rw [h0]; ext k; fin_cases k <;> simp [rot]
  · change rot 1 3 c' s' (rot 1 2 c s u) = _
    ext k; fin_cases k <;> simp [rot, u0]
    · linear_combination c' * h1 + h1' + hq
    · linear_combination h2
    · linear_combination s' * h1 + h2'

/-- Rotations and boosts generate the proper orthochronous Lorentz group: every linear map
preserving the carrier pairing, with determinant one and `Λe₀` future directed, is a product of
coordinate rotations and coordinate boosts. -/
theorem lorentz_generation (Λ : Module.End ℝ V4) (hΛ : IsProperLorentz Λ)
    (hpos : 0 < Λ (Pi.single 0 1) 0) : Λ ∈ Submonoid.closure generators := by
  set v := Λ (Pi.single 0 1) with hv
  have vv : v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 = 1 := by
    have := hΛ.1 (Pi.single 0 1) (Pi.single 0 1); simp [gpair, ← hv] at this; linarith
  obtain ⟨c, s, hcs, h1, h2⟩ := givens (v 3) (v 2)
  set r := Real.sqrt (v 3 ^ 2 + v 2 ^ 2) with hr
  have hr2 : r ^ 2 = v 3 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨c', s', hcs', h1', h2'⟩ := givens r (v 1)
  set q := Real.sqrt (r ^ 2 + v 1 ^ 2) with hq
  have hq2 : q ^ 2 = r ^ 2 + v 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hb : v 0 ^ 2 - (-q) ^ 2 = 1 := by rw [neg_sq, hq2, hr2]; linarith
  apply peel_rot 3 2 (by decide) (by decide) (by decide) c s hcs
  apply peel_rot 3 1 (by decide) (by decide) (by decide) c' s' hcs'
  apply peel_bst 3 (by decide) (v 0) (-q) hpos hb
  apply fix0_gen
  · exact proper_bst 3 (by decide) _ _ hb _
      (proper_rot 3 1 (by decide) (by decide) (by decide) c' s' hcs' _
        (proper_rot 3 2 (by decide) (by decide) (by decide) c s hcs _ hΛ))
  · change bst 3 (v 0) (-q) (rot 3 1 c' s' (rot 3 2 c s v)) = _
    ext k; fin_cases k <;> simp [bst, rot]
    · linear_combination (-q) * (c' * h1 + h1') + hb
    · linear_combination s' * h1 + h2'
    · linear_combination h2
    · linear_combination v 0 * (c' * h1 + h1')

end QEG.Foundations
