module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 13: the first nonlinear homogeneous extension of the carrier

The primitive static scalar port is a nonzero continuous determination `D : H → ℝ` on the
already generated linear storage port `H` (a real Hilbert space with energy `½‖u‖²`).

* `D_B`: the Riesz section `B a = a/(DD*) · D*1` returns the recorded datum, `D (B a) = a`.
* `storage_pythagoras`, `min_storage`: every preparation `v` of the datum `a` stores
  `‖v‖² = ‖B a‖² + ‖v - B a‖²`; `B` is the unique minimum-storage right inverse.
* `unmarked_section`: a preparation that is fixed by every isometry of the port that fixes
  the determination (no selectable direction in `ker D`) is `B a`. The kernel component is
  excluded by the unmarked symmetry itself, through a reflection in `ker D`.
* `same_datum_forces_id`: a preparation `B ∘ F` returns the recorded datum only for `F = id`.
* `storage_law`: `½‖B a‖² = c₄ a²`, with `c₄ = 1/(2 DD*) > 0` (Theorem 13.3).
* `exact_quartic_closure`: for the quadratic comparison `Q X = h X X`, the primitive potential
  is `V₀ + c₂ Q + c₄ Q²` exactly, and its nonlinear increment is homogeneous of degree four
  (Theorem 13.5).
-/

namespace QEG.PaperII.Quartic

open RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz vector `D*1` of the determination. -/
noncomputable def rieszVec (D : StrongDual ℝ H) : H := (InnerProductSpace.toDual ℝ H).symm D

theorem rieszVec_inner (D : StrongDual ℝ H) (x : H) : ⟪rieszVec D, x⟫ = D x :=
  InnerProductSpace.toDual_symm_apply

/-- The source compliance `DD* = ‖D*1‖²`. -/
noncomputable def DDstar (D : StrongDual ℝ H) : ℝ := ‖rieszVec D‖ ^ 2

theorem rieszVec_ne_zero {D : StrongDual ℝ H} (hD : D ≠ 0) : rieszVec D ≠ 0 := by
  intro h
  apply hD
  have : (InnerProductSpace.toDual ℝ H).symm D = (InnerProductSpace.toDual ℝ H).symm 0 := by
    rw [map_zero]; exact h
  exact (InnerProductSpace.toDual ℝ H).symm.injective this

theorem DDstar_pos {D : StrongDual ℝ H} (hD : D ≠ 0) : 0 < DDstar D := by
  unfold DDstar
  have := norm_pos_iff.mpr (rieszVec_ne_zero hD)
  positivity

/-- The minimum-storage section `B = D*(DD*)⁻¹`. -/
noncomputable def B (D : StrongDual ℝ H) (a : ℝ) : H := (a / DDstar D) • rieszVec D

/-- **Same-datum return:** `D B = 1`. -/
theorem D_B {D : StrongDual ℝ H} (hD : D ≠ 0) (a : ℝ) : D (B D a) = a := by
  have hpos := DDstar_pos hD
  have hn : 0 < ‖rieszVec D‖ := norm_pos_iff.mpr (rieszVec_ne_zero hD)
  rw [B, map_smul, ← rieszVec_inner, real_inner_self_eq_norm_sq, smul_eq_mul]
  unfold DDstar at hpos ⊢
  field_simp

theorem B_inner_ker (D : StrongDual ℝ H) (a : ℝ) {w : H} (hw : D w = 0) :
    ⟪B D a, w⟫ = 0 := by
  rw [B, real_inner_smul_left, rieszVec_inner, hw, mul_zero]

/-- **Storage splits orthogonally.** -/
theorem storage_pythagoras {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} {v : H} (hv : D v = a) :
    ‖v‖ ^ 2 = ‖B D a‖ ^ 2 + ‖v - B D a‖ ^ 2 := by
  have hw : D (v - B D a) = 0 := by rw [map_sub, hv, D_B hD, sub_self]
  have h0 := B_inner_ker D a hw
  have : v = B D a + (v - B D a) := by abel
  conv_lhs => rw [this]
  rw [norm_add_sq_real, h0]
  ring

/-- **`B` is the unique minimum-storage right inverse of `D`.** -/
theorem min_storage {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} {v : H} (hv : D v = a) :
    ‖B D a‖ ^ 2 ≤ ‖v‖ ^ 2 ∧ (‖v‖ ^ 2 = ‖B D a‖ ^ 2 ↔ v = B D a) := by
  have h := storage_pythagoras hD hv
  refine ⟨by rw [h]; nlinarith [sq_nonneg ‖v - B D a‖], ?_⟩
  constructor
  · intro he
    have : ‖v - B D a‖ ^ 2 = 0 := by linarith
    have : ‖v - B D a‖ = 0 := by nlinarith [norm_nonneg (v - B D a)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  · intro he; rw [he]

/-- **The unmarked symmetry alone fixes the preparation.** A preparation of the datum `a`
that is fixed by every isometry of the port fixing the determination is `B a`: a nonzero
kernel component `w` would be reversed by the reflection in `(ℝ w)ᗮ`, which fixes `D*1`. -/
theorem unmarked_section {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} {v : H} (hv : D v = a)
    (hinv : ∀ R : H ≃ₗᵢ[ℝ] H, R (rieszVec D) = rieszVec D → R v = v) : v = B D a := by
  set w := v - B D a with hwdef
  have hw : D w = 0 := by rw [hwdef, map_sub, hv, D_B hD, sub_self]
  set R : H ≃ₗᵢ[ℝ] H := Submodule.reflection (ℝ ∙ w)ᗮ
  have hdmem : rieszVec D ∈ (ℝ ∙ w)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, rieszVec_inner, hw]
  have hBmem : B D a ∈ (ℝ ∙ w)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact B_inner_ker D a hw
  have hRd : R (rieszVec D) = rieszVec D := Submodule.reflection_mem_subspace_eq_self hdmem
  have hRB : R (B D a) = B D a := Submodule.reflection_mem_subspace_eq_self hBmem
  have hRw : R w = -w := Submodule.reflection_orthogonalComplement_singleton_eq_neg w
  have hvsplit : v = B D a + w := by rw [hwdef]; abel
  have hfix := hinv R hRd
  rw [hvsplit, map_add, hRB, hRw] at hfix
  have h2 : (2 : ℝ) • w = 0 := by
    have : B D a + -w - (B D a + w) = 0 := by rw [hfix, sub_self]
    rw [two_smul]
    have h' : -(w + w) = 0 := by rw [← this]; abel
    exact neg_eq_zero.mp h'
  have hw0 : w = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hvsplit, hw0, add_zero]

/-- **A non-unit factor breaks the same-datum identity.** -/
theorem same_datum_forces_id {D : StrongDual ℝ H} (hD : D ≠ 0) {F : ℝ → ℝ}
    (h : ∀ a, D (B D (F a)) = a) : F = id := by
  funext a
  have := h a
  rwa [D_B hD] at this

theorem norm_B_sq {D : StrongDual ℝ H} (hD : D ≠ 0) (a : ℝ) :
    ‖B D a‖ ^ 2 = a ^ 2 / DDstar D := by
  have hpos := DDstar_pos hD
  rw [B, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold DDstar at hpos ⊢
  field_simp

/-- The quartic coefficient `c₄ = 1/(2 DD*)`. -/
noncomputable def c4 (D : StrongDual ℝ H) : ℝ := 1 / (2 * DDstar D)

theorem c4_pos {D : StrongDual ℝ H} (hD : D ≠ 0) : 0 < c4 D := by
  have := DDstar_pos hD
  unfold c4; positivity

/-- **Exact Riesz storage law** (Theorem 13.3): `½‖B a‖² = c₄ a²`, with `c₄ = ½‖B 1‖²`. -/
theorem storage_law {D : StrongDual ℝ H} (hD : D ≠ 0) (a : ℝ) :
    (1 / 2) * ‖B D a‖ ^ 2 = c4 D * a ^ 2 ∧ c4 D = (1 / 2) * ‖B D 1‖ ^ 2 := by
  have hpos := DDstar_pos hD
  refine ⟨?_, ?_⟩
  · rw [norm_B_sq hD, c4]; field_simp
  · rw [norm_B_sq hD, c4]; field_simp

section Closure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The primitive nonlinear storage of the recorded quadratic comparison `Q X = h X X`. -/
noncomputable def Wprim (D : StrongDual ℝ H) (h : LinearMap.BilinForm ℝ V) (X : V) : ℝ :=
  (1 / 2) * ‖B D (h X X)‖ ^ 2

/-- **Exact quartic closure** (Theorem 13.5): the primitive potential is
`V₀ + c₂ Q + c₄ Q²` exactly, and its nonlinear increment is homogeneous of degree four. -/
theorem exact_quartic_closure {D : StrongDual ℝ H} (hD : D ≠ 0)
    (h : LinearMap.BilinForm ℝ V) (V₀ c₂ : ℝ) :
    (∀ X, V₀ + c₂ * h X X + Wprim D h X = V₀ + c₂ * h X X + c4 D * (h X X) ^ 2) ∧
    (∀ (t : ℝ) X, Wprim D h (t • X) = t ^ 4 * Wprim D h X) := by
  have hW : ∀ X, Wprim D h X = c4 D * (h X X) ^ 2 := fun X => (storage_law hD _).1
  refine ⟨fun X => by rw [hW], fun t X => ?_⟩
  rw [hW, hW, LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
  ring

end Closure

end QEG.PaperII.Quartic
