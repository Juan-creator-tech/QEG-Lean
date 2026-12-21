module

public import Mathlib

/-!
# Paper I, Supplement, Proposition «Lorentzian carrier configurations carry an integer homotopy
class»

Fix an auxiliary positive form `δ` (an inner product). A Lorentzian value `G` (one sign on a line,
the opposite definite sign on its `δ`-complement) determines its minority `δ`-eigenline uniquely
(`minority_line_unique`), and the set of values with a given line is convex
(`fibre_convex`): the straight-line homotopy in each fibre retracts `Lor(V)` onto the flattened
forms, a copy of the space of lines. The integer class `π₃(ℝP³) ≅ π₃(S³) ≅ ℤ` (standard algebraic
topology) is not formalized here.
-/

@[expose] public section

namespace QEG.PaperI.Sectors

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `G` is Lorentzian with minority line `ℝ e` (relative to the inner product `δ = ⟪·,·⟫`):
positive on `e`, `G(e, ·)` vanishes on `e^⊥`, negative definite on `e^⊥`. -/
def InFibre (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : V) : Prop :=
  0 < G e e ∧ (∀ w, inner ℝ e w = 0 → G e w = 0) ∧
    ∀ w, inner ℝ e w = 0 → w ≠ 0 → G w w < 0

/-- **The fibre over a line is convex.** -/
theorem fibre_convex (e : V) : Convex ℝ {G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ | InFibre G e} := by
  intro G₁ h₁ G₂ h₂ a b ha hb hab
  obtain ⟨p1, o1, n1⟩ := h₁
  obtain ⟨p2, o2, n2⟩ := h₂
  refine ⟨?_, fun w hw => ?_, fun w hw hne => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp; exact p2
    · nlinarith [mul_pos ha' p1, mul_nonneg hb p2.le]
  · simp [o1 w hw, o2 w hw]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have := n1 w hw hne; have := n2 w hw hne
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp; exact n2 w hw hne
    · nlinarith [mul_neg_of_pos_of_neg ha' (n1 w hw hne), mul_nonpos_of_nonneg_of_nonpos hb (n2 w hw hne).le]

/-- `G(e, ·) = λ δ(e, ·)` for a line in the fibre: `e` is a `δ`-eigenvector. -/
theorem eigen_of_fibre (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : V) (he : e ≠ 0)
    (ho : ∀ w, inner ℝ e w = 0 → G e w = 0) (x : V) :
    G e x = (G e e / inner ℝ e e) * inner ℝ e x := by
  have hee : inner ℝ e e ≠ (0 : ℝ) := by
    rw [real_inner_self_eq_norm_sq]; positivity
  set c := inner ℝ e x / inner ℝ e e
  have hw : inner ℝ e (x - c • e) = (0 : ℝ) := by
    rw [inner_sub_right, real_inner_smul_right]; simp only [c]; field_simp; ring
  have := ho _ hw
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this]; simp only [c]; field_simp

/-- **The minority eigenline is unique**: two lines in the fibre of the same `G` coincide. -/
theorem minority_line_unique (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, G x y = G y x) (e e' : V)
    (h : InFibre G e) (h' : InFibre G e') : ∃ α : ℝ, e' = α • e := by
  obtain ⟨p, o, n⟩ := h
  obtain ⟨p', o', -⟩ := h'
  have he : e ≠ 0 := fun h0 => by simp [h0] at p
  have he' : e' ≠ 0 := fun h0 => by simp [h0] at p'
  have hee : (0 : ℝ) < inner ℝ e e := by rw [real_inner_self_eq_norm_sq]; positivity
  have hee' : (0 : ℝ) < inner ℝ e' e' := by rw [real_inner_self_eq_norm_sq]; positivity
  set α := inner ℝ e e' / inner ℝ e e
  set w := e' - α • e
  have hw : inner ℝ e w = (0 : ℝ) := by
    simp only [w, α, inner_sub_right, real_inner_smul_right]; field_simp; ring
  refine ⟨α, ?_⟩
  by_contra hne
  have hw0 : w ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  -- `G(e', w) = G(w, w) < 0` but also `G(e', w) = λ' |w|² ≥ 0`
  have h1 : G e' w = G w w := by
    have : e' = w + α • e := by simp [w]
    conv_lhs => rw [this]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, o w hw, smul_zero,
      add_zero]
  have h2 : G e' w = (G e' e' / inner ℝ e' e') * inner ℝ e' w := eigen_of_fibre G e' he' o' w
  have h3 : inner ℝ e' w = ‖w‖ ^ 2 := by
    have : e' = w + α • e := by simp [w]
    rw [this, inner_add_left, real_inner_smul_left, real_inner_comm, hw, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have h4 : 0 ≤ G e' w := by rw [h2, h3]; positivity
  have := n w hw hw0
  linarith

/-- The flattened form of a unit line: `δ`-eigenvalue `+1` on `ℝe`, `−1` on `e^⊥`. -/
noncomputable def flat (e : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => 2 * (inner ℝ e x * inner ℝ e y) - inner ℝ x y)
    (fun x x' y => by simp only [inner_add_right, inner_add_left]; ring)
    (fun c x y => by simp only [real_inner_smul_right, real_inner_smul_left, smul_eq_mul]; ring)
    (fun x y y' => by simp only [inner_add_right]; ring)
    (fun c x y => by simp only [real_inner_smul_right, smul_eq_mul]; ring)

theorem flat_apply (e x y : V) :
    flat e x y = 2 * (inner ℝ e x * inner ℝ e y) - inner ℝ x y := rfl

/-- **The flattened form lies in the fibre of its line** (for a unit vector `e`). -/
theorem flat_inFibre (e : V) (he : ‖e‖ = 1) : InFibre (flat e) e := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  refine ⟨?_, fun w hw => ?_, fun w hw hne => ?_⟩
  · rw [flat_apply, hee]; norm_num
  · rw [flat_apply, hw, hee]; simp [hw]
  · rw [flat_apply, hw, real_inner_self_eq_norm_sq]
    simp only [mul_zero, zero_mul, zero_sub, neg_neg_iff_pos]
    have := norm_pos_iff.mpr hne
    positivity

/-- **The straight-line homotopy to the flattened form stays in the fibre** (deformation
retraction of `Lor(V)` onto the flattened forms, fibrewise). -/
theorem retraction_in_fibre (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : V) (he : ‖e‖ = 1) (hG : InFibre G e)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : InFibre ((1 - t) • G + t • flat e) e :=
  fibre_convex e hG (flat_inFibre e he) (by linarith) ht0 (by ring)

/-- **The flattened forms are the lines**: `flat e = flat e'` for unit `e, e'` exactly when
`e' = ±e`, so the flattened forms form a copy of `ℝP^{n−1}`. -/
theorem flat_eq_iff (e e' : V) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) :
    flat e = flat e' ↔ e' = e ∨ e' = -e := by
  constructor
  · intro h
    have hsymm : ∀ x y, flat e x y = flat e y x := fun x y => by
      rw [flat_apply, flat_apply, real_inner_comm x y]; ring
    obtain ⟨α, hα⟩ := minority_line_unique (flat e) hsymm e e' (flat_inFibre e he)
      (h ▸ flat_inFibre e' he')
    have hα2 : |α| = 1 := by
      have := congrArg norm hα
      rw [norm_smul, he, he', Real.norm_eq_abs, mul_one] at this
      exact this.symm
    rcases abs_eq (zero_le_one) |>.mp hα2 with h1 | h1
    · left; rw [hα, h1, one_smul]
    · right; rw [hα, h1, neg_one_smul]
  · rintro (rfl | rfl)
    · rfl
    · ext x y; simp [flat_apply, inner_neg_left]

end QEG.PaperI.Sectors
