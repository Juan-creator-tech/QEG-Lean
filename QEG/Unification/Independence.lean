module

public import Mathlib

@[expose] public section

/-!
# Gravity and electromagnetism: independence of the two readings

* `no_equivariant_two_one`, `no_equivariant_one_two`: between a real plane on which the
  rotations about a null momentum act with weight two (the transverse strain) and one on
  which they act with weight one (the radiative connection) there is no nonzero real-linear
  map commuting with the rotations, in either direction (Theorem 4.1).
* `horizontal_vertical_compl`: a projection `π` onto the strain space with a section `s`
  splits the configuration tangent as the range of `s` (horizontal) and the kernel of `π`
  (vertical, the connection variations); the two blocks are complementary.
* `radiative_content`: two radiative strain modes and two radiative phase modes give a
  radiative content of real dimension four.
-/

namespace QEG.Unification

open Complex

/-- The rotation by `θ` with weight `w` on a plane identified with `ℂ` through its
complex structure. -/
noncomputable def rot (w : ℤ) (θ : ℝ) (z : ℂ) : ℂ := exp ((w * θ : ℝ) * I) * z

theorem rot_pi_two (z : ℂ) : rot 2 Real.pi z = z := by
  unfold rot
  have : exp (((2 : ℤ) * Real.pi : ℝ) * I) = 1 := by
    have h := Complex.exp_two_pi_mul_I
    push_cast
    simpa [mul_assoc] using h
  rw [this, one_mul]

theorem rot_pi_one (z : ℂ) : rot 1 Real.pi z = -z := by
  unfold rot
  have : exp (((1 : ℤ) * Real.pi : ℝ) * I) = -1 := by
    push_cast; simp
  rw [this]; ring

/-- No nonzero map from the weight-two plane to the weight-one plane commutes with the
rotations. -/
theorem no_equivariant_two_one (L : ℂ →ₗ[ℝ] ℂ)
    (hL : ∀ θ z, L (rot 2 θ z) = rot 1 θ (L z)) : L = 0 := by
  ext z
  have h := hL Real.pi z
  rw [rot_pi_two, rot_pi_one] at h
  have : L z = 0 := by
    have h2 : (2 : ℂ) * L z = 0 := by linear_combination h
    simpa using h2
  simp [this]

/-- No nonzero map from the weight-one plane to the weight-two plane commutes with the
rotations. -/
theorem no_equivariant_one_two (L : ℂ →ₗ[ℝ] ℂ)
    (hL : ∀ θ z, L (rot 1 θ z) = rot 2 θ (L z)) : L = 0 := by
  ext z
  have h := hL Real.pi z
  rw [rot_pi_one, rot_pi_two, map_neg] at h
  have : L z = 0 := by
    have h2 : (2 : ℂ) * L z = 0 := by linear_combination -h
    simpa using h2
  simp [this]

/-- Horizontal and vertical blocks: the range of a section of a projection and the kernel
of the projection are complementary. -/
theorem horizontal_vertical_compl {E B : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup B] [Module ℝ B] (π : E →ₗ[ℝ] B) (s : B →ₗ[ℝ] E)
    (hs : π.comp s = LinearMap.id) :
    IsCompl (LinearMap.range s) (LinearMap.ker π) := by
  have hs' : ∀ b, π (s b) = b := fun b => by
    simpa using LinearMap.congr_fun hs b
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨b, rfl⟩ hx
    rw [LinearMap.mem_ker, hs'] at hx
    simp [hx]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have : x = s (π x) + (x - s (π x)) := by abel
    rw [this]
    refine Submodule.add_mem_sup ⟨π x, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, hs', sub_self]

/-- Two plus two radiative modes. -/
theorem radiative_content {W H : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (hW : Module.finrank ℝ W = 2) (hH : Module.finrank ℝ H = 2) :
    Module.finrank ℝ (W × H) = 4 := by
  rw [Module.finrank_prod, hW, hH]

end QEG.Unification
