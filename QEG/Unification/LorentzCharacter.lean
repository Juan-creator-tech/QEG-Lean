module

public import Mathlib

@[expose] public section

/-!
# Lemma 4.1: the phase circle descends, and the Lorentz frames carry no character

* `conj_indep`: identifying the return circles at `k` and `k'` by conjugation with a rotation
  `g` (`g k = k'`) does not depend on `g` when the little group of `k` commutes with the
  return: two such rotations differ by an element of the little group.
* `char_trivial_family`: a homomorphism into a commutative group is trivial on a
  one-parameter family `u θ` with `u (θ/2)² = u θ` whose members are conjugate to their
  inverses.
* The coordinate rotations and boosts form such families (`rot12`, `rot23`, `rot13`,
  `boost1`, `boost2`, `boost3`, conjugated by the half-turns `P12`, `P13`, `P23`), so every
  homomorphism from the Lorentz frames into a commutative group, in particular into `U(1)`,
  is trivial on the group they generate (`lorentz_char_trivial`). This group is the proper
  orthochronous Lorentz group (Euler decomposition), so the phase bundle of Lemma 4.1 has
  trivial transition functions in Lorentzian frames.
-/

namespace QEG.Unification.Lorentz

/-! ### Independence of the identification -/

/-- Conjugating the return by two rotations that differ by an element `h` commuting with it
gives the same map. -/
theorem conj_indep {G : Type*} [Group G] (g₁ g₂ E : G) (hc : (g₂⁻¹ * g₁) * E = E * (g₂⁻¹ * g₁)) :
    g₁ * E * g₁⁻¹ = g₂ * E * g₂⁻¹ := by
  have : g₁ = g₂ * (g₂⁻¹ * g₁) := by group
  rw [this, mul_inv_rev, show g₂ * (g₂⁻¹ * g₁) * E * ((g₂⁻¹ * g₁)⁻¹ * g₂⁻¹)
      = g₂ * ((g₂⁻¹ * g₁) * E) * (g₂⁻¹ * g₁)⁻¹ * g₂⁻¹ by group, hc]
  group

/-! ### Characters -/

/-- A character is trivial on a one-parameter family of square roots conjugate to their
inverses. -/
theorem char_trivial_family {G A : Type*} [Group G] [CommGroup A] (φ : G →* A)
    (u : ℝ → G) (p : G) (hsq : ∀ θ, u (θ / 2) * u (θ / 2) = u θ)
    (hconj : ∀ θ, p * u θ * p⁻¹ = (u θ)⁻¹) (θ : ℝ) : φ (u θ) = 1 := by
  have h2 : ∀ θ, φ (u θ) * φ (u θ) = 1 := by
    intro θ
    have := congrArg φ (hconj θ)
    simp only [map_mul, map_inv] at this
    have e : φ p * φ (u θ) * (φ p)⁻¹ = φ (u θ) := by
      rw [mul_comm (φ p), mul_assoc, mul_inv_cancel, mul_one]
    rw [e] at this
    nth_rewrite 2 [this]
    exact mul_inv_cancel _
  rw [← hsq θ, map_mul]
  exact h2 (θ / 2)

/-! ### Coordinate rotations and boosts (index 0 is time) -/

open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def rot12M (c s : ℝ) : M4 := !![1, 0, 0, 0; 0, c, -s, 0; 0, s, c, 0; 0, 0, 0, 1]
def rot23M (c s : ℝ) : M4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, c, -s; 0, 0, s, c]
def rot13M (c s : ℝ) : M4 := !![1, 0, 0, 0; 0, c, 0, -s; 0, 0, 1, 0; 0, s, 0, c]
def boost1M (c s : ℝ) : M4 := !![c, s, 0, 0; s, c, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
def boost2M (c s : ℝ) : M4 := !![c, 0, s, 0; 0, 1, 0, 0; s, 0, c, 0; 0, 0, 0, 1]
def boost3M (c s : ℝ) : M4 := !![c, 0, 0, s; 0, 1, 0, 0; 0, 0, 1, 0; s, 0, 0, c]
/-- Half-turns. -/
def P12M : M4 := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]
def P13M : M4 := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
def P23M : M4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

theorem P_sq (P : M4) (hP : P = P12M ∨ P = P13M ∨ P = P23M) : P * P = 1 := by
  rcases hP with rfl | rfl | rfl <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P12M, P13M, P23M, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- A unit from a matrix and an explicit inverse. -/
def mkUnit (A B : M4) (h₁ : A * B = 1) (h₂ : B * A = 1) : M4ˣ := ⟨A, B, h₁, h₂⟩

section Families

variable (F : ℝ → ℝ → M4)

/-- Rotation families: `(cos θ, sin θ)`. -/
theorem rot_family_char {A : Type*} [CommGroup A] (φ : M4ˣ →* A) (P : M4)
    (hP : P * P = 1)
    (hinv : ∀ θ, F (Real.cos θ) (Real.sin θ) * F (Real.cos θ) (- Real.sin θ) = 1)
    (hinv' : ∀ θ, F (Real.cos θ) (- Real.sin θ) * F (Real.cos θ) (Real.sin θ) = 1)
    (hsq : ∀ θ, F (Real.cos (θ / 2)) (Real.sin (θ / 2)) * F (Real.cos (θ / 2)) (Real.sin (θ / 2))
      = F (Real.cos θ) (Real.sin θ))
    (hconj : ∀ θ, P * F (Real.cos θ) (Real.sin θ) * P = F (Real.cos θ) (- Real.sin θ))
    (θ : ℝ) :
    φ (mkUnit _ _ (hinv θ) (hinv' θ)) = 1 := by
  let u : ℝ → M4ˣ := fun θ => mkUnit _ _ (hinv θ) (hinv' θ)
  let p : M4ˣ := mkUnit P P hP hP
  refine char_trivial_family φ u p (fun θ => ?_) (fun θ => ?_) θ
  · ext1; exact hsq θ
  · ext1
    show P * F (Real.cos θ) (Real.sin θ) * P = F (Real.cos θ) (- Real.sin θ)
    exact hconj θ

/-- Boost families: `(cosh η, sinh η)`. -/
theorem boost_family_char {A : Type*} [CommGroup A] (φ : M4ˣ →* A) (P : M4)
    (hP : P * P = 1)
    (hinv : ∀ η, F (Real.cosh η) (Real.sinh η) * F (Real.cosh η) (- Real.sinh η) = 1)
    (hinv' : ∀ η, F (Real.cosh η) (- Real.sinh η) * F (Real.cosh η) (Real.sinh η) = 1)
    (hsq : ∀ η, F (Real.cosh (η / 2)) (Real.sinh (η / 2)) *
      F (Real.cosh (η / 2)) (Real.sinh (η / 2)) = F (Real.cosh η) (Real.sinh η))
    (hconj : ∀ η, P * F (Real.cosh η) (Real.sinh η) * P = F (Real.cosh η) (- Real.sinh η))
    (η : ℝ) :
    φ (mkUnit _ _ (hinv η) (hinv' η)) = 1 := by
  let u : ℝ → M4ˣ := fun η => mkUnit _ _ (hinv η) (hinv' η)
  let p : M4ˣ := mkUnit P P hP hP
  refine char_trivial_family φ u p (fun η => ?_) (fun η => ?_) η
  · ext1; exact hsq η
  · ext1
    show P * F (Real.cosh η) (Real.sinh η) * P = F (Real.cosh η) (- Real.sinh η)
    exact hconj η

end Families

/-! ### The six families satisfy the hypotheses -/

theorem trig_half (θ : ℝ) :
    Real.cos θ = Real.cos (θ / 2) * Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin (θ / 2) ∧
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have h : θ = 2 * (θ / 2) := by ring
  constructor
  · conv_lhs => rw [h]
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  · conv_lhs => rw [h]
    rw [Real.sin_two_mul]

theorem hyp_half (η : ℝ) :
    Real.cosh η = Real.cosh (η / 2) * Real.cosh (η / 2) + Real.sinh (η / 2) * Real.sinh (η / 2) ∧
    Real.sinh η = 2 * Real.sinh (η / 2) * Real.cosh (η / 2) := by
  have h : η = 2 * (η / 2) := by ring
  constructor
  · conv_lhs => rw [h]
    rw [Real.cosh_two_mul]; ring
  · conv_lhs => rw [h]
    rw [Real.sinh_two_mul]


macro "mat_tac" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [rot12M, rot23M, rot13M, boost1M, boost2M, boost3M, P12M, P13M, P23M, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]))

theorem rot12M_inv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rot12M c s * rot12M c (-s) = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem rot12M_inv' (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rot12M c (-s) * rot12M c s = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem rot12M_sq (c s : ℝ) : rot12M c s * rot12M c s = rot12M (c * c - s * s) (2 * s * c) := by
  mat_tac <;> ring
theorem rot12M_conj (c s : ℝ) : P23M * rot12M c s * P23M = rot12M c (-s) := by
  mat_tac
theorem rot23M_inv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rot23M c s * rot23M c (-s) = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem rot23M_inv' (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rot23M c (-s) * rot23M c s = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem rot23M_sq (c s : ℝ) : rot23M c s * rot23M c s = rot23M (c * c - s * s) (2 * s * c) := by
  mat_tac <;> ring
theorem rot23M_conj (c s : ℝ) : P12M * rot23M c s * P12M = rot23M c (-s) := by
  mat_tac
theorem rot13M_inv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rot13M c s * rot13M c (-s) = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem rot13M_inv' (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rot13M c (-s) * rot13M c s = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem rot13M_sq (c s : ℝ) : rot13M c s * rot13M c s = rot13M (c * c - s * s) (2 * s * c) := by
  mat_tac <;> ring
theorem rot13M_conj (c s : ℝ) : P12M * rot13M c s * P12M = rot13M c (-s) := by
  mat_tac
theorem boost1M_inv (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) : boost1M c s * boost1M c (-s) = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem boost1M_inv' (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) : boost1M c (-s) * boost1M c s = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem boost1M_sq (c s : ℝ) : boost1M c s * boost1M c s = boost1M (c * c + s * s) (2 * s * c) := by
  mat_tac <;> ring
theorem boost1M_conj (c s : ℝ) : P12M * boost1M c s * P12M = boost1M c (-s) := by
  mat_tac
theorem boost2M_inv (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) : boost2M c s * boost2M c (-s) = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem boost2M_inv' (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) : boost2M c (-s) * boost2M c s = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem boost2M_sq (c s : ℝ) : boost2M c s * boost2M c s = boost2M (c * c + s * s) (2 * s * c) := by
  mat_tac <;> ring
theorem boost2M_conj (c s : ℝ) : P12M * boost2M c s * P12M = boost2M c (-s) := by
  mat_tac
theorem boost3M_inv (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) : boost3M c s * boost3M c (-s) = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem boost3M_inv' (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) : boost3M c (-s) * boost3M c s = 1 := by
  mat_tac <;> first | ring1 | linarith [h]
theorem boost3M_sq (c s : ℝ) : boost3M c s * boost3M c s = boost3M (c * c + s * s) (2 * s * c) := by
  mat_tac <;> ring
theorem boost3M_conj (c s : ℝ) : P23M * boost3M c s * P23M = boost3M c (-s) := by
  mat_tac

theorem P12_sq : P12M * P12M = 1 := P_sq _ (Or.inl rfl)
theorem P23_sq : P23M * P23M = 1 := P_sq _ (Or.inr (Or.inr rfl))

/-- The generators: coordinate rotations and boosts. -/
def gens : Set M4ˣ :=
  {g | ∃ t : ℝ, (g : M4) = rot12M (Real.cos t) (Real.sin t) ∨ (g : M4) = rot23M (Real.cos t) (Real.sin t)
    ∨ (g : M4) = rot13M (Real.cos t) (Real.sin t) ∨ (g : M4) = boost1M (Real.cosh t) (Real.sinh t)
    ∨ (g : M4) = boost2M (Real.cosh t) (Real.sinh t) ∨ (g : M4) = boost3M (Real.cosh t) (Real.sinh t)}

/-- **The Lorentz frames carry no character.** Every homomorphism from the group generated
by the coordinate rotations and boosts into a commutative group is trivial. -/
theorem lorentz_char_trivial {A : Type*} [CommGroup A] (φ : M4ˣ →* A) :
    ∀ g ∈ Subgroup.closure gens, φ g = 1 := by
  intro g hg
  have hle : Subgroup.closure gens ≤ φ.ker := by
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨t, h⟩ := hg
    show φ g = 1
    have cs := Real.sin_sq_add_cos_sq
    have ch := Real.cosh_sq_sub_sinh_sq
    have r_rot12M : ∀ θ, φ (mkUnit _ _ (rot12M_inv _ _ (Real.cos_sq_add_sin_sq θ)) (rot12M_inv' _ _ (Real.cos_sq_add_sin_sq θ))) = 1 :=
      rot_family_char rot12M φ P23M (P_sq _ (by simp)) _ _
        (fun θ => by rw [rot12M_sq]; obtain ⟨h1, h2⟩ := trig_half θ; rw [h1, h2])
        (fun θ => rot12M_conj _ _)
    have r_rot23M : ∀ θ, φ (mkUnit _ _ (rot23M_inv _ _ (Real.cos_sq_add_sin_sq θ)) (rot23M_inv' _ _ (Real.cos_sq_add_sin_sq θ))) = 1 :=
      rot_family_char rot23M φ P12M (P_sq _ (by simp)) _ _
        (fun θ => by rw [rot23M_sq]; obtain ⟨h1, h2⟩ := trig_half θ; rw [h1, h2])
        (fun θ => rot23M_conj _ _)
    have r_rot13M : ∀ θ, φ (mkUnit _ _ (rot13M_inv _ _ (Real.cos_sq_add_sin_sq θ)) (rot13M_inv' _ _ (Real.cos_sq_add_sin_sq θ))) = 1 :=
      rot_family_char rot13M φ P12M (P_sq _ (by simp)) _ _
        (fun θ => by rw [rot13M_sq]; obtain ⟨h1, h2⟩ := trig_half θ; rw [h1, h2])
        (fun θ => rot13M_conj _ _)
    have r_boost1M : ∀ θ, φ (mkUnit _ _ (boost1M_inv _ _ (ch θ)) (boost1M_inv' _ _ (ch θ))) = 1 :=
      boost_family_char boost1M φ P12M (P_sq _ (by simp)) _ _
        (fun θ => by rw [boost1M_sq]; obtain ⟨h1, h2⟩ := hyp_half θ; rw [h1, h2])
        (fun θ => boost1M_conj _ _)
    have r_boost2M : ∀ θ, φ (mkUnit _ _ (boost2M_inv _ _ (ch θ)) (boost2M_inv' _ _ (ch θ))) = 1 :=
      boost_family_char boost2M φ P12M (P_sq _ (by simp)) _ _
        (fun θ => by rw [boost2M_sq]; obtain ⟨h1, h2⟩ := hyp_half θ; rw [h1, h2])
        (fun θ => boost2M_conj _ _)
    have r_boost3M : ∀ θ, φ (mkUnit _ _ (boost3M_inv _ _ (ch θ)) (boost3M_inv' _ _ (ch θ))) = 1 :=
      boost_family_char boost3M φ P23M (P_sq _ (by simp)) _ _
        (fun θ => by rw [boost3M_sq]; obtain ⟨h1, h2⟩ := hyp_half θ; rw [h1, h2])
        (fun θ => boost3M_conj _ _)
    rcases h with h | h | h | h | h | h
    · rw [show g = mkUnit _ _ _ _ from Units.ext h]; exact r_rot12M t
    · rw [show g = mkUnit _ _ _ _ from Units.ext h]; exact r_rot23M t
    · rw [show g = mkUnit _ _ _ _ from Units.ext h]; exact r_rot13M t
    · rw [show g = mkUnit _ _ _ _ from Units.ext h]; exact r_boost1M t
    · rw [show g = mkUnit _ _ _ _ from Units.ext h]; exact r_boost2M t
    · rw [show g = mkUnit _ _ _ _ from Units.ext h]; exact r_boost3M t
  exact hle hg

/-! ### Characters defined on the generated group itself -/

/-- The group generated by the coordinate rotations and boosts. -/
abbrev LorH : Subgroup M4ˣ := Subgroup.closure gens

theorem mem_rot12 (t : ℝ) (h₁ h₂) : mkUnit (rot12M (Real.cos t) (Real.sin t))
    (rot12M (Real.cos t) (-Real.sin t)) h₁ h₂ ∈ LorH :=
  Subgroup.subset_closure ⟨t, Or.inl rfl⟩
theorem mem_rot23 (t : ℝ) (h₁ h₂) : mkUnit (rot23M (Real.cos t) (Real.sin t))
    (rot23M (Real.cos t) (-Real.sin t)) h₁ h₂ ∈ LorH :=
  Subgroup.subset_closure ⟨t, Or.inr (Or.inl rfl)⟩
theorem mem_rot13 (t : ℝ) (h₁ h₂) : mkUnit (rot13M (Real.cos t) (Real.sin t))
    (rot13M (Real.cos t) (-Real.sin t)) h₁ h₂ ∈ LorH :=
  Subgroup.subset_closure ⟨t, Or.inr (Or.inr (Or.inl rfl))⟩
theorem mem_boost1 (t : ℝ) (h₁ h₂) : mkUnit (boost1M (Real.cosh t) (Real.sinh t))
    (boost1M (Real.cosh t) (-Real.sinh t)) h₁ h₂ ∈ LorH :=
  Subgroup.subset_closure ⟨t, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
theorem mem_boost2 (t : ℝ) (h₁ h₂) : mkUnit (boost2M (Real.cosh t) (Real.sinh t))
    (boost2M (Real.cosh t) (-Real.sinh t)) h₁ h₂ ∈ LorH :=
  Subgroup.subset_closure ⟨t, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
theorem mem_boost3 (t : ℝ) (h₁ h₂) : mkUnit (boost3M (Real.cosh t) (Real.sinh t))
    (boost3M (Real.cosh t) (-Real.sinh t)) h₁ h₂ ∈ LorH :=
  Subgroup.subset_closure ⟨t, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

/-- The half-turns are rotations by `π`, hence members of the generated group. -/
theorem P12_eq : P12M = rot12M (Real.cos Real.pi) (Real.sin Real.pi) := by
  simp [P12M, rot12M]
theorem P23_eq : P23M = rot23M (Real.cos Real.pi) (Real.sin Real.pi) := by
  simp [P23M, rot23M]

/-- **The generated Lorentz group carries no character.** Every homomorphism *defined on* the
group generated by the coordinate rotations and boosts, into a commutative group, is
trivial. -/
theorem lorentz_char_trivial_subgroup {A : Type*} [CommGroup A] (φ : LorH →* A) :
    ∀ g : LorH, φ g = 1 := by
  have cs : ∀ θ, Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq
  have ch : ∀ θ, Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq
  -- the half-turns as elements of the group
  let p12 : LorH := ⟨mkUnit _ _ (rot12M_inv _ _ (cs Real.pi)) (rot12M_inv' _ _ (cs Real.pi)),
    mem_rot12 _ _ _⟩
  let p23 : LorH := ⟨mkUnit _ _ (rot23M_inv _ _ (cs Real.pi)) (rot23M_inv' _ _ (cs Real.pi)),
    mem_rot23 _ _ _⟩
  have hp12 : (p12 : M4ˣ).val = P12M := by rw [P12_eq]; rfl
  have hp23 : (p23 : M4ˣ).val = P23M := by rw [P23_eq]; rfl
  have hp12i : ((p12⁻¹ : LorH) : M4ˣ).val = P12M := by
    show rot12M (Real.cos Real.pi) (-Real.sin Real.pi) = P12M
    simp [rot12M, P12M]
  have hp23i : ((p23⁻¹ : LorH) : M4ˣ).val = P23M := by
    show rot23M (Real.cos Real.pi) (-Real.sin Real.pi) = P23M
    simp [rot23M, P23M]
  have t_rot12M : ∀ θ, φ ⟨mkUnit _ _ (rot12M_inv _ _ (cs θ)) (rot12M_inv' _ _ (cs θ)), mem_rot12 _ _ _⟩ = 1 := by
    refine char_trivial_family φ (fun θ => ⟨mkUnit _ _ (rot12M_inv _ _ (cs θ)) (rot12M_inv' _ _ (cs θ)),
      mem_rot12 _ _ _⟩) p23 (fun θ => ?_) (fun θ => ?_)
    · apply Subtype.ext; apply Units.ext
      show rot12M (Real.cos (θ / 2)) (Real.sin (θ / 2)) * rot12M (Real.cos (θ / 2)) (Real.sin (θ / 2)) = rot12M (Real.cos θ) (Real.sin θ)
      obtain ⟨h1, h2⟩ := trig_half θ
      rw [rot12M_sq, h1, h2]
    · apply Subtype.ext; apply Units.ext
      show ((p23 : M4ˣ) : M4) * rot12M (Real.cos θ) (Real.sin θ) * (((p23⁻¹ : LorH) : M4ˣ) : M4)
        = rot12M (Real.cos θ) (-Real.sin θ)
      rw [hp23, hp23i, rot12M_conj]
  have t_rot23M : ∀ θ, φ ⟨mkUnit _ _ (rot23M_inv _ _ (cs θ)) (rot23M_inv' _ _ (cs θ)), mem_rot23 _ _ _⟩ = 1 := by
    refine char_trivial_family φ (fun θ => ⟨mkUnit _ _ (rot23M_inv _ _ (cs θ)) (rot23M_inv' _ _ (cs θ)),
      mem_rot23 _ _ _⟩) p12 (fun θ => ?_) (fun θ => ?_)
    · apply Subtype.ext; apply Units.ext
      show rot23M (Real.cos (θ / 2)) (Real.sin (θ / 2)) * rot23M (Real.cos (θ / 2)) (Real.sin (θ / 2)) = rot23M (Real.cos θ) (Real.sin θ)
      obtain ⟨h1, h2⟩ := trig_half θ
      rw [rot23M_sq, h1, h2]
    · apply Subtype.ext; apply Units.ext
      show ((p12 : M4ˣ) : M4) * rot23M (Real.cos θ) (Real.sin θ) * (((p12⁻¹ : LorH) : M4ˣ) : M4)
        = rot23M (Real.cos θ) (-Real.sin θ)
      rw [hp12, hp12i, rot23M_conj]
  have t_rot13M : ∀ θ, φ ⟨mkUnit _ _ (rot13M_inv _ _ (cs θ)) (rot13M_inv' _ _ (cs θ)), mem_rot13 _ _ _⟩ = 1 := by
    refine char_trivial_family φ (fun θ => ⟨mkUnit _ _ (rot13M_inv _ _ (cs θ)) (rot13M_inv' _ _ (cs θ)),
      mem_rot13 _ _ _⟩) p12 (fun θ => ?_) (fun θ => ?_)
    · apply Subtype.ext; apply Units.ext
      show rot13M (Real.cos (θ / 2)) (Real.sin (θ / 2)) * rot13M (Real.cos (θ / 2)) (Real.sin (θ / 2)) = rot13M (Real.cos θ) (Real.sin θ)
      obtain ⟨h1, h2⟩ := trig_half θ
      rw [rot13M_sq, h1, h2]
    · apply Subtype.ext; apply Units.ext
      show ((p12 : M4ˣ) : M4) * rot13M (Real.cos θ) (Real.sin θ) * (((p12⁻¹ : LorH) : M4ˣ) : M4)
        = rot13M (Real.cos θ) (-Real.sin θ)
      rw [hp12, hp12i, rot13M_conj]
  have t_boost1M : ∀ θ, φ ⟨mkUnit _ _ (boost1M_inv _ _ (ch θ)) (boost1M_inv' _ _ (ch θ)), mem_boost1 _ _ _⟩ = 1 := by
    refine char_trivial_family φ (fun θ => ⟨mkUnit _ _ (boost1M_inv _ _ (ch θ)) (boost1M_inv' _ _ (ch θ)),
      mem_boost1 _ _ _⟩) p12 (fun θ => ?_) (fun θ => ?_)
    · apply Subtype.ext; apply Units.ext
      show boost1M (Real.cosh (θ / 2)) (Real.sinh (θ / 2)) * boost1M (Real.cosh (θ / 2)) (Real.sinh (θ / 2)) = boost1M (Real.cosh θ) (Real.sinh θ)
      obtain ⟨h1, h2⟩ := hyp_half θ
      rw [boost1M_sq, h1, h2]
    · apply Subtype.ext; apply Units.ext
      show ((p12 : M4ˣ) : M4) * boost1M (Real.cosh θ) (Real.sinh θ) * (((p12⁻¹ : LorH) : M4ˣ) : M4)
        = boost1M (Real.cosh θ) (-Real.sinh θ)
      rw [hp12, hp12i, boost1M_conj]
  have t_boost2M : ∀ θ, φ ⟨mkUnit _ _ (boost2M_inv _ _ (ch θ)) (boost2M_inv' _ _ (ch θ)), mem_boost2 _ _ _⟩ = 1 := by
    refine char_trivial_family φ (fun θ => ⟨mkUnit _ _ (boost2M_inv _ _ (ch θ)) (boost2M_inv' _ _ (ch θ)),
      mem_boost2 _ _ _⟩) p12 (fun θ => ?_) (fun θ => ?_)
    · apply Subtype.ext; apply Units.ext
      show boost2M (Real.cosh (θ / 2)) (Real.sinh (θ / 2)) * boost2M (Real.cosh (θ / 2)) (Real.sinh (θ / 2)) = boost2M (Real.cosh θ) (Real.sinh θ)
      obtain ⟨h1, h2⟩ := hyp_half θ
      rw [boost2M_sq, h1, h2]
    · apply Subtype.ext; apply Units.ext
      show ((p12 : M4ˣ) : M4) * boost2M (Real.cosh θ) (Real.sinh θ) * (((p12⁻¹ : LorH) : M4ˣ) : M4)
        = boost2M (Real.cosh θ) (-Real.sinh θ)
      rw [hp12, hp12i, boost2M_conj]
  have t_boost3M : ∀ θ, φ ⟨mkUnit _ _ (boost3M_inv _ _ (ch θ)) (boost3M_inv' _ _ (ch θ)), mem_boost3 _ _ _⟩ = 1 := by
    refine char_trivial_family φ (fun θ => ⟨mkUnit _ _ (boost3M_inv _ _ (ch θ)) (boost3M_inv' _ _ (ch θ)),
      mem_boost3 _ _ _⟩) p23 (fun θ => ?_) (fun θ => ?_)
    · apply Subtype.ext; apply Units.ext
      show boost3M (Real.cosh (θ / 2)) (Real.sinh (θ / 2)) * boost3M (Real.cosh (θ / 2)) (Real.sinh (θ / 2)) = boost3M (Real.cosh θ) (Real.sinh θ)
      obtain ⟨h1, h2⟩ := hyp_half θ
      rw [boost3M_sq, h1, h2]
    · apply Subtype.ext; apply Units.ext
      show ((p23 : M4ˣ) : M4) * boost3M (Real.cosh θ) (Real.sinh θ) * (((p23⁻¹ : LorH) : M4ˣ) : M4)
        = boost3M (Real.cosh θ) (-Real.sinh θ)
      rw [hp23, hp23i, boost3M_conj]
  intro g
  have key : ∀ x (hx : x ∈ LorH), φ ⟨x, hx⟩ = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨t, h⟩ := hy
      rcases h with h | h | h | h | h | h
      · have e : y = mkUnit _ _ (rot12M_inv _ _ (cs t)) (rot12M_inv' _ _ (cs t)) := Units.ext h
        subst e; exact t_rot12M t
      · have e : y = mkUnit _ _ (rot23M_inv _ _ (cs t)) (rot23M_inv' _ _ (cs t)) := Units.ext h
        subst e; exact t_rot23M t
      · have e : y = mkUnit _ _ (rot13M_inv _ _ (cs t)) (rot13M_inv' _ _ (cs t)) := Units.ext h
        subst e; exact t_rot13M t
      · have e : y = mkUnit _ _ (boost1M_inv _ _ (ch t)) (boost1M_inv' _ _ (ch t)) := Units.ext h
        subst e; exact t_boost1M t
      · have e : y = mkUnit _ _ (boost2M_inv _ _ (ch t)) (boost2M_inv' _ _ (ch t)) := Units.ext h
        subst e; exact t_boost2M t
      · have e : y = mkUnit _ _ (boost3M_inv _ _ (ch t)) (boost3M_inv' _ _ (ch t)) := Units.ext h
        subst e; exact t_boost3M t
    | one => exact map_one φ
    | mul y z hy hz ihy ihz =>
      have : (⟨y * z, Subgroup.mul_mem _ hy hz⟩ : LorH) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [this, map_mul, ihy, ihz, one_mul]
    | inv y hy ihy =>
      have : (⟨y⁻¹, Subgroup.inv_mem _ hy⟩ : LorH) = (⟨y, hy⟩ : LorH)⁻¹ := rfl
      rw [this, map_inv, ihy, inv_one]
  exact key g.1 g.2

end QEG.Unification.Lorentz
