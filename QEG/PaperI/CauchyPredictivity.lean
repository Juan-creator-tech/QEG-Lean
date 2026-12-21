module

public import QEG.PaperI.Persistence

/-!
# Paper I, Supplement, Proposition «Cauchy predictivity uniquely selects Lorentzian inertia»

For a nondegenerate symmetric `G` and a covector `N` with `a = G(N,N) ≠ 0`, hyperbolicity with
respect to `N` (every `t ↦ G(ξ + tN, ξ + tN)` has a real root) holds exactly when `G/a` is negative
definite on `N^⊥`: one sign opposite to all remaining (`hyperbolic_iff`). A positive-definite form is
never hyperbolic (`definite_not_hyperbolic`).
-/

@[expose] public section

namespace QEG.PaperI

/-- Hyperbolicity with respect to `N`. -/
def Hyperbolic {V : Type*} [AddCommGroup V] [Module ℝ V] (G : LinearMap.BilinForm ℝ V) (N : V) :
    Prop :=
  ∀ ξ : V, ∃ t : ℝ, G (ξ + t • N) (ξ + t • N) = 0

theorem hyperbolic_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (G : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, G x y = G y x) (hnd : ∀ x, (∀ y, G x y = 0) → x = 0) (N : V)
    (ha : G N N ≠ 0) :
    Hyperbolic G N ↔ ∀ ξ, G N ξ = 0 → ξ ≠ 0 → G ξ ξ / G N N < 0 := by
  set a := G N N
  have hexp : ∀ ξ, G N ξ = 0 → ∀ t : ℝ, G (ξ + t • N) (ξ + t • N) = G ξ ξ + t ^ 2 * a := by
    intro ξ hξ t
    have hξN : G ξ N = 0 := by rw [hsymm]; exact hξ
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hξ, hξN]
    ring
  constructor
  · intro hH
    -- semidefiniteness of `G/a` on `N^⊥`, then definiteness by nondegeneracy
    have hsemi : ∀ ξ : LinearMap.ker (G N), G ξ ξ / a ≤ 0 := by
      intro ξ
      obtain ⟨t, ht⟩ := hH ξ
      rw [hexp ξ ξ.2 t] at ht
      have : G ξ ξ = -(t ^ 2 * a) := by linarith
      rw [this, neg_div, mul_div_assoc, div_self ha, mul_one]
      nlinarith [sq_nonneg t]
    let Bp : LinearMap.BilinForm ℝ (LinearMap.ker (G N)) :=
      (a⁻¹ • G).compl₁₂ (LinearMap.ker (G N)).subtype (LinearMap.ker (G N)).subtype
    have hBp : ∀ x y : LinearMap.ker (G N), Bp x y = G x y / a := fun x y => by
      simp [Bp, div_eq_inv_mul]
    have hndp : ∀ x : LinearMap.ker (G N), (∀ y, Bp x y = 0) → x = 0 := by
      intro x hx
      have hx' : ∀ y : LinearMap.ker (G N), G x y = 0 := fun y => by
        have := hx y; rw [hBp, div_eq_zero_iff] at this; exact this.resolve_right ha
      ext
      refine hnd x fun v => ?_
      have hξ : G N (v - (G N v / a) • N) = 0 := by
        simp only [map_sub, map_smul, smul_eq_mul]; field_simp; ring
      have h1 := hx' ⟨_, hξ⟩
      have hxN : G x N = 0 := by rw [hsymm]; exact x.2
      simp only [map_sub, map_smul, smul_eq_mul, hxN, mul_zero, sub_zero] at h1
      exact h1
    intro ξ hξ hne
    have := negdef_of_semidef_nondeg Bp (fun x y => by rw [hBp, hBp, hsymm]) (fun x => by
      rw [hBp]; exact hsemi x) hndp ⟨ξ, hξ⟩ (fun h => hne (congrArg Subtype.val h))
    rwa [hBp] at this
  · intro hneg ξ
    -- decompose `ξ = ξ⊥ + β N` and solve the quadratic in `t + β`
    set β := G N ξ / a
    set ξp := ξ - β • N
    have hξp : G N ξp = 0 := by
      simp only [ξp, β, map_sub, map_smul, smul_eq_mul]; field_simp; ring
    have hle : G ξp ξp / a ≤ 0 := by
      by_cases h : ξp = 0
      · rw [h]; simp
      · exact (hneg ξp hξp h).le
    have hnn : 0 ≤ -(G ξp ξp / a) := by linarith
    refine ⟨Real.sqrt (-(G ξp ξp / a)) - β, ?_⟩
    have e : ξ + (Real.sqrt (-(G ξp ξp / a)) - β) • N = ξp + Real.sqrt (-(G ξp ξp / a)) • N := by
      simp only [ξp, sub_smul]; abel
    rw [e, hexp ξp hξp, Real.sq_sqrt hnn]
    field_simp
    ring

/-- **A definite form is not hyperbolic**: `G(ξ + tN) > 0` for every `t` when `ξ ∉ ℝN`. -/
theorem definite_not_hyperbolic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : LinearMap.BilinForm ℝ V) (hpos : ∀ x, x ≠ 0 → 0 < G x x) (N ξ : V)
    (hξ : ∀ t : ℝ, ξ + t • N ≠ 0) : ¬ Hyperbolic G N := by
  intro hH
  obtain ⟨t, ht⟩ := hH ξ
  exact (hpos _ (hξ t)).ne' ht

end QEG.PaperI
