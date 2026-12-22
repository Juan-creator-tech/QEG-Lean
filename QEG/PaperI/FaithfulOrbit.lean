module

public import QEG.PaperI.Assembly
public import QEG.PaperI.OrbitAction

/-!
# Paper I, Theorem «Primitive faithful character of a derived circle», on the action circle

The primitive circle is the action circle of a closed orbit (Theorem «Canonical action of closed
orbits»): `A ↦ q_σ(A)` has period `A_* = 2πJ` and identifies exactly the actions differing by a
multiple of `A_*` (`Orbit.action_parametrization`). A phase that represents that return and
preserves its distinctions (the completeness clause) has `χ(A) = χ(A')` exactly when the orbit
points agree. Hence its kernel is `A_* ℤ` (`hfaith` derived) and, with the shift by `A_*` an
automorphism, `χ(σA) = exp(2πiA/A_*)` (`faithful_character_orbit`).
-/

@[expose] public section

namespace QEG.PaperI

open QEG Real

/-- **Theorem «Primitive faithful character», with the circle the action circle of a closed orbit.** -/
theorem faithful_character_orbit (hC : Cited.RealCharacters) {H : Type*} [Group H]
    [MulAction H ℝ] (S : Stage H) {J : ℝ} (hJ : 0 < J) (a : Fin 2 → ℝ) (ha : a ≠ 0) (σo : ℝ)
    (hσo : σo = 1 ∨ σo = -1) (χ : ℝ → ℂ) (hχc : Continuous χ)
    (hχm : ∀ x y, χ (x + y) = χ x * χ y) (hχu : ∀ x, ‖χ x‖ = 1) (hχ : InvariantFun S χ)
    (g : H) (hg : g ∈ S.Aut) (hgA : ∀ x : ℝ, g • x = x + 2 * π * J)
    (hrep : ∀ A A' : ℝ, χ A = χ A' ↔
      Orbit.orbit a (σo • Orbit.Iplus a) (A / J) = Orbit.orbit a (σo • Orbit.Iplus a) (A' / J)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x, χ (σ * x) = Complex.exp (2 * Real.pi * Complex.I * ((x / (2 * π * J) : ℝ) : ℂ)) := by
  have hA : 0 < 2 * π * J := by positivity
  have hχ0 : χ 0 = 1 := by
    have h := hχm 0 0
    rw [add_zero] at h
    have hn : χ 0 ≠ 0 := by
      intro h0; have := hχu 0; rw [h0, norm_zero] at this; exact zero_ne_one this
    have : χ 0 * (χ 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hn)
  have hfaith : ∀ x, χ x = 1 → ∃ m : ℤ, x = m * (2 * π * J) := by
    intro x hx
    have := ((Orbit.action_parametrization J hJ a ha σo hσo).2.2 0 x).mp
      ((hrep 0 x).mp (by rw [hχ0, hx]))
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [hk, zero_add]⟩
  exact faithful_character_oriented hC S hA χ hχc hχm hχu hχ g hg hgA hfaith

end QEG.PaperI
