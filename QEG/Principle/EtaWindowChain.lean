module

public import QEG.Principle.GravityChainsDerived
public import QEG.Gravity.VertexForm

/-!
# `η_b` at the carrier point, on the retained window

The vertex bound of one block step at the carrier point, with the scale window: the degree-one
constant is `α_n = 3κ_n⁺/(2(κ_n⁻)^{1/2})` (Lemma S-dressed (e) with `Δ_f = 1`), the ground-window
value is `U₂(κ_n⁻)`, the window bounds of the retained coordinates are derived
(`VertexForm.eta_window`), and the carrier window gives `κ_n⁺ ≤ (11/10)γ₄`, `κ_n⁻ ≥ γ₄/2`
(`window_params`). Then `η_b < 10⁻¹⁹` (`eta_carrier_window`).
-/

@[expose] public section

namespace QEG.Principle

open QEG.Gravity QEG.Gravity.VertexForm QEG.Gravity.RetainedWindow

/-- **`η_b < 10⁻¹⁹` at the carrier point under the scale window.** -/
theorem eta_carrier_window {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG)
    (hl1 : lam 1 0 = 6 * gammaQEG) (hl2 : lam 2 0 = gammaQEG) (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8)) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)
    (pr : Fin 21 → Fin 6 × Fin 6)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H : LinearMap.BilinForm ℝ E)
    (hF₁ : ∀ i y, |F₁ i y y| ≤ 3 * κp n / (2 * Real.sqrt (κm n) * 1) * H y y)
    (hF₂ : ∀ p y, |F₂ p y y| ≤ 3 / 8 * 3 ^ 2 * κp n * H y y)
    (x : Win (Fin 6) → E) {E₀ Δ t m : ℝ} (hE0 : 0 ≤ E₀) (hE : E₀ < 36.4)
    (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) (hΔ1 : Δ ≤ 1) (hm : 0 ≤ m) (hgap : Δ * m ≤ t)
    (hh : tform 1 H x = t + E₀ * m) :
    ∃ η, η < 1 / 10 ^ 19 ∧
      |∑ i, tform (Real.sqrt (Mixing.U2 1 64 (κm n)) • winMat (ladK i)) (F₁ i) x +
        ∑ p, tform (Mixing.U2 1 64 (κm n) • winMat (pairK (pr p))) (F₂ p) x| ≤ η * t := by
  obtain ⟨hκ0, hκ, hκm', -, -⟩ :=
    window_params lam hl0 hl1 hl2 κp κm β hκp hκm hβ n hwin
  have hγ := gammaQEG_window
  have hα := (CoeffLemma.alpha_carrier gammaQEG (κp n) (κm n) hγ.1 hγ.2 hκ0 hκ hκm').1
  have hU := CoeffLemma.U2_carrier gammaQEG (κm n) hγ.1 hκm'
  have hκm0 : 0 < κm n := by linarith [gammaQEG_pos]
  exact eta_window pr (by positivity) hα (by unfold Mixing.U2; positivity) hU hκ0
    (by nlinarith [hγ.2]) F₁ F₂ H hF₁ hF₂ x hE0 hE hΔ hΔ1 hm hgap hh

end QEG.Principle
