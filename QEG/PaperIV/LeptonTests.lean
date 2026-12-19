module

public import Mathlib

/-!
# Paper IV: stationary tests of the lepton characters

Supplemental Proposition `prop:qegIVv25electronfullenvelope`, Theorem
`thm:qegIVstationarymasslogtest`, Theorem `thm:qegIVv39relativeenvelope`:

* `envelope_log`: along a stationary branch the logarithmic slope is `B(q₀)/E₀(q₀)`;
* `electron_coefficient`, `electron_profile`: the electron coefficient `A₀/(18πE₀)` equals `1/(18π)`
  exactly when `R₀ = 0`, and the profile gradient is `g_e = −(18π)⁻¹DR₀`;
* `muon_gate`: `L_μ(0) = 0`, `L_μ'(0) = 4/5`, `L_μ''(0) = 2` exactly for `1 + (4/5)α + (33/25)α²`;
* `tau_gate`, `tau_second_order`: the tau character as `L_τ = 4α/3 − log D_e`, and
  `L_τ''(0) = −1/(108π²)`;
* `rescaling_invariant`, `relative_slope`, `zeroth_order`: the tests are blind to a common rescaling,
  the relative slope is `1/α + E_s'/E_s − E_e'/E_e`, and the normalizations are `3/2` and `8π`.
-/

@[expose] public section

namespace QEG.PaperIV.LeptonTests
open Real

/-- **Stationary envelope** (Supp. Prop. `prop:qegIVv25electronfullenvelope`, Thm.
`thm:qegIVstationarymasslogtest`(iii)): along a differentiable stationary branch `q_α`
(`DE₀(q₀) = 0`), `E_α(q_α) = E₀(q_α) + αB(q_α) + α²C(α)` has `d/dα|₀ = B(q₀)`, and
`d/dα|₀ log = B(q₀)/E₀(q₀)`. -/
theorem envelope_log {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E₀ B : V → ℝ}
    {q : ℝ → V} {q' : V} {C : ℝ → ℝ} {c : ℝ} {dB : V →L[ℝ] ℝ}
    (hq : HasDerivAt q q' 0) (hE : HasFDerivAt E₀ (0 : V →L[ℝ] ℝ) (q 0))
    (hB : HasFDerivAt B dB (q 0)) (hC : HasDerivAt C c 0) (hpos : 0 < E₀ (q 0)) :
    HasDerivAt (fun α => Real.log (E₀ (q α) + α * B (q α) + α ^ 2 * C α))
      (B (q 0) / E₀ (q 0)) 0 := by
  have h1 : HasDerivAt (fun α => E₀ (q α)) 0 0 := by
    have := hE.comp_hasDerivAt (x := 0) hq
    rw [zero_apply] at this
    exact this
  have h2 : HasDerivAt (fun α => α * B (q α)) (B (q 0)) 0 := by
    have := (hasDerivAt_id' (0 : ℝ)).mul (hB.comp_hasDerivAt (x := 0) hq)
    convert this using 1 <;> first | (funext x; rfl) | simp
  have h3 : HasDerivAt (fun α => α ^ 2 * C α) 0 0 := by
    have := (hasDerivAt_pow 2 (0 : ℝ)).mul hC
    convert this using 1 <;> first | (funext x; rfl) | simp
  have hf : HasDerivAt (fun α => E₀ (q α) + α * B (q α) + α ^ 2 * C α) (B (q 0)) 0 := by
    convert (h1.add h2).add h3 using 1 <;> first | (funext x; rfl) | ring
  have hval : E₀ (q 0) + 0 * B (q 0) + 0 ^ 2 * C 0 = E₀ (q 0) := by ring
  have := hf.log (by rw [hval]; exact hpos.ne')
  convert this using 1
  rw [hval]

/-- **The electron return coefficient**: with `B_e = A₀/(18π)` the relative first-order coefficient is
`A₀/(18πE₀)`; it equals `1/(18π)` exactly when `A₀ = E₀`, i.e. `R₀ = 0`. -/
theorem electron_coefficient {A₀ E₀ : ℝ} (hE : 0 < E₀) :
    A₀ / (18 * π) / E₀ = 1 / (18 * π) ↔ A₀ = E₀ := by
  have hπ : 0 < 18 * π := by positivity
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; field_simp

/-- **Profile term of the electron**: stationarity `DA₀ + DR₀ = 0` gives
`g_e = DB_e = (18π)⁻¹DA₀ = −(18π)⁻¹DR₀`, which vanishes exactly when `DR₀ = 0`. -/
theorem electron_profile {V : Type*} [AddCommGroup V] [Module ℝ V] (dA dR : V →ₗ[ℝ] ℝ)
    (hst : dA + dR = 0) : (18 * π)⁻¹ • dA = -((18 * π)⁻¹ • dR) ∧
      ((18 * π)⁻¹ • dA = 0 ↔ dR = 0) := by
  have hA : dA = -dR := eq_neg_of_add_eq_zero_left hst
  have hπ : (18 * π)⁻¹ ≠ 0 := by positivity
  refine ⟨by rw [hA, smul_neg], ?_⟩
  rw [hA, smul_neg, neg_eq_zero, smul_eq_zero]
  simp [hπ]

/-- **Muon test** (Supp. Thm. `thm:qegIVstationarymasslogtest`(i)): for Taylor data `g₀ > 0, g₁, g₂`
of `g = (2α/3)E_μ/E_e`, `L = log g` has `L(0) = 0`, `L'(0) = 4/5`, `L''(0) = 2` exactly when
`g = 1 + (4/5)α + (33/25)α² + O(α³)`. -/
theorem muon_gate {g₀ g₁ g₂ : ℝ} (h0 : 0 < g₀) :
    (Real.log g₀ = 0 ∧ g₁ / g₀ = 4 / 5 ∧ g₂ / g₀ - (g₁ / g₀) ^ 2 = 2) ↔
      (g₀ = 1 ∧ g₁ = 4 / 5 ∧ g₂ / 2 = 33 / 25) := by
  constructor
  · rintro ⟨hl, h1, h2⟩
    have hg0 : g₀ = 1 := by
      have := Real.eq_one_of_pos_of_log_eq_zero h0 hl; exact this
    subst hg0
    simp only [div_one] at h1 h2
    refine ⟨rfl, h1, ?_⟩
    rw [h1] at h2; linarith
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨Real.log_one, by simp [h1], ?_⟩
    simp only [div_one]; rw [h1]; linarith

/-- **Tau test on the whole interval** (Supp. Thm. `thm:qegIVstationarymasslogtest`(ii)):
`L_τ = 4α/3 − log D_e` exactly when `E_τ/E_e = (8π/α)e^{4α/3}/D_e`. -/
theorem tau_gate {α r D : ℝ} (hα : 0 < α) (hr : 0 < r) (hD : 0 < D) :
    Real.log (α / (8 * π) * r) = 4 * α / 3 - Real.log D ↔
      r = 8 * π / α * Real.exp (4 * α / 3) / D := by
  have hπ : 0 < 8 * π := by positivity
  have hpos : 0 < α / (8 * π) * r := by positivity
  rw [← Real.log_exp (4 * α / 3), ← Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_exp]
  constructor
  · intro h
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr (by positivity)) h
    field_simp at this ⊢; linarith
  · intro h; rw [h]; congr 1; field_simp

/-- Through second order, with `log D_e = α/(18π) + (3/2)α²/(18π)²`, the tau gate is
`L_τ'(0) = 4/3 − 1/(18π)` and `L_τ''(0) = −2·(3/2)/(18π)² = −1/(108π²)`. -/
theorem tau_second_order : -(2 * (3 / 2) / (18 * π) ^ 2) = -(1 / (108 * π ^ 2)) := by
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- **A common rescaling cancels** from the test functions. -/
theorem rescaling_invariant {k Es Ee c : ℝ} (hc : c ≠ 0) (hEe : Ee ≠ 0) :
    k * (c * Es) / (c * Ee) = k * Es / Ee := by
  field_simp

/-- **Relative logarithmic slope** (Supp. Thm. `thm:qegIVv39relativeenvelope`): for `α > 0`,
`d/dα log(αE_s/E_e) = 1/α + E_s'/E_s − E_e'/E_e`. -/
theorem relative_slope {Es Ee : ℝ → ℝ} {es ee α : ℝ} (hα : 0 < α) (hs : HasDerivAt Es es α)
    (he : HasDerivAt Ee ee α) (hs0 : 0 < Es α) (he0 : 0 < Ee α) :
    HasDerivAt (fun a => Real.log (a * Es a / Ee a)) (1 / α + es / Es α - ee / Ee α) α := by
  have h0 : HasDerivAt (fun a => a * Es a / Ee a)
      (((1 * Es α + α * es) * Ee α - α * Es α * ee) / Ee α ^ 2) α :=
    ((hasDerivAt_id' α).mul hs).div he he0.ne'
  have h := h0.log (by positivity)
  convert h using 1
  field_simp

/-- **Zeroth-order normalizations**: the muon and tau characters at `α = 0` give
`Ẽ_μ(0)/Ẽ_e(0) = 3/2` and `Ẽ_τ(0)/Ẽ_e(0) = 8π`. -/
theorem zeroth_order {rμ rτ : ℝ} (hμ : 2 / 3 * rμ = 1) (hτ : 1 / (8 * π) * rτ = 1) :
    rμ = 3 / 2 ∧ rτ = 8 * π := by
  have : π ≠ 0 := Real.pi_ne_zero
  constructor
  · linarith
  · field_simp at hτ; linarith

/-- **Boundary returns of the ground closure** (Supp. Prop. `prop:qegelectronreturns`(R1)): with
`E₀ = A₀` (`R₀ = 0`) and first return `B₁ = A₀/(18π)`, the relative first-order coefficient of the
electron is exactly `1/(18π)`. -/
theorem ground_closure_coefficient {A₀ : ℝ} (hA : 0 < A₀) : A₀ / (18 * π) / A₀ = 1 / (18 * π) :=
  (electron_coefficient hA).mpr rfl

end QEG.PaperIV.LeptonTests
