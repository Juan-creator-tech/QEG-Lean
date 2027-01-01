module

public import QEG.PaperVN.FastWickN
public import QEG.PaperVN.RelativeMixing

/-!
# The one-step trace–shear coupling map on the concrete fast block (Paper V, Supplement, Thm S1.29)

The fast vacuum of a step is the product Gaussian `vac μ_τ μ_S` of the 42 fast modes, and the cell fields are
`fastEmb z c`. Then:

* `cell_cov`: the covariance of each cell field is `diag(v_τ, v_S, …, v_S)`, `v = 𝔳(μ)` (`cellVar_eq`);
* `coupling_map`: the first-order blocked potential of the retained mode under the canonical rescaling
  `ξ' = 2^{−1/2} ξ̄`, `H' = 2H_eff` is
  `½·4[μ_τ + γ₄(3Θ + 18v_τ)]τ² + ½·4[μ_S + γ₄(κ_VΘ + 2κ_V²v_S)]|S|²
    + ¼(9γ₄τ⁴ + 6κ_Vγ₄τ²|S|² + κ_V²γ₄|S|⁴) + 4γ₄(Θ² + 2Ξ)`,
  i.e. the trace and shear flows, the quartic source ray and the vacuum term of `ε' = 16ε + 4γ₄(Θ² + 2Ξ)`;
* `trace_flow`, `shear_flow`: the masses as second derivatives of the rescaled potential;
* `schur_window`: the omitted Schur term is at most `Δ₂B_N² ≤ Δ₂B_N²/(1 − B_N)` for real `z ≤ 0`, from the
  positivity of the complete quartic and the relative-form bound.
-/

@[expose] public section

open MeasureTheory Matrix QEG.PaperVN.Blocking QEG.PaperVN.FastCell QEG.PaperVN.FastWick

namespace QEG.PaperVN.CouplingStep

/-- **The covariance of a cell field** is `diag(v_τ, v_S, …, v_S)` with `v = 𝔳(μ)`. -/
theorem cell_cov {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) :
    (diagonal fun i => (cellVar μτ μS i : ℝ)) =
      diagonal (kvec (QEG.N.Gravity.CanonicalStep.fastVar μτ) (QEG.N.Gravity.CanonicalStep.fastVar μS)) := by
  congr 1
  funext i
  rw [cellVar_eq hμ]
  fin_cases i <;> simp [compMass, kvec]

/-- the first-order blocked potential of the step -/
noncomputable def Vstep (μτ μS γ κ : ℝ) (u : Fin 6 → ℝ) : ℝ :=
  blockedPotential (vac μτ μS) (fun z c => fastEmb z c) μτ μS γ κ u

/-- the canonically rescaled potential `H' = 2H`, `ξ = √2 ξ'` -/
noncomputable def Vcan (μτ μS γ κ : ℝ) (u : Fin 6 → ℝ) : ℝ := 2 * Vstep μτ μS γ κ (Real.sqrt 2 • u)

theorem step_wick (hW : StdWick) {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (c : Fin 8) :
    WickMoments (vac μτ μS) (fun z => fastEmb z c)
      (diagonal (kvec (QEG.N.Gravity.CanonicalStep.fastVar μτ) (QEG.N.Gravity.CanonicalStep.fastVar μS))) := by
  rw [← cell_cov hμ]; exact vac_wick hW μτ μS c

/-- **Thm S1.29 through first order in `γ₄`**: the canonically rescaled blocked potential of the concrete step. -/
theorem coupling_map (hW : StdWick) {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (γ κ : ℝ) (u : Fin 6 → ℝ) :
    let vτ := QEG.N.Gravity.CanonicalStep.fastVar μτ
    let vS := QEG.N.Gravity.CanonicalStep.fastVar μS
    let Θ := 3 * vτ + 5 * κ * vS
    let Ξ := 9 * vτ ^ 2 + 5 * κ ^ 2 * vS ^ 2
    let S2 := u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2
    Vcan μτ μS γ κ u =
      1 / 2 * (4 * (μτ + γ * (3 * Θ + 18 * vτ))) * u 0 ^ 2 +
      1 / 2 * (4 * (μS + γ * (κ * Θ + 2 * κ ^ 2 * vS))) * S2 +
      1 / 4 * (9 * γ * u 0 ^ 4 + 6 * κ * γ * u 0 ^ 2 * S2 + κ ^ 2 * γ * S2 ^ 2) +
      4 * γ * (Θ ^ 2 + 2 * Ξ) := by
  intro vτ vS Θ Ξ S2
  unfold Vcan Vstep
  rw [blockedPotential_eq (fun z c => fastEmb z c) (fun z => funext fun e => by
      simpa using QEG.PaperVN.FastSecond.cell_sum_zero z e) μτ μS γ κ vτ vS (step_wick hW hμ)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, h2]
  simp only [S2]
  ring

/-- **The vacuum flow** `ε' = 2(8ε + V(0)) = 16ε + 4γ₄(Θ² + 2Ξ)`. -/
theorem vacuum_flow (hW : StdWick) {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (γ κ ε : ℝ) :
    2 * (8 * ε + Vstep μτ μS γ κ 0) = 16 * ε + 4 * γ *
      ((3 * QEG.N.Gravity.CanonicalStep.fastVar μτ + 5 * κ * QEG.N.Gravity.CanonicalStep.fastVar μS) ^ 2 +
        2 * (9 * QEG.N.Gravity.CanonicalStep.fastVar μτ ^ 2 + 5 * κ ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar μS ^ 2)) := by
  have h := coupling_map hW hμ γ κ 0
  simp only [Vcan, smul_zero, Pi.zero_apply] at h
  norm_num at h
  linarith

/-- **The trace flow** `μ'_τ = 4[μ_τ + γ₄(3Θ + 18v_τ)]` as the second `τ`-derivative of the rescaled potential. -/
theorem trace_flow (hW : StdWick) {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (γ κ : ℝ) :
    massCoeff (Vcan μτ μS γ κ) = 4 * (μτ + γ * (3 * (3 * QEG.N.Gravity.CanonicalStep.fastVar μτ +
      5 * κ * QEG.N.Gravity.CanonicalStep.fastVar μS) + 18 * QEG.N.Gravity.CanonicalStep.fastVar μτ)) := by
  unfold massCoeff
  have e : (fun t : ℝ => Vcan μτ μS γ κ (Pi.single 0 t)) = fun t =>
      (1 / 2 * (4 * (μτ + γ * (3 * (3 * QEG.N.Gravity.CanonicalStep.fastVar μτ +
        5 * κ * QEG.N.Gravity.CanonicalStep.fastVar μS) + 18 * QEG.N.Gravity.CanonicalStep.fastVar μτ)))) * t ^ 2 +
      (9 * γ / 4) * t ^ 4 + 4 * γ * ((3 * QEG.N.Gravity.CanonicalStep.fastVar μτ +
        5 * κ * QEG.N.Gravity.CanonicalStep.fastVar μS) ^ 2 + 2 * (9 * QEG.N.Gravity.CanonicalStep.fastVar μτ ^ 2 +
          5 * κ ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar μS ^ 2)) := by
    funext t
    rw [coupling_map hW hμ γ κ]
    simp [Pi.single_apply]
    ring
  rw [e, deriv2_quartic]; ring

/-- **The shear flow** `μ'_S = 4[μ_S + γ₄(κ_VΘ + 2κ_V²v_S)]` as the second derivative along a shear direction. -/
theorem shear_flow (hW : StdWick) {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (γ κ : ℝ) :
    massCoeffS (Vcan μτ μS γ κ) = 4 * (μS + γ * (κ * (3 * QEG.N.Gravity.CanonicalStep.fastVar μτ +
      5 * κ * QEG.N.Gravity.CanonicalStep.fastVar μS) + 2 * κ ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar μS)) := by
  unfold massCoeffS
  have e : (fun t : ℝ => Vcan μτ μS γ κ (Pi.single 1 t)) = fun t =>
      (1 / 2 * (4 * (μS + γ * (κ * (3 * QEG.N.Gravity.CanonicalStep.fastVar μτ +
        5 * κ * QEG.N.Gravity.CanonicalStep.fastVar μS) + 2 * κ ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar μS)))) *
          t ^ 2 + (κ ^ 2 * γ / 4) * t ^ 4 + 4 * γ * ((3 * QEG.N.Gravity.CanonicalStep.fastVar μτ +
        5 * κ * QEG.N.Gravity.CanonicalStep.fastVar μS) ^ 2 + 2 * (9 * QEG.N.Gravity.CanonicalStep.fastVar μτ ^ 2 +
          5 * κ ^ 2 * QEG.N.Gravity.CanonicalStep.fastVar μS ^ 2)) := by
    funext t
    rw [coupling_map hW hμ γ κ]
    simp [Pi.single_apply]
    ring
  rw [e, deriv2_quartic]; ring

/-- **The omitted Schur term** (eq. `qeguvschurremainder`): with the complete quartic positive (`V_Q ⪰ 0`), the
free fast block above its gap (`H_{0,Q} ⪰ Δ₂`), a real `z ≤ 0`, and the relative-form bound `‖W x‖ ≤ X‖x‖` with
`X/Δ₂ ≤ B` (`relative_form_bound`), the sandwich `Wᵀ[Q(H − z)Q]⁻¹W` is at most `Δ₂B²`, hence `≤ Δ₂B²/(1 − B)`
for `0 ≤ B < 1`. -/
theorem schur_window {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix n m ℝ) (H0 VQ : Matrix n n ℝ) (Δ X B z : ℝ) (hΔ : 0 < Δ) (hX : 0 ≤ X)
    (hgap : (H0 - Δ • (1 : Matrix n n ℝ)).PosSemidef) (hV : VQ.PosSemidef) (hz : z ≤ 0)
    (hW : ∀ x, (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ X ^ 2 * (x ⬝ᵥ x)) (hXB : X / Δ ≤ B) (hB1 : B < 1) (x : m → ℝ) :
    (W *ᵥ x) ⬝ᵥ ((H0 + VQ - z • (1 : Matrix n n ℝ))⁻¹ *ᵥ (W *ᵥ x)) ≤ Δ * B ^ 2 * (x ⬝ᵥ x) ∧
      Δ * B ^ 2 * (x ⬝ᵥ x) ≤ Δ * (B ^ 2 / (1 - B)) * (x ⬝ᵥ x) := by
  have hz' : ((-z) • (1 : Matrix n n ℝ)).PosSemidef := PosSemidef.one.smul (by linarith)
  have hgap' : (H0 + VQ - z • (1 : Matrix n n ℝ) - Δ • (1 : Matrix n n ℝ)).PosSemidef := by
    have e : H0 + VQ - z • (1 : Matrix n n ℝ) - Δ • (1 : Matrix n n ℝ) =
        (H0 - Δ • (1 : Matrix n n ℝ)) + VQ + (-z) • (1 : Matrix n n ℝ) := by
      rw [neg_smul]; abel
    rw [e]; exact (hgap.add hV).add hz'
  have hpd : (H0 + VQ - z • (1 : Matrix n n ℝ)).PosDef := by
    have e : H0 + VQ - z • (1 : Matrix n n ℝ) =
        (H0 + VQ - z • (1 : Matrix n n ℝ) - Δ • (1 : Matrix n n ℝ)) + Δ • (1 : Matrix n n ℝ) := by abel
    rw [e]; exact PosDef.posSemidef_add hgap' (PosDef.one.smul hΔ)
  have hB0 : 0 ≤ B := le_trans (div_nonneg hX hΔ.le) hXB
  refine ⟨QEG.PaperVN.SchurExtraction.rel_from_vertex W _ hpd Δ X B hΔ hX hgap' hW hXB x, ?_⟩
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h : Δ * B ^ 2 ≤ Δ * (B ^ 2 / (1 - B)) := by
    apply mul_le_mul_of_nonneg_left _ hΔ.le
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg B]
  exact mul_le_mul_of_nonneg_right h hxx

end QEG.PaperVN.CouplingStep
