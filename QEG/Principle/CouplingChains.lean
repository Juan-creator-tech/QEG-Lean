module

public import QEG.Principle.BridgeChains
public import QEG.PaperV.SupplementI
public import QEG.PaperV.SupplementIII
public import QEG.PaperV.SupplementIV
public import QEG.PaperV.BlockFlow

/-!
# Coupling chains: Paper V results at the couplings read from the derived α

`QEG.Principle.BridgeChains` reads the quartic coupling `λ = lambdaQEG` and the carrier coupling
`γ₄ = gammaQEG` from the derived α, and `ν = nuQEG` is the gravitational unit of the carrier. This
file instantiates at those values the quartic potential (coercivity, shear identifiability, radial
and directional Hessian floors), the block flow (limit, pole tuning, compensated bounds, two-step
map, vanishing shear scale), the mixing factor from the window margin and the Einstein pole.
-/

@[expose] public section

open Filter Topology

namespace QEG.Principle

theorem lambdaQEG_pos : 0 < lambdaQEG := by linarith [lambdaQEG_window.1]

theorem gammaQEG_pos : 0 < gammaQEG := by linarith [gammaQEG_window.1]

/-- The gravitational unit `ν = 1/(2π c⁶)` of the carrier. -/
noncomputable def nuQEG : ℝ := QEG.Gravity.CarrierInputs.nu 299792458

theorem nuQEG_window : 2.1922e-52 ≤ nuQEG ∧ nuQEG ≤ 2.1923e-52 :=
  QEG.Gravity.CarrierInputs.nu_range

theorem nuQEG_pos : 0 < nuQEG := by linarith [nuQEG_window.1]

/-- **The quartic potential at the derived coupling** (Paper V, Supp. I and IV): at `λ = lambdaQEG`,
read from the derived α, the trace potential `ρ(a χ²/2 + λχ⁴/4)` is nonnegative, has the stated
derivatives and is coercive; the shear data `(b, κ)` are identifiable from the two moduli; and the
radial and directional Hessians of the quartic carrier have the floor `min(a, b)`. -/
theorem qeg_quartic_coupling {a b ρ κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) (hκ : 0 < κ) :
    (let V := fun χ : ℝ => ρ * (a / 2 * χ ^ 2 + lambdaQEG / 4 * χ ^ 4);
      (∀ χ, 0 ≤ V χ) ∧ HasDerivAt (fun χ => ρ * (a * χ + lambdaQEG * χ ^ 3)) (a * ρ) 0 ∧
        (∀ χ, HasDerivAt V (ρ * (a * χ + lambdaQEG * χ ^ 3)) χ) ∧ Tendsto V (cocompact ℝ) atTop) ∧
    (∀ b₁ κ₁ b₂ κ₂ : ℝ, 0 < κ₁ → 0 < κ₂ →
      3 / 2 * b₁ * ρ = 3 / 2 * b₂ * ρ →
      9 / 4 * lambdaQEG * κ₁ ^ 2 * ρ = 9 / 4 * lambdaQEG * κ₂ ^ 2 * ρ → b₁ = b₂ ∧ κ₁ = κ₂) ∧
    (∀ x r v₁ v₂ : ℝ, min a b * (v₁ ^ 2 + v₂ ^ 2) ≤
      (a + lambdaQEG * (3 * x ^ 2 + κ * r ^ 2)) * v₁ ^ 2 +
        2 * (2 * lambdaQEG * κ * x * r) * v₁ * v₂ +
        (b + lambdaQEG * κ * (x ^ 2 + 3 * κ * r ^ 2)) * v₂ ^ 2) ∧
    (∀ x v₀ s₀ s₁ s₂ : ℝ, 0 ≤ s₀ → 0 ≤ s₂ → min a b * (v₀ ^ 2 + s₂) ≤
      a * v₀ ^ 2 + b * s₂ + lambdaQEG / 2 * (2 * x * v₀ + 2 * κ * s₁) ^ 2 +
        lambdaQEG * (x ^ 2 + κ * s₀) * (v₀ ^ 2 + κ * s₂)) := by
  refine ⟨QEG.PaperV.trace_coercivity ha lambdaQEG_pos hρ,
    (QEG.PaperV.shear_identifiability hρ lambdaQEG_pos).1,
    fun x r v₁ v₂ => (QEG.PaperV.radial_hessian_floor ha hb lambdaQEG_pos hκ x r v₁ v₂).1,
    fun x v₀ s₀ s₁ s₂ h₀ h₂ =>
      QEG.PaperV.directional_hessian_floor ha hb lambdaQEG_pos hκ x v₀ s₀ s₁ s₂ h₀ h₂⟩

/-- **Block flow at the derived carrier coupling** (Paper V, Supp. III): for the flow
`μₙ₊₁ = 4(μₙ + γ₄ fₙ)` with `γ₄ = gammaQEG` read from α and bounded sources, the rescaled mass
converges; it tends to a target exactly when `μ₀` is tuned by the source sum; and the compensated
flow with positive sources stays in `[−4γ₄F/3, 0)`. -/
theorem qeg_carrier_flow (μ f : ℕ → ℝ) (F : ℝ)
    (h : ∀ n, μ (n + 1) = 4 * (μ n + gammaQEG * f n)) (hf : ∀ n, |f n| ≤ F) :
    (Summable (fun k => (4:ℝ)⁻¹ ^ k * f k) ∧
      Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μ n) atTop
        (𝓝 (μ 0 + gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k))) ∧
    (∀ target : ℝ, Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μ n) atTop (𝓝 target) ↔
      μ 0 = target - gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k) ∧
    ((∀ n, 0 < f n) → μ 0 = -(gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k) → ∀ n,
      μ n = -(gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f (k + n)) ∧
        -(4 / 3 * gammaQEG * F) ≤ μ n ∧ μ n < 0) := by
  refine ⟨QEG.PaperV.flow_limit μ f gammaQEG F h hf,
    fun target => QEG.PaperV.pole_condition μ f gammaQEG F h hf target, fun hpos h0 n => ?_⟩
  exact QEG.PaperV.compensated_flow_bounds μ f gammaQEG F gammaQEG_pos h hpos
    (fun n => (abs_of_pos (hpos n)).symm ▸ hf n) h0 n

/-- **Mixing factor from the window margin** (Paper V, Supp. III with the window margin): at
`γ₄ = gammaQEG` every carrier bound `B₀ = BN(K, γ₄, N)` in the window is at most `1/5`, so the
contraction rate is `1/4` and the mixing factor of any `B ≤ 2B₀` is at most `20B₀²/3`. -/
theorem qeg_mixing_from_window (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 9.0001) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ 9.0e88) (hB₀ : 0 ≤ QEG.PaperV.WindowMargin.BNcar K gammaQEG N) :
    max (1 / 4) (QEG.PaperV.WindowMargin.BNcar K gammaQEG N /
        (1 - QEG.PaperV.WindowMargin.BNcar K gammaQEG N)) = 1 / 4 ∧
      ∀ {B : ℝ}, 0 ≤ B → B ≤ 2 * QEG.PaperV.WindowMargin.BNcar K gammaQEG N →
        B ^ 2 / (1 - B) ≤ 20 / 3 * QEG.PaperV.WindowMargin.BNcar K gammaQEG N ^ 2 := by
  have h5 := (qeg_window_margin K hK0 hK).2.2.2.1 N hN0 hN
  exact ⟨QEG.PaperV.quarter_contraction h5,
    fun hB0 hB => (QEG.PaperV.mixing_factor hB₀ h5 hB0 hB).1⟩

/-- **Einstein pole at the carrier's gravitational unit** (Paper V, fast gap and Supp. IV): at
`ν = nuQEG`, the TT kernel has dimension two, the Einstein pole frequency `√(3νa₀)` is positive,
below the unit floor and below every massive frequency, and the gap `E√(3νa)` is positive. -/
theorem qeg_einstein_pole {a₀ b₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1)
    (hb0 : -(1 / 10) < nuQEG * b₀) (hb1 : nuQEG * b₀ ≤ 0) :
    Module.finrank ℝ (LinearMap.ker (QEG.TT.traceQ 2)) = 2 ∧
      min 1 (√(3 * nuQEG * a₀)) = √(3 * nuQEG * a₀) ∧ 0 < √(3 * nuQEG * a₀) ∧
      (∀ s : ℕ, 1 ≤ s → √(3 * nuQEG * a₀) ≤ √(s : ℝ)) ∧
      (∀ s : ℕ, 1 ≤ s → ∀ m : ℝ, min 0 b₀ ≤ m → √(3 * nuQEG * a₀) ≤ √(s + nuQEG * m)) ∧
      ∀ {E : ℝ}, 0 < E → E * min 1 (√(3 * nuQEG * a₀)) = E * √(3 * nuQEG * a₀) ∧
        0 < E * √(3 * nuQEG * a₀) := by
  have hν1 : nuQEG < 1 / 10 := by linarith [nuQEG_window.2]
  have h3 : 3 * nuQEG * a₀ ≤ 1 := by nlinarith [nuQEG_pos]
  have h := QEG.PaperV.einstein_pole_data nuQEG_pos hν1 ha0 ha1 hb0 hb1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    fun hE => QEG.PaperV.einstein_pole_gap hE nuQEG_pos ha0 h3⟩

/-- **Two-step block map at the derived carrier coupling** (Paper V, block flow): for a Lipschitz
source map, the two-step composition of `ν ↦ 4ν + 4γ₄ A ν` at `γ₄ = gammaQEG` differs from its
linearization by at most `16 L γ₄² ‖Aμ‖`, and a shear mass `|μ_S| < 5γ₄` gives a scale that vanishes
along the flow below `√(10γ₄)/(2ⁿℓ)`. -/
theorem qeg_block_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V → V)
    {L : NNReal} (hA : LipschitzWith L A) (μ : V) :
    (‖(4 : ℝ) • ((4 : ℝ) • μ + (4 * gammaQEG) • A μ) +
        (4 * gammaQEG) • A ((4 : ℝ) • μ + (4 * gammaQEG) • A μ) -
        ((16 : ℝ) • μ + (16 * gammaQEG) • A μ + (4 * gammaQEG) • A ((4 : ℝ) • μ))‖ ≤
      16 * L * gammaQEG ^ 2 * ‖A μ‖) ∧
    ∀ (n : ℕ) {μS ℓ : ℝ}, 0 < ℓ → |μS| < 5 * gammaQEG →
      Real.sqrt (|2 * μS|) / (2 ^ n * ℓ) ≤ Real.sqrt (10 * gammaQEG) / (2 ^ n * ℓ) :=
  ⟨QEG.PaperV.BlockFlow.two_step A hA gammaQEG gammaQEG_pos.le μ,
    fun n _ _ hℓ hb => QEG.PaperV.BlockFlow.shear_scale_vanishes n hℓ hb⟩

end QEG.Principle
