module

public import QEG.PaperIV.Numerics
public import QEG.PaperIV.ChargedFactors
public import QEG.PaperIV.ElectronSector
public import QEG.PaperIV.NucleonCavity
public import QEG.PaperIV.LightFlavour
public import QEG.PaperIV.LeptonTests
public import QEG.PaperIV.MarkedReading
public import QEG.PaperIV.Generations
public import QEG.PaperIV.NeutralDescendant
public import QEG.PaperV.MoveStrength
public import QEG.PaperV.ActionDescendants
public import QEG.PaperV.RecordAmplitude
public import QEG.PaperV.DarkSector

/-!
# Alpha chains: the α-dependent results of Papers IV and V at the derived α

`alphaQEG := 1 / alphaInvRet`, the reciprocal of the retained-return value of `α⁻¹` derived from
the one substrate (`alpha_window_structural`). Every α-dependent result of Papers IV and V is
instantiated here at `alphaQEG`, with each side condition (`α ≠ 0`, `α < 1/100`, `1 − 7α² ≠ 0`,
`0 < 8πα³ < 1`) discharged from the derived window.
-/

@[expose] public section

open Real Matrix

namespace QEG.Principle

/-! ## The fine-structure coupling of the one substrate -/

/-- The fine-structure coupling read from the single substrate: the inverse of the closed return
`QEG.PaperIV.alphaInvRet` of `alpha_window_structural`. -/
noncomputable def alphaQEG : ℝ := 1 / QEG.PaperIV.alphaInvRet

/-- The window of the substrate coupling, `7.2973·10⁻³ ≤ α ≤ 7.2974·10⁻³`. -/
theorem alphaQEG_window : 7.2973e-3 ≤ alphaQEG ∧ alphaQEG ≤ 7.2974e-3 := by
  have h := alpha_window_structural
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem alphaQEG_pos : 0 < alphaQEG := by
  have := alphaQEG_window.1; linarith

theorem alphaQEG_ne_zero : alphaQEG ≠ 0 := alphaQEG_pos.ne'

theorem alphaQEG_lt : alphaQEG < 1 / 100 := by
  have := alphaQEG_window.2; linarith

theorem alphaQEG_ne_one : alphaQEG ≠ 1 := by
  have := alphaQEG_lt; intro h; linarith

theorem alphaQEG_sq_small : alphaQEG ^ 2 < 1 / 2 := by
  have h0 := alphaQEG_pos; have h1 := alphaQEG_lt; nlinarith

theorem alphaQEG_seven : 1 - 7 * alphaQEG ^ 2 ≠ 0 := by
  have h0 := alphaQEG_pos; have h1 := alphaQEG_lt; nlinarith

/-- The record amplitude `8πα³` of the substrate coupling lies in `(0, 1)`. -/
theorem record_unit_interval : 0 < 8 * π * alphaQEG ^ 3 ∧ 8 * π * alphaQEG ^ 3 < 1 := by
  have h0 := alphaQEG_pos; have h1 := alphaQEG_lt
  have hπ := Real.pi_lt_four
  refine ⟨by positivity, ?_⟩
  have : alphaQEG ^ 3 < (1 / 100) ^ 3 := by gcongr
  nlinarith [Real.pi_pos]

/-! ## Paper IV at the substrate coupling -/

/-- **Charged lepton factors at the substrate coupling** (Paper IV, Section 14). -/
theorem qeg_charged_factors (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (De : ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ).trace / (1 - vecMulVec n n).trace / alphaQEG =
        3 / (2 * alphaQEG)) ∧
      (3 / (2 * alphaQEG)) * Real.sqrt (QEG.PaperIV.MarkedReading.cayley (alphaQEG / 5)) *
          Real.exp alphaQEG * (1 + alphaQEG ^ 2 / (1 + 3 * alphaQEG)) =
        3 / (2 * alphaQEG) * Real.exp alphaQEG * √((1 - alphaQEG / 5) / (1 + alphaQEG / 5)) *
          (1 + alphaQEG ^ 2 / (1 + 3 * alphaQEG)) ∧
      (8 * π) * alphaQEG⁻¹ * (Real.exp (2 / 3 * alphaQEG) * Real.exp (2 / 3 * alphaQEG)) / De =
        8 * π / alphaQEG * Real.exp (4 / 3 * alphaQEG) / De :=
  ⟨(QEG.PaperIV.ChargedFactors.localization_weight n hn alphaQEG_pos alphaQEG_ne_one).1,
    QEG.PaperIV.ChargedFactors.muon_from_factors alphaQEG,
    QEG.PaperIV.ChargedFactors.tau_from_factors alphaQEG De⟩

/-- **The terminal return at the substrate coupling.** -/
theorem qeg_terminal_return (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    (1 - vecMulVec n n : Matrix (Fin 3) (Fin 3) ℝ).trace * (4 * π) = 8 * π ∧
      Real.exp (2 / 3 * alphaQEG) * Real.exp (2 / 3 * alphaQEG) = Real.exp (4 / 3 * alphaQEG) :=
  ⟨(QEG.PaperIV.ChargedFactors.terminal_return n hn alphaQEG_ne_zero).1,
    (QEG.PaperIV.ChargedFactors.terminal_return n hn alphaQEG_ne_zero).2.1⟩

/-- **The electron at the substrate coupling** (envelope and action relation). -/
theorem qeg_electron (E₀ : ℝ) {μ c ε ħ q : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hħ : 0 < ħ)
    (hε : ε * μ * c ^ 2 = 1) (hq : 0 < q) (hq2 : q ^ 2 = 4 * π * alphaQEG * ħ * c * ε) :
    E₀ * (1 + 1 / (18 * π) * alphaQEG) + alphaQEG ^ 2 * (2 * (1 / (18 * π)) ^ 2 * E₀) =
        E₀ * (1 + alphaQEG / (18 * π) + alphaQEG ^ 2 / (162 * π ^ 2)) ∧
      μ * q / ε = Real.sqrt (4 * π * alphaQEG * μ ^ 3 * c ^ 3 * ħ) :=
  ⟨QEG.PaperIV.ElectronSector.electron_envelope E₀ alphaQEG,
    QEG.PaperIV.ElectronSector.action_relation hμ hc hħ alphaQEG_pos hε hq hq2⟩

/-- **Nucleon to electron at the substrate coupling.** -/
theorem qeg_nucleon_electron {ħ c ℓ μ De X : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hDe : De ≠ 0) :
    (ħ * c / (2 * π ^ 2 * ℓ) * X) / (18 / 5 * De * Real.sqrt (4 * π * alphaQEG * μ ^ 3 * c ^ 3 * ħ)) =
      5 * c * X / (36 * π ^ 2 * De * Real.sqrt (4 * π * alphaQEG * μ ^ 3 * c ^ 3 * ℓ ^ 2 / ħ)) :=
  QEG.PaperIV.NucleonCavity.nucleon_electron_ratio hħ hc hℓ hμ alphaQEG_pos hDe

/-- **Light flavours at the substrate coupling.** -/
theorem qeg_light_flavour (mN μ F FZ Fμ : ℝ) (hm : mN ≠ 0) (hμ' : μ ≠ 0) (hF : F ≠ 0)
    (hZ : FZ ≠ 0) (hFμ : Fμ ≠ 0) :
    2 / 3 * alphaQEG * mN * Real.sqrt (exp (9 * alphaQEG)) =
        2 / 3 * alphaQEG * mN * exp (9 / 2 * alphaQEG) ∧
      (∀ k ∈ ({0, 1 / 2, 9, 5, 3, 5 / 2} : Finset ℝ), exp (k * alphaQEG) ≠ exp (9 / 2 * alphaQEG)) ∧
      (2 / 3 * alphaQEG * mN) / (5 / 6 * alphaQEG * mN / Real.sqrt (12 * π / 5)) =
        4 / 5 * Real.sqrt (12 * π / 5) ∧
      (3 / 5 * (μ / (4 * π))) / (1 / 2 * (μ * alphaQEG ^ 2 * F)) =
        3 / (10 * π * alphaQEG ^ 2 * F) ∧
      mN / alphaQEG * FZ / Fμ = mN * FZ / (alphaQEG * Fμ) :=
  ⟨QEG.PaperIV.LightFlavour.down_mass alphaQEG mN,
    QEG.PaperIV.LightFlavour.stiffness_alternatives alphaQEG_ne_zero,
    QEG.PaperIV.LightFlavour.leading_ratio alphaQEG_ne_zero hm,
    QEG.PaperIV.LightFlavour.isostatic_ratio hμ' alphaQEG_ne_zero hF,
    (QEG.PaperIV.LightFlavour.nucleon_scale alphaQEG_ne_zero hZ hFμ).2.2⟩

/-- **The tau test at the substrate coupling.** -/
theorem qeg_tau_gate {r D : ℝ} (hr : 0 < r) (hD : 0 < D) :
    Real.log (alphaQEG / (8 * π) * r) = 4 * alphaQEG / 3 - Real.log D ↔
      r = 8 * π / alphaQEG * Real.exp (4 * alphaQEG / 3) / D :=
  QEG.PaperIV.LeptonTests.tau_gate alphaQEG_pos hr hD

/-- **Reading rules, node transfer and core character at the substrate coupling.** -/
theorem qeg_core_readings :
    (Real.exp (alphaQEG * 1) = Real.exp alphaQEG ∧
      Real.exp (alphaQEG * (1 / 3)) ≠ Real.exp alphaQEG) ∧
    √((1 - alphaQEG / 5) / (1 + alphaQEG / 5)) =
      exp (-(1 / 2 * Real.log ((1 + alphaQEG / 5) / (1 - alphaQEG / 5)))) ∧
    1 < (1 + 5 * alphaQEG) * (5 + 12 * alphaQEG) / (5 * (1 + 3 * alphaQEG) * (1 + 4 * alphaQEG)) :=
  ⟨QEG.PaperIV.MarkedReading.traversal_selected alphaQEG_ne_zero,
    (QEG.PaperIV.node_transfer alphaQEG_pos (by have := alphaQEG_lt; linarith)).2,
    (QEG.PaperIV.core_character alphaQEG_pos).2⟩

/-- **Electroweak matching at the substrate coupling.** -/
theorem qeg_ew_matching {mW mZ mH : ℝ} (hW : 0 < mW) (hWZ : mW < mZ) (hH : 0 < mH) :
    let p := QEG.PaperIV.ewFwd alphaQEG mW mZ mH
    0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧
    1 / p.1 ^ 2 = 1 / p.2.1 ^ 2 + 1 / p.2.2.1 ^ 2 ∧
    QEG.PaperIV.ewInv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = (alphaQEG, mW, mZ, mH) :=
  QEG.PaperIV.ew_matching_left alphaQEG_pos hW hWZ hH

/-- **The neutral descendant at the substrate coupling.** -/
theorem qeg_neutral (me : ℝ) (hme : me ≠ 0) :
    (1 / 4 : ℝ) * alphaQEG * alphaQEG * alphaQEG * me *
        (1 + (1 : Matrix (Fin 1) (Fin 1) ℝ).trace * alphaQEG) = 1 / 4 * me * alphaQEG ^ 3 * (1 + alphaQEG) ∧
      me * alphaQEG ^ 3 ≠ 1 / 4 * me * alphaQEG ^ 3 ∧
      1 / 16 * me * alphaQEG ^ 3 ≠ 1 / 4 * me * alphaQEG ^ 3 ∧
      1 / 4 * me * alphaQEG ^ 2 ≠ 1 / 4 * me * alphaQEG ^ 3 ∧
      1 / 4 * me * alphaQEG ^ 4 ≠ 1 / 4 * me * alphaQEG ^ 3 :=
  ⟨QEG.PaperIV.NeutralDescendant.neutrino_mass me alphaQEG,
    QEG.PaperIV.NeutralDescendant.neutral_alternatives me alphaQEG hme alphaQEG_ne_zero alphaQEG_ne_one⟩

/-! ## Paper V at the substrate coupling -/

/-- **Connectivity moves at the substrate coupling**: the record amplitude is `8πα³ ∈ (0,1)`,
distinct from the photon pair, the move strengths never vanish and every extra record suppresses. -/
theorem qeg_move_strength {NΔ κg g : ℝ} (h1 : NΔ ≠ 0) (h3 : κg ≠ 0) (h4 : g ≠ 0) :
    (Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) : ℝ) * (π * alphaQEG ^ 3) = 8 * π * alphaQEG ^ 3 ∧
      8 * π * alphaQEG ^ 3 ≠ 4 * π * alphaQEG ∧
      (∀ d, QEG.PaperV.MoveStrength.strength NΔ alphaQEG κg g d ≠ 0) ∧
      ∀ t τ p k : ℕ, 1 ≤ k → 0 < QEG.PaperV.MoveStrength.strength NΔ alphaQEG κg g (t, 1, τ, p) →
        QEG.PaperV.MoveStrength.strength NΔ alphaQEG κg g (t, k + 1, τ, p) <
          QEG.PaperV.MoveStrength.strength NΔ alphaQEG κg g (t, 1, τ, p) :=
  ⟨QEG.PaperV.RecordAmplitude.record_amplitude alphaQEG,
    QEG.PaperV.MoveStrength.record_ne_photon_pair alphaQEG_pos alphaQEG_sq_small,
    QEG.PaperV.MoveStrength.strength_ne_zero h1 alphaQEG_ne_zero h3 h4,
    fun t τ p k hk hpos => QEG.PaperV.MoveStrength.multi_record_small record_unit_interval.1
      record_unit_interval.2 t τ p k hk hpos⟩

/-- **Action descendants at the substrate coupling** (electron and cavity relations, port norm). -/
theorem qeg_action_descendants {μ c ε ħch q De ħb ℓ S c₁ c₂ : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hħ : 0 < ħch) (hε : ε * μ * c ^ 2 = 1) (hq : 0 < q)
    (hq2 : q ^ 2 = 4 * π * alphaQEG * ħch * c * ε) (hℓ : ℓ ≠ 0) (hS : S ≠ 0) (hc₂ : c₂ ≠ 0)
    (hstore : c₂ * S = 1) (hread : c₁ = 1 - 7 * alphaQEG ^ 2) :
    18 / 5 * (μ * q / ε) * De = 18 / 5 * De * Real.sqrt (4 * π * alphaQEG * μ ^ 3 * c ^ 3 * ħch) ∧
      2 * (1 / (2 * π)) ^ 2 * ((ħb / (S * (1 - 7 * alphaQEG ^ 2))) * (c / ℓ)) =
        (ħb * c / ℓ) / (2 * π ^ 2 * S * (1 - 7 * alphaQEG ^ 2)) ∧
      c₁ ^ 2 * S / c₂ = (S * (1 - 7 * alphaQEG ^ 2)) ^ 2 :=
  ⟨QEG.PaperV.ActionDescendants.electron_relation hμ hc hħ alphaQEG_pos hε hq hq2,
    QEG.PaperV.ActionDescendants.cavity_relation hℓ hS alphaQEG_seven,
    QEG.PaperV.ActionDescendants.port_norm hc₂ hstore hread⟩

/-- **Dark sector at the substrate coupling.** -/
theorem qeg_dark_sector (ρ L S mN0c2 mbc2 : ℝ) (hmb : mbc2 ≠ 0) :
    8 * π * alphaQEG ^ 3 * (1 / (4 * π)) ^ 2 = alphaQEG ^ 3 / (2 * π) ∧
      3 * (1 / (4 * π)) * (2 * π ^ 2 * S * (1 - 7 * alphaQEG ^ 2) * mN0c2) / mbc2 =
        3 * π / 2 * S * (1 - 7 * alphaQEG ^ 2) * (mN0c2 / mbc2) :=
  ⟨QEG.PaperV.transfer_strength alphaQEG,
    (QEG.PaperV.dark_baryon_ratio ρ L S alphaQEG mN0c2 mbc2 hmb).2⟩

end QEG.Principle
