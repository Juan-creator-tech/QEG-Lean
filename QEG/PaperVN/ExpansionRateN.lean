module

public import Mathlib
public import QEG.PaperV.CellChainN
public import QEG.PaperVN.DarkRatioN

/-!
# Paper V, main Prop. 13.4: the expansion rate of the carrier

The homogeneous constraint `3c²H²/(8πG) = ρ_m c² + ρ_r c² + ρ_vac` (Paper II Thms 6.3, 6.13; CITED
Friedmann reduction) is read with `H₀ = 100 h km s⁻¹ Mpc⁻¹`: its left side is `h² ρ₁₀₀`.

* `vac_ratio_eq`: `ρ_vac/ρ₁₀₀ = 4 G Mpc²/(3c³·10¹⁰)`, with `ρ_vac = 1/(2πc)` the carrier vacuum density
  (`CellChainN.rho_vac_SI`, row 6025) and `ρ₁₀₀ = 3c²(10⁵/Mpc)²/(8πG)`; the factor `π` cancels.
* `vac_ratio_window`: at the SI chart of `G` (CODATA window, the reference length of the Newton
  identification) the vacuum term lies in `(0.314465, 0.314481)`.
* `rate_bbn`: with the derived dark-to-baryon ratio `R ∈ (5.302, 5.306)` (`DarkRatioN.density_ratio`)
  and the light-element baryon density `ω_b = 0.02218`, `ω_ν = 0.00064` (CITED), `h ∈ (0.67444, 0.67454)`,
  `Ω_Λ ∈ (0.6911, 0.6914)`.
* `rate_bbn_spread`: `δh = (1+R) δω_b/(2h) ∈ (0.00256, 0.00258)` for `δω_b = 0.00055`.
* `rate_cmb`: with `ω_m = 0.1430` (CITED) `h ∈ (0.67635, 0.67639)` and `δh = 0.0011/(2h) ∈ (0.00081, 0.00082)`.
* `radiation_shift`: the present radiation term `4·10⁻⁵` moves `h` by less than `5·10⁻⁵`.
-/

@[expose] public section

open Real

namespace QEG.PaperVN.ExpansionRateN

/-- The megaparsec in metres (IAU 2015). -/
noncomputable def Mpc : ℝ := 3.0856775814913673e22

/-- The SI speed of light. -/
noncomputable def cSI : ℝ := 299792458

/-- `ρ₁₀₀ = 3c²(100 km s⁻¹ Mpc⁻¹)²/(8πG)`. -/
noncomputable def rho100 (G : ℝ) : ℝ := 3 * cSI ^ 2 * (1e5 / Mpc) ^ 2 / (8 * π * G)

/-- **The vacuum term of the constraint**: `ρ_vac/ρ₁₀₀ = 4 G Mpc²/(3c³·10¹⁰)`. -/
theorem vac_ratio_eq {G : ℝ} (hG : 0 < G) :
    (1 / (2 * π * cSI)) / rho100 G = 4 * G * Mpc ^ 2 / (3 * cSI ^ 3 * 1e10) := by
  have hπ : 0 < π := pi_pos
  unfold rho100 cSI Mpc
  field_simp
  ring

/-- **The vacuum term at the SI chart of `G`.** -/
theorem vac_ratio_window {G : ℝ} (hG1 : 6.67415e-11 ≤ G) (hG2 : G ≤ 6.67445e-11) :
    0.314465 < (1 / (2 * π * cSI)) / rho100 G ∧ (1 / (2 * π * cSI)) / rho100 G < 0.314481 := by
  rw [vac_ratio_eq (by linarith)]
  unfold Mpc cSI
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- **The expansion rate with the light-element baryon density.** For a vacuum term `v` in the
window of `vac_ratio_window` and the derived ratio `R`, `h² = v + ω_b(1+R) + ω_ν`. -/
theorem rate_bbn {v R h : ℝ} (hv1 : 0.314465 < v) (hv2 : v < 0.314481)
    (hR1 : 5.302 < R) (hR2 : R < 5.306) (hh : 0 < h)
    (hcon : h ^ 2 = v + 0.02218 * (1 + R) + 0.00064) :
    0.67444 < h ∧ h < 0.67454 ∧ 0.6911 < v / h ^ 2 ∧ v / h ^ 2 < 0.6914 := by
  have h2lo : 0.4548 < h ^ 2 := by rw [hcon]; linarith
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity), hcon]; nlinarith
  · rw [div_lt_iff₀ (by positivity), hcon]; nlinarith

/-- **The baryon error**: `δh = (1+R)δω_b/(2h)`. -/
theorem rate_bbn_spread {R h : ℝ} (hR1 : 5.302 < R) (hR2 : R < 5.306)
    (hh1 : 0.67444 < h) (hh2 : h < 0.67454) :
    0.00256 < (1 + R) * 0.00055 / (2 * h) ∧ (1 + R) * 0.00055 / (2 * h) < 0.00258 := by
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- **The expansion rate with the CMB matter density** `ω_m = 0.1430 ± 0.0011`. -/
theorem rate_cmb {v h : ℝ} (hv1 : 0.314465 < v) (hv2 : v < 0.314481) (hh : 0 < h)
    (hcon : h ^ 2 = v + 0.1430) :
    0.67635 < h ∧ h < 0.67639 ∧ 0.00081 < 0.0011 / (2 * h) ∧ 0.0011 / (2 * h) < 0.00082 := by
  have hlo : 0.67635 < h := by nlinarith
  have hhi : h < 0.67639 := by nlinarith
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- **The radiation term** `ω_r = 4·10⁻⁵` changes `h` by less than `5·10⁻⁵`. -/
theorem radiation_shift {x : ℝ} (hx : 0.45 ≤ x) :
    Real.sqrt (x + 4e-5) - Real.sqrt x < 5e-5 := by
  have h1 : 0.67 < Real.sqrt x := by
    rw [show (0.67 : ℝ) = Real.sqrt (0.67 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have h2 : Real.sqrt x ≤ Real.sqrt (x + 4e-5) := Real.sqrt_le_sqrt (by linarith)
  have hs1 := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ x + 4e-5 by linarith)
  nlinarith

/-- **Prop. 13.4, composed**: the carrier vacuum term at the SI chart of `G`, the derived dark-to-baryon
ratio (`density_ratio`) and the light-element baryon density give `h ∈ (0.67444, 0.67454)`,
`Ω_Λ ∈ (0.6911, 0.6914)`. -/
theorem expansion_rate_carrier {G R h : ℝ} (hG1 : 6.67415e-11 ≤ G) (hG2 : G ≤ 6.67445e-11)
    (hR1 : 5.302 < R) (hR2 : R < 5.306) (hh : 0 < h)
    (hcon : h ^ 2 = (1 / (2 * π * cSI)) / rho100 G + 0.02218 * (1 + R) + 0.00064) :
    0.67444 < h ∧ h < 0.67454 ∧
      0.6911 < (1 / (2 * π * cSI)) / rho100 G / h ^ 2 ∧
      (1 / (2 * π * cSI)) / rho100 G / h ^ 2 < 0.6914 := by
  obtain ⟨v1, v2⟩ := vac_ratio_window hG1 hG2
  exact rate_bbn v1 v2 hR1 hR2 hh hcon

end QEG.PaperVN.ExpansionRateN

namespace QEG.PaperVN.ExpansionRateN

/-- **Prop. 13.4 from the carrier chain**: the dark-to-baryon ratio is the energy per baryon of the
cogenesis (`DarkRatioN.energy_per_baryon`, at the derived `α⁻¹` and the nucleon mass of Paper IV) over the
baryon mass `0.93713 GeV` (`DarkRatioN.density_ratio`), and the vacuum term is the carrier vacuum density
at the SI chart of `G`. -/
theorem expansion_rate_chain {A mn G h : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036)
    (hm1 : 0.9395629 ≤ mn) (hm2 : mn ≤ 0.9395631)
    (hG1 : 6.67415e-11 ≤ G) (hG2 : G ≤ 6.67445e-11) (hh : 0 < h)
    (hcon : h ^ 2 = (1 / (2 * π * cSI)) / rho100 G + 0.02218 * (1 + 3 * π / 2 * Real.log (1 + √5) *
        (1 - 7 * (1 / A) ^ 2) * (mn / (Real.exp (2 * π / A) * (1 - 21 * (1 / A) ^ 2))) / 0.93713) + 0.00064) :
    0.67444 < h ∧ h < 0.67454 := by
  obtain ⟨e1, e2⟩ := QEG.PaperVN.DarkRatio.energy_per_baryon A mn h1 h2 hm1 hm2
  obtain ⟨r1, r2⟩ := QEG.PaperVN.DarkRatio.density_ratio _ e1 e2
  obtain ⟨a, b, -, -⟩ := expansion_rate_carrier hG1 hG2 r1 r2 hh hcon
  exact ⟨a, b⟩

end QEG.PaperVN.ExpansionRateN

namespace QEG.PaperVN.ExpansionRateN

/-- **Prop. 13.24**: the three comparisons `(H_QEG − H_X)²/(σ_QEG² + σ_X²)` with `σ_QEG = 0.26` and the
derived rate `H_QEG ∈ (67.444, 67.454)`. -/
theorem chi_squares_derived {H : ℝ} (h1 : 67.444 < H) (h2 : H < 67.454) :
    (0.019 < (H - 67.36) ^ 2 / (0.26 ^ 2 + 0.54 ^ 2) ∧ (H - 67.36) ^ 2 / (0.26 ^ 2 + 0.54 ^ 2) < 0.025) ∧
      (2.76 < (68.51 - H) ^ 2 / (0.26 ^ 2 + 0.58 ^ 2) ∧ (68.51 - H) ^ 2 / (0.26 ^ 2 + 0.58 ^ 2) < 2.82) ∧
      (2.60 < (69.96 - H) ^ 2 / (0.26 ^ 2 + 1.53 ^ 2) ∧ (69.96 - H) ^ 2 / (0.26 ^ 2 + 1.53 ^ 2) < 2.63) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    first
    | (rw [lt_div_iff₀ (by norm_num)]; nlinarith)
    | (rw [div_lt_iff₀ (by norm_num)]; nlinarith)

end QEG.PaperVN.ExpansionRateN
