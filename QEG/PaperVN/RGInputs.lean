module

public import Mathlib
public import QEG.PaperVN.RGClosure
public import QEG.N.Gravity.PoleConditions
public import QEG.N.Gravity.RemainderTransfer

/-!
# Paper V: the higher-order remainder and the initial trace mass at the carrier point

* `eps1`, `eps1_window`, `eta_carrier`: at the carrier point `ε₁ = 54R₀²U₀𝔍₁ < 2.82·10⁻⁹³` with
  `U₀ = 9γ₄` read from `gammaQEG_window`, and the relative remainder `η = 18𝔎ε₁²/(1-ε₁) ≤ 10⁻¹²⁰`
  for `𝔎 ≤ 10³⁰` (`RemainderTransfer.eta3_carrier` at the window of the derived `γ₄`, with the
  factor `18 = 2U₀/min u_i(0)` that turns the absolute bound into a relative one);
* `trace_cell_mass`: the pole condition `4^{-n}μ_{τ,n} → 3ν` of the coefficient flow fixes the
  trace cell value, `μ_{τ,0} ≥ 6.5·10⁻⁵²` (Supp. Prop. `qeguvpoleconditions`(ii));
* `master_flow_carrier_derived`: `master_flow_carrier_point` with `η` and `μ₀` derived.
-/

open MeasureTheory Matrix Filter Topology

@[expose] public section

namespace QEG.PaperVN.Feshbach

/-- The relative size of one quartic insertion at the carrier point,
`ε₁ = 54 R₀² U₀ 𝔍₁` with `R₀ = 9`, `U₀ = 9γ₄`, `𝔍₁ = 7/512`. -/
noncomputable def eps1 : ℝ := 54 * 9 ^ 2 * (9 * QEG.N.Principle.gammaQEG) * (7 / 512)

theorem eps1_window : 0 < eps1 ∧ eps1 < 2.82e-93 := by
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  unfold eps1; constructor <;> nlinarith

/-- **The relative bound of the higher-order remainder** (Supp. eq. `qegalphaeta3`): with
extraction norm `𝔎 ≤ 10³⁰`, `η = 18 𝔎 ε₁²/(1 - ε₁) ≤ 10⁻¹²⁰`. -/
theorem eta_carrier (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    0 ≤ 18 * K * eps1 ^ 2 / (1 - eps1) ∧ 18 * K * eps1 ^ 2 / (1 - eps1) ≤ 1e-120 := by
  obtain ⟨e0, e1⟩ := eps1_window
  have hd : 0 < 1 - eps1 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hd]
  have h2 : eps1 ^ 2 ≤ (2.82e-93) ^ 2 := pow_le_pow_left₀ e0.le e1.le 2
  have h3 : 18 * K * eps1 ^ 2 ≤ 18 * 1e30 * (2.82e-93) ^ 2 :=
    mul_le_mul (by linarith) h2 (by positivity) (by norm_num)
  have h4 : (18 : ℝ) * 1e30 * (2.82e-93) ^ 2 ≤ 1e-120 * (1 - 2.82e-93) := by norm_num
  nlinarith

end QEG.PaperVN.Feshbach

namespace QEG.PaperVN.TraceCell

/-- **The trace cell value from the pole condition** (Supp. Prop. `qeguvpoleconditions`(ii)): if the
trace coordinate of the coefficient flow obeys `μ_{n+1} = 4[μ_n + γ₄(3Θ_n + 18v_{τ,n} + r_n)]` on
the map domain `μ ≥ -1/2`, with `κ_V ≤ 1` and higher-order parts `|r_n| ≤ 1`, and its dimensionful
limit is the vacuum-cell trace weight `3ν`, then `μ_{τ,0} = 3ν a₀ ≥ 6.5·10⁻⁵²`. -/
theorem trace_cell_mass (y yS r : ℕ → ℝ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hwin : ∀ n, -(1 / 2) ≤ y n ∧ -(1 / 2) ≤ yS n) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.N.Principle.gammaQEG *
      (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.N.Gravity.CarrierInputs.nu 299792458))) :
    6.5e-52 ≤ y 0 := by
  set γ := QEG.N.Principle.gammaQEG
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  obtain ⟨n1, n2⟩ := QEG.N.Gravity.CarrierInputs.nu_range
  have hs2 : √2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set H : ℝ := γ * ((27 + 15 * 1) * (7 * 1.415 / 16) + 1) with hH
  have hh : ∀ k, |γ * (QEG.N.Principle.tadTrace κ (y k) (yS k) + r k)| ≤ H := by
    intro k
    have ht := QEG.N.Principle.tadTrace_bound hκ0 hκ1 (hwin k).1 (hwin k).2
    have ht' : |QEG.N.Principle.tadTrace κ (y k) (yS k)| ≤ (27 + 15 * 1) * (7 * 1.415 / 16) :=
      ht.trans (by nlinarith)
    have hγ0 : 0 ≤ γ := by linarith
    rw [abs_mul, abs_of_nonneg hγ0]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht' (hr k))) hγ0
  have h0 := (QEG.N.Gravity.Pole.trace_cell_unique y _ H _ hh hy).mp hlim
  have hgeo : HasSum (fun k : ℕ => H * (1 / 4 : ℝ) ^ k) (H * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left H
  have hbd : ∀ k, ‖(1 / 4 : ℝ) ^ k * (γ * (QEG.N.Principle.tadTrace κ (y k) (yS k) + r k))‖ ≤
      H * (1 / 4 : ℝ) ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hh k) (by positivity)
  have hT := tsum_of_norm_bounded hgeo hbd
  rw [Real.norm_eq_abs] at hT
  have hT' := (abs_le.mp hT).2
  rw [h0]
  have : H * (1 - 1 / 4 : ℝ)⁻¹ ≤ 1e-90 := by rw [hH]; norm_num; nlinarith
  linarith

end QEG.PaperVN.TraceCell

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open QEG.PaperVN.Feshbach QEG.N.Gravity.Feshbach in
/-- **The RG closure at the carrier point with the remainder and the initial mass derived**: as
`master_flow_carrier_point`, but the higher-order quartic remainder is the tail of the Feshbach
resolvent series, `ρ_{i,n} = Σ_{k≥1} L_{i,n}(b(-gv)^k gc)`, with extraction norm `‖L‖ ≤ 𝔎`, one
insertion `‖g‖‖v‖ ≤ ε₁` and vertex pair `‖b‖ ≤ β`, `‖gc‖ ≤ ε₁γ_c` with `βγ_c ≤ U₀ = 9γ₄`; its
relative bound `η = 18𝔎ε₁²/(1-ε₁) ≤ 10⁻¹²⁰` follows (`Gravity.Feshbach.feshbach_higher_order`,
`eta_carrier`). The initial trace mass is the
trace cell value fixed by the pole condition `4^{-n}μ_{τ,n} → 3ν` of the coefficient flow
(`trace_cell_mass`). -/
theorem master_flow_carrier_derived
    {A : Type*} [NormedRing A] [CompleteSpace A] [NormOneClass A] [NormedAlgebra ℝ A]
    (u ρ : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hwin : ∀ n, -(1 / 2) ≤ y n ∧ -(1 / 2) ≤ yS n) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.N.Principle.gammaQEG *
      (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.N.Gravity.CarrierInputs.nu 299792458)))
    (L : Fin 3 → ℕ → A →L[ℝ] ℝ) (b g v c : ℕ → A) (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (hL : ∀ i n, ‖L i n‖ ≤ K) (β γc : ℝ) (hβ : 0 ≤ β) (hγc : 0 ≤ γc)
    (hβγ : β * γc ≤ 9 * QEG.N.Principle.gammaQEG)
    (hgv : ∀ n, ‖g n‖ * ‖v n‖ ≤ eps1) (hb : ∀ n, ‖b n‖ ≤ β) (hc : ∀ n, ‖g n * c n‖ ≤ eps1 * γc)
    (hρF : ∀ i n, ρ i n = ∑' k : ℕ, L i n (b n * ((-(g n * v n)) ^ (k + 1) * g n) * c n))
    (hqstep : ∀ n,
      u 0 (n + 1) = u 0 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 0 0 / 6 + ρ 0 n ∧
      u 1 (n + 1) = u 1 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 1 1 + ρ 1 n ∧
      u 2 (n + 1) = u 2 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 1 1 1 1 / 6 + ρ 2 n)
    (Kp : ℝ) (hKp0 : 0 ≤ Kp) (hKp : Kp ≤ 9.0001)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
        QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0 ^ 2) := by
  set γ := QEG.N.Principle.gammaQEG
  have hγ : 0 < γ := QEG.N.Principle.gammaQEG_pos
  obtain ⟨e0, e1⟩ := eps1_window
  obtain ⟨η0, η1⟩ := eta_carrier K hK0 hK
  have hμ0 : 6.5e-52 ≤ μ 0 :=
    hy0 ▸ QEG.PaperVN.TraceCell.trace_cell_mass y yS r κ hκ hκ1 hwin hr hy hlim
  have hρ : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, |ρ i n| ≤ 18 * K * eps1 ^ 2 / (1 - eps1) * u i n := by
    intro n hw i
    obtain ⟨-, -, htail⟩ := feshbach_higher_order (L i n) (b n) (c n) (g n) (v n) β γc eps1 hβ hγc
      e0.le (by linarith) (hgv n) (hb n) (hc n)
    rw [hρF i n]
    have hui : 9 * γ ≤ 18 * u i n := by
      have h1 := (hw i).1
      have : γ ≤ u i 0 := by fin_cases i <;> simp [hu0, hu1, hu2] <;> linarith
      linarith
    have hd : 0 < 1 - eps1 := by linarith
    have hLK : ‖L i n‖ * β * γc ≤ K * (9 * γ) := by
      calc ‖L i n‖ * β * γc = ‖L i n‖ * (β * γc) := by ring
        _ ≤ K * (9 * γ) := mul_le_mul (hL i n) hβγ (by positivity) hK0
    calc |∑' k : ℕ, L i n (b n * ((-(g n * v n)) ^ (k + 1) * g n) * c n)|
        ≤ ‖L i n‖ * β * γc * eps1 ^ 2 / (1 - eps1) := htail
      _ ≤ K * (9 * γ) * eps1 ^ 2 / (1 - eps1) := by gcongr
      _ ≤ K * (18 * u i n) * eps1 ^ 2 / (1 - eps1) := by gcongr
      _ = 18 * K * eps1 ^ 2 / (1 - eps1) * u i n := by ring
  exact master_flow_carrier_point u ρ _ η0 η1 hu0 hu1 hu2 κ hκ μ μS s hm hμ0 hρ hqstep Kp hKp0
    hKp K hK0 hK Pn hP Y hsum hW hflowB hs R J rk hrk hJdef G hR C hC hG

end QEG.PaperVN.Blocking
