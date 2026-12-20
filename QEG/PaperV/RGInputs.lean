module

public import Mathlib
public import QEG.PaperV.RGClosure
public import QEG.Gravity.PoleConditions

/-!
# Paper V: the higher-order remainder and the initial trace mass at the carrier point

* `term`, `neumann`, `term_hasSum`: the fast resolvent as the Neumann series
  `(h₀+v)⁻¹ = Σ_k (-gv)^k g`, so the second Feshbach term is `Σ_k T_k`, `T_k = b(-gv)^k gc`
  (Supp. eq. `qegfastresolventseries`);
* `term_bound`, `tail_bound`: each further insertion costs `‖gv‖`, and the terms with three or more
  insertions sum to at most `𝔎ε²U/(1-ε)` (Supp. eqs. `qegfeshbachtermbound`, `qegalphaeta3`);
* `eps1`, `eps1_window`, `eta_carrier`: at the carrier point `ε₁ = 54R₀²U₀𝔍₁ < 2.82·10⁻⁹³` and the
  relative remainder `η = 18𝔎ε₁²/(1-ε₁) ≤ 10⁻¹²⁰` for `𝔎 ≤ 10³⁰`;
* `trace_cell_mass`: the pole condition `4^{-n}μ_{τ,n} → 3ν` of the coefficient flow fixes the
  trace cell value, `μ_{τ,0} ≥ 6.5·10⁻⁵²` (Supp. Prop. `qeguvpoleconditions`(ii));
* `master_flow_carrier_derived`: `master_flow_carrier_point` with `η` and `μ₀` derived.
-/

open MeasureTheory Matrix Filter Topology

@[expose] public section

namespace QEG.PaperV.Feshbach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The `k`-th term of the second Feshbach term: `T_k = b(-gv)^k gc`. -/
def term (b g v c : A) (k : ℕ) : A := b * (-(g * v)) ^ k * (g * c)

/-- **Neumann series of the fast resolvent**: for `‖gv‖ < 1`, `Σ_k (-gv)^k = (1 + gv)⁻¹`. -/
theorem neumann (g v : A) (h : ‖g * v‖ < 1) :
    (∑' k : ℕ, (-(g * v)) ^ k) * (1 + g * v) = 1 ∧ (1 + g * v) * ∑' k : ℕ, (-(g * v)) ^ k = 1 := by
  have h' : ‖-(g * v)‖ < 1 := by rwa [norm_neg]
  have e1 := geom_series_mul_neg (-(g * v)) h'
  have e2 := mul_neg_geom_series (-(g * v)) h'
  rw [sub_neg_eq_add] at e1 e2
  exact ⟨e1, e2⟩

/-- **The second Feshbach term is the sum of the insertion terms**: `b(1+gv)⁻¹gc = Σ_k T_k`. -/
theorem term_hasSum (b g v c : A) (h : ‖g * v‖ < 1) :
    HasSum (term b g v c) (b * (∑' k : ℕ, (-(g * v)) ^ k) * (g * c)) := by
  have h' : ‖-(g * v)‖ < 1 := by rwa [norm_neg]
  have hs := (summable_geometric_of_norm_lt_one h').hasSum
  exact ((hs.mul_left b).mul_right (g * c))

/-- **Each further quartic insertion costs one factor `‖gv‖`** (Supp. eq. `qegfeshbachtermbound`):
`|L(T_{k+1})| ≤ ‖L‖ ‖b‖ ‖gc‖ ‖gv‖^{k+1}`. -/
theorem term_bound (L : A →L[ℝ] ℝ) (b g v c : A) (k : ℕ) :
    |L (term b g v c (k + 1))| ≤ ‖L‖ * (‖b‖ * ‖g * c‖) * ‖g * v‖ ^ (k + 1) := by
  have h1 : |L (term b g v c (k + 1))| ≤ ‖L‖ * ‖term b g v c (k + 1)‖ := by
    rw [← Real.norm_eq_abs]; exact L.le_opNorm _
  have h2 : ‖term b g v c (k + 1)‖ ≤ ‖b‖ * ‖g * v‖ ^ (k + 1) * ‖g * c‖ := by
    unfold term
    calc ‖b * (-(g * v)) ^ (k + 1) * (g * c)‖
        ≤ ‖b * (-(g * v)) ^ (k + 1)‖ * ‖g * c‖ := norm_mul_le _ _
      _ ≤ ‖b‖ * ‖(-(g * v)) ^ (k + 1)‖ * ‖g * c‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖b‖ * ‖-(g * v)‖ ^ (k + 1) * ‖g * c‖ := by
          gcongr; exact norm_pow_le' _ (Nat.succ_pos k)
      _ = ‖b‖ * ‖g * v‖ ^ (k + 1) * ‖g * c‖ := by rw [norm_neg]
  calc |L (term b g v c (k + 1))| ≤ ‖L‖ * ‖term b g v c (k + 1)‖ := h1
    _ ≤ ‖L‖ * (‖b‖ * ‖g * v‖ ^ (k + 1) * ‖g * c‖) := by gcongr
    _ = ‖L‖ * (‖b‖ * ‖g * c‖) * ‖g * v‖ ^ (k + 1) := by ring

/-- **The degree-at-least-three remainder** (Supp. eq. `qegalphaeta3`): with `‖L‖ ≤ 𝔎`,
`‖gv‖ ≤ ε < 1` and `‖b‖‖gc‖ ≤ εU`, the terms with three or more insertions are summable and
`|Σ_{k≥1} L(T_k)| ≤ 𝔎 ε² U / (1 - ε)`. -/
theorem tail_bound (L : A →L[ℝ] ℝ) (b g v c : A) (K ε U : ℝ) (hK : ‖L‖ ≤ K) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hgv : ‖g * v‖ ≤ ε) (hbc : ‖b‖ * ‖g * c‖ ≤ ε * U) :
    Summable (fun k => L (term b g v c (k + 1))) ∧
      |∑' k, L (term b g v c (k + 1))| ≤ K * ε ^ 2 * U / (1 - ε) := by
  have hU : 0 ≤ ε * U := le_trans (by positivity) hbc
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) hK
  have hgeo : Summable (fun k : ℕ => K * (ε * U) * ε ^ (k + 1)) := by
    have := (summable_geometric_of_lt_one hε0 hε1).mul_left (K * (ε * U) * ε)
    refine this.congr fun k => by ring
  have hbd : ∀ k, ‖L (term b g v c (k + 1))‖ ≤ K * (ε * U) * ε ^ (k + 1) := by
    intro k
    rw [Real.norm_eq_abs]
    refine (term_bound L b g v c k).trans ?_
    have hp : ‖g * v‖ ^ (k + 1) ≤ ε ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hgv _
    have : 0 ≤ ‖b‖ * ‖g * c‖ := by positivity
    exact mul_le_mul (mul_le_mul hK hbc this hK0) hp (by positivity) (by positivity)
  have hs : Summable (fun k => L (term b g v c (k + 1))) :=
    Summable.of_norm_bounded hgeo hbd
  refine ⟨hs, ?_⟩
  rw [← Real.norm_eq_abs]
  calc ‖∑' k, L (term b g v c (k + 1))‖ ≤ ∑' k, K * (ε * U) * ε ^ (k + 1) :=
        tsum_of_norm_bounded hgeo.hasSum hbd
    _ = K * ε ^ 2 * U / (1 - ε) := by
        rw [show (fun k : ℕ => K * (ε * U) * ε ^ (k + 1)) = fun k => (K * (ε * U) * ε) * ε ^ k from
          funext fun k => by ring, tsum_mul_left, tsum_geometric_of_lt_one hε0 hε1]
        field_simp


/-- The relative size of one quartic insertion at the carrier point,
`ε₁ = 54 R₀² U₀ 𝔍₁` with `R₀ = 9`, `U₀ = 9γ₄`, `𝔍₁ = 7/512`. -/
noncomputable def eps1 : ℝ := 54 * 9 ^ 2 * (9 * QEG.Principle.gammaQEG) * (7 / 512)

theorem eps1_window : 0 < eps1 ∧ eps1 < 2.82e-93 := by
  obtain ⟨g1, g2⟩ := QEG.Principle.gammaQEG_window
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

end QEG.PaperV.Feshbach

namespace QEG.PaperV.TraceCell

/-- **The trace cell value from the pole condition** (Supp. Prop. `qeguvpoleconditions`(ii)): if the
trace coordinate of the coefficient flow obeys `μ_{n+1} = 4[μ_n + γ₄(3Θ_n + 18v_{τ,n} + r_n)]` on
the map domain `μ ≥ -1/2`, with `κ_V ≤ 1` and higher-order parts `|r_n| ≤ 1`, and its dimensionful
limit is the vacuum-cell trace weight `3ν`, then `μ_{τ,0} = 3ν a₀ ≥ 6.5·10⁻⁵²`. -/
theorem trace_cell_mass (y yS r : ℕ → ℝ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hwin : ∀ n, -(1 / 2) ≤ y n ∧ -(1 / 2) ≤ yS n) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.Principle.gammaQEG *
      (QEG.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.Gravity.CarrierInputs.nu 299792458))) :
    6.5e-52 ≤ y 0 := by
  set γ := QEG.Principle.gammaQEG
  obtain ⟨g1, g2⟩ := QEG.Principle.gammaQEG_window
  obtain ⟨n1, n2⟩ := QEG.Gravity.CarrierInputs.nu_range
  have hs2 : √2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set H : ℝ := γ * ((27 + 15 * 1) * (7 * 1.415 / 16) + 1) with hH
  have hh : ∀ k, |γ * (QEG.Principle.tadTrace κ (y k) (yS k) + r k)| ≤ H := by
    intro k
    have ht := QEG.Principle.tadTrace_bound hκ0 hκ1 (hwin k).1 (hwin k).2
    have ht' : |QEG.Principle.tadTrace κ (y k) (yS k)| ≤ (27 + 15 * 1) * (7 * 1.415 / 16) :=
      ht.trans (by nlinarith)
    have hγ0 : 0 ≤ γ := by linarith
    rw [abs_mul, abs_of_nonneg hγ0]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht' (hr k))) hγ0
  have h0 := (QEG.Gravity.Pole.trace_cell_unique y _ H _ hh hy).mp hlim
  have hgeo : HasSum (fun k : ℕ => H * (1 / 4 : ℝ) ^ k) (H * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left H
  have hbd : ∀ k, ‖(1 / 4 : ℝ) ^ k * (γ * (QEG.Principle.tadTrace κ (y k) (yS k) + r k))‖ ≤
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

end QEG.PaperV.TraceCell

namespace QEG.PaperV.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open QEG.PaperV.Feshbach in
/-- **The RG closure at the carrier point with the remainder and the initial mass derived**: as
`master_flow_carrier_point`, but the higher-order quartic remainder is the tail of the Feshbach
resolvent series, `ρ_{i,n} = Σ_{k≥1} L_{i,n}(b(-gv)^k gc)`, with extraction norm `‖L‖ ≤ 𝔎`, one
insertion `‖gv‖ ≤ ε₁` and vertex pair `‖b‖‖gc‖ ≤ ε₁U₀` (`U₀ = 9γ₄`); its relative bound
`η = 18𝔎ε₁²/(1-ε₁) ≤ 10⁻¹²⁰` follows (`tail_bound`, `eta_carrier`). The initial trace mass is the
trace cell value fixed by the pole condition `4^{-n}μ_{τ,n} → 3ν` of the coefficient flow
(`trace_cell_mass`). -/
theorem master_flow_carrier_derived
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (u ρ : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hwin : ∀ n, -(1 / 2) ≤ y n ∧ -(1 / 2) ≤ yS n) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.Principle.gammaQEG *
      (QEG.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.Gravity.CarrierInputs.nu 299792458)))
    (L : Fin 3 → ℕ → A →L[ℝ] ℝ) (b g v c : ℕ → A) (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (hL : ∀ i n, ‖L i n‖ ≤ K) (hgv : ∀ n, ‖g n * v n‖ ≤ eps1)
    (hbc : ∀ n, ‖b n‖ * ‖g n * c n‖ ≤ eps1 * (9 * QEG.Principle.gammaQEG))
    (hρF : ∀ i n, ρ i n = ∑' k, L i n (term (b n) (g n) (v n) (c n) (k + 1)))
    (hqstep : ∀ n,
      u 0 (n + 1) = u 0 n + QEG.Gravity.QuarticBeta.dLam (QEG.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 0 0 / 6 + ρ 0 n ∧
      u 1 (n + 1) = u 1 n + QEG.Gravity.QuarticBeta.dLam (QEG.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 1 1 + ρ 1 n ∧
      u 2 (n + 1) = u 2 n + QEG.Gravity.QuarticBeta.dLam (QEG.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 1 1 1 1 / 6 + ρ 2 n)
    (Kp : ℝ) (hKp0 : 0 ≤ Kp) (hKp : Kp ≤ 9.0001)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.Principle.vfast (μ n)) (QEG.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * BNrun Kp (QEG.Gravity.Master.gUp u QEG.Principle.gammaQEG n)
      (QEG.Gravity.Master.gLo u QEG.Principle.gammaQEG n) ^ 2)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * BNrun Kp (QEG.Gravity.Master.gUp u QEG.Principle.gammaQEG n)
      (QEG.Gravity.Master.gLo u QEG.Principle.gammaQEG n) ^ 2) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun Kp (QEG.Gravity.Master.gUp u QEG.Principle.gammaQEG n)
        (QEG.Gravity.Master.gLo u QEG.Principle.gammaQEG n) ≤
          2 * QEG.PaperV.WindowMargin.BNcar Kp QEG.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
        QEG.PaperV.WindowMargin.BNcar Kp QEG.Principle.gammaQEG 0 ^ 2) := by
  set γ := QEG.Principle.gammaQEG
  have hγ : 0 < γ := QEG.Principle.gammaQEG_pos
  obtain ⟨e0, e1⟩ := eps1_window
  obtain ⟨η0, η1⟩ := eta_carrier K hK0 hK
  have hμ0 : 6.5e-52 ≤ μ 0 :=
    hy0 ▸ QEG.PaperV.TraceCell.trace_cell_mass y yS r κ hκ hκ1 hwin hr hy hlim
  have hρ : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, |ρ i n| ≤ 18 * K * eps1 ^ 2 / (1 - eps1) * u i n := by
    intro n hw i
    obtain ⟨-, htail⟩ := tail_bound (L i n) (b n) (g n) (v n) (c n) K eps1 (9 * γ) (hL i n)
      e0.le (by linarith) (hgv n) (hbc n)
    rw [hρF i n]
    have hui : 9 * γ ≤ 18 * u i n := by
      have h1 := (hw i).1
      have : γ ≤ u i 0 := by fin_cases i <;> simp [hu0, hu1, hu2] <;> linarith
      linarith
    have hd : 0 < 1 - eps1 := by linarith
    calc |∑' k, L i n (term (b n) (g n) (v n) (c n) (k + 1))|
        ≤ K * eps1 ^ 2 * (9 * γ) / (1 - eps1) := htail
      _ ≤ K * eps1 ^ 2 * (18 * u i n) / (1 - eps1) := by gcongr
      _ = 18 * K * eps1 ^ 2 / (1 - eps1) * u i n := by ring
  exact master_flow_carrier_point u ρ _ η0 η1 hu0 hu1 hu2 κ hκ μ μS s hm hμ0 hρ hqstep Kp hKp0
    hKp K hK0 hK Pn hP Y hsum hW hflowB hs R J rk hrk hJdef G hR C hC hG

end QEG.PaperV.Blocking
