module

public import Mathlib
public import QEG.PaperVN.LadderRemainder
public import QEG.N.Gravity.CarrierInputs

/-!
# Paper V: the Schur corrections and the quartic prefactor at the carrier point

* `ExtractionNorm`, `schur_extraction`: the extracted Schur term `L(WᵀA⁻¹W)` of the retained–fast
  vertex is bounded by `𝔎Δη²` when `A ≥ A₀ = H_{0,Q}` (`schur_sandwich`) and the relative mixing is
  `η` (Supp. Def. `def:qeguvrelativenorm`, Thm. `thm:qeguvrelativederivation`);
* `master_flow_carrier_schur`: the RG closure with the trace-mass Schur correction and the
  generated irrelevant source derived from that bound;
* `tadShear`, `tadShear_bound`, `shear_compensation`, `kpShear`: the shear cell value of the bounded
  shear orbit is below `10⁻⁹⁰`, so the prefactor `C_*²/(1 - νb₋)^{3/2}` of `B_N` is at most `9.0001`;
* `master_flow_carrier_complete`: the RG closure at the carrier point with that prefactor.
-/

open Matrix

@[expose] public section

namespace QEG.PaperVN.SchurExtraction

open QEG.N.Gravity.Sandwich

/-- `L` has extraction norm `𝔎` on positive forms: a positive form bounded by `M` has image of norm
at most `𝔎 M`. -/
def ExtractionNorm {m : Type*} [Fintype m] {E : Type*} [NormedAddCommGroup E]
    (L : Matrix m m ℝ → E) (K : ℝ) : Prop :=
  ∀ (S : Matrix m m ℝ) (M : ℝ), (∀ x, 0 ≤ x ⬝ᵥ (S *ᵥ x) ∧ x ⬝ᵥ (S *ᵥ x) ≤ M * (x ⬝ᵥ x)) →
    ‖L S‖ ≤ K * M

/-- **The Schur correction is bounded by the relative mixing** (Supp. Thm.
`thm:qeguvuniformattraction`(i), (v)): with the retained–fast vertex `W`, the fast block
`A ≥ A₀ = H_{0,Q} > 0` (`schur_sandwich`) and relative mixing `(Wx)ᵀA₀⁻¹(Wx) ≤ Δη²|x|²`, the
extracted Schur term `L(WᵀA⁻¹W)` has norm at most `𝔎Δη²`. -/
theorem schur_extraction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {E : Type*} [NormedAddCommGroup E] (L : Matrix m m ℝ → E) (K Δ η : ℝ) (hL : ExtractionNorm L K)
    (W : Matrix n m ℝ) (A A₀ : Matrix n n ℝ) (hA : A.PosDef) (hA₀ : A₀.PosDef)
    (hle : (A - A₀).PosSemidef)
    (hrel : ∀ x, (W *ᵥ x) ⬝ᵥ (A₀⁻¹ *ᵥ (W *ᵥ x)) ≤ Δ * η ^ 2 * (x ⬝ᵥ x)) :
    ‖L (Wᵀ * A⁻¹ * W)‖ ≤ K * (Δ * η ^ 2) := by
  apply hL
  intro x
  have hq : x ⬝ᵥ ((Wᵀ * A⁻¹ * W) *ᵥ x) = (W *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ (W *ᵥ x)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hq]
  refine ⟨?_, (inv_quadratic_antitone hA hA₀ hle _).trans (hrel x)⟩
  exact hA.inv.posSemidef.dotProduct_mulVec_nonneg _

end QEG.PaperVN.SchurExtraction

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.N.Gravity.QuarticBeta QEG.PaperVN.LadderRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.SchurExtraction

/-- **The RG closure at the carrier point with the Schur corrections derived**: the trace-mass
Schur correction and the generated irrelevant source are the extracted Schur term
`L(WᵀA⁻¹W)` of the retained–fast vertex `W` (fast block `A ≥ A₀ = H_{0,Q}`, `schur_sandwich`);
with relative mixing `(Wx)ᵀA₀⁻¹(Wx) ≤ Δ B_N²|x|²` (Supp. Thm. `thm:qeguvrelativederivation`) their
bounds `𝔎Δ B_N²` and `C Δ B_N²` follow (`schur_extraction`). -/
theorem master_flow_carrier_schur
    (u : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hwin : ∀ n, -(1 / 2) ≤ y n ∧ -(1 / 2) ≤ yS n) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.N.Principle.gammaQEG *
      (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.N.Gravity.CarrierInputs.nu 299792458)))
    (hzp : ∀ n X, 1 / 24 * Qf (Lam (u 0 (n + 1)) (u 1 (n + 1)) (u 2 (n + 1))) X =
      1 / 24 * Qf (Lam (u 0 n) (u 1 n) (u 2 n)) X + zp (u 0 n) (u 1 n) (u 2 n) (μ n) (μS n) X +
      1 / 24 * Qf (Lam
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 0)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 1)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 2)) X)
    (Kp : ℝ) (hKp0 : 0 ≤ Kp) (hKp : Kp ≤ 9.0001)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n)
    {m nf : Type*} [Fintype m] [Fintype nf] [DecidableEq nf]
    (W : ℕ → Matrix nf m ℝ) (A A₀ : ℕ → Matrix nf nf ℝ) (hA : ∀ n, (A n).PosDef)
    (hA₀ : ∀ n, (A₀ n).PosDef) (hle : ∀ n, (A n - A₀ n).PosSemidef) (Δ : ℝ)
    (hrel : ∀ n x, (W n *ᵥ x) ⬝ᵥ ((A₀ n)⁻¹ *ᵥ (W n *ᵥ x)) ≤
      Δ * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2 * (x ⬝ᵥ x))
    (Ls : ℕ → Matrix m m ℝ → ℝ) (Ks : ℝ) (hLs : ∀ n, ExtractionNorm (Ls n) Ks)
    (hKs0 : 0 ≤ Ks * Δ) (hKs : Ks * Δ ≤ 1e30)
    (hsS : ∀ n, s n = -Ls n ((W n)ᵀ * (A n)⁻¹ * W n))
    (Lg : ℕ → Matrix m m ℝ → (ι → ℝ)) (Cg : ℝ) (hLg : ∀ n, ExtractionNorm (Lg n) Cg)
    (hCg : 0 ≤ Cg * Δ) (hGS : ∀ n, G n = Lg n ((W n)ᵀ * (A n)⁻¹ * W n)) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * (Cg * Δ) *
        QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0 ^ 2) := by
  have hs : ∀ n, |s n| ≤ Ks * Δ * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2 := by
    intro n
    have := schur_extraction (Ls n) Ks Δ _ (hLs n) (W n) (A n) (A₀ n) (hA n) (hA₀ n) (hle n) (hrel n)
    rw [hsS n, abs_neg, ← Real.norm_eq_abs]
    linarith
  have hG : ∀ n, ‖G n‖ ≤ Cg * Δ * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2 := by
    intro n
    have := schur_extraction (Lg n) Cg Δ _ (hLg n) (W n) (A n) (A₀ n) (hA n) (hA₀ n) (hle n) (hrel n)
    rw [hGS n]; linarith
  exact master_flow_carrier_ladder u hu0 hu1 hu2 κ hκ hκ1 μ μS s hm yS r y hy0 hwin hr hy hlim hzp
    Kp hKp0 hKp (Ks * Δ) hKs0 hKs Pn hP Y hsum hW hflowB hs R J rk hrk hJdef G hR (Cg * Δ) hCg hG

end QEG.PaperVN.Blocking

namespace QEG.PaperVN.ShearCell

open Filter Topology

/-- The shear tadpole `κ_VΘ + 2κ_V²v_S` of the coupling map. -/
noncomputable def tadShear (κ μτ μS : ℝ) : ℝ :=
  κ * (3 * QEG.N.Principle.vfast μτ + 5 * κ * QEG.N.Principle.vfast μS) + 2 * κ ^ 2 * QEG.N.Principle.vfast μS

theorem tadShear_bound {κ μτ μS : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hτ : -(1 / 2) ≤ μτ)
    (hS : -(1 / 2) ≤ μS) : |tadShear κ μτ μS| ≤ 7 := by
  obtain ⟨a0, a1⟩ := QEG.N.Principle.vfast_bounds hτ
  obtain ⟨b0, b1⟩ := QEG.N.Principle.vfast_bounds hS
  have hs2 : √2 ≤ 1.415 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hnn : 0 ≤ tadShear κ μτ μS := by unfold tadShear; positivity
  rw [abs_of_nonneg hnn]; unfold tadShear
  have hv1 : QEG.N.Principle.vfast μτ ≤ 0.62 := by nlinarith
  have hv2 : QEG.N.Principle.vfast μS ≤ 0.62 := by nlinarith
  have hk2 : κ ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul hκ1 hv1 a0 (by norm_num : (0:ℝ) ≤ 1),
    mul_le_mul hk2 hv2 b0 (by norm_num : (0:ℝ) ≤ 1), mul_nonneg hκ a0, mul_nonneg hκ b0,
    mul_nonneg (mul_nonneg hκ hκ) b0]

/-- **The shear compensation is tiny** (Supp. Prop. `qeguvpoleconditions`(i)): on a bounded
orbit `z_{n+1} = 4(z_n + γ₄ g_n)` with `|g_n| ≤ 8`, the cell value obeys `|z₀| ≤ (32/3)γ₄`, below
`10⁻⁹⁰` at `γ₄ = gammaQEG`. -/
theorem shear_compensation (z g : ℕ → ℝ) (M : ℝ) (hg : ∀ k, |g k| ≤ 8)
    (hz : ∀ n, z (n + 1) = 4 * (z n + QEG.N.Principle.gammaQEG * g n)) (hM : ∀ n, |z n| ≤ M) :
    |z 0| ≤ 1e-90 := by
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  have hγ0 : 0 ≤ QEG.N.Principle.gammaQEG := by linarith
  have hh : ∀ k, |QEG.N.Principle.gammaQEG * g k| ≤ QEG.N.Principle.gammaQEG * 8 := by
    intro k; rw [abs_mul, abs_of_nonneg hγ0]; exact mul_le_mul_of_nonneg_left (hg k) hγ0
  have h0 := QEG.N.Gravity.Pole.bounded_orbit_unique z _ _ M hh hz hM
  have hgeo : HasSum (fun k : ℕ => QEG.N.Principle.gammaQEG * 8 * (1 / 4 : ℝ) ^ k)
      (QEG.N.Principle.gammaQEG * 8 * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbd : ∀ k, ‖(1 / 4 : ℝ) ^ k * (QEG.N.Principle.gammaQEG * g k)‖ ≤
      QEG.N.Principle.gammaQEG * 8 * (1 / 4 : ℝ) ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hh k) (by positivity)
  have hT := tsum_of_norm_bounded hgeo hbd
  rw [h0, abs_neg, ← Real.norm_eq_abs]
  refine hT.trans ?_
  nlinarith

/-- The quartic prefactor of `B_N` at the shear cell value `z₀ = νb`: `9/(1 - νb₋)^{3/2}`. -/
noncomputable def kpShear (z0 : ℝ) : ℝ := 9 / (1 - max (-z0) 0) ^ ((3 : ℝ) / 2)

end QEG.PaperVN.ShearCell

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.N.Gravity.QuarticBeta QEG.PaperVN.LadderRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.SchurExtraction

/-- **The RG closure at the carrier point, complete form**: as `master_flow_carrier_schur`, with the
quartic prefactor `C_*²/(1 - νb₋)^{3/2}` of `B_N` read from the shear cell value fixed by the
bounded shear orbit (Supp. Prop. `qeguvpoleconditions`(i), `shear_compensation`,
`prefactor_range`). -/
theorem master_flow_carrier_complete
    (u : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hwin : ∀ n, -(1 / 2) ≤ y n ∧ -(1 / 2) ≤ yS n) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.N.Principle.gammaQEG *
      (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.N.Gravity.CarrierInputs.nu 299792458)))
    (hzp : ∀ n X, 1 / 24 * Qf (Lam (u 0 (n + 1)) (u 1 (n + 1)) (u 2 (n + 1))) X =
      1 / 24 * Qf (Lam (u 0 n) (u 1 n) (u 2 n)) X + zp (u 0 n) (u 1 n) (u 2 n) (μ n) (μS n) X +
      1 / 24 * Qf (Lam
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 0)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 1)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 2)) X)
    (rS : ℕ → ℝ) (hrS : ∀ n, |rS n| ≤ 1)
    (hyS : ∀ n, yS (n + 1) = 4 * (yS n + QEG.N.Principle.gammaQEG *
      (QEG.PaperVN.ShearCell.tadShear κ (y n) (yS n) + rS n)))
    (MS : ℝ) (hMS : ∀ n, |yS n| ≤ MS)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n)
    {m nf : Type*} [Fintype m] [Fintype nf] [DecidableEq nf]
    (W : ℕ → Matrix nf m ℝ) (A A₀ : ℕ → Matrix nf nf ℝ) (hA : ∀ n, (A n).PosDef)
    (hA₀ : ∀ n, (A₀ n).PosDef) (hle : ∀ n, (A n - A₀ n).PosSemidef) (Δ : ℝ)
    (hrel : ∀ n x, (W n *ᵥ x) ⬝ᵥ ((A₀ n)⁻¹ *ᵥ (W n *ᵥ x)) ≤
      Δ * BNrun (QEG.PaperVN.ShearCell.kpShear (yS 0)) (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2 * (x ⬝ᵥ x))
    (Ls : ℕ → Matrix m m ℝ → ℝ) (Ks : ℝ) (hLs : ∀ n, ExtractionNorm (Ls n) Ks)
    (hKs0 : 0 ≤ Ks * Δ) (hKs : Ks * Δ ≤ 1e30)
    (hsS : ∀ n, s n = -Ls n ((W n)ᵀ * (A n)⁻¹ * W n))
    (Lg : ℕ → Matrix m m ℝ → (ι → ℝ)) (Cg : ℝ) (hLg : ∀ n, ExtractionNorm (Lg n) Cg)
    (hCg : 0 ≤ Cg * Δ) (hGS : ∀ n, G n = Lg n ((W n)ᵀ * (A n)⁻¹ * W n)) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun (QEG.PaperVN.ShearCell.kpShear (yS 0)) (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * (Cg * Δ) *
        QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0 ^ 2) := by
  have hg : ∀ k, |QEG.PaperVN.ShearCell.tadShear κ (y k) (yS k) + rS k| ≤ 8 := by
    intro k
    have h1 := QEG.PaperVN.ShearCell.tadShear_bound hκ hκ1 (hwin k).1 (hwin k).2
    have h2 := hrS k
    have h3 := abs_add_le (QEG.PaperVN.ShearCell.tadShear κ (y k) (yS k)) (rS k)
    linarith
  have hx := QEG.PaperVN.ShearCell.shear_compensation yS _ MS hg hyS hMS
  have hx0 : 0 ≤ max (-yS 0) 0 := le_max_right _ _
  have hx1 : max (-yS 0) 0 ≤ 1e-90 := max_le (by linarith [neg_abs_le (yS 0)]) (by norm_num)
  have hKp := QEG.N.Gravity.CarrierInputs.prefactor_range _ hx0 hx1
  have hKp0 : 0 ≤ QEG.PaperVN.ShearCell.kpShear (yS 0) := by
    unfold QEG.PaperVN.ShearCell.kpShear
    have : 0 < 1 - max (-yS 0) 0 := by linarith
    positivity
  exact master_flow_carrier_schur u hu0 hu1 hu2 κ hκ hκ1 μ μS s hm yS r y hy0 hwin hr hy hlim hzp
    _ hKp0 hKp Pn hP Y hsum hW hflowB R J rk hrk hJdef G hR W A A₀ hA hA₀ hle Δ hrel Ls Ks hLs hKs0
    hKs hsS Lg Cg hLg hCg hGS

end QEG.PaperVN.Blocking
