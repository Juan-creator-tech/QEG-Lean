module

public import Mathlib
public import QEG.PaperVN.SchurExtraction
public import QEG.PaperVN.RelativeForm

/-!
# Paper V: the relative mixing from the vertex norm and the fast gap

* `rel_from_vertex`: `H_{0,Q} ≥ Δ` and `|Wx| ≤ X|x|` give `(Wx)ᵀH_{0,Q}⁻¹(Wx) ≤ Δ(X/Δ)²|x|²`;
* `relative_form_running`: the relative-form bound with the quartic prefactor at the upper envelope
  and the slow moments at the lower envelope (Supp. Thm. `thm:qeguvuniformattraction`(iii));
* `kpShear_eq`, `sCell`: the prefactor of `B_N` is `C_*²/s⁶` with `C_* = 3`, `s = (1 - νb₋)^{1/4}`;
* `master_flow_carrier_vertex`: the RG closure at the carrier point with the relative mixing derived
  from the fast gap, the vertex norm and the fast and slow moments.
-/

open Matrix

@[expose] public section

namespace QEG.PaperVN.SchurExtraction

open QEG.N.Gravity.Sandwich

/-- **Relative mixing from the vertex norm and the fast gap**: if `H_{0,Q} ≥ Δ` and
`|Wx| ≤ X|x|`, then `(Wx)ᵀH_{0,Q}⁻¹(Wx) ≤ Δ (X/Δ)² |x|²`; with `X/Δ ≤ B_N`
(`relative_form_bound`), the relative mixing is at most `B_N`. -/
theorem rel_from_vertex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix n m ℝ) (A₀ : Matrix n n ℝ) (hA₀ : A₀.PosDef) (Δ X B : ℝ) (hΔ : 0 < Δ)
    (hX : 0 ≤ X) (hgap : (A₀ - Δ • (1 : Matrix n n ℝ)).PosSemidef)
    (hW : ∀ x, (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ X ^ 2 * (x ⬝ᵥ x)) (hXB : X / Δ ≤ B) (x : m → ℝ) :
    (W *ᵥ x) ⬝ᵥ (A₀⁻¹ *ᵥ (W *ᵥ x)) ≤ Δ * B ^ 2 * (x ⬝ᵥ x) := by
  have hD : (Δ • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul hΔ
  have h1 := inv_quadratic_antitone hA₀ hD hgap (W *ᵥ x)
  have hinv : (Δ • (1 : Matrix n n ℝ))⁻¹ = Δ⁻¹ • (1 : Matrix n n ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hΔ.ne', one_smul]
  rw [hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hB : X / Δ ≥ 0 := div_nonneg hX hΔ.le
  have h2 : Δ⁻¹ * ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) ≤ Δ⁻¹ * (X ^ 2 * (x ⬝ᵥ x)) :=
    mul_le_mul_of_nonneg_left (hW x) (inv_nonneg.mpr hΔ.le)
  have h3 : Δ⁻¹ * (X ^ 2 * (x ⬝ᵥ x)) = Δ * (X / Δ) ^ 2 * (x ⬝ᵥ x) := by
    field_simp
  have h4 : (X / Δ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hB hXB 2
  have h5 : Δ * (X / Δ) ^ 2 * (x ⬝ᵥ x) ≤ Δ * B ^ 2 * (x ⬝ᵥ x) := by
    apply mul_le_mul_of_nonneg_right _ hxx
    exact mul_le_mul_of_nonneg_left h4 hΔ.le
  linarith

end QEG.PaperVN.SchurExtraction

namespace QEG.PaperVN.RelativeForm

/-- **The relative-form bound at a running step** (Supp. Thm. `thm:qeguvuniformattraction`(iii)):
as `relative_form_bound`, with the quartic prefactor at the upper envelope `γ` and the slow
moments at the lower envelope `γl`. -/
theorem relative_form_running {γ γl C c nN s Δ X m2 m3 m4 a1 a2 Y2 Y3 Y4 : ℝ} (hγ : 0 ≤ γ)
    (hc : 0 < c) (hs : 0 < s) (hs1 : s ≤ 1) (hΔ : s ^ 2 ≤ Δ)
    (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hm2 : 0 ≤ m2 ∧ m2 ≤ Y2 / s ^ 2) (hm3 : 0 ≤ m3 ∧ m3 ≤ Y3 / s ^ 3) (hm4 : m4 ≤ Y4 / s ^ 4)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ QEG.N.Gravity.Mixing.U2 c nN γl)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ Real.sqrt (QEG.N.Gravity.Mixing.U2 c nN γl))
    (hX : X ≤ γ * C ^ 2 * (m4 / 4 + 3 * m2 * a2 / 16 + m3 * a1 / Real.sqrt 8)) :
    X / Δ ≤ QEG.N.Gravity.Mixing.BN (C ^ 2 / s ^ 6) Y2 Y3 Y4 c nN γ γl := by
  set U := QEG.N.Gravity.Mixing.U2 c nN γl
  have hU0 : 0 ≤ U := by unfold U QEG.N.Gravity.Mixing.U2; positivity
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hBN : QEG.N.Gravity.Mixing.BN (C ^ 2 / s ^ 6) Y2 Y3 Y4 c nN γ γl
      = γ * C ^ 2 * (Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8) / s ^ 6 := by
    unfold QEG.N.Gravity.Mixing.BN; simp only [Nat.cast_ofNat]; ring
  rw [hBN]
  have hBr : 0 ≤ Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8 := by positivity
  -- the bracket with the fast and slow moments, divided by the gap
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have k4 : m4 / 4 ≤ Y4 / 4 / s ^ 4 := by
    rw [show Y4 / 4 / s ^ 4 = Y4 / s ^ 4 / 4 by ring]; linarith
  have k2 : 3 * m2 * a2 / 16 ≤ 3 * Y2 * U / 16 / s ^ 2 := by
    have := mul_le_mul hm2.2 ha2.2 ha2.1 (by positivity)
    calc 3 * m2 * a2 / 16 ≤ 3 * (Y2 / s ^ 2 * U) / 16 := by nlinarith
      _ = _ := by ring
  have k3 : m3 * a1 / Real.sqrt 8 ≤ Y3 * Real.sqrt U / Real.sqrt 8 / s ^ 3 := by
    have := mul_le_mul hm3.2 ha1.2 ha1.1 (by positivity)
    calc m3 * a1 / Real.sqrt 8 ≤ Y3 / s ^ 3 * Real.sqrt U / Real.sqrt 8 := by gcongr
      _ = _ := by ring
  -- all three are below the bracket over s⁴
  have hs4 : 0 < s ^ 4 := by positivity
  have k2' : 3 * Y2 * U / 16 / s ^ 2 ≤ 3 * Y2 * U / 16 / s ^ 4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have k3' : Y3 * Real.sqrt U / Real.sqrt 8 / s ^ 3 ≤ Y3 * Real.sqrt U / Real.sqrt 8 / s ^ 4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [pow_le_one₀ hs.le hs1 (n := 3), pow_pos hs 3]
  have hbr : m4 / 4 + 3 * m2 * a2 / 16 + m3 * a1 / Real.sqrt 8
      ≤ (Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8) / s ^ 4 := by
    rw [add_div, add_div]; linarith
  have hXb : X ≤ γ * C ^ 2 * ((Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8) / s ^ 4) :=
    hX.trans (by gcongr)
  set M := γ * C ^ 2 * (Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8)
  have hM0 : 0 ≤ M := by positivity
  have hXM : X ≤ M / s ^ 4 := by simpa [M, mul_div_assoc] using hXb
  rcases le_or_gt X 0 with hX0 | hX0
  · exact (div_nonpos_of_nonpos_of_nonneg hX0 hΔ0.le).trans (by positivity)
  · calc X / Δ ≤ X / s ^ 2 := div_le_div_of_nonneg_left hX0.le (by positivity) hΔ
      _ ≤ M / s ^ 4 / s ^ 2 := by gcongr
      _ = M / s ^ 6 := by rw [div_div]; ring_nf

end QEG.PaperVN.RelativeForm

namespace QEG.PaperVN.ShearCell

/-- The prefactor of `B_N` at the shear cell value is `C_*²/s⁶` with `C_* = 3` and
`s = (1 - νb₋)^{1/4}`. -/
theorem kpShear_eq (z0 : ℝ) (hx : max (-z0) 0 < 1) :
    kpShear z0 = 3 ^ 2 / ((1 - max (-z0) 0) ^ ((1 : ℝ) / 4)) ^ 6 := by
  unfold kpShear
  have h0 : 0 ≤ 1 - max (-z0) 0 := by linarith
  have : ((1 - max (-z0) 0) ^ ((1 : ℝ) / 4)) ^ (6 : ℕ) = (1 - max (-z0) 0) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [this]; norm_num

/-- `s = (1 - νb₋)^{1/4}` at the shear cell value. -/
noncomputable def sCell (z0 : ℝ) : ℝ := (1 - max (-z0) 0) ^ ((1 : ℝ) / 4)

end QEG.PaperVN.ShearCell

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.N.Gravity.QuarticBeta QEG.PaperVN.LadderRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.SchurExtraction

/-- **The RG closure at the carrier point with the relative mixing derived**: as
`master_flow_carrier_complete`, with the operator-level relative mixing obtained from the fast gap
`H_{0,Q} ≥ Δ ≥ s²` and the vertex norm `|Wx| ≤ X|x|`, where `X` is bounded by the quartic prefactor
at the upper envelope times the fast moments (`≤ Y_k/s^k`) and the slow window moments (`≤ U₂`)
(`rel_from_vertex`, `relative_form_running`, Supp. Thm. `thm:qeguvrelativederivation`). -/
theorem master_flow_carrier_vertex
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
    (hgap : ∀ n, (A₀ n - Δ • (1 : Matrix nf nf ℝ)).PosSemidef) (hΔ : (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2 ≤ Δ)
    (X : ℕ → ℝ) (hX0 : ∀ n, 0 ≤ X n)
    (hWX : ∀ n x, (W n *ᵥ x) ⬝ᵥ (W n *ᵥ x) ≤ X n ^ 2 * (x ⬝ᵥ x))
    (m2 m3 m4 a1 a2 : ℕ → ℝ)
    (hm2 : ∀ n, 0 ≤ m2 n ∧ m2 n ≤ (1 / 2) * Real.sqrt (42 * 44) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2)
    (hm3 : ∀ n, 0 ≤ m3 n ∧ m3 n ≤ Real.sqrt (42 * 44 * 46 / 8) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 3)
    (hm4 : ∀ n, 0 ≤ m4 n ∧ m4 n ≤ (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 4)
    (ha2 : ∀ n, 0 ≤ a2 n ∧ a2 n ≤ QEG.N.Gravity.Mixing.U2 1 64
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n))
    (ha1 : ∀ n, 0 ≤ a1 n ∧ a1 n ≤ Real.sqrt (QEG.N.Gravity.Mixing.U2 1 64
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n)))
    (hXm : ∀ n, X n ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n * 3 ^ 2 *
      (m4 n / 4 + 3 * m2 n * a2 n / 16 + m3 n * a1 n / Real.sqrt 8))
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
  have hx1 : max (-yS 0) 0 < 1 := max_lt (by linarith [neg_abs_le (yS 0)]) (by norm_num)
  have hpos : 0 < 1 - max (-yS 0) 0 := by linarith
  have hs0 : 0 < (QEG.PaperVN.ShearCell.sCell (yS 0)) := by unfold QEG.PaperVN.ShearCell.sCell; positivity
  have hs1 : (QEG.PaperVN.ShearCell.sCell (yS 0)) ≤ 1 := by
    unfold QEG.PaperVN.ShearCell.sCell
    exact Real.rpow_le_one hpos.le (by linarith [le_max_right (-yS 0) 0]) (by norm_num)
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hkp := QEG.PaperVN.ShearCell.kpShear_eq (yS 0) hx1
  have hrel : ∀ n x, (W n *ᵥ x) ⬝ᵥ ((A₀ n)⁻¹ *ᵥ (W n *ᵥ x)) ≤
      Δ * BNrun (QEG.PaperVN.ShearCell.kpShear (yS 0)) (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2 * (x ⬝ᵥ x) := by
    intro n x
    set B := BNrun (QEG.PaperVN.ShearCell.kpShear (yS 0)) (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) with hBdef
    have hXB : X n / Δ ≤ |B| := by
      rcases le_or_gt 0 (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n) with hgu | hgu
      · have := QEG.PaperVN.RelativeForm.relative_form_running (C := 3) hgu one_pos hs0 hs1 hΔ
          (by positivity) (by positivity) (by positivity) (hm2 n) (hm3 n) (hm4 n).2 (ha2 n)
          (ha1 n) (hXm n)
        have hBe : B = QEG.N.Gravity.Mixing.BN (3 ^ 2 / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 6) ((1 / 2) * Real.sqrt (42 * 44))
            (Real.sqrt (42 * 44 * 46 / 8)) ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64
            (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
            (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) := by
          rw [hBdef]; unfold BNrun; rw [hkp]; rfl
        rw [hBe]; exact this.trans (le_abs_self _)
      · have hbr : 0 ≤ m4 n / 4 + 3 * m2 n * a2 n / 16 + m3 n * a1 n / Real.sqrt 8 := by
          have := (hm4 n).1; have := (hm2 n).1; have := (ha2 n).1; have := (hm3 n).1
          have := (ha1 n).1; positivity
        have hX : X n ≤ 0 := (hXm n).trans (by nlinarith)
        exact (div_nonpos_of_nonpos_of_nonneg hX hΔ0.le).trans (abs_nonneg _)
    have := QEG.PaperVN.SchurExtraction.rel_from_vertex (W n) (A₀ n) (hA₀ n) Δ (X n) |B| hΔ0 (hX0 n)
      (hgap n) (hWX n) hXB x
    rwa [sq_abs] at this
  exact master_flow_carrier_complete u hu0 hu1 hu2 κ hκ hκ1 μ μS s hm yS r y hy0 hwin hr hy hlim hzp
    rS hrS hyS MS hMS Pn hP Y hsum hW hflowB R J rk hrk hJdef G hR W A A₀ hA hA₀ hle Δ hrel Ls Ks
    hLs hKs0 hKs hsS Lg Cg hLg hCg hGS

end QEG.PaperVN.Blocking
