module

public import Mathlib
public import QEG.PaperV.FastGap
public import QEG.PaperVN.FastSector

/-!
# Paper V: the operator inputs of the RG closure made explicit

* `fast_block_gap`: on the excited occupation states of the fast oscillators (frequencies `≥ Δ`,
  quartic compression `≥ 0`) the fast block obeys `H_{0,Q} ≥ Δ` and `H_{0,Q} > 0`
  (Supp. Prop. `qeguvconcretekineticgap`, through `eliminated_gap`);
* `extraction_norm_sym`: a linear reading `Σ c_{ij}(S_{ij} + S_{ji})/2` of the Schur matrix has
  extraction norm at most `Σ|c_{ij}|` (the finite coefficient-extraction norm `𝔎_N` of
  Supp. Def. `def:qeguvsmallcell`);
* `master_flow_carrier_operator`: the RG closure at the carrier point with the fast gap, the
  extraction norms and the shear domain (bounded orbit in `[-1/4, 1/4]`, Supp. Prop.
  `prop:qeguvpoleconditions`) derived, on top of `master_flow_carrier_L2`.
-/

open Matrix MeasureTheory

@[expose] public section

namespace QEG.PaperVN.FastSector

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The fast gap on the occupation basis** (Supp. Prop. `qeguvconcretekineticgap`,
`eliminated_gap`): if the fast block on the excited occupation states is diagonal with entries
`Σ_k ω_k n_{ik} + V_i`, `n_i ≠ 0`, `V_i ≥ 0`, every frequency `ω_k ≥ Δ > 0`, then
`H_{0,Q} ≥ Δ` and `H_{0,Q} > 0`. -/
theorem fast_block_gap {nf κs : Type*} [Fintype nf] [DecidableEq nf] [Fintype κs]
    (ω : κs → ℝ) (occ : nf → κs → ℕ) (Vq : nf → ℝ) (Δ : ℝ) (hΔ : 0 < Δ)
    (hω : ∀ k, Δ ≤ ω k) (hocc : ∀ i, occ i ≠ 0) (hV : ∀ i, 0 ≤ Vq i) :
    (diagonal (fun i => ∑ k, ω k * occ i k + Vq i) - Δ • (1 : Matrix nf nf ℝ)).PosSemidef ∧
      (diagonal (fun i => ∑ k, ω k * occ i k + Vq i)).PosDef := by
  have hE : ∀ i, Δ ≤ ∑ k, ω k * occ i k + Vq i := fun i =>
    QEG.PaperV.eliminated_gap ω hΔ.le hω (occ i) (hocc i) (hV i)
  constructor
  · have : diagonal (fun i => ∑ k, ω k * occ i k + Vq i) - Δ • (1 : Matrix nf nf ℝ) =
        diagonal (fun i => ∑ k, ω k * occ i k + Vq i - Δ) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [diagonal]
      · simp [diagonal, h]
    rw [this, posSemidef_diagonal_iff]
    exact fun i => by linarith [hE i]
  · rw [posDef_diagonal_iff]; exact fun i => by linarith [hE i]

/-- **Finite extraction norm of a coefficient reading**: a linear reading of the symmetric part
`L S = Σ c_{ij}(S_{ij} + S_{ji})/2` has extraction norm at most `Σ|c_{ij}|`. -/
theorem quad_single (S : Matrix m m ℝ) (i j : m) (t : ℝ) :
    (Pi.single i 1 + t • Pi.single j 1 : m → ℝ) ⬝ᵥ (S *ᵥ (Pi.single i 1 + t • Pi.single j 1)) =
      S i i + t * (S i j + S j i) + t ^ 2 * S j j := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, mulVec_single_one, single_one_dotProduct, smul_eq_mul]
  simp [Matrix.col, transpose_apply]
  ring

/-- **Finite extraction norm of a coefficient reading**: a linear reading of the symmetric part
`L S = Σ c_{ij}(S_{ij} + S_{ji})/2` has extraction norm at most `Σ|c_{ij}|`. -/
theorem extraction_norm_sym [Nonempty m] (c : m → m → ℝ) (K : ℝ)
    (hK : ∑ i, ∑ j, |c i j| ≤ K) :
    QEG.PaperVN.SchurExtraction.ExtractionNorm
      (fun S : Matrix m m ℝ => ∑ i, ∑ j, c i j * ((S i j + S j i) / 2)) K := by
  intro S M hS
  have hss : ∀ i : m, (Pi.single i 1 : m → ℝ) ⬝ᵥ (Pi.single i 1) = 1 := fun i => by simp
  have hM0 : 0 ≤ M := by
    obtain ⟨i⟩ := ‹Nonempty m›
    have := hS (Pi.single i 1); rw [hss] at this; linarith [this.1, this.2]
  have hsym : ∀ i j, |(S i j + S j i) / 2| ≤ M := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have := hS (Pi.single i 1)
      have e := quad_single S i i 0
      simp only [zero_smul, add_zero, zero_mul, zero_add, sq, mul_zero] at e
      rw [hss, e] at this
      rw [show (S i i + S i i) / 2 = S i i by ring, abs_of_nonneg this.1]; linarith [this.2]
    · have hn : ∀ t : ℝ, (Pi.single i 1 + t • Pi.single j 1 : m → ℝ) ⬝ᵥ
          (Pi.single i 1 + t • Pi.single j 1) = 1 + t ^ 2 := fun t => by
        simp [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, hij, Ne.symm hij,
          Pi.single_apply]; ring
      have hp := hS (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
      have hm := hS (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
      rw [quad_single, hn] at hp hm
      rw [abs_le]; constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]
  calc ‖∑ i, ∑ j, c i j * ((S i j + S j i) / 2)‖ ≤ ∑ i, ∑ j, |c i j| * M := by
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsym i j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |c i j|) * M := by rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    _ ≤ K * M := mul_le_mul_of_nonneg_right hK hM0

end QEG.PaperVN.FastSector

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.N.Gravity.QuarticBeta QEG.PaperVN.LadderRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.SchurExtraction

/-- **The RG closure at the carrier point, operator inputs explicit**: as
`master_flow_carrier_L2`, with the fast block `H_{0,Q}` diagonal on the excited occupation states
of the fast oscillators (frequencies `≥ Δ`, quartic compression `≥ 0`), so the fast gap and
`H_{0,Q} > 0` are derived (`fast_block_gap`); the extraction maps are linear readings of the
symmetric part with coefficient sums `≤ 𝔎`, `≤ C`, so their extraction norms are derived
(`extraction_norm_sym`); and the shear orbit is the bounded orbit in `[-1/4, 1/4]` of the pole
conditions, so its domain is derived. -/
theorem master_flow_carrier_operator
    (u : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hS14 : ∀ n, |yS n| ≤ 1 / 4) (hr : ∀ n, |r n| ≤ 1)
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
    (hle : ∀ n, (A n - A₀ n).PosSemidef) (Δ : ℝ)
    {κs : Type*} [Fintype κs] (ω : ℕ → κs → ℝ) (occ : ℕ → nf → κs → ℕ) (Vq : ℕ → nf → ℝ)
    (hA₀def : ∀ n, A₀ n = diagonal (fun i => ∑ k, ω n k * occ n i k + Vq n i))
    (hω : ∀ n k, Δ ≤ ω n k) (hocc : ∀ n i, occ n i ≠ 0) (hVq : ∀ n i, 0 ≤ Vq n i) (hΔ : (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2 ≤ Δ)
    (Pr : ℕ → Measure (Fin 6 → ℝ)) [hPr : ∀ n, IsFiniteMeasure (Pr n)]
    (hYm : ∀ n, Measurable (Y n))
    (hY2 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 2) (Pn n))
    (hY3 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 3) (Pn n))
    (hY4 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 4) (Pn n))
    (hm2 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 2 ∂(Pn n)) ≤
      (1 / 2) * Real.sqrt (42 * 44) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2)
    (hm3 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 3 ∂(Pn n)) ≤
      Real.sqrt (42 * 44 * 46 / 8) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 3)
    (hm4 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 4 ∂(Pn n)) ≤
      (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 4)
    (V : ℕ → (Fin 6 → ℝ) × Ω → ℝ) (hVm : ∀ n, Measurable (V n))
    (hV : ∀ n p, |V n p| ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n / 4 * 9 *
      FastSector.vbound p.1 (Y n p.2))
    (f : ℕ → nf → (Fin 6 → ℝ) × Ω → ℝ) (hfm : ∀ n i, Measurable (f n i))
    (hfi : ∀ n i k, Integrable (fun p => f n i p * f n k p) ((Pr n).prod (Pn n)))
    (hfo : ∀ n i k, ∫ p, f n i p * f n k p ∂((Pr n).prod (Pn n)) = if i = k then 1 else 0)
    [DecidableEq m] (g : ℕ → m → (Fin 6 → ℝ) → ℝ) (hgm : ∀ n j, Measurable (g n j))
    (hg0 : ∀ n j k, Integrable (fun u => g n j u * g n k u * 1) (Pr n))
    (hg1 : ∀ n j k, Integrable (fun u => g n j u * g n k u * (u ⬝ᵥ u)) (Pr n))
    (hg2 : ∀ n j k, Integrable (fun u => g n j u * g n k u * (u ⬝ᵥ u) ^ 2) (Pr n))
    (hgo : ∀ n j k, ∫ u, g n j u * g n k u ∂(Pr n) = if j = k then 1 else 0)
    (hWdef : ∀ n, W n = FastSector.Wmix ((Pr n).prod (Pn n)) (f n) (g n) (V n))
    (ν lam b : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 ≤ b n)
    (hwin8 : ∀ n, 8 * ν n * b n ^ 2 ≤ lam n * 1 ^ 2)
    (Q : ℕ → (Fin 6 → ℝ) → ℝ) (hQ : ∀ n u, 1 * (u ⬝ᵥ u) ≤ Q n u)
    (hgQ : ∀ n j k, Integrable (fun u => g n j u * g n k u * Q n u ^ 2) (Pr n))
    (hE : ∀ n x, ∫ u, FastSector.Gx (g n) x u ^ 2 *
      (ν n * lam n * Q n u ^ 2 / (4 * 8) - ν n * b n / 2 * (u ⬝ᵥ u)) ∂(Pr n) ≤
        (0 + 1 / 2) * ∫ u, FastSector.Gx (g n) x u ^ 2 ∂(Pr n))
    (hγ4 : ∀ n, 0 ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n →
      0 < QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n ∧
        QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n ≤ ν n * lam n)
    [Nonempty m] (Ls : ℕ → Matrix m m ℝ → ℝ) (Ks : ℝ) (cs : ℕ → m → m → ℝ)
    (hLsdef : ∀ n S, Ls n S = ∑ i, ∑ j, cs n i j * ((S i j + S j i) / 2))
    (hcs : ∀ n, ∑ i, ∑ j, |cs n i j| ≤ Ks)
    (hKs0 : 0 ≤ Ks * Δ) (hKs : Ks * Δ ≤ 1e30)
    (hsS : ∀ n, s n = -Ls n ((W n)ᵀ * (A n)⁻¹ * W n))
    (Lg : ℕ → Matrix m m ℝ → (ι → ℝ)) (Cg : ℝ) (cg : ℕ → ι → m → m → ℝ)
    (hLgdef : ∀ n S k, Lg n S k = ∑ i, ∑ j, cg n k i j * ((S i j + S j i) / 2))
    (hcg : ∀ n k, ∑ i, ∑ j, |cg n k i j| ≤ Cg)
    (hCg : 0 ≤ Cg * Δ) (hGS : ∀ n, G n = Lg n ((W n)ᵀ * (A n)⁻¹ * W n)) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun (QEG.PaperVN.ShearCell.kpShear (yS 0)) (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * (Cg * Δ) *
        QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0 ^ 2)  := by
  classical
  have hMS : ∀ n, |yS n| ≤ 1 / 4 := hS14
  have hwinS : ∀ n, -(1 / 2) ≤ yS n := fun n => by linarith [neg_abs_le (yS n), hS14 n]
  have hg8 : ∀ k, |QEG.PaperVN.ShearCell.tadShear κ (y k) (yS k) + rS k| ≤ 8 := by
    intro k
    have hγ1 : QEG.N.Principle.gammaQEG ≤ 1 := by linarith [QEG.N.Principle.gammaQEG_window.2]
    have hy00 : 0 ≤ y 0 := by rw [hy0]; exact (hm 0).1
    have htd := trace_domain κ QEG.N.Principle.gammaQEG hκ QEG.N.Principle.gammaQEG_pos hγ1 y yS r
      hy00 hr hy k
    have h1 := QEG.PaperVN.ShearCell.tadShear_bound hκ hκ1 (show -(1 / 2) ≤ y k by linarith) (hwinS k)
    have h2 := hrS k
    have h3 := abs_add_le (QEG.PaperVN.ShearCell.tadShear κ (y k) (yS k)) (rS k)
    linarith
  have hx := QEG.PaperVN.ShearCell.shear_compensation yS _ (1 / 4) hg8 hyS hMS
  have hx1 : max (-yS 0) 0 < 1 := max_lt (by linarith [neg_abs_le (yS 0)]) (by norm_num)
  have hpos : 0 < 1 - max (-yS 0) 0 := by linarith
  have hs0 : 0 < QEG.PaperVN.ShearCell.sCell (yS 0) := by
    unfold QEG.PaperVN.ShearCell.sCell; positivity
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hgapA := fun n => FastSector.fast_block_gap (ω n) (occ n) (Vq n) Δ hΔ0 (hω n) (hocc n) (hVq n)
  have hA₀ : ∀ n, (A₀ n).PosDef := fun n => by rw [hA₀def n]; exact (hgapA n).2
  have hgap : ∀ n, (A₀ n - Δ • (1 : Matrix nf nf ℝ)).PosSemidef := fun n => by
    rw [hA₀def n]; exact (hgapA n).1
  have hLs : ∀ n, ExtractionNorm (Ls n) Ks := fun n => by
    have h := FastSector.extraction_norm_sym (cs n) Ks (hcs n)
    have e : Ls n = fun S : Matrix m m ℝ => ∑ i, ∑ j, cs n i j * ((S i j + S j i) / 2) :=
      funext (hLsdef n)
    rw [e]; exact h
  have hCg0 : 0 ≤ Cg := by
    by_contra h; push Not at h; nlinarith
  have hLg : ∀ n, ExtractionNorm (Lg n) Cg := fun n => by
    intro S M hS
    have hM0 : 0 ≤ M := by
      obtain ⟨i⟩ := ‹Nonempty m›
      have := hS (Pi.single i 1)
      have h1 : (Pi.single i 1 : m → ℝ) ⬝ᵥ (Pi.single i 1) = 1 := by simp
      rw [h1] at this; linarith [this.1, this.2]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCg0 hM0)).2 fun k => ?_
    have h := FastSector.extraction_norm_sym (cg n k) Cg (hcg n k) S M hS
    rw [hLgdef n S k]; exact h
  exact master_flow_carrier_L2 u hu0 hu1 hu2 κ hκ hκ1 μ μS s hm yS r y hy0 hwinS hr hy hlim hzp
    rS hrS hyS (1 / 4) hMS Pn hP Y hsum hW hflowB R J rk hrk hJdef G hR W A A₀ hA hA₀ hle Δ hgap hΔ
    Pr hYm hY2 hY3 hY4 hm2 hm3 hm4 V hVm hV f hfm hfi hfo g hgm hg0 hg1 hg2 hgo hWdef ν lam b hν
    hlam hb hwin8 Q hQ hgQ hE hγ4 Ls Ks hLs hKs0 hKs hsS Lg Cg hLg hCg hGS

end QEG.PaperVN.Blocking
