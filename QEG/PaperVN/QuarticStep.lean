module

public import Mathlib
public import QEG.PaperVN.BlockBeta
public import QEG.PaperVN.RGInputs

/-!
# Paper V: the step equation of the quartic coordinates from the zero-point energy

* `Lam_swap12`, `Lam_swap23`, `Sym4`, `Lam_sym4`, `chan_pair`, `dLam_sym4`: the chart and the block
  beta are fully symmetric four-leg tensors;
* `Qf`, `pt`, `Qf_pt`, `Qf_even`: the quartic form on the trace–shear plane and the extraction of
  the three coordinates from it;
* `zp`, `step_from_zero_point`: if one block step changes the effective quartic potential by the
  second-order zero-point shift of the fast modes plus a remainder, the coordinates obey the step
  equation `hqstep` of the RG closure (with `block_beta_second_order`);
* `master_flow_carrier_zero_point`: the RG closure at the carrier point with that step.
-/

open Finset

@[expose] public section

namespace QEG.PaperVN.QuarticStep

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.BlockBeta

theorem Lam_swap12 (utt uts uss : ℝ) (a b c d : Fin 6) :
    Lam utt uts uss a b c d = Lam utt uts uss b a c d := by
  have hn : ntr b a c d = ntr a b c d := by unfold ntr; omega
  have hs : S3 b a c d = S3 a b c d := by
    unfold S3; rw [dl_symm b a]; ring
  unfold Lam; rw [hn, hs]

theorem Lam_swap23 (utt uts uss : ℝ) (a b c d : Fin 6) :
    Lam utt uts uss a b c d = Lam utt uts uss a c b d := by
  have hn : ntr a c b d = ntr a b c d := by unfold ntr; omega
  have hs : S3 a c b d = S3 a b c d := by
    unfold S3; rw [dl_symm c b]; ring
  unfold Lam; rw [hn, hs]

/-- A fully symmetric four-leg tensor. -/
structure Sym4 (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) : Prop where
  s12 : ∀ a b c d, T a b c d = T b a c d
  s23 : ∀ a b c d, T a b c d = T a c b d
  s34 : ∀ a b c d, T a b c d = T a b d c

theorem Lam_sym4 (utt uts uss : ℝ) : Sym4 (Lam utt uts uss) :=
  ⟨Lam_swap12 utt uts uss, Lam_swap23 utt uts uss, Lam_swap34 utt uts uss⟩

theorem chan_pair (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (J : Fin 6 → Fin 6 → ℝ)
    (hL : ∀ a b c d, L a b c d = L c d a b) (a b c d : Fin 6) :
    chan L J a b c d = chan L J c d a b := by
  unfold chan
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [hL a b e f, hL e f c d]; ring

/-- **The block beta is a symmetric tensor**: for a symmetric chart, `δΛ` is symmetric. -/
theorem dLam_sym4 (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (J : Fin 6 → Fin 6 → ℝ) (hL : Sym4 L)
    (hP : ∀ a b c d, L a b c d = L c d a b) : Sym4 (dLam L J) := by
  have c12 : ∀ a b c d, chan L J a b c d = chan L J b a c d := fun a b c d => by
    unfold chan; simp_rw [hL.s12 a b]
  have c34 : ∀ a b c d, chan L J a b c d = chan L J a b d c := fun a b c d => by
    unfold chan; simp_rw [hL.s34 _ _ c d]
  have cp := chan_pair L J hP
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
  · unfold dLam
    rw [c12 b a c d, cp b c a d, cp b d a c]; ring
  · unfold dLam
    rw [c34 a d c b]; ring
  · unfold dLam
    rw [c34 a b d c]; ring

/-- The quartic form of a four-leg tensor. -/
def Qf (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (X : Fin 6 → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, T a b c d * X a * X b * X c * X d

/-- A retained field with trace component `x` and one shear component `y`. -/
def pt (x y : ℝ) : Fin 6 → ℝ := ![x, y, 0, 0, 0, 0]

theorem sum6 (x y : ℝ) (F : Fin 6 → ℝ) : ∑ a, pt x y a * F a = x * F 0 + y * F 1 := by
  simp [Fin.sum_univ_six, pt]

/-- **The quartic form on the trace–shear plane** of a symmetric tensor. -/
theorem Qf_pt (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (hT : Sym4 T) (x y : ℝ) :
    Qf T (pt x y) = T 0 0 0 0 * x ^ 4 + 4 * T 0 0 0 1 * x ^ 3 * y + 6 * T 0 0 1 1 * x ^ 2 * y ^ 2 +
      4 * T 0 1 1 1 * x * y ^ 3 + T 1 1 1 1 * y ^ 4 := by
  have h : Qf T (pt x y) =
      ∑ a, pt x y a * ∑ b, pt x y b * ∑ c, pt x y c * ∑ d, pt x y d * T a b c d := by
    unfold Qf
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [h]
  simp only [sum6]
  have e1 : T 0 0 1 0 = T 0 0 0 1 := (hT.s34 0 0 0 1).symm
  have e2 : T 0 1 0 0 = T 0 0 0 1 := by rw [← e1]; exact (hT.s23 0 0 1 0).symm
  have e3 : T 1 0 0 0 = T 0 0 0 1 := by rw [← e2]; exact (hT.s12 0 1 0 0).symm
  have f1 : T 0 1 0 1 = T 0 0 1 1 := (hT.s23 0 0 1 1).symm
  have f2 : T 0 1 1 0 = T 0 0 1 1 := by rw [← f1]; exact (hT.s34 0 1 0 1).symm
  have f3 : T 1 0 0 1 = T 0 0 1 1 := by rw [← f1]; exact (hT.s12 0 1 0 1).symm
  have f4 : T 1 0 1 0 = T 0 0 1 1 := by rw [← f2]; exact (hT.s12 0 1 1 0).symm
  have f5 : T 1 1 0 0 = T 0 0 1 1 := by rw [← f4]; exact (hT.s23 1 0 1 0).symm
  have g1 : T 1 0 1 1 = T 0 1 1 1 := (hT.s12 0 1 1 1).symm
  have g2 : T 1 1 0 1 = T 0 1 1 1 := by rw [← g1]; exact (hT.s23 1 0 1 1).symm
  have g3 : T 1 1 1 0 = T 0 1 1 1 := by rw [← g2]; exact (hT.s34 1 1 0 1).symm
  rw [e1, e2, e3, f1, f2, f3, f4, f5, g1, g2, g3]
  ring

/-- Even part of the quartic form on the plane: `Q(1,1) + Q(1,-1) = 2(T₀₀₀₀ + 6T₀₀₁₁ + T₁₁₁₁)`. -/
theorem Qf_even (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (hT : Sym4 T) :
    Qf T (pt 1 0) = T 0 0 0 0 ∧ Qf T (pt 0 1) = T 1 1 1 1 ∧
      Qf T (pt 1 1) + Qf T (pt 1 (-1)) = 2 * (T 0 0 0 0 + 6 * T 0 0 1 1 + T 1 1 1 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Qf_pt T hT] <;> ring

/-- The second-order zero-point shift of the fast modes at frozen retained field `X`, in the coordinates of
the next step: the block-level shift `-(1/8) Σ G²/(ω_iω_j(ω_i+ω_j))` times the engineering factor `8` of a
quartic coordinate. -/
noncomputable def zp (utt uts uss μτ μS : ℝ) (X : Fin 6 → ℝ) : ℝ :=
  8 * (-(1 / 8) * ∑ i, ∑ j, Gfast (Lam utt uts uss) X i j ^ 2 /
    (fastFreq μτ μS i * fastFreq μτ μS j * (fastFreq μτ μS i + fastFreq μτ μS j)))

/-- **The step equation of the quartic coordinates, derived** (`hqstep` of the RG closure): if one
block step changes the effective quartic potential `(1/24)Q(Λ)` by the second-order zero-point shift
of the fast modes plus a remainder in the chart, then the coordinates obey
`u'_ττ = u_ττ + δΛ₀₀₀₀/6 + ρ_ττ`, `u'_τS = u_τS + δΛ₀₀₁₁ + ρ_τS`, `u'_SS = u_SS + δΛ₁₁₁₁/6 + ρ_SS`
(`block_beta_second_order`, `Qf_even`). -/
theorem step_from_zero_point (u0 u1 u2 v0 v1 v2 r0 r1 r2 μτ μS : ℝ)
    (h : ∀ X, 1 / 24 * Qf (Lam v0 v1 v2) X =
      1 / 24 * Qf (Lam u0 u1 u2) X + zp u0 u1 u2 μτ μS X + 1 / 24 * Qf (Lam r0 r1 r2) X) :
    v0 = u0 + dLam (Lam u0 u1 u2) (shellJ μτ μS) 0 0 0 0 / 6 + r0 ∧
    v1 = u1 + dLam (Lam u0 u1 u2) (shellJ μτ μS) 0 0 1 1 + r1 ∧
    v2 = u2 + dLam (Lam u0 u1 u2) (shellJ μτ μS) 1 1 1 1 / 6 + r2 := by
  have hz : ∀ X, zp u0 u1 u2 μτ μS X = 1 / 24 * Qf (dLam (Lam u0 u1 u2) (shellJ μτ μS)) X :=
    fun X => block_beta_second_order u0 u1 u2 μτ μS X
  have hD : Sym4 (dLam (Lam u0 u1 u2) (shellJ μτ μS)) :=
    dLam_sym4 _ _ (Lam_sym4 u0 u1 u2) (Lam_pair_symm u0 u1 u2)
  obtain ⟨a1, a2, a3⟩ := Qf_even _ (Lam_sym4 v0 v1 v2)
  obtain ⟨b1, b2, b3⟩ := Qf_even _ (Lam_sym4 u0 u1 u2)
  obtain ⟨c1, c2, c3⟩ := Qf_even _ hD
  obtain ⟨d1, d2, d3⟩ := Qf_even _ (Lam_sym4 r0 r1 r2)
  obtain ⟨cv1, cv2, cv3⟩ := chart_values v0 v1 v2
  obtain ⟨cu1, cu2, cu3⟩ := chart_values u0 u1 u2
  obtain ⟨cr1, cr2, cr3⟩ := chart_values r0 r1 r2
  have h10 := h (pt 1 0); have h01 := h (pt 0 1)
  have h11 := h (pt 1 1); have h1m := h (pt 1 (-1))
  rw [hz] at h10 h01 h11 h1m
  rw [a1, b1, c1, d1, cv1, cu1, cr1] at h10
  rw [a2, b2, c2, d2, cv3, cu3, cr3] at h01
  refine ⟨by linarith, by linarith, by linarith⟩

end QEG.PaperVN.QuarticStep

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.PaperVN.Feshbach QEG.N.Gravity.Feshbach QEG.N.Gravity.QuarticBeta

/-- **The RG closure at the carrier point with the quartic step derived from the zero-point
energy**: `master_flow_carrier_derived` with the step equation `hqstep` replaced by the block step
itself: the effective quartic potential `(1/24)Q(Λ)` changes by the second-order zero-point shift
of the fast modes (`zp`) plus the Feshbach remainder in the chart (`step_from_zero_point`). -/
theorem master_flow_carrier_zero_point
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
    (hzp : ∀ n X, 1 / 24 * QEG.PaperVN.QuarticStep.Qf (Lam (u 0 (n + 1)) (u 1 (n + 1)) (u 2 (n + 1))) X =
      1 / 24 * QEG.PaperVN.QuarticStep.Qf (Lam (u 0 n) (u 1 n) (u 2 n)) X +
        QEG.PaperVN.QuarticStep.zp (u 0 n) (u 1 n) (u 2 n) (μ n) (μS n) X +
        1 / 24 * QEG.PaperVN.QuarticStep.Qf (Lam (ρ 0 n) (ρ 1 n) (ρ 2 n)) X)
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
  have hqstep := fun n => QEG.PaperVN.QuarticStep.step_from_zero_point _ _ _ _ _ _ _ _ _ _ _ (hzp n)
  exact master_flow_carrier_derived u ρ hu0 hu1 hu2 κ hκ hκ1 μ μS s hm yS r y hy0 hwin hr hy hlim
    L b g v c K hK0 hK hL β γc hβ hγc hβγ hgv hb hc hρF hqstep Kp hKp0 hKp Pn hP Y hsum hW hflowB hs
    R J rk hrk hJdef G hR C hC hG

end QEG.PaperVN.Blocking
