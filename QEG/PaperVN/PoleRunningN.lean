module

public import Mathlib
public import QEG.PaperVN.PoleFiniteN
public import QEG.PaperVN.QuarticWindowN

/-!
# Paper V v67, Supp. Prop. S1.30 with the first-order parts at the running quartic

The cell flow of `PoleFiniteN` with the first-order parts of Eq. (qeguvrunningsources): with the
quartic factors `(a_n, b_n, c_n) = (u_ττ,n/9γ₄, u_τS,n/6γ₄, u_SS,n/γ₄)` of step `n`,
`f⁽¹⁾_τ = 27a v_τ + 15b v_S`, `f⁽¹⁾_S = 3b v_τ + 7c v_S` (`srcTr`, `srcSr`; on the initial ray
`a = b = c = 1` they are `srcT`, `srcS`). The factors obey the window of Thm S1.43 (ii):
`1/2 ≤ f ≤ 1 + 10⁻²⁴` and `|f_n − 1| ≤ n·1.1·10⁻⁹²` (`FactorWin`). The statements of `PoleFiniteN`
hold with the same printed values.
-/

@[expose] public section

open Real Finset

namespace QEG.PaperVN.PoleRunning

open QEG.UnifN QEG.Unification.Chain QEG.PaperVN.PoleFinite QEG.N.Gravity

/-- the running first-order parts -/
noncomputable def srcTr (a b c x y : ℝ) : ℝ :=
  27 * a * CanonicalStep.fastVar x + 15 * b * CanonicalStep.fastVar y
noncomputable def srcSr (a b c x y : ℝ) : ℝ :=
  3 * b * CanonicalStep.fastVar x + 7 * c * CanonicalStep.fastVar y

theorem srcTr_one (x y : ℝ) : srcTr 1 1 1 x y = srcT x y := by unfold srcTr srcT; ring
theorem srcSr_one (x y : ℝ) : srcSr 1 1 1 x y = srcS x y := by unfold srcSr srcS; ring

/-- the window of one factor -/
def Wf (a : ℝ) : Prop := 1 / 2 ≤ a ∧ a ≤ 1 + 1e-24
def Wf3 (a b c : ℝ) : Prop := Wf a ∧ Wf b ∧ Wf c

/-- **The factor window** of Thm S1.43 (ii) through the scale range. -/
structure FactorWin (fa fb fc : ℕ → ℝ) : Prop where
  w : ∀ n, Wf3 (fa n) (fb n) (fc n)
  near : ∀ n, |fa n - 1| ≤ n * 1.1e-92 ∧ |fb n - 1| ≤ n * 1.1e-92 ∧ |fc n - 1| ≤ n * 1.1e-92

theorem srcTr_dom {a b c x y : ℝ} (h : Wf3 a b c) (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y) :
    0 ≤ srcTr a b c x y ∧ srcTr a b c x y ≤ 16.64 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -⟩ := h
  have p := fastVar_quarter hx; have q := fastVar_quarter hy
  have p0 := (QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < x by linarith)).le
  have q0 := (QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < y by linarith)).le
  unfold srcTr; constructor <;> nlinarith

theorem srcSr_dom {a b c x y : ℝ} (h : Wf3 a b c) (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y) :
    0 < srcSr a b c x y ∧ srcSr a b c x y ≤ 3.97 := by
  obtain ⟨-, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := h
  have p := fastVar_quarter hx; have q := fastVar_quarter hy
  have p0 := QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < x by linarith)
  have q0 := QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < y by linarith)
  unfold srcSr; constructor <;> nlinarith

theorem srcSr_low {a b c x y : ℝ} (h : Wf3 a b c) (hx : -(1 / 4) ≤ x) (hy0 : -(1 / 4) ≤ y) (hy : y ≤ 1 / 4) :
    1.12 ≤ srcSr a b c x y := by
  obtain ⟨-, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := h
  have p0 := QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < x by linarith)
  have q := fastVar_low hy0 hy
  unfold srcSr; nlinarith

theorem srcSr_window {a b c x y : ℝ} (h : Wf3 a b c) (hx : 0 ≤ x) (hy0 : -(1 / 10 ^ 80) ≤ y) (hy : y ≤ 0) :
    1.12 < srcSr a b c x y ∧ srcSr a b c x y ≤ 3.5621 := by
  obtain ⟨-, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := h
  have p := fastVar_le (show -(1 / 10 ^ 80) ≤ x by linarith)
  have q := fastVar_le hy0
  have p0 := QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < x by linarith)
  have q1 := fastVar_low (show -(1 / 4) ≤ y by nlinarith) (by linarith)
  unfold srcSr; constructor <;> nlinarith

theorem srcTr_lip {a b c x y x' y' : ℝ} (h : Wf3 a b c) (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y)
    (hx' : -(1 / 4) ≤ x') (hy' : -(1 / 4) ≤ y') :
    |srcTr a b c x y - srcTr a b c x' y'| ≤ 5.41 * (|x - x'| + |y - y'|) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -⟩ := h
  have l1 := fastVar_lip hx hx'; have l2 := fastVar_lip hy hy'
  have e : srcTr a b c x y - srcTr a b c x' y' = 27 * a * (CanonicalStep.fastVar x - CanonicalStep.fastVar x') +
      15 * b * (CanonicalStep.fastVar y - CanonicalStep.fastVar y') := by unfold srcTr; ring
  rw [e]
  have t := abs_add_le (27 * a * (CanonicalStep.fastVar x - CanonicalStep.fastVar x'))
    (15 * b * (CanonicalStep.fastVar y - CanonicalStep.fastVar y'))
  have q1 : |27 * a * (CanonicalStep.fastVar x - CanonicalStep.fastVar x')| = 27 * a * |CanonicalStep.fastVar x - CanonicalStep.fastVar x'| := by
    rw [abs_mul (27 * a), abs_of_nonneg (show (0 : ℝ) ≤ 27 * a by positivity)]
  have q2 : |15 * b * (CanonicalStep.fastVar y - CanonicalStep.fastVar y')| = 15 * b * |CanonicalStep.fastVar y - CanonicalStep.fastVar y'| := by
    rw [abs_mul (15 * b), abs_of_nonneg (show (0 : ℝ) ≤ 15 * b by positivity)]
  rw [q1, q2] at t
  have u1 := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 27 * a)
  have u2 := mul_le_mul_of_nonneg_left l2 (by positivity : (0 : ℝ) ≤ 15 * b)
  nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y')]

theorem srcSr_lip {a b c x y x' y' : ℝ} (h : Wf3 a b c) (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y)
    (hx' : -(1 / 4) ≤ x') (hy' : -(1 / 4) ≤ y') :
    |srcSr a b c x y - srcSr a b c x' y'| ≤ 5.41 * (|x - x'| + |y - y'|) := by
  obtain ⟨-, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := h
  have l1 := fastVar_lip hx hx'; have l2 := fastVar_lip hy hy'
  have e : srcSr a b c x y - srcSr a b c x' y' = 3 * b * (CanonicalStep.fastVar x - CanonicalStep.fastVar x') +
      7 * c * (CanonicalStep.fastVar y - CanonicalStep.fastVar y') := by unfold srcSr; ring
  rw [e]
  have t := abs_add_le (3 * b * (CanonicalStep.fastVar x - CanonicalStep.fastVar x'))
    (7 * c * (CanonicalStep.fastVar y - CanonicalStep.fastVar y'))
  have q1 : |3 * b * (CanonicalStep.fastVar x - CanonicalStep.fastVar x')| = 3 * b * |CanonicalStep.fastVar x - CanonicalStep.fastVar x'| := by
    rw [abs_mul (3 * b), abs_of_nonneg (show (0 : ℝ) ≤ 3 * b by positivity)]
  have q2 : |7 * c * (CanonicalStep.fastVar y - CanonicalStep.fastVar y')| = 7 * c * |CanonicalStep.fastVar y - CanonicalStep.fastVar y'| := by
    rw [abs_mul (7 * c), abs_of_nonneg (show (0 : ℝ) ≤ 7 * c by positivity)]
  rw [q1, q2] at t
  have u1 := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 3 * b)
  have u2 := mul_le_mul_of_nonneg_left l2 (by positivity : (0 : ℝ) ≤ 7 * c)
  nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y')]

variable {fa fb fc : ℕ → ℝ} (FW : FactorWin fa fb fc)
include FW

structure CellFlowR (γ : ℝ) (N : ℕ) (fa fb fc μτ μS rτ rS : ℕ → ℝ) : Prop where
  dom_τ : ∀ n ≤ N, -(1 / 4) ≤ μτ n
  dom_S : ∀ n ≤ N, -(1 / 4) ≤ μS n ∧ μS n ≤ 1 / 4
  rem_τ : ∀ n < N, |rτ n| ≤ 3.1e-90
  rem_S : ∀ n < N, |rS n| ≤ 3.1e-90
  flow_τ : ∀ n < N, μτ (n + 1) = 4 * (μτ n + γ * (srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n))
  flow_S : ∀ n < N, μS (n + 1) = 4 * (μS n + γ * (srcSr (fa n) (fb n) (fc n) (μτ n) (μS n) + rS n))

/-- **Bounds along the pole orbit of the finite range.** -/
theorem finite_boundsR {ν γ : ℝ} (hν : 5.4e-53 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {μτ μS rτ rS : ℕ → ℝ} (F : CellFlowR γ N fa fb fc μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * ν)) (hSN : μS N = 0) :
    ∀ n ≤ N, 0 ≤ μτ n ∧ μτ n ≤ 4 ^ n * (3 * ν) ∧ -(5 * γ) < μS n ∧ μS n ≤ 0 := by
  -- first pass: the shear coordinate is nonpositive and small, the trace coordinate is bounded
  have key : ∀ m ≤ N, 4 ^ (N - m) * (3 * ν) - 4 / 3 * (17 * γ) ≤ μτ (N - m) ∧
      μτ (N - m) ≤ 4 ^ (N - m) * (3 * ν) ∧ -(4 / 3 * (3.5621 * γ + 3.1e-90 * γ)) ≤ μS (N - m) ∧
      μS (N - m) ≤ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hτN, hSN, le_refl, true_and, and_true]
      constructor
      · nlinarith
      · nlinarith
    | succ m ih =>
      intro hm
      obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
      set n := N - (m + 1) with hn
      have hn1 : n + 1 = N - m := by omega
      have hnN : n < N := by omega
      rw [← hn1] at a1 a2 a3 a4
      have dτ := F.dom_τ n hnN.le
      obtain ⟨dS0, dS1⟩ := F.dom_S n hnN.le
      have fτ := F.flow_τ n hnN
      have fS := F.flow_S n hnN
      have rτb := abs_le.mp (F.rem_τ n hnN)
      have rSb := abs_le.mp (F.rem_S n hnN)
      have sT := srcTr_dom (FW.w n) dτ dS0
      have sS := srcSr_low (FW.w n) dτ dS0 dS1
      have sS2 := (srcSr_dom (FW.w n) dτ dS0).2
      have h4 : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
      -- the shear coordinate
      have hS_le : μS n ≤ 0 := by nlinarith
      have hS_ge0 : -(1 / 10 ^ 80) ≤ μS n := by nlinarith
      -- the trace coordinate: nonnegative source
      have hv := fastVar_low dS0 dS1
      have hT_lo : 4 ^ n * (3 * ν) - 4 / 3 * (17 * γ) ≤ μτ n := by nlinarith
      have hT0 : 0 ≤ μτ n := by
        have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have sS3 := (srcSr_window (FW.w n) hT0 hS_ge0 hS_le).2
      have hpos : 0 ≤ srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n := by
        have : 2.4 ≤ srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) := by
          unfold srcTr
          have := QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < μτ n by linarith)
          obtain ⟨⟨fa0, -⟩, ⟨fb0, -⟩, -⟩ := FW.w n
          have hv' : 0.32 ≤ CanonicalStep.fastVar (μS n) := hv
          nlinarith [mul_le_mul fb0 hv' (by norm_num) (by linarith)]
        linarith
      refine ⟨hT_lo, ?_, ?_, hS_le⟩
      · nlinarith
      · nlinarith
  intro n hn
  obtain ⟨a1, a2, a3, a4⟩ := key (N - n) (by omega)
  rw [show N - (N - n) = n by omega] at a1 a2 a3 a4
  have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨by nlinarith, a2, by nlinarith, a4⟩

/-- **Bounds along the pole orbit of the finite range, with the lower trace bound** `4ⁿ·3ν − (68/3)γ ≤ μ_{τ,n}`. -/
theorem finite_boundsR_lo {ν γ : ℝ} (hν : 5.4e-53 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {μτ μS rτ rS : ℕ → ℝ} (F : CellFlowR γ N fa fb fc μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * ν)) (hSN : μS N = 0) :
    ∀ n ≤ N, 4 ^ n * (3 * ν) - 4 / 3 * (17 * γ) ≤ μτ n ∧ μτ n ≤ 4 ^ n * (3 * ν) ∧ -(5 * γ) < μS n ∧ μS n ≤ 0 := by
  -- first pass: the shear coordinate is nonpositive and small, the trace coordinate is bounded
  have key : ∀ m ≤ N, 4 ^ (N - m) * (3 * ν) - 4 / 3 * (17 * γ) ≤ μτ (N - m) ∧
      μτ (N - m) ≤ 4 ^ (N - m) * (3 * ν) ∧ -(4 / 3 * (3.5621 * γ + 3.1e-90 * γ)) ≤ μS (N - m) ∧
      μS (N - m) ≤ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hτN, hSN, le_refl, true_and, and_true]
      constructor
      · nlinarith
      · nlinarith
    | succ m ih =>
      intro hm
      obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
      set n := N - (m + 1) with hn
      have hn1 : n + 1 = N - m := by omega
      have hnN : n < N := by omega
      rw [← hn1] at a1 a2 a3 a4
      have dτ := F.dom_τ n hnN.le
      obtain ⟨dS0, dS1⟩ := F.dom_S n hnN.le
      have fτ := F.flow_τ n hnN
      have fS := F.flow_S n hnN
      have rτb := abs_le.mp (F.rem_τ n hnN)
      have rSb := abs_le.mp (F.rem_S n hnN)
      have sT := srcTr_dom (FW.w n) dτ dS0
      have sS := srcSr_low (FW.w n) dτ dS0 dS1
      have sS2 := (srcSr_dom (FW.w n) dτ dS0).2
      have h4 : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
      -- the shear coordinate
      have hS_le : μS n ≤ 0 := by nlinarith
      have hS_ge0 : -(1 / 10 ^ 80) ≤ μS n := by nlinarith
      -- the trace coordinate: nonnegative source
      have hv := fastVar_low dS0 dS1
      have hT_lo : 4 ^ n * (3 * ν) - 4 / 3 * (17 * γ) ≤ μτ n := by nlinarith
      have hT0 : 0 ≤ μτ n := by
        have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have sS3 := (srcSr_window (FW.w n) hT0 hS_ge0 hS_le).2
      have hpos : 0 ≤ srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n := by
        have : 2.4 ≤ srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) := by
          unfold srcTr
          have := QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < μτ n by linarith)
          obtain ⟨⟨fa0, -⟩, ⟨fb0, -⟩, -⟩ := FW.w n
          have hv' : 0.32 ≤ CanonicalStep.fastVar (μS n) := hv
          nlinarith [mul_le_mul fb0 hv' (by norm_num) (by linarith)]
        linarith
      refine ⟨hT_lo, ?_, ?_, hS_le⟩
      · nlinarith
      · nlinarith
  intro n hn
  obtain ⟨a1, a2, a3, a4⟩ := key (N - n) (by omega)
  rw [show N - (N - n) = n by omega] at a1 a2 a3 a4
  have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨a1, a2, by nlinarith, a4⟩

/-- The sources with the remainder functions, on the flow domain. -/
noncomputable def FT (fa fb fc : ℕ → ℝ) (rτ : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ := srcTr (fa n) (fb n) (fc n) a b + rτ n a b
noncomputable def FS (fa fb fc : ℕ → ℝ) (rS : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ := srcSr (fa n) (fb n) (fc n) a b + rS n a b

theorem FT_lip {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) {a b a' b' : ℝ}
    (h : InDom a b) (h' : InDom a' b') : |FT fa fb fc rτ n a b - FT fa fb fc rτ n a' b'| ≤ 5.6 * (|a - a'| + |b - b'|) := by
  have s := srcTr_lip (FW.w n) h.1 h.2.1 h'.1 h'.2.1
  have r := hr.lipτ n a b a' b' h h'
  have e : FT fa fb fc rτ n a b - FT fa fb fc rτ n a' b' = (srcTr (fa n) (fb n) (fc n) a b - srcTr (fa n) (fb n) (fc n) a' b') + (rτ n a b - rτ n a' b') := by
    unfold FT; ring
  rw [e]
  have := abs_add_le (srcTr (fa n) (fb n) (fc n) a b - srcTr (fa n) (fb n) (fc n) a' b') (rτ n a b - rτ n a' b')
  nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b')]

theorem FS_lip {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) {a b a' b' : ℝ}
    (h : InDom a b) (h' : InDom a' b') : |FS fa fb fc rS n a b - FS fa fb fc rS n a' b'| ≤ 5.6 * (|a - a'| + |b - b'|) := by
  have s := srcSr_lip (FW.w n) h.1 h.2.1 h'.1 h'.2.1
  have r := hr.lipS n a b a' b' h h'
  have e : FS fa fb fc rS n a b - FS fa fb fc rS n a' b' = (srcSr (fa n) (fb n) (fc n) a b - srcSr (fa n) (fb n) (fc n) a' b') + (rS n a b - rS n a' b') := by
    unfold FS; ring
  rw [e]
  have := abs_add_le (srcSr (fa n) (fb n) (fc n) a b - srcSr (fa n) (fb n) (fc n) a' b') (rS n a b - rS n a' b')
  nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b')]

/-- **Backward contraction of the differences.** Two orbits in the flow domain through `N`:
`D_n ≤ D_{n+1}/(4(1 − 11γ))`, `D_n = |Δμ_τ| + |Δμ_S|`, hence `D_0 ≤ D_N · 2⁻ᴺ`. -/
theorem backward_contractionR {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) {μτ μS μτ' μS' : ℕ → ℝ}
    (F : CellFlowR γ N fa fb fc μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)))
    (F' : CellFlowR γ N fa fb fc μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n))) :
    |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤ (1 / 2) ^ N * (|μτ N - μτ' N| + |μS N - μS' N|) := by
  have step : ∀ n < N, |μτ n - μτ' n| + |μS n - μS' n| ≤
      (1 / 2) * (|μτ (n + 1) - μτ' (n + 1)| + |μS (n + 1) - μS' (n + 1)|) := by
    intro n hn
    have d : InDom (μτ n) (μS n) := ⟨F.dom_τ n hn.le, (F.dom_S n hn.le).1, (F.dom_S n hn.le).2⟩
    have d' : InDom (μτ' n) (μS' n) := ⟨F'.dom_τ n hn.le, (F'.dom_S n hn.le).1, (F'.dom_S n hn.le).2⟩
    have l1 := FT_lip FW hr n d d'
    have l2 := FS_lip FW hr n d d'
    have f1 := F.flow_τ n hn
    have f2 := F.flow_S n hn
    have g1 := F'.flow_τ n hn
    have g2 := F'.flow_S n hn
    unfold FT at l1; unfold FS at l2
    set D := |μτ n - μτ' n| + |μS n - μS' n|
    set E := |μτ (n + 1) - μτ' (n + 1)| + |μS (n + 1) - μS' (n + 1)|
    have e1 : μτ n - μτ' n = (μτ (n + 1) - μτ' (n + 1)) / 4 -
        γ * ((srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n (μτ n) (μS n)) - (srcTr (fa n) (fb n) (fc n) (μτ' n) (μS' n) + rτ n (μτ' n) (μS' n))) := by
      rw [f1, g1]; ring
    have e2 : μS n - μS' n = (μS (n + 1) - μS' (n + 1)) / 4 -
        γ * ((srcSr (fa n) (fb n) (fc n) (μτ n) (μS n) + rS n (μτ n) (μS n)) - (srcSr (fa n) (fb n) (fc n) (μτ' n) (μS' n) + rS n (μτ' n) (μS' n))) := by
      rw [f2, g2]; ring
    have b1 : |μτ n - μτ' n| ≤ |μτ (n + 1) - μτ' (n + 1)| / 4 + γ * (5.6 * D) := by
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hγ0]
      gcongr
    have b2 : |μS n - μS' n| ≤ |μS (n + 1) - μS' (n + 1)| / 4 + γ * (5.6 * D) := by
      rw [e2]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hγ0]
      gcongr
    have hD : D ≤ E / 4 + 11.2 * γ * D := by simp only [D, E] at *; linarith
    have hD0 : 0 ≤ D := by positivity
    have : (1 - 11.2 * γ) * D ≤ E / 4 := by linarith
    have hc : (1 : ℝ) / 2 ≤ 1 - 11.2 * γ := by linarith
    nlinarith
  have hall : ∀ m ≤ N, |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤
      (1 / 2) ^ m * (|μτ m - μτ' m| + |μS m - μS' m|) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have := step m (by omega)
      have h1 := ih (by omega)
      calc _ ≤ (1 / 2) ^ m * (|μτ m - μτ' m| + |μS m - μS' m|) := h1
        _ ≤ (1 / 2) ^ m * ((1 / 2) * (|μτ (m + 1) - μτ' (m + 1)| + |μS (m + 1) - μS' (m + 1)|)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [pow_succ]; ring
  exact hall N le_rfl

/-- **Uniqueness on the finite range.** Two orbits with the same end conditions coincide at `0`,
and hence along the range. -/
theorem finite_uniqueR {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) {μτ μS μτ' μS' : ℕ → ℝ}
    (F : CellFlowR γ N fa fb fc μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)))
    (F' : CellFlowR γ N fa fb fc μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)))
    (hτ : μτ N = μτ' N) (hS : μS N = μS' N) : μτ 0 = μτ' 0 ∧ μS 0 = μS' 0 := by
  have h := backward_contractionR FW hγ0 hγ hr F F'
  rw [hτ, hS, sub_self, sub_self, abs_zero, add_zero, mul_zero] at h
  have a := abs_nonneg (μτ 0 - μτ' 0)
  have b := abs_nonneg (μS 0 - μS' 0)
  constructor
  · have : |μτ 0 - μτ' 0| = 0 := by linarith
    linarith [abs_eq_zero.mp this, sub_eq_zero.mp (abs_eq_zero.mp this)]
  · have : |μS 0 - μS' 0| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp this)

/-- **Sensitivity on the finite range.** An orbit staying in the flow domain through `N` with the
trace end condition has its initial values within `(1/4)·2⁻ᴺ` of those of the pole orbit. -/
theorem finite_sensitivityR {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) {μτ μS μτ' μS' : ℕ → ℝ}
    (F : CellFlowR γ N fa fb fc μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)))
    (F' : CellFlowR γ N fa fb fc μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)))
    (hτ : μτ N = μτ' N) (hS : μS N = 0) :
    |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤ 1 / 4 * (1 / 2) ^ N := by
  have h := backward_contractionR FW hγ0 hγ hr F F'
  rw [hτ, hS, sub_self, abs_zero, zero_add, zero_sub, abs_neg] at h
  have hb : |μS' N| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(F'.dom_S N le_rfl).1], (F'.dom_S N le_rfl).2⟩
  calc _ ≤ (1 / 2) ^ N * |μS' N| := h
    _ ≤ (1 / 2) ^ N * (1 / 4) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- the clamped sources -/
noncomputable def G1 (fa fb fc : ℕ → ℝ) (rτ : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ := FT fa fb fc rτ n (clT p.1) (clS p.2)
noncomputable def G2 (fa fb fc : ℕ → ℝ) (rS : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ := FS fa fb fc rS n (clT p.1) (clS p.2)


theorem G1_bound {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) (p : ℝ × ℝ) : |G1 fa fb fc rτ n p| ≤ 17 := by
  obtain ⟨d1, d2, d3⟩ := cl_dom p
  have s := srcTr_dom (FW.w n) d1 d2
  have r := abs_le.1 (hr.bd_τ n _ _ (cl_dom p))
  unfold G1 FT; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem G2_bound {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) (p : ℝ × ℝ) : |G2 fa fb fc rS n p| ≤ 17 := by
  obtain ⟨d1, d2, d3⟩ := cl_dom p
  have s := srcSr_dom (FW.w n) d1 d2
  have r := abs_le.1 (hr.bd_S n _ _ (cl_dom p))
  unfold G2 FS; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem G_lip {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) (p q : ℝ × ℝ) :
    |G1 fa fb fc rτ n p - G1 fa fb fc rτ n q| ≤ 11.2 * dist p q ∧ |G2 fa fb fc rS n p - G2 fa fb fc rS n q| ≤ 11.2 * dist p q := by
  have l1 := FT_lip FW hr n (cl_dom p) (cl_dom q)
  have l2 := FS_lip FW hr n (cl_dom p) (cl_dom q)
  have c1 := clT_lip p.1 q.1
  have c2 := clS_lip p.2 q.2
  have d1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have d2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq (p.2)]; exact le_max_right _ _
  unfold G1 G2
  constructor <;> nlinarith [abs_nonneg (clT p.1 - clT q.1), abs_nonneg (clS p.2 - clS q.2)]

/-- the backward step map at scale `n` towards the target `q` -/
noncomputable def Psi (γ : ℝ) (fa fb fc : ℕ → ℝ) (rτ rS : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (q : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 / 4 - γ * G1 fa fb fc rτ n p, q.2 / 4 - γ * G2 fa fb fc rS n p)

theorem Psi_contracting {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {rτ rS : ℕ → ℝ → ℝ → ℝ}
    (hr : RemaindersW rτ rS) (n : ℕ) (q : ℝ × ℝ) :
    ContractingWith (Real.toNNReal (11.2 * γ)) (Psi γ fa fb fc rτ rS n q) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]; norm_num; linarith
  · rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq]
    obtain ⟨l1, l2⟩ := G_lip FW hr n p p'
    simp only [Psi, Real.dist_eq]
    apply max_le
    · rw [show q.1 / 4 - γ * G1 fa fb fc rτ n p - (q.1 / 4 - γ * G1 fa fb fc rτ n p') = -(γ * (G1 fa fb fc rτ n p - G1 fa fb fc rτ n p')) by ring,
        abs_neg, abs_mul, abs_of_pos hγ0]
      nlinarith
    · rw [show q.2 / 4 - γ * G2 fa fb fc rS n p - (q.2 / 4 - γ * G2 fa fb fc rS n p') = -(γ * (G2 fa fb fc rS n p - G2 fa fb fc rS n p')) by ring,
        abs_neg, abs_mul, abs_of_pos hγ0]
      nlinarith

/-- **Existence of the pole orbit on the finite range** (backward construction from the end conditions
`μ_{τ,N} = 4ᴺ·3ν`, `μ_{S,N} = 0`, one contraction per scale step). -/
theorem finite_existsR {ν γ : ℝ} (hν : 5.4e-53 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96)
    {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (N : ℕ) :
    ∃ μτ μS : ℕ → ℝ, CellFlowR γ N fa fb fc μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μτ N = 4 ^ N * (3 * ν) ∧ μS N = 0 := by
  let back : ℕ → ℝ × ℝ → ℝ × ℝ := fun n q =>
    ContractingWith.fixedPoint (Psi γ fa fb fc rτ rS n q) (Psi_contracting FW hγ0 hγ hr n q)
  have hfix : ∀ n q, Psi γ fa fb fc rτ rS n q (back n q) = back n q := fun n q =>
    ContractingWith.fixedPoint_isFixedPt (Psi_contracting FW hγ0 hγ hr n q)
  let st : ℕ → ℝ × ℝ := fun m => Nat.rec ((4 : ℝ) ^ N * (3 * ν), (0 : ℝ))
    (fun m q => back (N - (m + 1)) q) m
  have st0 : st 0 = ((4 : ℝ) ^ N * (3 * ν), 0) := rfl
  have stS : ∀ m, st (m + 1) = back (N - (m + 1)) (st m) := fun m => rfl
  set c := 4 / 3 * (17 * γ) with hc
  -- bounds along the backward construction
  have bd : ∀ m ≤ N, 4 ^ (N - m) * (3 * ν) - c ≤ (st m).1 ∧ |(st m).2| ≤ c := by
    intro m
    induction m with
    | zero => intro _; simp only [st0, Nat.sub_zero, abs_zero]; constructor <;> nlinarith
    | succ m ih =>
      intro hm
      obtain ⟨a1, a2⟩ := ih (by omega)
      have hf := hfix (N - (m + 1)) (st m)
      rw [← stS] at hf
      have e1 : (st (m + 1)).1 = (st m).1 / 4 - γ * G1 fa fb fc rτ (N - (m + 1)) (st (m + 1)) := by
        have := congrArg Prod.fst hf; simp only [Psi] at this; linarith
      have e2 : (st (m + 1)).2 = (st m).2 / 4 - γ * G2 fa fb fc rS (N - (m + 1)) (st (m + 1)) := by
        have := congrArg Prod.snd hf; simp only [Psi] at this; linarith
      have b1 := abs_le.mp (G1_bound FW hr (N - (m + 1)) (st (m + 1)))
      have b2 := abs_le.mp (G2_bound FW hr (N - (m + 1)) (st (m + 1)))
      have h4 : (4 : ℝ) ^ (N - m) = 4 * 4 ^ (N - (m + 1)) := by
        rw [show N - m = N - (m + 1) + 1 by omega, pow_succ]; ring
      have a2' := abs_le.mp a2
      constructor
      · rw [e1]; nlinarith
      · rw [e2, abs_le]; constructor <;> nlinarith
  let μτ : ℕ → ℝ := fun n => (st (N - n)).1
  let μS : ℕ → ℝ := fun n => (st (N - n)).2
  have hc1 : c ≤ 1 / 10 ^ 80 := by rw [hc]; nlinarith
  have domτ : ∀ n ≤ N, 0 ≤ μτ n := by
    intro n hn
    obtain ⟨a1, -⟩ := bd (N - n) (by omega)
    rw [show N - (N - n) = n by omega] at a1
    have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    show 0 ≤ (st (N - n)).1; nlinarith
  have domS : ∀ n ≤ N, |μS n| ≤ c := fun n hn => (bd (N - n) (by omega)).2
  have clTe : ∀ n ≤ N, clT (μτ n) = μτ n := fun n hn => clT_of (by linarith [domτ n hn])
  have clSe : ∀ n ≤ N, clS (μS n) = μS n := fun n hn => by
    have := abs_le.mp (domS n hn); exact clS_of (by nlinarith) (by nlinarith)
  have dom : ∀ n ≤ N, InDom (μτ n) (μS n) := fun n hn => by
    have := abs_le.mp (domS n hn)
    exact ⟨by linarith [domτ n hn], by nlinarith, by nlinarith⟩
  refine ⟨μτ, μS, ⟨fun n hn => (dom n hn).1, fun n hn => ⟨(dom n hn).2.1, (dom n hn).2.2⟩,
    fun n hn => hr.bd_τ n _ _ (dom n hn.le), fun n hn => hr.bd_S n _ _ (dom n hn.le), ?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    have hm : N - n = (N - (n + 1)) + 1 := by omega
    have hf := hfix (N - ((N - (n + 1)) + 1)) (st (N - (n + 1)))
    rw [← stS, ← hm, show N - (N - n) = n by omega] at hf
    have e1 : (st (N - n)).1 = (st (N - (n + 1))).1 / 4 - γ * G1 fa fb fc rτ n (st (N - n)) := by
      have := congrArg Prod.fst hf; simp only [Psi] at this; linarith
    show (st (N - (n + 1))).1 = 4 * ((st (N - n)).1 + γ * (srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n (μτ n) (μS n)))
    have : G1 fa fb fc rτ n (st (N - n)) = srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n (μτ n) (μS n) := by
      unfold G1 FT; rw [clTe n hn.le, clSe n hn.le]
    rw [this] at e1; linarith
  · intro n hn
    have hm : N - n = (N - (n + 1)) + 1 := by omega
    have hf := hfix (N - ((N - (n + 1)) + 1)) (st (N - (n + 1)))
    rw [← stS, ← hm, show N - (N - n) = n by omega] at hf
    have e2 : (st (N - n)).2 = (st (N - (n + 1))).2 / 4 - γ * G2 fa fb fc rS n (st (N - n)) := by
      have := congrArg Prod.snd hf; simp only [Psi] at this; linarith
    show (st (N - (n + 1))).2 = 4 * ((st (N - n)).2 + γ * (srcSr (fa n) (fb n) (fc n) (μτ n) (μS n) + rS n (μτ n) (μS n)))
    have : G2 fa fb fc rS n (st (N - n)) = srcSr (fa n) (fb n) (fc n) (μτ n) (μS n) + rS n (μτ n) (μS n) := by
      unfold G2 FS; rw [clTe n hn.le, clSe n hn.le]
    rw [this] at e2; linarith
  · show (st (N - N)).1 = _; rw [Nat.sub_self, st0]
  · show (st (N - N)).2 = _; rw [Nat.sub_self, st0]


omit FW in
theorem pow_two_ge (k : ℕ) : (k : ℝ) ≤ 2 ^ k := by
  exact_mod_cast (Nat.lt_two_pow_self).le

/-- **The running first-order parts stay within `2ᵏ·2.4·10⁻⁹¹` of those of the initial ray at step `k`.** -/
theorem dev_sources (k : ℕ) {x y : ℝ} (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y) :
    |srcSr (fa k) (fb k) (fc k) x y - srcS x y| ≤ 2 ^ k * 6e-92 ∧
      |srcTr (fa k) (fb k) (fc k) x y - srcT x y| ≤ 2 ^ k * 2.4e-91 := by
  obtain ⟨na, nb, nc⟩ := FW.near k
  have p := fastVar_quarter hx; have q := fastVar_quarter hy
  have p0 := (QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < x by linarith)).le
  have q0 := (QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < y by linarith)).le
  have hk := pow_two_ge k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_le] at na nb nc
  constructor
  · have e : srcSr (fa k) (fb k) (fc k) x y - srcS x y =
        3 * (fb k - 1) * CanonicalStep.fastVar x + 7 * (fc k - 1) * CanonicalStep.fastVar y := by
      unfold srcSr srcS; ring
    rw [e, abs_le]; constructor <;> nlinarith
  · have e : srcTr (fa k) (fb k) (fc k) x y - srcT x y =
        27 * (fa k - 1) * CanonicalStep.fastVar x + 15 * (fb k - 1) * CanonicalStep.fastVar y := by
      unfold srcTr srcT; ring
    rw [e, abs_le]; constructor <;> nlinarith

open QEG.PaperVN.PoleCells in
set_option maxHeartbeats 4000000 in
/-- **The printed cell values on the finite range** (v66, Supp. Prop. S1.30 (i), (ii)). -/
theorem cell_digits_R {N : ℕ} (hN : 100 ≤ N) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlowR QEG.N.Principle.gammaQEG N fa fb fc μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * (QEG.N.Principle.nuQEG / 4))) (hSN : μS N = 0) :
    -1.1324035e-43 < μS 0 / QEG.N.Principle.nuQEG ∧ μS 0 / QEG.N.Principle.nuQEG < -1.1324025e-43 ∧
      1.5853635e-43 < 1 / 4 - μτ 0 / (3 * QEG.N.Principle.nuQEG) ∧
        1 / 4 - μτ 0 / (3 * QEG.N.Principle.nuQEG) < 1.5853645e-43 := by
  set ν := QEG.N.Principle.nuQEG with hνdef
  set lam := QEG.N.Principle.lambdaQEG with hlamdef
  set γ := QEG.N.Principle.gammaQEG with hγdef
  have hgnl : γ = ν * lam := rfl
  obtain ⟨ν1, ν2⟩ : 2.1922e-52 ≤ ν ∧ ν ≤ 2.1923e-52 := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨l1, l2⟩ := lambdaQEG_fine
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  obtain ⟨v1, v2⟩ := fastVar_zero
  have hν0 : 0 < ν := by linarith
  have hγ0 : 0 < γ := by linarith
  set V := QEG.N.Gravity.CanonicalStep.fastVar
  have B := finite_boundsR FW (ν := ν / 4) (by linarith) hγ0 g2 F hτN hSN
  have hq := quarter_pow_small hN
  -- variance windows for `k < N`
  have hvS : ∀ k < N, V 0 ≤ V (μS k) ∧ V (μS k) ≤ V 0 + γ := by
    intro k hk
    obtain ⟨-, -, a, b⟩ := B k hk.le
    have hd : -(1 / 4) ≤ μS k := by linarith
    refine ⟨fastVar_anti hd b, ?_⟩
    have hl := abs_le.mp (fastVar_lip hd (by norm_num : -(1 / 4 : ℝ) ≤ 0))
    have : |μS k - 0| ≤ 5 * γ := by rw [sub_zero, abs_le]; constructor <;> linarith
    linarith
  have hdef : ∀ k < N, 0 ≤ V 0 - V (μτ k) ∧ V 0 - V (μτ k) ≤ 2 ^ k * √(0.6 * ν * 0.35616692) := by
    intro k hk
    obtain ⟨t0, t1, -, -⟩ := B k hk.le
    have hd0 : 0 ≤ V 0 - V (μτ k) := by
      have := fastVar_anti (by norm_num : -(1 / 4 : ℝ) ≤ 0) t0; linarith
    refine ⟨hd0, min_sqrt k hd0 (by positivity) (by norm_num) ?_ ?_⟩
    · have hl := abs_le.mp (fastVar_lip (by norm_num : -(1 / 4 : ℝ) ≤ 0) (by linarith : -(1 / 4) ≤ μτ k))
      have : |(0 : ℝ) - μτ k| = μτ k := by rw [zero_sub, abs_neg, abs_of_nonneg t0]
      nlinarith
    · have := fastVar_nonneg (μτ k); linarith
  set s := √(0.6 * ν * 0.35616692) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 7e-27 := by rw [hs, Real.sqrt_le_left (by norm_num)]; nlinarith
  -- the error sequences, extended by zero beyond `N`
  let eS : ℕ → ℝ := fun k => if k < N then (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k) - 10 * V 0 else 0
  let eT : ℕ → ℝ := fun k => if k < N then (srcTr (fa k) (fb k) (fc k) (μτ k) (μS k) + rτ k) - 42 * V 0 else 0
  have heS : ∀ k, |eS k| ≤ 2 ^ k * (3 * s + 6e-92) + (7 * γ + 3.1e-90) := by
    intro k
    by_cases hk : k < N
    · simp only [eS, if_pos hk]
      have h0 : |srcS (μτ k) (μS k) + rS k - 10 * V 0| ≤ 2 ^ k * (3 * s) + (7 * γ + 3.1e-90) := by
        unfold srcS
        obtain ⟨d0, d1⟩ := hdef k hk
        obtain ⟨w0, w1⟩ := hvS k hk
        have hr := abs_le.mp (F.rem_S k hk)
        rw [abs_le]
        constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have dv := (dev_sources FW k (F.dom_τ k hk.le) (F.dom_S k hk.le).1).1
      have := abs_add_le (srcS (μτ k) (μS k) + rS k - 10 * V 0)
        (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) - srcS (μτ k) (μS k))
      rw [show srcS (μτ k) (μS k) + rS k - 10 * V 0 + (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) - srcS (μτ k) (μS k)) =
        srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k - 10 * V 0 by ring] at this
      nlinarith
    · simp only [eS, if_neg hk, abs_zero]; positivity
  have heT : ∀ k, |eT k| ≤ 2 ^ k * (27 * s + 2.4e-91) + (15 * γ + 3.1e-90) := by
    intro k
    by_cases hk : k < N
    · simp only [eT, if_pos hk]
      have h0 : |srcT (μτ k) (μS k) + rτ k - 42 * V 0| ≤ 2 ^ k * (27 * s) + (15 * γ + 3.1e-90) := by
        unfold srcT
        obtain ⟨d0, d1⟩ := hdef k hk
        obtain ⟨w0, w1⟩ := hvS k hk
        have hr := abs_le.mp (F.rem_τ k hk)
        rw [abs_le]
        constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have dv := (dev_sources FW k (F.dom_τ k hk.le) (F.dom_S k hk.le).1).2
      have := abs_add_le (srcT (μτ k) (μS k) + rτ k - 42 * V 0)
        (srcTr (fa k) (fb k) (fc k) (μτ k) (μS k) - srcT (μτ k) (μS k))
      rw [show srcT (μτ k) (μS k) + rτ k - 42 * V 0 + (srcTr (fa k) (fb k) (fc k) (μτ k) (μS k) - srcT (μτ k) (μS k)) =
        srcTr (fa k) (fb k) (fc k) (μτ k) (μS k) + rτ k - 42 * V 0 by ring] at this
      nlinarith
    · simp only [eT, if_neg hk, abs_zero]; positivity
  have wS := finite_window (10 * V 0) (3 * s + 6e-92) (7 * γ + 3.1e-90) eS (by positivity) (by positivity) heS N
  have wT := finite_window (42 * V 0) (27 * s + 2.4e-91) (15 * γ + 3.1e-90) eT (by positivity) (by positivity) heT N
  have eqS : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (10 * V 0 + eS k) =
      ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [eS, if_pos (mem_range.mp hk)]; ring
  have eqT : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (42 * V 0 + eT k) =
      ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcTr (fa k) (fb k) (fc k) (μτ k) (μS k) + rτ k) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [eT, if_pos (mem_range.mp hk)]; ring
  rw [eqS] at wS
  rw [eqT] at wT
  set TS := ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k) with hTS
  set TT := ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcTr (fa k) (fb k) (fc k) (μτ k) (μS k) + rτ k) with hTT
  -- the closed forms
  have cS := closed_form_N μS (fun k => γ * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k)) F.flow_S N le_rfl
  have cT := closed_form_N μτ (fun k => γ * (srcTr (fa k) (fb k) (fc k) (μτ k) (μS k) + rτ k)) F.flow_τ N le_rfl
  have h4 : (0 : ℝ) < 4 ^ N := by positivity
  have sumS : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (γ * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k)) = γ * TS := by
    rw [hTS, mul_sum]; congr 1; funext k; ring
  have sumT : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (γ * (srcTr (fa k) (fb k) (fc k) (μτ k) (μS k) + rτ k)) = γ * TT := by
    rw [hTT, mul_sum]; congr 1; funext k; ring
  rw [sumS, hSN] at cS
  rw [sumT, hτN] at cT
  have hS0 : μS 0 = -(γ * TS) := by
    have : μS 0 + γ * TS = 0 := by
      rcases mul_eq_zero.mp cS.symm with h | h
      · linarith
      · exact h
    linarith
  have hT0 : μτ 0 = 3 * (ν / 4) - γ * TT := by
    have : 3 * (ν / 4) = μτ 0 + γ * TT := mul_left_cancel₀ h4.ne' cT
    linarith
  have hbS : μS 0 / ν = -(lam * TS) := by rw [hS0, hgnl]; field_simp
  have haT : 1 / 4 - μτ 0 / (3 * ν) = lam / 3 * TT := by rw [hT0, hgnl]; field_simp; ring
  rw [abs_le] at wS wT
  have hcS : |10 * V 0| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith
  have hcT : |42 * V 0| ≤ 16 := by rw [abs_le]; constructor <;> nlinarith
  have tailS : 4 / 3 * |10 * V 0| * (1 / 4 : ℝ) ^ N ≤ 1e-58 := by nlinarith [abs_nonneg (10 * V 0)]
  have tailT : 4 / 3 * |42 * V 0| * (1 / 4 : ℝ) ^ N ≤ 1e-58 := by nlinarith [abs_nonneg (42 * V 0)]
  have TS1 : 4 / 3 * (10 * 0.35616691) - 1e-25 ≤ TS := by nlinarith
  have TS2 : TS ≤ 4 / 3 * (10 * 0.35616692) + 1e-25 := by nlinarith
  have TT1 : 4 / 3 * (42 * 0.35616691) - 1e-24 ≤ TT := by nlinarith
  have TT2 : TT ≤ 4 / 3 * (42 * 0.35616692) + 1e-24 := by nlinarith
  have hl0 : 0 ≤ lam := by linarith
  rw [hbS, haT]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : lam * TS ≤ 2.38456241e-44 * (4 / 3 * (10 * 0.35616692) + 1e-25) :=
      mul_le_mul l2 TS2 (by linarith) (by norm_num)
    linarith [show (2.38456241e-44 : ℝ) * (4 / 3 * (10 * 0.35616692) + 1e-25) < 1.1324035e-43 by norm_num]
  · have : 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) ≤ lam * TS :=
      mul_le_mul l1 TS1 (by norm_num) hl0
    linarith [show (1.1324025e-43 : ℝ) < 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) by norm_num]
  · have : 2.38456239e-44 / 3 * (4 / 3 * (42 * 0.35616691) - 1e-24) ≤ lam / 3 * TT :=
      mul_le_mul (by linarith) TT1 (by norm_num) (by linarith)
    linarith [show (1.5853635e-43 : ℝ) < 2.38456239e-44 / 3 * (4 / 3 * (42 * 0.35616691) - 1e-24) by norm_num]
  · have : lam / 3 * TT ≤ 2.38456241e-44 / 3 * (4 / 3 * (42 * 0.35616692) + 1e-24) :=
      mul_le_mul (by linarith) TT2 (by linarith) (by norm_num)
    linarith [show (2.38456241e-44 : ℝ) / 3 * (4 / 3 * (42 * 0.35616692) + 1e-24) < 1.5853645e-43 by norm_num]

open QEG.PaperVN.PoleCells in
set_option maxHeartbeats 4000000 in
/-- **(iii) on the finite range.** Along an orbit with `μ_{S,0} = 0` that stays in the flow domain
through `N ≥ 100` (trace coordinate in `[0, 4ᵏ·3ν]`), the dimensionful shear coordinate
`4⁻ᴺμ_{S,N}` lies in `(1.1324025, 1.1324035)·10⁻⁴³ν`. -/
theorem free_shear_R {N : ℕ} (hN : 100 ≤ N) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlowR QEG.N.Principle.gammaQEG N fa fb fc μτ μS rτ rS) (hS0 : μS 0 = 0)
    (hτ0 : ∀ k < N, 0 ≤ μτ k) (hτup : ∀ k < N, μτ k ≤ 4 ^ k * (3 * QEG.N.Principle.nuQEG)) :
    1.1324025e-43 * QEG.N.Principle.nuQEG < (1 / 4 : ℝ) ^ N * μS N ∧
      (1 / 4 : ℝ) ^ N * μS N < 1.1324035e-43 * QEG.N.Principle.nuQEG := by
  set ν := QEG.N.Principle.nuQEG with hνdef
  set lam := QEG.N.Principle.lambdaQEG with hlamdef
  set γ := QEG.N.Principle.gammaQEG with hγdef
  have hgnl : γ = ν * lam := rfl
  obtain ⟨ν1, ν2⟩ : 2.1922e-52 ≤ ν ∧ ν ≤ 2.1923e-52 := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨l1, l2⟩ := lambdaQEG_fine
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  obtain ⟨v1, v2⟩ := fastVar_zero
  have hν0 : 0 < ν := by linarith
  have hγ0 : 0 < γ := by linarith
  set V := QEG.N.Gravity.CanonicalStep.fastVar
  have hq := quarter_pow_small hN
  -- `|μ_{S,k}| ≤ 4ᵏ·(16/3)γ`
  have hgS : ∀ k < N, |γ * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k)| ≤ 4 * γ := by
    intro k hk
    have hs := srcSr_dom (FW.w k) (F.dom_τ k hk.le) (F.dom_S k hk.le).1
    have hr := abs_le.mp (F.rem_S k hk)
    have h4 : |srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hr.1, hr.2]
    rw [abs_mul, abs_of_pos hγ0]; nlinarith
  have cS := closed_form_N μS (fun k => γ * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k)) F.flow_S
  have hSup : ∀ k < N, |μS k| ≤ 4 ^ k * (16 / 3 * γ) := by
    intro k hk
    rw [cS k hk.le, hS0, zero_add, abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |∑ j ∈ range k, (1 / 4 : ℝ) ^ j * (γ * (srcSr (fa j) (fb j) (fc j) (μτ j) (μS j) + rS j))|
        ≤ ∑ j ∈ range k, (1 / 4 : ℝ) ^ j * (4 * γ) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hgS j (by have := mem_range.mp hj; omega)) (by positivity)
      _ ≤ 16 / 3 * γ := by
          rw [← sum_mul, geom_sum_eq (by norm_num) k]
          have : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
          have e : ((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1) = 4 / 3 * (1 - (1 / 4) ^ k) := by field_simp; ring
          rw [e]; nlinarith
  have hdτ : ∀ k < N, 0 ≤ V 0 - V (μτ k) ∧ V 0 - V (μτ k) ≤ 2 ^ k * √(0.6 * ν * 0.35616692) := by
    intro k hk
    have hd0 : 0 ≤ V 0 - V (μτ k) := by
      have := fastVar_anti (by norm_num : -(1 / 4 : ℝ) ≤ 0) (hτ0 k hk); linarith
    refine ⟨hd0, min_sqrt k hd0 (by positivity) (by norm_num) ?_ ?_⟩
    · have hl := abs_le.mp (fastVar_lip (by norm_num : -(1 / 4 : ℝ) ≤ 0) (by linarith [hτ0 k hk] : -(1 / 4) ≤ μτ k))
      have := hτup k hk
      have : |(0 : ℝ) - μτ k| = μτ k := by rw [zero_sub, abs_neg, abs_of_nonneg (hτ0 k hk)]
      nlinarith
    · have := fastVar_nonneg (μτ k); linarith
  have hdS : ∀ k < N, |V (μS k) - V 0| ≤ 2 ^ k * √(16 / 15 * γ * 0.396) := by
    intro k hk
    have hd := (F.dom_S k hk.le).1
    have hl := fastVar_lip hd (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    rw [sub_zero] at hl
    refine min_sqrt k (abs_nonneg _) (by positivity) (by norm_num) ?_ ?_
    · have := hSup k hk; nlinarith
    · rw [abs_le]
      have a := QEG.UnifN.fastVar_quarter hd
      have b := QEG.UnifN.fastVar_quarter (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      have c := fastVar_nonneg (μS k)
      constructor <;> linarith
  set s := √(0.6 * ν * 0.35616692) with hs
  set t := √(16 / 15 * γ * 0.396) with ht
  have hs1 : s ≤ 7e-27 := by rw [hs, Real.sqrt_le_left (by norm_num)]; nlinarith
  have ht1 : t ≤ 2e-48 := by rw [ht, Real.sqrt_le_left (by norm_num)]; nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  let eS : ℕ → ℝ := fun k => if k < N then (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k) - 10 * V 0 else 0
  have heS : ∀ k, |eS k| ≤ 2 ^ k * (3 * s + 7 * t + 6e-92) + 3.1e-90 := by
    intro k
    by_cases hk : k < N
    · simp only [eS, if_pos hk]
      have h0 : |srcS (μτ k) (μS k) + rS k - 10 * V 0| ≤ 2 ^ k * (3 * s + 7 * t) + 3.1e-90 := by
        unfold srcS
        obtain ⟨d0, d1⟩ := hdτ k hk
        have w := abs_le.mp (hdS k hk)
        have hr := abs_le.mp (F.rem_S k hk)
        rw [abs_le]
        constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have dv := (dev_sources FW k (F.dom_τ k hk.le) (F.dom_S k hk.le).1).1
      have := abs_add_le (srcS (μτ k) (μS k) + rS k - 10 * V 0)
        (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) - srcS (μτ k) (μS k))
      rw [show srcS (μτ k) (μS k) + rS k - 10 * V 0 + (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) - srcS (μτ k) (μS k)) =
        srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k - 10 * V 0 by ring] at this
      nlinarith
    · simp only [eS, if_neg hk, abs_zero]; positivity
  have wS := finite_window (10 * V 0) (3 * s + 7 * t + 6e-92) 3.1e-90 eS (by positivity) (by positivity) heS N
  have eqS : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (10 * V 0 + eS k) =
      ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [eS, if_pos (mem_range.mp hk)]; ring
  rw [eqS] at wS
  set TS := ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k) with hTS
  have sumS : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (γ * (srcSr (fa k) (fb k) (fc k) (μτ k) (μS k) + rS k)) = γ * TS := by
    rw [hTS, mul_sum]; congr 1; funext k; ring
  have cN := cS N le_rfl
  rw [hS0, zero_add, sumS] at cN
  have hval : (1 / 4 : ℝ) ^ N * μS N = γ * TS := by
    rw [cN, ← mul_assoc, ← mul_pow]; norm_num
  rw [hval]
  rw [abs_le] at wS
  have hcS : |10 * V 0| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith
  have tailS : 4 / 3 * |10 * V 0| * (1 / 4 : ℝ) ^ N ≤ 1e-58 := by nlinarith [abs_nonneg (10 * V 0)]
  have TS1 : 4 / 3 * (10 * 0.35616691) - 1e-25 ≤ TS := by nlinarith
  have TS2 : TS ≤ 4 / 3 * (10 * 0.35616692) + 1e-25 := by nlinarith
  rw [hgnl, mul_assoc]
  constructor
  · have : 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) ≤ lam * TS :=
      mul_le_mul l1 TS1 (by norm_num) (by linarith)
    nlinarith [show (1.1324025e-43 : ℝ) < 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) by norm_num]
  · have : lam * TS ≤ 2.38456241e-44 * (4 / 3 * (10 * 0.35616692) + 1e-25) :=
      mul_le_mul l2 TS2 (by linarith) (by norm_num)
    nlinarith [show (2.38456241e-44 : ℝ) * (4 / 3 * (10 * 0.35616692) + 1e-25) < 1.1324035e-43 by norm_num]


omit FW in
theorem CellFlowR.congr {γ : ℝ} {N : ℕ} {μτ μS rτ rS rτ' rS' : ℕ → ℝ} (F : CellFlowR γ N fa fb fc μτ μS rτ rS)
    (hτ : ∀ n < N, rτ n = rτ' n) (hS : ∀ n < N, rS n = rS' n) : CellFlowR γ N fa fb fc μτ μS rτ' rS' where
  dom_τ := F.dom_τ
  dom_S := F.dom_S
  rem_τ n hn := hτ n hn ▸ F.rem_τ n hn
  rem_S n hn := hS n hn ▸ F.rem_S n hn
  flow_τ n hn := hτ n hn ▸ F.flow_τ n hn
  flow_S n hn := hS n hn ▸ F.flow_S n hn

/-- **v66, Supp. Prop. S1.30 (i), (ii) on the scale range `n ≤ N`**: with the higher-order parts of the
steps `n < N` realized at the running quartic coefficient of each step (`q_n ∈ (0, 5.228·10⁻⁹⁶]`), there is a
pole orbit with `μ_{S,N} = 0`, `μ_{τ,N} = 4ᴺ·3ν`; along it `0 ≤ μ_{τ,n} ≤ 4ⁿ·3ν` and `−5γ₄ < μ_{S,n} ≤ 0`; it
is the only orbit with these end conditions; and every orbit staying in the flow domain with the trace end
condition starts within `(1/4)·2⁻ᴺ` of it. Applied with `N = n_*`.

*Superseded by the volume weight `c₂ = ρ_vac/8`*: stated for the old trace target `3ν`; the carrier chain uses
`PoleRunning.cell_digits_R` and `FastPoleCited.pole_coupled` with target `3ν/4`. -/
theorem pole_running {N : ℕ} (hN : 0 < N) (q : ℕ → ℝ) (hq : ∀ n < N, 0 < q n ∧ q n ≤ 5.228e-96)
    (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n < N, ∀ b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n < N, ∀ a, -(1 / 4) ≤ a → LineSources (q n) (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n < N, ∀ b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n < N, ∀ a, -(1 / 4) ≤ a → LineSources (q n) (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    ∃ μτ μS : ℕ → ℝ,
      CellFlowR QEG.N.Principle.gammaQEG N fa fb fc μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μτ N = 4 ^ N * (3 * QEG.N.Principle.nuQEG) ∧ μS N = 0 ∧
      (∀ n ≤ N, 0 ≤ μτ n ∧ μτ n ≤ 4 ^ n * (3 * QEG.N.Principle.nuQEG) ∧
        -(5 * QEG.N.Principle.gammaQEG) < μS n ∧ μS n ≤ 0) ∧
      (∀ μτ' μS' : ℕ → ℝ,
        CellFlowR QEG.N.Principle.gammaQEG N fa fb fc μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)) →
        μτ' N = 4 ^ N * (3 * QEG.N.Principle.nuQEG) →
        |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤ 1 / 4 * (1 / 2) ^ N ∧ (μS' N = 0 → μτ' 0 = μτ 0 ∧ μS' 0 = μS 0)) := by
  obtain ⟨ν1, -⟩ := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  have hν : (5.4e-53 : ℝ) ≤ QEG.N.Principle.nuQEG := by unfold QEG.N.Principle.nuQEG; linarith
  have hγ0 : 0 < QEG.N.Principle.gammaQEG := by linarith
  -- the steps beyond the range repeat the last step; they never enter a finite-range orbit
  let m : ℕ → ℕ := fun n => min n (N - 1)
  have hm : ∀ n, m n < N := fun n => by simp only [m]; omega
  have hmn : ∀ n < N, m n = n := fun n hn => by simp only [m]; omega
  have hr := QEG.PaperVN.PoleCells.remaindersW_running (fun n => q (m n)) (fun n => hq _ (hm n))
    (fun n => rτ (m n)) (fun n => rS (m n)) (fun n => lτa _ (hm n)) (fun n => lτb _ (hm n))
    (fun n => lSa _ (hm n)) (fun n => lSb _ (hm n))
  obtain ⟨μτ, μS, F, hτN, hSN⟩ := finite_existsR FW hν hγ0 g2 hr N
  have back : ∀ {x y : ℕ → ℝ}, CellFlowR QEG.N.Principle.gammaQEG N fa fb fc x y
      (fun n => rτ (m n) (x n) (y n)) (fun n => rS (m n) (x n) (y n)) →
      CellFlowR QEG.N.Principle.gammaQEG N fa fb fc x y (fun n => rτ n (x n) (y n)) (fun n => rS n (x n) (y n)) :=
    fun F => F.congr (fun n hn => by simp only [hmn n hn]) (fun n hn => by simp only [hmn n hn])
  have fwd : ∀ {x y : ℕ → ℝ}, CellFlowR QEG.N.Principle.gammaQEG N fa fb fc x y
      (fun n => rτ n (x n) (y n)) (fun n => rS n (x n) (y n)) →
      CellFlowR QEG.N.Principle.gammaQEG N fa fb fc x y
        (fun n => rτ (m n) (x n) (y n)) (fun n => rS (m n) (x n) (y n)) :=
    fun F => F.congr (fun n hn => by simp only [hmn n hn]) (fun n hn => by simp only [hmn n hn])
  refine ⟨μτ, μS, back F, hτN, hSN, finite_boundsR FW hν hγ0 g2 F hτN hSN,
    fun μτ' μS' F' hτ' => ⟨?_, fun hS' => ?_⟩⟩
  · exact finite_sensitivityR FW hγ0 g2 hr F (fwd F') (by rw [hτN, hτ']) hSN
  · obtain ⟨a, b⟩ := finite_uniqueR FW hγ0 g2 hr F (fwd F') (by rw [hτN, hτ']) (by rw [hSN, hS'])
    exact ⟨a.symm, b.symm⟩


omit FW in
/-- **The factor window from the quartic window** (`carrier_window_nstar`): the normalized quartic
coordinates `u_i(min(n, N))/u_i(0)` obey `FactorWin`. -/
theorem factorWin_of_window (u : Fin 3 → ℕ → ℝ) (N : ℕ) (hu0 : ∀ i, 0 < u i 0)
    (W : ∀ n ≤ N, ∀ i, u i 0 * (7 / 9 - 1e-24) ≤ u i n ∧ u i n ≤ u i 0 * (1 + 1e-24) ∧
      u i 0 * (1 - n * 1.1e-92) ≤ u i n ∧ u i n ≤ u i 0 * (1 + n * 1.1e-92)) :
    FactorWin (fun n => u 0 (min n N) / u 0 0) (fun n => u 1 (min n N) / u 1 0)
      (fun n => u 2 (min n N) / u 2 0) := by
  have one : ∀ i n, Wf (u i (min n N) / u i 0) ∧ |u i (min n N) / u i 0 - 1| ≤ n * 1.1e-92 := by
    intro i n
    obtain ⟨a, b, c, d⟩ := W (min n N) (min_le_right _ _) i
    have h0 := hu0 i
    have hm : ((min n N : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_left n N
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ h0]; nlinarith
    · rw [div_le_iff₀ h0]; linarith
    · rw [abs_le]; constructor
      · rw [le_sub_iff_add_le, show -(↑n * 1.1e-92 : ℝ) + 1 = 1 - n * 1.1e-92 by ring, le_div_iff₀ h0]; nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ h0]; nlinarith
  exact ⟨fun n => ⟨(one 0 n).1, (one 1 n).1, (one 2 n).1⟩, fun n => ⟨(one 0 n).2, (one 1 n).2, (one 2 n).2⟩⟩

end QEG.PaperVN.PoleRunning
