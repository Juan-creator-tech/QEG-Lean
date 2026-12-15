module

public import QEG.PaperII.PhaseVariation

@[expose] public section

/-!
# The phase stress as Hilbert source, at field level

A metric field `g` (continuous, symmetric, invertible at every point), a phase curvature
field `f` (continuous, antisymmetric) and a metric variation `δ` (continuous, symmetric,
with compact support). The change of the phase action along `g + sδ` is
`ΔS(s) = ∫ (L(g + sδ) - L(g))`, with `L(G) = -(Z/4) Φ(G⁻¹, f) √|det G|`.

* `phase_field_variation`: `ΔS` is differentiable at `0` and
  `ΔS'(0) = ∫ -(Z/2) √|det g| (tr(δ g⁻¹ f g⁻¹ f g⁻¹) + ¼ Φ tr(g⁻¹ δ))`,
  the integral of the pointwise variation `phase_metric_variation`, i.e. of
  `-(1/2c) T^{ρσ} δ_{ρσ} √|det g|` with `T` the phase stress.

Differentiation under the integral sign is justified by a uniform bound on a compact
neighbourhood: invertibility persists for small `s` on the support of `δ` (tube lemma) and
the derivative is continuous there.
-/

namespace QEG.Unification

open MeasureTheory Matrix Filter Topology QEG.PaperII

local notation "X" => (Fin 4 → ℝ)
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

/-- Phase density as a function of a metric, an inverse metric and a curvature. -/
noncomputable def Lph' (Z : ℝ) (G Gi F : M4) : ℝ := -(Z / 4) * ffG Gi F * Real.sqrt |G.det|

/-- Phase density at a metric `G` and curvature `F`. -/
noncomputable def Lph (Z : ℝ) (G F : M4) : ℝ := Lph' Z G G⁻¹ F

/-- Pointwise variation as a function of a metric, an inverse metric, a variation and a
curvature. -/
noncomputable def Dph' (Z : ℝ) (G Gi δ F : M4) : ℝ :=
  -(Z / 2) * Real.sqrt |G.det| * (trace (δ * (Gi * F * Gi * F * Gi)) +
    (1 / 4) * ffG Gi F * trace (Gi * δ))

/-- Pointwise metric variation of the phase density. -/
noncomputable def Dph (Z : ℝ) (G δ F : M4) : ℝ := Dph' Z G G⁻¹ δ F

/-- Change of the phase action. -/
noncomputable def phaseDeltaS (Z : ℝ) (g δ f : X → M4) (s : ℝ) : ℝ :=
  ∫ x, (Lph Z (g x + s • δ x) (f x) - Lph Z (g x) (f x))

theorem continuous_ffG : Continuous (fun p : M4 × M4 => ffG p.1 p.2) := by
  unfold ffG
  fun_prop

theorem continuousAt_inv_of_unit {A : M4} (h : IsUnit A.det) : ContinuousAt Inv.inv A := by
  refine continuousAt_matrix_inv A ?_
  have hne : A.det ≠ 0 := h.ne_zero
  have : (Ring.inverse : ℝ → ℝ) = fun t => t⁻¹ := by funext t; simp [Ring.inverse_eq_inv']
  rw [this]
  exact continuousAt_inv₀ hne

theorem continuous_Lph' (Z : ℝ) : Continuous (fun p : M4 × M4 × M4 => Lph' Z p.1 p.2.1 p.2.2) := by
  have h := continuous_ffG
  unfold Lph'
  have h2 : Continuous (fun p : M4 × M4 × M4 => ffG p.2.1 p.2.2) :=
    h.comp (continuous_snd.fst.prodMk continuous_snd.snd)
  have h3 : Continuous (fun p : M4 × M4 × M4 => p.1.det) := continuous_fst.matrix_det
  exact (continuous_const.mul h2).mul h3.abs.sqrt

theorem continuous_Dph' (Z : ℝ) :
    Continuous (fun p : M4 × M4 × M4 × M4 => Dph' Z p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h := continuous_ffG
  unfold Dph'
  have h2 : Continuous (fun p : M4 × M4 × M4 × M4 => ffG p.2.1 p.2.2.2) :=
    h.comp (f := fun p : M4 × M4 × M4 × M4 => (p.2.1, p.2.2.2)) (by fun_prop)
  have h3 : Continuous (fun p : M4 × M4 × M4 × M4 => p.1.det) := continuous_fst.matrix_det
  have h4 : Continuous (fun p : M4 × M4 × M4 × M4 =>
      trace (p.2.2.1 * (p.2.1 * p.2.2.2 * p.2.1 * p.2.2.2 * p.2.1))) := by
    exact (continuous_snd.snd.fst.matrix_mul (((((continuous_snd.fst.matrix_mul
      continuous_snd.snd.snd).matrix_mul continuous_snd.fst).matrix_mul
      continuous_snd.snd.snd).matrix_mul continuous_snd.fst))).matrix_trace
  have h5 : Continuous (fun p : M4 × M4 × M4 × M4 => trace (p.2.1 * p.2.2.1)) :=
    (continuous_snd.fst.matrix_mul continuous_snd.snd.fst).matrix_trace
  exact (continuous_const.mul h3.abs.sqrt).mul (h4.add ((continuous_const.mul h2).mul h5))

/-- **Metric variation of the phase action at field level.** -/
theorem phase_field_variation (Z : ℝ) {g δ f : X → M4} (hg : Continuous g)
    (hgu : ∀ x, IsUnit (g x).det) (hgs : ∀ x, (g x)ᵀ = g x) (hδ : Continuous δ)
    (hδs : ∀ x, (δ x)ᵀ = δ x) (hδc : HasCompactSupport δ) (hf : Continuous f)
    (hfa : ∀ x, (f x)ᵀ = -f x) :
    HasDerivAt (phaseDeltaS Z g δ f) (∫ x, Dph Z (g x) (δ x) (f x)) 0 := by
  set K := tsupport δ
  have hK : IsCompact K := hδc
  have hδ0 : ∀ x, x ∉ K → δ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hG : Continuous (fun p : ℝ × X => g p.2 + p.1 • δ p.2) := by fun_prop
  have hdet : Continuous (fun p : ℝ × X => (g p.2 + p.1 • δ p.2).det) := hG.matrix_det
  -- invertibility persists near `s = 0`, uniformly on the support
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K, (g x + s • δ x).det ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have h0 : (fun p : ℝ × X => (g p.2 + p.1 • δ p.2).det) (0, y) ≠ 0 := by
      simpa using (hgu y).ne_zero
    exact hdet.continuousAt.eventually_ne h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hall : ∀ s : ℝ, |s| < ε → ∀ x, IsUnit (g x + s • δ x).det := by
    intro s hs x
    refine isUnit_iff_ne_zero.mpr ?_
    by_cases hx : x ∈ K
    · exact hball (by simpa [Real.dist_eq] using hs) x hx
    · simpa [hδ0 x hx] using (hgu x).ne_zero
  set ε' := ε / 2 with hεe
  have hε' : 0 < ε' := by positivity
  -- continuity of the integrand and of its derivative
  have hInvAt : ∀ p : ℝ × X, |p.1| < ε →
      ContinuousAt (fun q : ℝ × X => (g q.2 + q.1 • δ q.2)⁻¹) p := fun p hp =>
    (continuousAt_inv_of_unit (hall p.1 hp p.2)).comp
      (f := fun q : ℝ × X => g q.2 + q.1 • δ q.2) hG.continuousAt
  have hDcont : ∀ p : ℝ × X, |p.1| < ε →
      ContinuousAt (fun q : ℝ × X => Dph Z (g q.2 + q.1 • δ q.2) (δ q.2) (f q.2)) p := by
    intro p hp
    have := (continuous_Dph' Z).continuousAt.comp (x := p)
      (hG.continuousAt.prodMk ((hInvAt p hp).prodMk ((hδ.comp continuous_snd).continuousAt.prodMk
        (hf.comp continuous_snd).continuousAt)))
    exact this
  -- the compact set and the bound
  set Q := Metric.closedBall (0 : ℝ) ε' ×ˢ K
  have hQ : IsCompact Q := (isCompact_closedBall _ _).prod hK
  have hcontQ : ContinuousOn (fun q : ℝ × X => Dph Z (g q.2 + q.1 • δ q.2) (δ q.2) (f q.2)) Q := by
    intro p hp
    have h1 : |p.1| < ε := by
      have := (Set.mem_prod.mp hp).1
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith [hεe]
    exact (hDcont p h1).continuousWithinAt
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hcontQ
  have hzero : ∀ (s : ℝ) (x : X), x ∉ K → Dph Z (g x + s • δ x) (δ x) (f x) = 0 := by
    intro s x hx; simp [Dph, Dph', hδ0 x hx]
  -- apply differentiation under the integral
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => Lph Z (g x + s • δ x) (f x) - Lph Z (g x) (f x))
    (F' := fun s x => Dph Z (g x + s • δ x) (δ x) (f x))
    (bound := K.indicator fun _ => C) (x₀ := (0 : ℝ))
    (Metric.ball_mem_nhds 0 hε') ?meas ?int ?meas' ?bnd ?bint ?diff
  · convert key.2 using 1
    · funext n; rfl
    · simp
  case meas =>
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    have hs' : |s| < ε := by simpa [Real.dist_eq] using hs
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hinv : ContinuousAt (fun y => (g y + s • δ y)⁻¹) x :=
      (continuousAt_inv_of_unit (hall s hs' x)).comp (f := fun y => g y + s • δ y)
        (by fun_prop : Continuous fun y => g y + s • δ y).continuousAt
    have hinv0 : ContinuousAt (fun y => (g y)⁻¹) x :=
      (continuousAt_inv_of_unit (hgu x)).comp (f := g) hg.continuousAt
    have a1 := (continuous_Lph' Z).continuousAt.comp (x := x)
      ((by fun_prop : Continuous fun y => g y + s • δ y).continuousAt.prodMk
        (hinv.prodMk hf.continuousAt))
    have a2 := (continuous_Lph' Z).continuousAt.comp (x := x)
      (hg.continuousAt.prodMk (hinv0.prodMk hf.continuousAt))
    exact a1.sub a2
  case int => simp
  case meas' =>
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun x => ?_)
    have := (hDcont (0, x) (by simpa using hε)).comp (x := x)
      (continuousAt_const.prodMk continuousAt_id)
    exact this
  case bnd =>
    refine Filter.Eventually.of_forall fun x s hs => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      refine hC (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩
    · rw [Set.indicator_of_notMem hx, hzero s x hx, norm_zero]
  case bint =>
    exact (integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator
      (isClosed_tsupport δ).measurableSet
  case diff =>
    refine Filter.Eventually.of_forall fun x s hs => ?_
    have hs' : |s| < ε := by
      have : dist s 0 < ε' := hs
      rw [Real.dist_eq, sub_zero] at this; linarith [hεe]
    have hsym : (g x + s • δ x)ᵀ = g x + s • δ x := by
      rw [transpose_add, transpose_smul, hgs, hδs]
    have hv := phase_metric_variation Z (g x + s • δ x) (δ x) (f x) (hall s hs' x) hsym (hδs x)
      (hfa x)
    have hv0 : HasDerivAt (fun t => -(Z / 4) * ffG (g x + s • δ x + t • δ x)⁻¹ (f x) *
        Real.sqrt |(g x + s • δ x + t • δ x).det|) (Dph Z (g x + s • δ x) (δ x) (f x)) (s - s) := by
      rw [sub_self]; exact hv
    have hv' := hv0.comp_sub_const s s
    have e : (fun t => -(Z / 4) * ffG (g x + s • δ x + (t - s) • δ x)⁻¹ (f x) *
        Real.sqrt |(g x + s • δ x + (t - s) • δ x).det|) =
        fun t => Lph Z (g x + t • δ x) (f x) := by
      funext t
      have : g x + s • δ x + (t - s) • δ x = g x + t • δ x := by
        rw [sub_smul]; abel
      rw [this]; rfl
    rw [e] at hv'
    exact hv'.sub_const _

end QEG.Unification
