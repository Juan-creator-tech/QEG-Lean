module

public import QEG.Unification.Chain.Palatini

/-!
# The first variation of the Einstein–Hilbert action

**Starting points**: `palatini` (`Palatini`) and `Wd_line` of Paper I.

`hilbert_variation`: for a metric `G` of class `C²` and a symmetric variation `δ` with compact support, the derivative at `t = 0` of
`∫ (√|G+tδ| R[G+tδ] − √|G| R[G])` is `−∫ √|G| (R^{ab} − ½ G^{ab} R) δ_{ab}`: the whole nonlinear Einstein tensor.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.Connection QEG.PaperI.EH Filter Topology

variable {d : ℕ}

/-! ### bounds that are uniform on a compact set -/

/-- `w(t, ·) = O(t)` on `K` -/
def Lin0 (K : Set (Fin d → ℝ)) (w : ℝ → (Fin d → ℝ) → ℝ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, |w t x| ≤ B * |t|
/-- `w(t, ·) = O(1)` on `K` -/
def Bdd0 (K : Set (Fin d → ℝ)) (w : ℝ → (Fin d → ℝ) → ℝ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, |w t x| ≤ B

theorem uniform_of_local {K : Set (Fin d → ℝ)} (hK : IsCompact K) {P : ℝ → ℝ → (Fin d → ℝ) → Prop} (hmono : ∀ B B' t x, B ≤ B' → P B t x → P B' t x)
    (h : ∀ x ∈ K, ∃ B, ∀ᶠ p : ℝ × (Fin d → ℝ) in 𝓝 (0, x), P B p.1 p.2) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, P B t x := by
  refine hK.induction_on (p := fun s => ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ s, P B t x) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s s' hs ⟨B, h0, hB⟩
    exact ⟨B, h0, hB.mono fun t ht x hx => ht x (hs hx)⟩
  · rintro s s' ⟨B, h0, hB⟩ ⟨B', h0', hB'⟩
    refine ⟨max B B', le_max_of_le_left h0, ?_⟩
    filter_upwards [hB, hB'] with t h1 h2 x hx
    rcases hx with hx | hx
    · exact hmono _ _ _ _ (le_max_left _ _) (h1 x hx)
    · exact hmono _ _ _ _ (le_max_right _ _) (h2 x hx)
  · intro x hx
    obtain ⟨B, hB⟩ := h x hx
    rw [nhds_prod_eq] at hB
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hB
    refine ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, max B 0, le_max_right _ _, hp.mono fun t ht y hy => hmono _ _ _ _ (le_max_left _ _) (hpq ht hy)⟩

theorem bdd_of_cont {K : Set (Fin d → ℝ)} (hK : IsCompact K) {w : ℝ → (Fin d → ℝ) → ℝ} (h : ∀ x ∈ K, ContinuousAt (fun p : ℝ × (Fin d → ℝ) => w p.1 p.2) (0, x)) : Bdd0 K w := by
  refine uniform_of_local hK (P := fun B t x => |w t x| ≤ B) (fun _ _ _ _ h1 h2 => h2.trans h1) fun x hx => ⟨|w 0 x| + 1, ?_⟩
  filter_upwards [(h x hx).abs.eventually (gt_mem_nhds (lt_add_one |w 0 x|))] with p hp using hp.le

theorem lin_of_c1 {K : Set (Fin d → ℝ)} (hK : IsCompact K) {w : ℝ → (Fin d → ℝ) → ℝ} (h : ∀ x ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × (Fin d → ℝ) => w p.1 p.2) (0, x)) :
    Lin0 K fun t x => w t x - w 0 x := by
  refine uniform_of_local hK (P := fun B t x => |w t x - w 0 x| ≤ B * |t|) (fun _ _ _ _ h1 h2 => h2.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))) fun x hx => ?_
  obtain ⟨L, s, hs, hL⟩ := (h x hx).exists_lipschitzOnWith
  refine ⟨L, ?_⟩
  have h2 : ∀ᶠ p : ℝ × (Fin d → ℝ) in 𝓝 (0, x), ((0 : ℝ), p.2) ∈ s := by
    have : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => ((0 : ℝ), p.2)) (0, x) := by fun_prop
    exact this.eventually hs
  filter_upwards [hs, h2] with p h1 h2
  have h3 := hL.dist_le_mul _ h1 _ h2
  rw [Real.dist_eq] at h3
  refine h3.trans_eq ?_
  congr 1
  rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg _)]

theorem Lin0.mul {K : Set (Fin d → ℝ)} {w r : ℝ → (Fin d → ℝ) → ℝ} (h1 : Lin0 K w) (h2 : Bdd0 K r) : Lin0 K fun t x => w t x * r t x := by
  obtain ⟨B, hB, h1⟩ := h1
  obtain ⟨B', hB', h2⟩ := h2
  refine ⟨B * B', mul_nonneg hB hB', ?_⟩
  filter_upwards [h1, h2] with t h1 h2 x hx
  rw [abs_mul]
  calc _ ≤ (B * |t|) * B' := mul_le_mul (h1 x hx) (h2 x hx) (abs_nonneg _) (mul_nonneg hB (abs_nonneg _))
    _ = _ := by ring

theorem Lin0.add {K : Set (Fin d → ℝ)} {w r : ℝ → (Fin d → ℝ) → ℝ} (h1 : Lin0 K w) (h2 : Lin0 K r) : Lin0 K fun t x => w t x + r t x := by
  obtain ⟨B, hB, h1⟩ := h1
  obtain ⟨B', hB', h2⟩ := h2
  refine ⟨B + B', add_nonneg hB hB', ?_⟩
  filter_upwards [h1, h2] with t h1 h2 x hx
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 x hx) (h2 x hx))

theorem Lin0.sum {K : Set (Fin d → ℝ)} {κ : Type*} (s : Finset κ) {w : κ → ℝ → (Fin d → ℝ) → ℝ} (h : ∀ i, Lin0 K (w i)) : Lin0 K fun t x => ∑ i ∈ s, w i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Lin0.neg {K : Set (Fin d → ℝ)} {w : ℝ → (Fin d → ℝ) → ℝ} (h : Lin0 K w) : Lin0 K fun t x => -w t x := by
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB, h.mono fun t ht x hx => by rw [abs_neg]; exact ht x hx⟩

theorem Lin0.bdd {K : Set (Fin d → ℝ)} {w : ℝ → (Fin d → ℝ) → ℝ} (h : Lin0 K w) : Bdd0 K w := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, ?_⟩
  filter_upwards [h, Metric.ball_mem_nhds (0 : ℝ) one_pos] with t h1 h2 x hx
  have : |t| ≤ 1 := by simpa using (mem_ball_zero_iff.1 h2).le
  exact (h1 x hx).trans (mul_le_of_le_one_right hB this)

/-- **Differentiation of an integral with uniform linear bound.** -/
theorem deriv_integral_of_lin {K : Set (Fin d → ℝ)} (hK : IsCompact K) {f : ℝ → (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → ℝ} (h0 : ∀ x, f 0 x = 0) (hsup : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, x ∉ K → f t x = 0)
    (hlin : Lin0 K f) (hmeas : ∀ᶠ t in 𝓝 (0 : ℝ), Continuous (f t)) (hder : ∀ x, HasDerivAt (fun t => f t x) (g x) 0) :
    HasDerivAt (fun t => ∫ x, f t x) (∫ x, g x) 0 := by
  obtain ⟨B, hB, hlin⟩ := hlin
  rw [hasDerivAt_iff_tendsto_slope]
  have e : slope (fun t => ∫ x, f t x) 0 = fun t => ∫ x, t⁻¹ * f t x := by
    funext t
    simp only [slope_def_field, h0, integral_zero, sub_zero, integral_const_mul]
    ring
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => B) ?_ ?_ ?_ ?_
  · filter_upwards [hmeas.filter_mono nhdsWithin_le_nhds] with t ht
    exact (continuous_const.mul ht).aestronglyMeasurable
  · filter_upwards [hlin.filter_mono nhdsWithin_le_nhds, hsup.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2 ht
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_inv]
      have : 0 < |t| := abs_pos.2 ht
      rw [inv_mul_le_iff₀ this, mul_comm]
      exact h1 x hx
    · rw [Set.indicator_of_notMem hx, h2 x hx]; simp
  · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_ne_top)
  · refine Eventually.of_forall fun x => ?_
    have := hasDerivAt_iff_tendsto_slope.1 (hder x)
    refine this.congr fun t => ?_
    simp only [slope_def_field, h0, sub_zero]; ring

/-! ### the line of metrics -/

/-- the line of metrics -/
def lineG (G δ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (y : (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ := G y + t • δ y

section line
variable {G δ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ a b, ContDiff ℝ 2 fun y => G y a b) (hδ : ∀ a b, ContDiff ℝ 2 fun y => δ y a b) (hd : ∀ y, (G y).det ≠ 0)
include hG hδ

theorem line_cd (t : ℝ) (a b : Fin d) : ContDiff ℝ 2 fun y => lineG G δ t y a b := (hG a b).add (contDiff_const.mul (hδ a b))

theorem line_joint (a b : Fin d) : ContDiff ℝ 2 fun p : ℝ × (Fin d → ℝ) => lineG G δ p.1 p.2 a b :=
  ((hG a b).comp contDiff_snd).add (contDiff_fst.mul ((hδ a b).comp contDiff_snd))

theorem line_dG (t : ℝ) (y : (Fin d → ℝ)) (μ a b : Fin d) : dG (lineG G δ t) y μ a b = dG G y μ a b + t * dG δ y μ a b := by
  show pd (fun y => G y a b + t * δ y a b) μ y = _
  have h1 : DifferentiableAt ℝ (fun y => G y a b) y := (hG a b).differentiable (by norm_num) y
  have h2 : DifferentiableAt ℝ (fun y => δ y a b) y := (hδ a b).differentiable (by norm_num) y
  unfold pd dG
  rw [fderiv_fun_add h1 (h2.const_mul t), fderiv_const_mul h2]
  simp [pd]

omit hG hδ in
theorem pd_cd {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (μ : Fin d) : ContDiff ℝ 1 fun y => pd F μ y :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem line_dG_joint (μ a b : Fin d) : ContDiff ℝ 1 fun p : ℝ × (Fin d → ℝ) => dG (lineG G δ p.1) p.2 μ a b := by
  simp only [line_dG hG hδ]
  exact ((pd_cd (hG a b) μ).comp contDiff_snd).add (contDiff_fst.mul ((pd_cd (hδ a b) μ).comp contDiff_snd))

/-- the connection is jointly regular along the line -/
theorem line_chr {t : ℝ} {x : (Fin d → ℝ)} (ht : (lineG G δ t x).det ≠ 0) (ρ μ ν : Fin d) :
    ContDiffAt ℝ 1 (fun p : ℝ × (Fin d → ℝ) => christoffel (lineG G δ p.1) p.2 ρ μ ν) (t, x) :=
  cd_Ga (G := fun p : ℝ × (Fin d → ℝ) => lineG G δ p.1 p.2) (P := fun p => dG (lineG G δ p.1) p.2)
    (fun a b => ((line_joint hG hδ a b).of_le (by norm_num)).contDiffAt) ht (fun κ a b => (line_dG_joint hG hδ κ a b).contDiffAt) ρ μ ν

theorem line_det_open {t : ℝ} {x : (Fin d → ℝ)} (ht : (lineG G δ t x).det ≠ 0) : ∀ᶠ p : ℝ × (Fin d → ℝ) in 𝓝 (t, x), (lineG G δ p.1 p.2).det ≠ 0 :=
  (cd_det (k := 2) (G := fun p : ℝ × (Fin d → ℝ) => lineG G δ p.1 p.2) fun a b => (line_joint hG hδ a b).contDiffAt).continuousAt.eventually_ne ht

/-- the first derivatives of the connection are jointly continuous along the line -/
theorem line_pd_chr {t : ℝ} {x : (Fin d → ℝ)} (ht : (lineG G δ t x).det ≠ 0) (ρ μ ν κ : Fin d) :
    ContinuousAt (fun p : ℝ × (Fin d → ℝ) => pd (fun y => christoffel (lineG G δ p.1) y ρ μ ν) κ p.2) (t, x) := by
  let Φ : ℝ × (Fin d → ℝ) → ℝ := fun p => christoffel (lineG G δ p.1) p.2 ρ μ ν
  have h1 : ∀ᶠ p : ℝ × (Fin d → ℝ) in 𝓝 (t, x), pd (fun y => christoffel (lineG G δ p.1) y ρ μ ν) κ p.2 = fderiv ℝ Φ p (0, Pi.single κ 1) := by
    filter_upwards [line_det_open hG hδ ht] with p hp
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ p) p := ((line_chr hG hδ (t := p.1) (x := p.2) hp ρ μ ν).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y : (Fin d → ℝ) => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) p.2 := hasFDerivAt_prodMk_right p.1 p.2
    have h4 : HasFDerivAt (fun y => Φ (p.1, y)) ((fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) p.2 := by
      have h2' : HasFDerivAt Φ (fderiv ℝ Φ p) ((fun y : Fin d → ℝ => (p.1, y)) p.2) := h2
      exact h2'.comp p.2 h3
    show fderiv ℝ (fun y => Φ (p.1, y)) p.2 _ = _
    rw [h4.fderiv]; rfl
  refine ContinuousAt.congr ?_ (h1.mono fun _ h => h.symm)
  have h5 : ContinuousAt (fderiv ℝ Φ) (t, x) := ((line_chr hG hδ ht ρ μ ν).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact h5.clm_apply continuousAt_const

theorem line_ricci {t : ℝ} {x : (Fin d → ℝ)} (ht : (lineG G δ t x).det ≠ 0) (σ ν : Fin d) :
    ContinuousAt (fun p : ℝ × (Fin d → ℝ) => ricci (lineG G δ p.1) p.2 σ ν) (t, x) := by
  have c := fun a b c => (line_chr hG hδ ht a b c).continuousAt
  unfold ricci riemann
  exact tendsto_finsetSum _ fun ρ _ => ((line_pd_chr hG hδ ht _ _ _ _).sub (line_pd_chr hG hδ ht _ _ _ _)).add
    (tendsto_finsetSum _ fun l _ => ((c _ _ _).mul (c _ _ _)).sub ((c _ _ _).mul (c _ _ _)))

theorem line_Wd {t : ℝ} {x : (Fin d → ℝ)} (ht : (lineG G δ t x).det ≠ 0) (a b : Fin d) : ContDiffAt ℝ 1 (fun p : ℝ × (Fin d → ℝ) => Wd (lineG G δ p.1 p.2) a b) (t, x) :=
  cd_Wd (G := fun p : ℝ × (Fin d → ℝ) => lineG G δ p.1 p.2) (fun a b => ((line_joint hG hδ a b).of_le (by norm_num)).contDiffAt) ht a b

end line

/-! ### the variation -/

/-- `√|G| R[G]` -/
noncomputable def ehD (G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ := Real.sqrt |(G x).det| * QEG.Connection.scalar G x

/-- **The Einstein tensor**, with upper indices: `R^{ab} − ½ G^{ab} R`. -/
noncomputable def einU (G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (a b : Fin d) : ℝ :=
  ((G x)⁻¹ * Matrix.of (ricci G x) * (G x)⁻¹) a b - 1 / 2 * QEG.Connection.scalar G x * (G x)⁻¹ a b

theorem ehD_eq (G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ehD G x = ∑ σ, ∑ ν, Wd (G x) σ ν * ricci G x σ ν := by
  unfold ehD QEG.Connection.scalar Wd
  simp only [Finset.mul_sum, mul_assoc]

/-- the variation of `√|G| G^{σν}` against the Ricci tensor is the Einstein tensor against the variation of the metric -/
theorem dWd_ricci (G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (hs : (G x)ᵀ = G x) {Q : Matrix (Fin d) (Fin d) ℝ} :
    ∑ σ, ∑ ν, dWd (G x) Q σ ν * ricci G x σ ν = -(Real.sqrt |(G x).det| * ∑ a, ∑ b, einU G x a b * Q a b) := by
  have hi : ((G x)⁻¹)ᵀ = (G x)⁻¹ := by rw [transpose_nonsing_inv, hs]
  have hi' : ∀ a b, (G x)⁻¹ a b = (G x)⁻¹ b a := fun a b => congrFun (congrFun hi b) a
  set I := (G x)⁻¹
  set S := Matrix.of (ricci G x) with hS
  have h1 : ∑ σ, ∑ ν, (I * Q * I) σ ν * ricci G x σ ν = ∑ a, ∑ b, (I * S * I) a b * Q a b := by
    have p : ∀ A B : Matrix (Fin d) (Fin d) ℝ, ∑ a, ∑ b, A a b * B a b = trace (Aᵀ * B) := fun A B => by
      rw [Finset.sum_comm]; simp only [trace, diag, Matrix.mul_apply, transpose_apply]
    have e1 : ∑ σ, ∑ ν, (I * Q * I) σ ν * ricci G x σ ν = trace ((I * Q * I)ᵀ * S) := p _ S
    rw [e1, p, transpose_mul, transpose_mul, transpose_mul, transpose_mul, hi]
    rw [← trace_transpose (I * (Qᵀ * I) * S)]
    simp only [transpose_mul, transpose_transpose, hi]
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : trace (I * Q) = ∑ a, ∑ b, I a b * Q a b := by
    simp only [trace, diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hi']
  have h3 : ∑ σ, ∑ ν, I σ ν * ricci G x σ ν = QEG.Connection.scalar G x := rfl
  have h4 : ∑ σ, ∑ ν, dWd (G x) Q σ ν * ricci G x σ ν =
      Real.sqrt |(G x).det| * (1 / 2 * trace (I * Q) * ∑ σ, ∑ ν, I σ ν * ricci G x σ ν - ∑ σ, ∑ ν, (I * Q * I) σ ν * ricci G x σ ν) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold dWd; ring
  have h5 : ∑ a, ∑ b, einU G x a b * Q a b = ∑ a, ∑ b, (I * S * I) a b * Q a b - 1 / 2 * QEG.Connection.scalar G x * ∑ a, ∑ b, I a b * Q a b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold einU; ring
  rw [h4, h5, h1, h2, h3]; ring

theorem deriv_mul_cont {w r : ℝ → ℝ} {w' : ℝ} (h : HasDerivAt w w' 0) (h0 : w 0 = 0) (hr : ContinuousAt r 0) : HasDerivAt (fun t => w t * r t) (w' * r 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  refine (h.mul (hr.tendsto.mono_left nhdsWithin_le_nhds)).congr fun t => ?_
  simp only [slope_def_field, h0, zero_mul, sub_zero]; ring

/-- the part of the variation that is not a divergence -/
noncomputable def varF (G δ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ σ, ∑ ν, ((Wd (lineG G δ t x) σ ν - Wd (lineG G δ 0 x) σ ν) * ricci (lineG G δ t) x σ ν +
    ∑ ρ, ∑ l, Wd (G x) σ ν * (dC G (lineG G δ t) x ρ ρ l * dC G (lineG G δ t) x l ν σ - dC G (lineG G δ t) x ρ ν l * dC G (lineG G δ t) x l ρ σ))

theorem lineG_zero (G δ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : lineG G δ 0 = G := by funext y; simp [lineG]

theorem line_det_all {G δ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ a b, ContDiff ℝ 2 fun y => G y a b) (hδ : ∀ a b, ContDiff ℝ 2 fun y => δ y a b)
    (hd : ∀ y, (G y).det ≠ 0) (hc : HasCompactSupport δ) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, (lineG G δ t y).det ≠ 0 := by
  have h : ∀ x ∈ tsupport δ, ∀ᶠ p : ℝ × (Fin d → ℝ) in 𝓝 (0, x), (lineG G δ p.1 p.2).det ≠ 0 := fun x _ =>
    line_det_open hG hδ (by rw [lineG_zero]; exact hd x)
  filter_upwards [hc.isCompact.eventually_forall_of_forall_eventually (P := fun t x => (lineG G δ t x).det ≠ 0) h] with t ht y
  by_cases hy : y ∈ tsupport δ
  · exact ht y hy
  · rw [lineG, image_eq_zero_of_notMem_tsupport hy, smul_zero, add_zero]; exact hd y

/-- **The first variation of the Einstein–Hilbert action**, on any nondegenerate metric of class `C²`. -/
theorem hilbert_variation {m : ℕ} {G δ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hG : ∀ a b, ContDiff ℝ 2 fun y => G y a b) (hs : ∀ y, (G y)ᵀ = G y)
    (hd : ∀ y, (G y).det ≠ 0) (hδ : ∀ a b, ContDiff ℝ 2 fun y => δ y a b) (hc : HasCompactSupport δ) :
    HasDerivAt (fun t : ℝ => ∫ x, (ehD (lineG G δ t) x - ehD G x)) (∫ x, -(Real.sqrt |(G x).det| * ∑ a, ∑ b, einU G x a b * δ x a b)) 0 := by
  have hK := hc.isCompact
  have h00 : ∀ x, (lineG G δ 0 x).det ≠ 0 := fun x => by rw [lineG_zero]; exact hd x
  have hall := line_det_all hG hδ hd hc
  -- outside the support nothing changes
  have hδ0 : ∀ x, x ∉ tsupport δ → δ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdδ : ∀ x, x ∉ tsupport δ → ∀ μ a b, dG δ x μ a b = 0 := fun x hx μ a b => by
    have h1 : (fun y => δ y a b) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport δ).isOpen_compl.mem_nhds hx] with y hy
      rw [hδ0 y hy]; rfl
    show fderiv ℝ (fun y => δ y a b) x _ = 0
    rw [h1.fderiv_eq]; simp
  have hC0 : ∀ t x, x ∉ tsupport δ → ∀ ρ μ ν, dC G (lineG G δ t) x ρ μ ν = 0 := fun t x hx ρ μ ν => by
    have e1 : lineG G δ t x = G x := by rw [lineG, hδ0 x hx, smul_zero, add_zero]
    have e2 : dG (lineG G δ t) x = dG G x := by
      funext κ; ext a b; rw [line_dG hG hδ, hdδ x hx, mul_zero, add_zero]
    unfold dC
    rw [christoffel_eq, christoffel_eq, e1, e2, sub_self]
  -- the variation is the integral of `varF`
  have hchr : ∀ t, (∀ y, (lineG G δ t y).det ≠ 0) → ∀ ρ μ ν, ContDiff ℝ 1 fun y => christoffel (lineG G δ t) y ρ μ ν := fun t ht ρ μ ν =>
    contDiff_iff_contDiffAt.2 fun x => (line_chr hG hδ (ht x) ρ μ ν).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hchr0 : ∀ ρ μ ν, ContDiff ℝ 1 fun y => christoffel G y ρ μ ν := fun ρ μ ν => by
    have := hchr 0 h00 ρ μ ν; rwa [lineG_zero] at this
  have hWd : ∀ t, (∀ y, (lineG G δ t y).det ≠ 0) → ∀ a b, ContDiff ℝ 1 fun y => Wd (lineG G δ t y) a b := fun t ht a b =>
    contDiff_iff_contDiffAt.2 fun x => (line_Wd hG hδ (ht x) a b).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hWd0 : ∀ a b, ContDiff ℝ 1 fun y => Wd (G y) a b := fun a b => by
    have := hWd 0 h00 a b; rwa [lineG_zero] at this
  have hric : ∀ t, (∀ y, (lineG G δ t y).det ≠ 0) → ∀ a b, Continuous fun y => ricci (lineG G δ t) y a b := fun t ht a b =>
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := fun y => (t, y)) (line_ricci hG hδ (ht x) a b) (by fun_prop)
  have hFc : ∀ t, (∀ y, (lineG G δ t y).det ≠ 0) → Continuous (varF G δ t) := fun t ht => by
    have c1 := fun a b c => ((hchr t ht a b c).sub (hchr0 a b c)).continuous
    refine continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun ν _ => ((((hWd t ht σ ν).continuous.sub (hWd 0 h00 σ ν).continuous)).mul (hric t ht σ ν)).add
      (continuous_finsetSum _ fun ρ _ => continuous_finsetSum _ fun l _ => (hWd0 σ ν).continuous.mul (((c1 _ _ _).mul (c1 _ _ _)).sub ((c1 _ _ _).mul (c1 _ _ _))))
  have hF0 : ∀ t x, x ∉ tsupport δ → varF G δ t x = 0 := fun t x hx => by
    have e1 : ∀ t, lineG G δ t x = G x := fun t => by rw [lineG, hδ0 x hx, smul_zero, add_zero]
    unfold varF
    simp [hC0 t x hx, e1]
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∫ x, (ehD (lineG G δ t) x - ehD G x) = ∫ x, varF G δ t x := by
    filter_upwards [hall] with t ht
    have hV : ∀ ρ, ContDiff ℝ 1 (Vp G (lineG G δ t) ρ) := fun ρ => by
      have c1 : ∀ a b c, ContDiff ℝ 1 fun y => dC G (lineG G δ t) y a b c := fun a b c => (hchr t ht a b c).sub (hchr0 a b c)
      exact ContDiff.sum fun σ _ => ContDiff.sum fun ν _ => ((hWd0 _ _).mul (c1 _ _ _)).sub ((hWd0 _ _).mul (c1 _ _ _))
    have hVc : ∀ ρ, HasCompactSupport (Vp G (lineG G δ t) ρ) := fun ρ => HasCompactSupport.intro hK fun x hx => by
      unfold Vp; simp [hC0 t x hx]
    have hpt : ∀ x, ehD (lineG G δ t) x - ehD G x = varF G δ t x + ∑ ρ, pd (Vp G (lineG G δ t) ρ) ρ x := fun x => by
      have h1 := palatini G (lineG G δ t) hG (line_cd hG hδ t) hs hd ht x
      have h2 : varF G δ t x = ∑ σ, ∑ ν, (Wd (lineG G δ t x) σ ν - Wd (G x) σ ν) * ricci (lineG G δ t) x σ ν +
          ∑ σ, ∑ ν, ∑ ρ, ∑ l, Wd (G x) σ ν * (dC G (lineG G δ t) x ρ ρ l * dC G (lineG G δ t) x l ν σ - dC G (lineG G δ t) x ρ ν l * dC G (lineG G δ t) x l ρ σ) := by
        unfold varF
        simp only [Finset.sum_add_distrib, lineG_zero]
      have h3 : ehD (lineG G δ t) x - ehD G x = ∑ σ, ∑ ν, (Wd (lineG G δ t x) σ ν - Wd (G x) σ ν) * ricci (lineG G δ t) x σ ν +
          ∑ σ, ∑ ν, Wd (G x) σ ν * (ricci (lineG G δ t) x σ ν - ricci G x σ ν) := by
        rw [ehD_eq, ehD_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ν _ => by ring
      rw [h3, h1, h2]; ring
    have hdc : ∀ ρ, Continuous fun x => pd (Vp G (lineG G δ t) ρ) ρ x := fun ρ => ((hV ρ).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdi : ∀ ρ, Integrable fun x => pd (Vp G (lineG G δ t) ρ) ρ x := fun ρ => (hdc ρ).integrable_of_hasCompactSupport ((hVc ρ).fderiv_apply (𝕜 := ℝ) _)
    simp only [hpt]
    rw [integral_add ((hFc t ht).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => hF0 t x hx)) (integrable_finsetSum _ fun ρ _ => hdi ρ),
      integral_finsetSum _ fun ρ _ => hdi ρ]
    have : ∀ ρ, ∫ x, pd (Vp G (lineG G δ t) ρ) ρ x = 0 := fun ρ => QEG.Moments.integral_fderiv_eq_zero (hV ρ) (hVc ρ) _
    simp [this]
  -- the derivative
  have hchr0' : ∀ x ∈ tsupport δ, ∀ ρ μ ν, ContDiffAt ℝ 1 (fun p : ℝ × (Fin m → ℝ) => christoffel (lineG G δ p.1) p.2 ρ μ ν) (0, x) :=
    fun x _ ρ μ ν => line_chr hG hδ (h00 x) ρ μ ν
  have hCl : ∀ ρ μ ν, Lin0 (tsupport δ) fun t x => dC G (lineG G δ t) x ρ μ ν := fun ρ μ ν => by
    have := lin_of_c1 hK (w := fun t x => christoffel (lineG G δ t) x ρ μ ν) fun x hx => hchr0' x hx ρ μ ν
    simp only [lineG_zero] at this
    exact this
  have hWb : ∀ σ ν, Bdd0 (tsupport δ) fun _ x => Wd (G x) σ ν := fun σ ν => bdd_of_cont hK fun x _ => ((hWd0 σ ν).continuous.comp continuous_snd).continuousAt
  have hlin : Lin0 (tsupport δ) (varF G δ) := by
    refine Lin0.sum _ fun σ => Lin0.sum _ fun ν => Lin0.add ?_ (Lin0.sum _ fun ρ => Lin0.sum _ fun l => ?_)
    · exact (lin_of_c1 hK (w := fun t x => Wd (lineG G δ t x) σ ν) fun x _ => line_Wd hG hδ (h00 x) σ ν).mul
        (bdd_of_cont hK fun x _ => line_ricci hG hδ (h00 x) σ ν)
    · have h1 := ((hCl ρ ρ l).mul (hCl l ν σ).bdd).add (((hCl ρ ν l).mul (hCl l ρ σ).bdd).neg)
      have h2 := h1.mul (hWb σ ν)
      refine (?_ : (fun t x => _) = _) ▸ h2
      funext t x; ring
  have hder : ∀ x, HasDerivAt (fun t => varF G δ t x) (-(Real.sqrt |(G x).det| * ∑ a, ∑ b, einU G x a b * δ x a b)) 0 := by
    intro x
    rw [← dWd_ricci G x (hs x)]
    have hι : ContDiffAt ℝ 1 (fun t : ℝ => (t, x)) 0 := contDiffAt_id.prodMk contDiffAt_const
    have hCd : ∀ ρ μ ν, DifferentiableAt ℝ (fun t => dC G (lineG G δ t) x ρ μ ν) 0 := fun ρ μ ν =>
      (((line_chr hG hδ (h00 x) ρ μ ν).comp (0 : ℝ) hι).differentiableAt (by simp)).sub_const _
    have hC00 : ∀ ρ μ ν, dC G (lineG G δ 0) x ρ μ ν = 0 := fun ρ μ ν => by unfold dC; rw [lineG_zero, sub_self]
    refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun ν _ => ?_
    have h1 : HasDerivAt (fun t => (Wd (lineG G δ t x) σ ν - Wd (lineG G δ 0 x) σ ν) * ricci (lineG G δ t) x σ ν) (dWd (G x) (δ x) σ ν * ricci G x σ ν) 0 := by
      have h2 := deriv_mul_cont (w := fun t => Wd (lineG G δ t x) σ ν - Wd (lineG G δ 0 x) σ ν) (r := fun t => ricci (lineG G δ t) x σ ν)
        ((Wd_line (G x) (δ x) (hd x) σ ν).sub_const _) (sub_self _)
        (ContinuousAt.comp (f := fun t : ℝ => (t, x)) (line_ricci hG hδ (h00 x) σ ν) hι.continuousAt)
      have h5 : ricci (lineG G δ 0) x σ ν = ricci G x σ ν := by rw [lineG_zero]
      rwa [h5] at h2
    have h3 : HasDerivAt (fun t => ∑ ρ, ∑ l, Wd (G x) σ ν * (dC G (lineG G δ t) x ρ ρ l * dC G (lineG G δ t) x l ν σ - dC G (lineG G δ t) x ρ ν l * dC G (lineG G δ t) x l ρ σ)) 0 0 := by
      have h4 : ∀ ρ l, HasDerivAt (fun t => Wd (G x) σ ν * (dC G (lineG G δ t) x ρ ρ l * dC G (lineG G δ t) x l ν σ - dC G (lineG G δ t) x ρ ν l * dC G (lineG G δ t) x l ρ σ)) 0 0 := fun ρ l => by
        have a1 := deriv_mul_cont (hCd ρ ρ l).hasDerivAt (hC00 _ _ _) (hCd l ν σ).continuousAt
        have a2 := deriv_mul_cont (hCd ρ ν l).hasDerivAt (hC00 _ _ _) (hCd l ρ σ).continuousAt
        have a3 := (a1.sub a2).const_mul (Wd (G x) σ ν)
        simpa [hC00] using a3
      have := HasDerivAt.fun_sum (u := Finset.univ) fun ρ _ => HasDerivAt.fun_sum (u := Finset.univ) fun l _ => h4 ρ l
      simpa using this
    have h6 := h1.add h3
    rw [add_zero] at h6
    exact h6
  have hfin := deriv_integral_of_lin hK (f := varF G δ) (g := fun x => -(Real.sqrt |(G x).det| * ∑ a, ∑ b, einU G x a b * δ x a b))
    (fun x => by unfold varF dC; simp [lineG_zero]) (Eventually.of_forall fun t x hx => hF0 t x hx) hlin (hall.mono fun t ht => hFc t ht) hder
  exact hfin.congr_of_eventuallyEq key

end QEG.Unification.Chain
