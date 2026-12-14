module

public import QEG.SimpleZero

@[expose] public section

/-!
# QEG, Paper I, §3.3: regularity read as "finite order"

The paper's regularity argument is read as: *every contribution belongs to some finite
order*. Two consequences are proved, with no analyticity and no smoothness assumed.

**Symbols (second order).** A homogeneous symbol whose leading contribution is of second
order (twice differentiable at the primitive zero, second derivative not identically zero)
has degree exactly `2` and *is* the quadratic form of its second derivative, on the whole
space (`symbol_quadratic`). This is the tensor counterpart of `U_constant_simple`.

**Fields (finite-order germs).** A field has at a point a first-order germ when its increment
is linear up to `o(h)` (`Germ1`). If the field and each quantity built from it that the paper
uses (its derivative) have first-order germs, and the last one varies continuously, the
field is `C²` (`contDiff_two_of_germs`). Nothing beyond the orders actually used is assumed.
-/

namespace QEG.AnalyticU

open Filter Topology

/-! ## One variable -/

/-- Degree one plus differentiability at `0` already gives linearity. -/
theorem linear_of_degree_one {f : ℝ → ℝ} (hf : Homogeneous f 1) {d : ℝ} (hd : HasDerivAt f d 0) :
    ∀ q, f q = d * q := by
  have hlin : ∀ l : ℝ, 0 < l → ∀ q, f (l * q) = l * f q := by
    intro l hl q; rw [hf l hl q, Real.rpow_one]
  have hf0 : f 0 = 0 := by
    have := hlin 2 two_pos 0; simp at this; linarith
  have hpos : ∀ t : ℝ, 0 < t → f t = t * f 1 := by
    intro t ht; have := hlin t ht 1; rwa [mul_one] at this
  have hneg : ∀ t : ℝ, t < 0 → f t = -t * f (-1) := by
    intro t ht; have := hlin (-t) (by linarith) (-1); rwa [mul_neg_one, neg_neg] at this
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hR : d = f 1 := by
    have ht : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
    have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t = f 1 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [slope_def_field, hpos t ht0, hf0, sub_zero, sub_zero]
      field_simp [ne_of_gt ht0]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hc.mono fun t h => h.symm))
  have hL : d = -f (-1) := by
    have ht : Tendsto (slope f 0) (𝓝[<] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
    have hc : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope f 0 t = -f (-1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t < 0 := ht
      have ht' : t ≠ 0 := ne_of_lt ht0
      rw [slope_def_field, hneg t ht0, hf0, sub_zero, sub_zero]
      field_simp
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hc.mono fun t h => h.symm))
  intro q
  rcases lt_trichotomy q 0 with hq | hq | hq
  · rw [hneg q hq, hL]; ring
  · rw [hq, hf0, mul_zero]
  · rw [hpos q hq, hR]; ring

/-- The derivative of a homogeneous function of degree `r` is homogeneous of degree `r - 1`. -/
theorem homogeneous_deriv {g g' : ℝ → ℝ} {r : ℝ} (hg : Homogeneous g r)
    (hd : ∀ t, HasDerivAt g (g' t) t) : Homogeneous g' (r - 1) := by
  intro l hl t
  have hl' : HasDerivAt (fun s : ℝ => l * s) l t := by
    simpa using (hasDerivAt_id t).const_mul l
  have h1 : HasDerivAt (fun s => g (l * s)) (g' (l * t) * l) t := (hd (l * t)).comp t hl'
  have h2 : HasDerivAt (fun s => l ^ r * g s) (l ^ r * g' t) t := (hd t).const_mul _
  have heq : (fun s => g (l * s)) = fun s => l ^ r * g s := funext (hg l hl)
  rw [heq] at h1
  have h3 := h1.unique h2
  rw [Real.rpow_sub_one (ne_of_gt hl), div_mul_eq_mul_div, eq_div_iff (ne_of_gt hl)]
  linarith

/-- **Degree two plus a second-order germ at `0` gives the exact quadratic.** -/
theorem quadratic_of_degree_two {g g' : ℝ → ℝ} (hg : Homogeneous g 2)
    (hd : ∀ t, HasDerivAt g (g' t) t) {d2 : ℝ} (hd2 : HasDerivAt g' d2 0) :
    ∀ t, g t = d2 / 2 * t ^ 2 := by
  have hg' : Homogeneous g' 1 := by
    have := homogeneous_deriv hg hd; norm_num at this; exact this
  have hlin := linear_of_degree_one hg' hd2
  have hg0 : g 0 = 0 := by
    have := hg 2 two_pos 0
    rw [mul_zero, Real.rpow_two] at this
    norm_num at this; linarith
  have hh : ∀ t, HasDerivAt (fun s => g s - d2 / 2 * s ^ 2) 0 t := by
    intro t
    have := (hd t).sub ((hasDerivAt_pow 2 t).const_mul (d2 / 2))
    convert this using 1
    rw [hlin t]; norm_num; ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt) (fun t => (hh t).deriv)
  intro t
  have := hc t 0
  rw [hg0] at this
  norm_num at this
  linarith

/-- **A second-order zero forces degree two and the exact quadratic.** -/
theorem quadratic_of_double_zero {g g' : ℝ → ℝ} {r d2 : ℝ} (hg : Homogeneous g r)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hd2 : HasDerivAt g' d2 0) (hd20 : d2 ≠ 0) :
    r = 2 ∧ ∀ t, g t = d2 / 2 * t ^ 2 := by
  have hr : r - 1 = 1 := degree_one_of_simple_zero (homogeneous_deriv hg hd) hd2 hd20
  have hr2 : r = 2 := by linarith
  subst hr2
  exact ⟨rfl, quadratic_of_degree_two hg hd hd2⟩

/-! ## Symbols on a vector space -/

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneity of a symbol under positive dilations. -/
def HomogeneousOn (f : E → ℝ) (r : ℝ) : Prop := ∀ l : ℝ, 0 < l → ∀ k, f (l • k) = l ^ r * f k

theorem line_homogeneous {f : E → ℝ} {r : ℝ} (hf : HomogeneousOn f r) (v : E) :
    Homogeneous (fun t : ℝ => f (t • v)) r := by
  intro l hl t; simp only; rw [mul_smul, hf l hl]

/-- **The tensor symbol is a quadratic form.** A homogeneous symbol, differentiable with
derivative `Df` that has a second derivative `D2` at the primitive zero, not identically zero
on the diagonal, has degree `2` and equals `½ D2 k k` for every `k`. -/
theorem symbol_quadratic {f : E → ℝ} {r : ℝ} (hf : HomogeneousOn f r)
    {Df : E → E →L[ℝ] ℝ} (hDf : ∀ k, HasFDerivAt f (Df k) k)
    {D2 : E →L[ℝ] E →L[ℝ] ℝ} (hD2 : HasFDerivAt Df D2 0) (hne : ∃ v, D2 v v ≠ 0) :
    r = 2 ∧ ∀ k, f k = 1 / 2 * D2 k k := by
  -- along each line: first and second derivatives
  have hline : ∀ v : E, ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • v) v t := fun v t => by
    simpa using (hasDerivAt_id t).smul_const v
  have hg : ∀ v : E, ∀ t, HasDerivAt (fun s : ℝ => f (s • v)) (Df (t • v) v) t := fun v t => by
    exact (hDf (t • v)).comp_hasDerivAt t (hline v t)
  have hg2 : ∀ v : E, HasDerivAt (fun s : ℝ => Df (s • v) v) (D2 v v) 0 := by
    intro v
    have h0 : HasFDerivAt Df D2 ((0 : ℝ) • v) := by rw [zero_smul]; exact hD2
    have hc : HasDerivAt (fun s : ℝ => Df (s • v)) (D2 v) 0 := h0.comp_hasDerivAt 0 (hline v 0)
    have := hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using this
  obtain ⟨v, hv⟩ := hne
  have hr := (quadratic_of_double_zero (line_homogeneous hf v) (hg v) (hg2 v) hv).1
  refine ⟨hr, fun k => ?_⟩
  subst hr
  have := quadratic_of_degree_two (line_homogeneous hf k) (hg k) (hg2 k) 1
  simp only [one_smul] at this
  rw [this]; ring

end Symbol

/-! ## Fields: finite-order germs give exactly the regularity used -/

section Fields

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A first-order germ at `x`: the increment is linear up to `o(h)`. -/
def Germ1 (φ : E → F) (x : E) (L : E →L[ℝ] F) : Prop :=
  (fun h : E => φ (x + h) - φ x - L h) =o[𝓝 0] fun h => h

theorem germ1_iff {φ : E → F} {x : E} {L : E →L[ℝ] F} : Germ1 φ x L ↔ HasFDerivAt φ L x :=
  hasFDerivAt_iff_isLittleO_nhds_zero.symm

/-- **Finite-order germs give `C¹`.** -/
theorem contDiff_one_of_germs {φ : E → F} {φ' : E → E →L[ℝ] F}
    (h1 : ∀ x, Germ1 φ x (φ' x)) (hc : Continuous φ') : ContDiff ℝ 1 φ := by
  have hd : ∀ x, HasFDerivAt φ (φ' x) x := fun x => germ1_iff.mp (h1 x)
  have hfd : fderiv ℝ φ = φ' := funext fun x => (hd x).fderiv
  exact contDiff_one_iff_fderiv.2 ⟨fun x => (hd x).differentiableAt, hfd ▸ hc⟩

/-- **Finite-order germs give `C²`.** -/
theorem contDiff_two_of_germs {φ : E → F} {φ' : E → E →L[ℝ] F}
    {φ'' : E → E →L[ℝ] E →L[ℝ] F}
    (h1 : ∀ x, Germ1 φ x (φ' x)) (h2 : ∀ x, Germ1 φ' x (φ'' x)) (hc : Continuous φ'') :
    ContDiff ℝ 2 φ := by
  have hd : ∀ x, HasFDerivAt φ (φ' x) x := fun x => germ1_iff.mp (h1 x)
  have hfd : fderiv ℝ φ = φ' := funext fun x => (hd x).fderiv
  have h1' : ContDiff ℝ 1 φ' := contDiff_one_of_germs h2 hc
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  exact ⟨fun x => (hd x).differentiableAt, by simp, hfd ▸ h1'⟩

/-- **Uniform reading: every field formed has a first-order germ.** No continuity is assumed:
the germ of the last field formed makes it continuous. -/
theorem contDiff_two_of_germs' {φ : E → F} {φ' : E → E →L[ℝ] F}
    {φ'' : E → E →L[ℝ] E →L[ℝ] F} {φ''' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (h1 : ∀ x, Germ1 φ x (φ' x)) (h2 : ∀ x, Germ1 φ' x (φ'' x))
    (h3 : ∀ x, Germ1 φ'' x (φ''' x)) : ContDiff ℝ 2 φ :=
  contDiff_two_of_germs h1 h2
    (continuous_iff_continuousAt.2 fun x => (germ1_iff.mp (h3 x)).continuousAt)

theorem contDiff_one_of_germs' {φ : E → F} {φ' : E → E →L[ℝ] F}
    {φ'' : E → E →L[ℝ] E →L[ℝ] F}
    (h1 : ∀ x, Germ1 φ x (φ' x)) (h2 : ∀ x, Germ1 φ' x (φ'' x)) : ContDiff ℝ 1 φ :=
  contDiff_one_of_germs h1
    (continuous_iff_continuousAt.2 fun x => (germ1_iff.mp (h2 x)).continuousAt)

end Fields

end QEG.AnalyticU
