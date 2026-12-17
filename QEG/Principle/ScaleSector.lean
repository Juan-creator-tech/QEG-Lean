module

public import QEG.Principle.SingleSubstrate
public import QEG.SimpleZero
public import QEG.Regularity

/-!
# The scale sector: homogeneity from the dilation of the substrate

Clause (f) of the principle gives every stage the common dilations `c ∈ ℚˣ`; a dilation changes
no recorded relation. The scale sector records nothing beyond them.

* `Scaled E`: a real space read through the dilations, `c • k = c k`.
* `scaleSubstrate`: group `ℚˣ`, nothing recorded, reversal `-1`, dilations the identity. Every
  stage is all of `ℚˣ` (`scale_stage_top`).
* `projRel f`: the relation recorded between two readings of `f`, the line through
  `(f k, f k')`. It is physical exactly when the dilations preserve the cross products
  `f (c k) f k' = f k f (c k')` (`cross_of_relation`).
* `char_rpow`: a continuous character of the positive reals is a power.
* `homogeneous_of_relation`: a continuous reading, not identically zero, whose relations are
  physical at a stage containing the dilations is homogeneous of some degree.
* `symbol_quadratic_of_relation`: a differentiable symbol with physical relations and a nonzero
  second derivative at the primitive zero is the quadratic form `½ D2 k k`.
* `U_constant_of_relation`: for `Φ(q) = q U(q)` with `U` continuous at `0` and `U(0) ≠ 0`,
  physical relations force `U` constant; only the rational dilations of the substrate and
  continuity at the primitive zero are used.
-/

@[expose] public section

open Filter Topology

namespace QEG.Principle

section Basic

/-- A real space read through the common dilations. -/
@[ext] structure Scaled (E : Type*) where
  /-- The underlying vector. -/
  v : E

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

instance : MulAction ℚˣ (Scaled E) where
  smul c x := ⟨(((c : ℚ) : ℝ)) • x.v⟩
  one_smul x := by
    change Scaled.mk _ = x
    ext; simp
  mul_smul c d x := by
    change Scaled.mk _ = Scaled.mk (((c : ℚ) : ℝ) • (((d : ℚ) : ℝ) • x.v))
    ext; simp [mul_smul]

theorem scaled_smul_v (c : ℚˣ) (x : Scaled E) : (c • x).v = (((c : ℚ) : ℝ)) • x.v := rfl

/-- The scale sector: nothing is recorded beyond the common dilations. -/
def scaleSubstrate : SingleSubstrate ℚˣ Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := -1
  reversal_fixes _ := rfl
  dilation := MonoidHom.id _
  dilation_fixes _ _ := rfl

theorem scale_stage_top (n : ℕ) : (scaleSubstrate.stage n).Aut = ⊤ := by
  ext g; simp [SingleSubstrate.mem_stage]

/-- The relation recorded between two readings of `f`: the line through `(f k, f k')`. -/
def projRel (f : E → ℝ) (p : Scaled E × Scaled E) : Set (ℝ × ℝ) :=
  {ab | ab.1 * f p.2.v = ab.2 * f p.1.v}

/-- **Physical relations preserve cross products under the dilations.** -/
theorem cross_of_relation {S : Stage ℚˣ} {f : E → ℝ} (hrel : InvariantFun S (projRel f))
    {c : ℚˣ} (hc : c ∈ S.Aut) (k k' : E) :
    f k * f ((((c : ℚ) : ℝ)) • k') = f k' * f ((((c : ℚ) : ℝ)) • k) := by
  have h := hrel c hc (⟨k⟩, ⟨k'⟩)
  have hm : (f k, f k') ∈ projRel f (⟨k⟩, ⟨k'⟩) := by
    simp only [projRel, Set.mem_ofPred_eq]; ring
  rw [← h] at hm
  exact hm

/-- **A continuous character of the positive dilations is a power.** -/
theorem char_rpow (c : ℝ → ℝ) (hmul : ∀ l m, 0 < l → 0 < m → c (l * m) = c l * c m)
    (hne : ∀ l, 0 < l → c l ≠ 0) (hcont : ContinuousOn c (Set.Ioi 0)) :
    ∃ r : ℝ, ∀ l, 0 < l → c l = l ^ r := by
  have hpos : ∀ l, 0 < l → 0 < c l := by
    intro l hl
    have hs := Real.sqrt_pos.mpr hl
    have h := hmul (√l) (√l) hs hs
    rw [Real.mul_self_sqrt hl.le] at h
    rw [h]
    exact mul_self_pos.mpr (hne _ hs)
  let g : ℝ → ℝ := fun t => Real.log (c (Real.exp t))
  have gadd : ∀ s t, g (s + t) = g s + g t := by
    intro s t
    simp only [g, Real.exp_add]
    rw [hmul _ _ (Real.exp_pos s) (Real.exp_pos t),
      Real.log_mul (hne _ (Real.exp_pos s)) (hne _ (Real.exp_pos t))]
  have gcont : Continuous g := by
    have h1 : Continuous fun t => c (Real.exp t) :=
      hcont.comp_continuous Real.continuous_exp (fun t => Real.exp_pos t)
    exact h1.log (fun t => hne _ (Real.exp_pos t))
  let G : ℝ →+ ℝ := AddMonoidHom.mk' g gadd
  have hlin : ∀ t, g t = t * g 1 := by
    intro t
    have := map_real_smul G gcont t 1
    simpa [G, smul_eq_mul] using this
  refine ⟨g 1, fun l hl => ?_⟩
  have h1 : c l = Real.exp (g (Real.log l)) := by
    simp only [g, Real.exp_log hl, Real.exp_log (hpos l hl)]
  rw [h1, hlin, Real.rpow_def_of_pos hl]

end Basic

section Homogeneity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- **Homogeneity from the dilation.** -/
theorem homogeneous_of_relation {S : Stage ℚˣ} (hS : ∀ c : ℚˣ, c ∈ S.Aut) {f : E → ℝ}
    (hrel : InvariantFun S (projRel f)) (hcont : Continuous f) (hne : ∃ k₀, f k₀ ≠ 0) :
    ∃ r : ℝ, QEG.AnalyticU.HomogeneousOn f r := by
  obtain ⟨k₀, hk₀⟩ := hne
  -- the cross identity for every real factor
  have hcross : ∀ l : ℝ, ∀ k k' : E, f k * f (l • k') = f k' * f (l • k) := by
    intro l k k'
    have hc1 : Continuous fun l : ℝ => f k * f (l • k') :=
      continuous_const.mul (hcont.comp (continuous_id.smul continuous_const))
    have hc2 : Continuous fun l : ℝ => f k' * f (l • k) :=
      continuous_const.mul (hcont.comp (continuous_id.smul continuous_const))
    have hd : Dense (Set.range ((↑) : ℚ → ℝ) \ {0}) :=
      (Rat.denseRange_cast).sdiff_singleton 0
    have := Continuous.ext_on hd hc1 hc2 (by
      rintro x ⟨⟨q, rfl⟩, hx⟩
      have hq : q ≠ 0 := by
        rintro rfl; exact hx (by simp)
      exact cross_of_relation hrel (hS (Units.mk0 q hq)) k k')
    exact congrFun this l
  let c : ℝ → ℝ := fun l => f (l • k₀) / f k₀
  have hfc : ∀ l : ℝ, ∀ k, f (l • k) = c l * f k := by
    intro l k
    have h := hcross l k k₀
    simp only [c]
    field_simp
    linarith [h]
  have hc0 : ∀ l : ℝ, 0 < l → c l ≠ 0 := by
    intro l hl h0
    have : f k₀ = 0 := by
      have h1 := hfc l (l⁻¹ • k₀)
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, h0, zero_mul] at h1
      -- f (l⁻¹ • k₀) arbitrary; use hfc again
      exact h1
    exact hk₀ this
  have hmul : ∀ l m, 0 < l → 0 < m → c (l * m) = c l * c m := by
    intro l m _ _
    have h := hfc l (m • k₀)
    rw [smul_smul, hfc m k₀] at h
    have : c (l * m) * f k₀ = (c l * c m) * f k₀ := by
      rw [← hfc (l * m) k₀]; rw [h]; ring
    exact mul_right_cancel₀ hk₀ this
  have hcc : ContinuousOn c (Set.Ioi 0) :=
    ((hcont.comp (continuous_id.smul continuous_const)).div_const _).continuousOn
  obtain ⟨r, hr⟩ := char_rpow c hmul hc0 hcc
  exact ⟨r, fun l hl k => by rw [hfc, hr l hl]⟩

/-- **`U` is constant from the rational dilations and continuity at the primitive zero.** -/
theorem U_constant_of_relation {S : Stage ℚˣ} (hS : ∀ c : ℚˣ, c ∈ S.Aut) (U : ℝ → ℝ)
    (hU : ContinuousAt U 0) (hU0 : U 0 ≠ 0)
    (hrel : InvariantFun S (projRel (fun q : ℝ => q * U q))) : ∀ q, U q = U 0 := by
  -- the sequence `1 / (n + 1)` of positive rationals
  let s : ℕ → ℚ := fun n => 1 / ((n : ℚ) + 1)
  have hs0 : ∀ n, s n ≠ 0 := fun n => by simp only [s]; positivity
  have hsT : Tendsto (fun n => ((s n : ℚ) : ℝ)) atTop (𝓝 0) := by
    simp only [s]; push_cast
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- `U (c q) = U q` for every nonzero rational `c`
  have hinv : ∀ (c : ℚ), c ≠ 0 → ∀ q : ℝ, U ((c : ℝ) * q) = U q := by
    intro c hc q
    by_cases hq : q = 0
    · simp [hq]
    have key : ∀ t : ℝ, t ≠ 0 → U ((c : ℝ) * q) * U t = U q * U ((c : ℝ) * t) := by
      intro t ht
      have h := cross_of_relation hrel (hS (Units.mk0 c hc)) q t
      simp only [Units.val_mk0, smul_eq_mul] at h
      have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      have : ((c : ℝ) * q * t) * (U ((c : ℝ) * q) * U t) =
          ((c : ℝ) * q * t) * (U q * U ((c : ℝ) * t)) := by linear_combination -h
      exact mul_left_cancel₀ (by positivity) this
    have h1 : Tendsto (fun n => U ((c : ℝ) * q) * U ((s n : ℚ) : ℝ)) atTop
        (𝓝 (U ((c : ℝ) * q) * U 0)) :=
      tendsto_const_nhds.mul (hU.tendsto.comp hsT)
    have h2 : Tendsto (fun n => U q * U ((c : ℝ) * ((s n : ℚ) : ℝ))) atTop (𝓝 (U q * U 0)) := by
      have : Tendsto (fun n => (c : ℝ) * ((s n : ℚ) : ℝ)) atTop (𝓝 0) := by
        simpa using hsT.const_mul (c : ℝ)
      exact tendsto_const_nhds.mul (hU.tendsto.comp this)
    have h3 := tendsto_nhds_unique (h1.congr fun n => key _ (by exact_mod_cast hs0 n)) h2
    exact mul_right_cancel₀ hU0 h3
  intro q
  have h1 : Tendsto (fun n => U (((s n : ℚ) : ℝ) * q)) atTop (𝓝 (U 0)) := by
    have : Tendsto (fun n => ((s n : ℚ) : ℝ) * q) atTop (𝓝 0) := by
      simpa using hsT.mul_const q
    exact hU.tendsto.comp this
  have h2 : (fun n => U (((s n : ℚ) : ℝ) * q)) = fun _ => U q := funext fun n => hinv _ (hs0 n) q
  rw [h2] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1


/-- **The tensor symbol is quadratic, from the dilation.** A differentiable symbol whose relations
are physical at a stage containing the dilations, with a second derivative at the primitive zero
not identically zero on the diagonal, has degree `2` and equals `½ D2 k k`: homogeneity is not
assumed, it is the dilation of the substrate. -/
theorem symbol_quadratic_of_relation {S : Stage ℚˣ} (hS : ∀ c : ℚˣ, c ∈ S.Aut) {f : E → ℝ}
    (hrel : InvariantFun S (projRel f)) {Df : E → E →L[ℝ] ℝ} (hDf : ∀ k, HasFDerivAt f (Df k) k)
    {D2 : E →L[ℝ] E →L[ℝ] ℝ} (hD2 : HasFDerivAt Df D2 0) (hne : ∃ v, D2 v v ≠ 0) :
    ∃ r, r = 2 ∧ QEG.AnalyticU.HomogeneousOn f r ∧ ∀ k, f k = 1 / 2 * D2 k k := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun k => (hDf k).continuousAt
  have hne0 : ∃ k₀, f k₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hf0 : f = fun _ => 0 := funext hall
    have hD0 : ∀ k, Df k = 0 := fun k => by
      have h1 := hDf k
      rw [hf0] at h1
      exact h1.unique (hasFDerivAt_const 0 k)
    have hDf0 : Df = fun _ => 0 := funext hD0
    rw [hDf0] at hD2
    have hD20 : D2 = 0 := hD2.unique (hasFDerivAt_const 0 0)
    obtain ⟨v, hv⟩ := hne
    exact hv (by rw [hD20]; rfl)
  obtain ⟨r, hr⟩ := homogeneous_of_relation hS hrel hcont hne0
  obtain ⟨h2, hq⟩ := QEG.AnalyticU.symbol_quadratic hr hDf hD2 hne
  exact ⟨r, h2, hr, hq⟩

end Homogeneity

end QEG.Principle
