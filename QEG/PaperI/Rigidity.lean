module

public import QEG.PaperI.Comparison

/-!
# Paper I, Lemma «Moduli rigidity of grade two»

* (i) `quadratic_finitely_many_orbits`: by Sylvester's law of inertia every real quadratic form on
  `V` is a change of chart of one of the finitely many forms `Σ wᵢ xᵢ²`, `wᵢ ∈ {-1, 0, 1}`
  (Mathlib's `QuadraticForm.equivalent_signType_weighted_sum_squared`): the quadratic level is
  rigid, hence carries no coupling (`rigid_no_coupling`).
* (ii) the binary quartics: the invariants `I = ae − 4bd + 3c²` and
  `J = det [[a,b,c],[b,c,d],[c,d,e]]` transform as `I ↦ (det g)⁴ I`, `J ↦ (det g)⁶ J`
  (`quarticI_subst`, `quarticJ_subst`), so `J²/I³` is a continuous invariant on the invariant open
  set `I ≠ 0`; on `x⁴ + γ x²y² + y⁴` it is not locally constant at `γ = 0`
  (`quartic_coupling`): the quartic level carries a coupling.
* (ii) general `n ≥ 2`, `r ≥ 4`: `n² < C(n+r−1, r)` (`QEG.quartic_dim_gt` for `r = 4`); the orbit
  dimension bound and Rosenlicht's theorem on invariant rational functions are cited
  (`Cited.RosenlichtCoupling`).
-/

@[expose] public section

namespace QEG.PaperI

open Filter Topology

/-! ## (i) The quadratic level -/

section Quadratic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Lemma «Moduli rigidity», (i).** Every real quadratic form is a change of chart of one of the
finitely many weighted sums of squares with weights in `{-1, 0, 1}`. -/
theorem quadratic_finitely_many_orbits (Q : QuadraticForm ℝ V) :
    ∃ w : Fin (Module.finrank ℝ V) → SignType,
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ fun i => (w i : ℝ)) :=
  Q.equivalent_signType_weighted_sum_squared

/-- The number of orbit labels is finite: at most `3 ^ n`. -/
theorem quadratic_orbit_labels :
    Fintype.card (Fin (Module.finrank ℝ V) → SignType) = 3 ^ Module.finrank ℝ V := by
  rw [Fintype.card_fun, Fintype.card_fin]; rfl

end Quadratic

/-! ## (ii) The binary quartics -/

/-- The polarized binary quartic `P(u₁,u₂,u₃,u₄)` of `a x⁴ + 4b x³y + 6c x²y² + 4d xy³ + e y⁴`. -/
def quarticPol (a b c d e : ℝ) (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℝ) : ℝ :=
  a * x₁ * x₂ * x₃ * x₄ +
  b * (y₁ * x₂ * x₃ * x₄ + x₁ * y₂ * x₃ * x₄ + x₁ * x₂ * y₃ * x₄ + x₁ * x₂ * x₃ * y₄) +
  c * (y₁ * y₂ * x₃ * x₄ + y₁ * x₂ * y₃ * x₄ + y₁ * x₂ * x₃ * y₄ + x₁ * y₂ * y₃ * x₄ +
    x₁ * y₂ * x₃ * y₄ + x₁ * x₂ * y₃ * y₄) +
  d * (x₁ * y₂ * y₃ * y₄ + y₁ * x₂ * y₃ * y₄ + y₁ * y₂ * x₃ * y₄ + y₁ * y₂ * y₃ * x₄) +
  e * y₁ * y₂ * y₃ * y₄

/-- The coefficients of the quartic after the change of chart `(x, y) ↦ (p x + q y, r x + s y)`:
`a' = P(u,u,u,u)`, `b' = P(u,u,u,v)`, … with `u = (p, r)`, `v = (q, s)`. -/
def quarticSubst (a b c d e p q r s : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (quarticPol a b c d e p r p r p r p r,
   quarticPol a b c d e p r p r p r q s,
   quarticPol a b c d e p r p r q s q s,
   quarticPol a b c d e p r q s q s q s,
   quarticPol a b c d e q s q s q s q s)

/-- The invariant `I = ae − 4bd + 3c²`. -/
def quarticI (a b c d e : ℝ) : ℝ := a * e - 4 * b * d + 3 * c ^ 2

/-- The invariant `J = det [[a,b,c],[b,c,d],[c,d,e]]`. -/
def quarticJ (a b c d e : ℝ) : ℝ :=
  a * (c * e - d * d) - b * (b * e - d * c) + c * (b * d - c * c)

theorem quarticPol_eval (a b c d e x y : ℝ) :
    quarticPol a b c d e x y x y x y x y =
      a * x ^ 4 + 4 * b * x ^ 3 * y + 6 * c * x ^ 2 * y ^ 2 + 4 * d * x * y ^ 3 + e * y ^ 4 := by
  unfold quarticPol; ring

/-- **`I` is an invariant of weight four.** -/
theorem quarticI_subst (a b c d e p q r s : ℝ) :
    let t := quarticSubst a b c d e p q r s
    quarticI t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = (p * s - q * r) ^ 4 * quarticI a b c d e := by
  simp only [quarticSubst, quarticI, quarticPol]; ring

/-- **`J` is an invariant of weight six.** -/
theorem quarticJ_subst (a b c d e p q r s : ℝ) :
    let t := quarticSubst a b c d e p q r s
    quarticJ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = (p * s - q * r) ^ 6 * quarticJ a b c d e := by
  simp only [quarticSubst, quarticJ, quarticPol]; ring

/-- The absolute invariant `J²/I³`. -/
noncomputable def quarticInv (a b c d e : ℝ) : ℝ := quarticJ a b c d e ^ 2 / quarticI a b c d e ^ 3

/-- **`J²/I³` is invariant under every change of chart** (where `I ≠ 0`). -/
theorem quarticInv_subst (a b c d e p q r s : ℝ) (hdet : p * s - q * r ≠ 0) :
    let t := quarticSubst a b c d e p q r s
    quarticInv t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = quarticInv a b c d e := by
  intro t
  unfold quarticInv
  rw [quarticJ_subst, quarticI_subst]
  by_cases hI : quarticI a b c d e = 0
  · simp [hI]
  · field_simp

/-- The value of `J²/I³` on `x⁴ + γ x²y² + y⁴`. -/
theorem quarticInv_family (γ : ℝ) :
    quarticInv 1 0 (γ / 6) 0 1 = γ ^ 2 * (γ ^ 2 - 36) ^ 2 / (27 * (γ ^ 2 + 12) ^ 3) := by
  unfold quarticInv quarticJ quarticI
  have h : (12 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **The quartic level carries a coupling.** On the invariant open set `I ≠ 0` of binary quartics,
`J²/I³` is continuous and invariant, and it is not locally constant at `x⁴ + y⁴`: arbitrarily close
to it, on `x⁴ + γ x²y² + y⁴`, it takes nonzero values while it vanishes at `γ = 0`. -/
theorem quartic_coupling :
    ContinuousOn (fun v : ℝ × ℝ × ℝ × ℝ × ℝ => quarticInv v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
      {v | quarticI v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 ≠ 0} ∧
    IsOpen {v : ℝ × ℝ × ℝ × ℝ × ℝ | quarticI v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 ≠ 0} ∧
    quarticInv 1 0 0 0 1 = 0 ∧
    ¬ ∀ᶠ γ in 𝓝 (0 : ℝ), quarticInv 1 0 (γ / 6) 0 1 = quarticInv 1 0 0 0 1 := by
  refine ⟨?_, ?_, by simp [quarticInv, quarticJ], ?_⟩
  · apply ContinuousOn.div (by unfold quarticJ; fun_prop) (by unfold quarticI; fun_prop)
    intro v hv; exact pow_ne_zero 3 hv
  · exact isOpen_ne_fun (by unfold quarticI; fun_prop) continuous_const
  · intro h
    have h0 : quarticInv 1 0 0 0 1 = 0 := by simp [quarticInv, quarticJ]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
    set γ := min (ε / 2) 1
    have hγ0 : 0 < γ := lt_min (by linarith) one_pos
    have hγ1 : γ ≤ 1 := min_le_right _ _
    have hγd : dist γ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hγ0]; linarith [min_le_left (ε / 2) 1]
    have := hball hγd
    rw [quarticInv_family, h0] at this
    have hnum : 0 < γ ^ 2 * (γ ^ 2 - 36) ^ 2 := by
      have : γ ^ 2 - 36 ≠ 0 := by nlinarith
      positivity
    have hden : 0 < 27 * (γ ^ 2 + 12) ^ 3 := by positivity
    exact (div_pos hnum hden).ne' this

/-- The binary form with coefficient vector `v` indexed by the monomials (multisets of indices of
size `r`): `P_v(x) = Σ_m v_m ∏_{i∈m} x_i`. -/
def symPoly {n r : ℕ} (v : Sym (Fin n) r → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ m : Sym (Fin n) r, v m * ((m : Multiset (Fin n)).map x).prod

/-- **Lemma «Moduli rigidity», (ii), general case** (Sard's theorem and Rosenlicht's theorem,
cited): when `n² < C(n+r−1, r) = dim Sym^r V*`, there is a rational function of the coefficients,
continuous and nowhere locally constant on a nonempty Zariski-open set of forms (hence open and
dense), invariant under every change of chart `P ↦ P ∘ g`, `g ∈ GL(V)`. -/
def Cited.RosenlichtCoupling : Prop :=
  ∀ n r : ℕ, 2 ≤ n → 4 ≤ r → n ^ 2 < (n + r - 1).choose r →
    ∃ (c : (Sym (Fin n) r → ℝ) → ℝ) (U : Set (Sym (Fin n) r → ℝ)),
      IsOpen U ∧ Dense U ∧ ContinuousOn c U ∧ (∀ v ∈ U, ¬ ∀ᶠ w in 𝓝 v, c w = c v) ∧
      ∀ g : Matrix (Fin n) (Fin n) ℝ, g.det ≠ 0 → ∀ v ∈ U, ∀ w ∈ U,
        (∀ x : Fin n → ℝ, symPoly w x = symPoly v (g.mulVec x)) → c w = c v

/-- The dimension inequality for the quartic level. -/
theorem quartic_level_dimension (n : ℕ) (hn : 2 ≤ n) : n ^ 2 < (n + 4 - 1).choose 4 := by
  have := QEG.quartic_dim_gt n hn
  simpa using this

/-- **The dimension inequality at every grade `r ≥ 4`**: `C(n+r−1, r)` increases with `r`. -/
theorem level_dimension (n r : ℕ) (hn : 2 ≤ n) (hr : 4 ≤ r) : n ^ 2 < (n + r - 1).choose r := by
  induction r, hr using Nat.le_induction with
  | base => exact quartic_level_dimension n hn
  | succ r hr ih =>
    have e : n + (r + 1) - 1 = (n + r - 1) + 1 := by omega
    rw [e, Nat.choose_succ_succ]
    omega

/-- **Every grade `r ≥ 4` carries a coupling** (Rosenlicht, consumed): a continuous invariant of
the forms of degree `r`, nowhere locally constant on a nonempty open set. -/
theorem grade_coupling (hR : Cited.RosenlichtCoupling) (n r : ℕ) (hn : 2 ≤ n) (hr : 4 ≤ r) :
    ∃ (c : (Sym (Fin n) r → ℝ) → ℝ) (U : Set (Sym (Fin n) r → ℝ)),
      IsOpen U ∧ Dense U ∧ ContinuousOn c U ∧ (∀ v ∈ U, ¬ ∀ᶠ w in 𝓝 v, c w = c v) ∧
      ∀ g : Matrix (Fin n) (Fin n) ℝ, g.det ≠ 0 → ∀ v ∈ U, ∀ w ∈ U,
        (∀ x : Fin n → ℝ, symPoly w x = symPoly v (g.mulVec x)) → c w = c v :=
  hR n r hn hr (level_dimension n r hn hr)

/-- Two forms of degree `r` are congruent when one is the other in another chart. -/
def FormCong {n r : ℕ} (w v : Sym (Fin n) r → ℝ) : Prop :=
  ∃ g : Matrix (Fin n) (Fin n) ℝ, g.det ≠ 0 ∧ ∀ x : Fin n → ℝ, symPoly w x = symPoly v (g.mulVec x)

/-- **Lemma «Moduli rigidity», (ii): at every grade `r ≥ 4` no congruence class is isolated.**
Arbitrarily close to every form there are forms not congruent to it: otherwise a whole open set
of the dense Rosenlicht locus would lie in one class, on which the invariant would be constant. -/
theorem grade_nonisolated (hR : Cited.RosenlichtCoupling) (n r : ℕ) (hn : 2 ≤ n) (hr : 4 ≤ r)
    (v : Sym (Fin n) r → ℝ) (V : Set (Sym (Fin n) r → ℝ)) (hV : V ∈ 𝓝 v) :
    ∃ w ∈ V, ¬ FormCong w v := by
  obtain ⟨c, U, hUo, hUd, -, hnl, hinv⟩ := grade_coupling hR n r hn hr
  by_contra hall
  push Not at hall
  obtain ⟨W, hWV, hWo, hvW⟩ := mem_nhds_iff.mp hV
  -- a point `u` of the Rosenlicht locus inside `W`
  obtain ⟨u, huW, huU⟩ := hUd.inter_open_nonempty W hWo ⟨v, hvW⟩
  apply hnl u huU
  filter_upwards [(hWo.inter hUo).mem_nhds ⟨huW, huU⟩] with w hw
  -- `w` and `u` are both congruent to `v`, hence to each other
  obtain ⟨g, hg, hgw⟩ := hall w (hWV hw.1)
  obtain ⟨h, hh, hhu⟩ := hall u (hWV huW)
  refine hinv (h⁻¹ * g) ?_ u huU w hw.2 fun x => ?_
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    rw [Ring.inverse_eq_inv']; exact mul_ne_zero (inv_ne_zero hh) hg
  · have hhinv : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hh)
    rw [hgw, hhu, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hhinv, Matrix.one_mul]

/-- **Lemma «Moduli rigidity», (ii): at every grade `r ≥ 4` no orbit is open.** -/
theorem grade_no_open_orbit (hR : Cited.RosenlichtCoupling) (n r : ℕ) (hn : 2 ≤ n) (hr : 4 ≤ r)
    (v : Sym (Fin n) r → ℝ) : ¬ ∃ V ∈ 𝓝 v, ∀ w ∈ V, FormCong w v := by
  rintro ⟨V, hV, hall⟩
  obtain ⟨w, hw, hnc⟩ := grade_nonisolated hR n r hn hr v V hV
  exact hnc (hall w hw)

/-- **Lemma «Moduli rigidity», (ii): at every grade `r ≥ 4` there are uncountably many orbits**:
an uncountable family of pairwise non-congruent forms. The coupling takes every value of an interval
on a ball of its locus, and congruent forms of the locus have the same value. -/
theorem grade_uncountable_orbits (hR : Cited.RosenlichtCoupling) (n r : ℕ) (hn : 2 ≤ n)
    (hr : 4 ≤ r) : ∃ S : Set (Sym (Fin n) r → ℝ), ¬ S.Countable ∧
      ∀ v ∈ S, ∀ w ∈ S, FormCong w v → w = v := by
  classical
  obtain ⟨c, U, hUo, hUd, hc, hnl, hinv⟩ := grade_coupling hR n r hn hr
  obtain ⟨u, huU⟩ := hUd.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo u huU
  -- `c` is not constant on the ball
  obtain ⟨w, hwB, hcw⟩ : ∃ w ∈ Metric.ball u ε, c w ≠ c u := by
    by_contra h
    push Not at h
    exact hnl u huU (Filter.eventually_of_mem (Metric.ball_mem_nhds u hε) h)
  have hpc : IsPreconnected (c '' Metric.ball u ε) :=
    (convex_ball u ε).isPreconnected.image c (hc.mono hball)
  set a := min (c u) (c w)
  set b := max (c u) (c w)
  have hab : a < b := min_lt_max.mpr hcw.symm
  have hIcc : Set.Icc a b ⊆ c '' Metric.ball u ε := by
    rcases le_total (c u) (c w) with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h]
      exact hpc.Icc_subset ⟨u, Metric.mem_ball_self hε, rfl⟩ ⟨w, hwB, rfl⟩
    · simp only [a, b, min_eq_right h, max_eq_left h]
      exact hpc.Icc_subset ⟨w, hwB, rfl⟩ ⟨u, Metric.mem_ball_self hε, rfl⟩
  -- a section of `c` over the interval
  have hsec : ∀ t ∈ Set.Icc a b, ∃ x ∈ Metric.ball u ε, c x = t := fun t ht => hIcc ht
  choose! f hfB hfc using hsec
  refine ⟨f '' Set.Icc a b, fun hcount => ?_, ?_⟩
  · have hsub : Set.Icc a b ⊆ c '' (f '' Set.Icc a b) := fun t ht => ⟨f t, ⟨t, ht, rfl⟩, hfc t ht⟩
    have : (Set.Icc a b).Countable := (hcount.image c).mono hsub
    have h0 := this.measure_zero MeasureTheory.volume
    rw [Real.volume_Icc] at h0
    exact absurd h0 (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ ⟨g, hg, hgx⟩
    have := hinv g hg (f s) (hball (hfB s hs)) (f t) (hball (hfB t ht)) hgx
    rw [hfc t ht, hfc s hs] at this
    rw [this]

end QEG.PaperI
