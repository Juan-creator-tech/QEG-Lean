module

public import QEG.PaperI.Closure
public import QEG.Quadratic

/-!
# Paper I, §2: reversal parity, refinement character, quadratic comparison

* Lemma «Reversal parity and the refinement character are derived»:
  - `reversal_parity`: the unmarked reversal of increments `v ↦ -v` fixes the physical comparison;
  - `refinement_character`: no dimensional ruler (ratios of values are fixed by common dilation)
    gives one continuous character `F (t v) = χ(t) F v`, `χ(st) = χ(s) χ(t)`, and `χ(t) = t^m`,
    `m > 0`.
* Theorem «Quadratic comparison»: the response grades (`GradeLE`), the first reversible scalar
  grade is two (`first_reversible_grade`), and the primitive comparison, realized at that grade,
  is the diagonal of a symmetric bilinear form, with refinement character `t²` and the
  parallelogram identity (`quadratic_comparison_primitive`).
* Corollary «Stage-stability and unit relative normalization»: `stage_stable`,
  `relative_unit`.
-/

@[expose] public section

namespace QEG.PaperI

open QEG

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Reversal parity -/

/-- **Unmarked reversal.** Composing a change with its reversal gives the null increment, so the
reversal of increments is `v ↦ -v`; it is an automorphism of every record (unmarked reversal), so
it fixes the physical comparison. -/
theorem reversal_parity (S : Stage (V ≃ₗ[ℝ] V)) (hrev : (QEG.reversal : V ≃ₗ[ℝ] V) ∈ S.Aut)
    (F : V → ℝ) (hF : Physical S F) (v : V) : F (-v) = F v :=
  physical_even S hrev F hF v

/-! ## The refinement character -/

/-- **The refinement character is derived.** The value line of the comparison carries no unit, so
its physical content lies in the ratios of values; no dimensional ruler is supplied, so the common
dilation `δ_t` fixes these ratios: `F (t v) F w = F (t w) F v`. Then `F (t v) = t^m F v` with
`m > 0`. -/
theorem refinement_character (F : V → ℝ) (hc : Continuous F) (h0 : F 0 = 0)
    (hne : ∃ w, F w ≠ 0)
    (hratio : ∀ t : ℝ, 0 < t → ∀ v w, F (t • v) * F w = F (t • w) * F v) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 < t → ∀ v, F (t • v) = t ^ m * F v := by
  obtain ⟨w, hw⟩ := hne
  set χ : ℝ → ℝ := fun t => F (t • w) / F w
  have hχ : ∀ t, 0 < t → ∀ v, F (t • v) = χ t * F v := fun t ht v => by
    simp only [χ]; field_simp; linarith [hratio t ht v w]
  have hχ1 : χ 1 = 1 := by simp [χ, hw]
  have hmul : ∀ s t, 0 < s → 0 < t → χ (s * t) = χ s * χ t := fun s t hs ht => by
    have h1 := hχ (s * t) (mul_pos hs ht) w
    rw [mul_smul, hχ s hs, hχ t ht] at h1
    have : χ (s * t) * F w = (χ s * χ t) * F w := by rw [← h1]; ring
    exact mul_right_cancel₀ hw this
  have hpos : ∀ t, 0 < t → 0 < χ t := fun t ht => by
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h := hmul _ _ hs hs
    rw [Real.mul_self_sqrt ht.le] at h
    have hne0 : χ (Real.sqrt t) ≠ 0 := by
      intro h0'
      have := hmul (Real.sqrt t) (Real.sqrt t)⁻¹ hs (inv_pos.mpr hs)
      rw [mul_inv_cancel₀ hs.ne', hχ1, h0', zero_mul] at this
      exact one_ne_zero this
    rw [h]; exact mul_self_pos.mpr hne0
  have hcont : ContinuousOn χ (Set.Ioi 0) :=
    ((hc.comp (continuous_id.smul continuous_const)).div_const _).continuousOn
  -- `ψ σ = log χ (e^σ)` is continuous and additive, hence linear
  set ψ : ℝ →+ ℝ :=
    { toFun := fun σ => Real.log (χ (Real.exp σ))
      map_zero' := by simp [hχ1]
      map_add' := fun a b => by
        rw [Real.exp_add, hmul _ _ (Real.exp_pos a) (Real.exp_pos b),
          Real.log_mul (hpos _ (Real.exp_pos a)).ne' (hpos _ (Real.exp_pos b)).ne'] }
  have hψc : Continuous ψ := by
    show Continuous fun σ => Real.log (χ (Real.exp σ))
    exact (Real.continuousOn_log.comp hcont fun t ht => (hpos t ht).ne').comp_continuous
      Real.continuous_exp fun σ => Real.exp_pos σ
  set m := ψ 1
  have hψ : ∀ σ, ψ σ = m * σ := fun σ => by
    have := map_real_smul ψ hψc σ 1
    simpa [smul_eq_mul, m, mul_comm] using this
  have hχform : ∀ t, 0 < t → χ t = t ^ m := fun t ht => by
    have h1 : Real.log (χ t) = m * Real.log t := by
      have := hψ (Real.log t); simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Real.exp_log ht] at this; exact this
    rw [Real.rpow_def_of_pos ht, mul_comm, ← h1, Real.exp_log (hpos t ht)]
  refine ⟨m, ?_, fun t ht v => by rw [hχ t ht, hχform t ht]⟩
  -- `χ(t) F w → F 0 = 0` as `t → 0⁺` forces `m > 0`
  by_contra hm
  push Not at hm
  have hlim : Filter.Tendsto (fun t : ℝ => F (t • w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun t : ℝ => F (t • w)) (nhds 0) (nhds (F ((0 : ℝ) • w))) :=
      (hc.comp (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hge : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |F w| ≤ |F (t • w)| := fun t ht => by
    rw [hχ t ht.1, hχform t ht.1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 m)]
    have : 1 ≤ t ^ m := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le hm
    nlinarith [abs_nonneg (F w)]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |F w| ≤ |F (t • w)| := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht using hge t ht
  have := ge_of_tendsto hlim.abs hev
  rw [abs_zero] at this
  exact hw (abs_nonpos_iff.mp this)

/-! ## Response grades and the quadratic comparison -/

/-- The iterated finite difference `Δ_{u₁} ⋯ Δ_{u_k} F` at `z`. -/
def iterDiff : List V → (V → ℝ) → V → ℝ
  | [], F => F
  | u :: us, F => fun z => iterDiff us F (z + u) - iterDiff us F z

/-- A response of grade at most `k`: every `(k+1)`-fold difference vanishes (it registers no
further independently varied change). -/
def GradeLE (k : ℕ) (F : V → ℝ) : Prop :=
  ∀ us : List V, us.length = k + 1 → ∀ z, iterDiff us F z = 0

/-- A reversible scalar response: continuous, even, vanishing on the null increment. -/
def Reversible (F : V → ℝ) : Prop := Continuous F ∧ F 0 = 0 ∧ ∀ v, F (-v) = F v

theorem iterDiff_two (F : V → ℝ) (u v z : V) :
    iterDiff [u, v] F z = F (z + u + v) - F (z + u) - F (z + v) + F z := by
  simp only [iterDiff]; ring

theorem iterDiff_three (F : V → ℝ) (u v w z : V) :
    iterDiff [u, v, w] F z = thirdDiff F z u v w := by
  simp only [iterDiff, thirdDiff]; ring

/-- **A single change carries no reversible scalar response.** A reversible response of grade at
most one is zero. -/
theorem reversible_grade_one_zero {F : V → ℝ} (hF : Reversible F) (h1 : GradeLE 1 F) :
    F = 0 := funext fun v =>
  even_grade_one_zero F hF.2.1 hF.2.2 (fun z u w => by
    have := h1 [u, w] rfl z; rwa [iterDiff_two] at this) v

/-- A response of grade at most `k` has grade at most `k + 1`. -/
theorem GradeLE.succ {k : ℕ} {F : V → ℝ} (h : GradeLE k F) : GradeLE (k + 1) F := by
  intro us hus z
  obtain ⟨u, us', rfl⟩ : ∃ u us', us = u :: us' := by
    cases us with
    | nil => simp at hus
    | cons u us' => exact ⟨u, us', rfl⟩
  simp only [List.length_cons, add_left_inj] at hus
  simp only [iterDiff, h us' hus, sub_self]

/-- A quadratic form `v ↦ ℓ(v)²` is a nonzero reversible response of grade at most two. -/
theorem exists_reversible_grade_two [Nontrivial V] :
    ∃ F : V → ℝ, Reversible F ∧ GradeLE 2 F ∧ F ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StrongDual ℝ V, ℓ v ≠ 0 := by
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    exact ⟨ℓ, by rw [hℓ]; simpa using hv⟩
  refine ⟨fun x => ℓ x ^ 2, ⟨by fun_prop, by simp, fun x => by simp⟩, ?_, ?_⟩
  · intro us hus z
    match us, hus with
    | [a, b, c], _ => simp only [iterDiff, map_add]; ring
  · intro h; have := congrFun h v; simp only [Pi.zero_apply, pow_eq_zero_iff, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at this; exact hℓ this

open Classical in
/-- **The first reversible scalar grade is two.** -/
theorem first_reversible_grade [Nontrivial V] :
    Nat.find (p := fun k => ∃ F : V → ℝ, Reversible F ∧ GradeLE k F ∧ F ≠ 0)
      (let ⟨F, h⟩ := (exists_reversible_grade_two (V := V)); ⟨2, F, h⟩) = 2 := by
  have hex : ∃ k, ∃ F : V → ℝ, Reversible F ∧ GradeLE k F ∧ F ≠ 0 :=
    let ⟨F, h⟩ := (exists_reversible_grade_two (V := V)); ⟨2, F, h⟩
  apply le_antisymm
  · exact Nat.find_min' hex (exists_reversible_grade_two (V := V))
  · by_contra hlt
    push Not at hlt
    obtain ⟨F, hF, hk, hne⟩ := Nat.find_spec hex
    have h1 : GradeLE 1 F := by
      interval_cases h : Nat.find hex
      · exact hk.succ
      · exact hk
    exact hne (reversible_grade_one_zero hF h1)

/-- **Theorem «Quadratic comparison».** The primitive comparison is the first reversible scalar
grade (the pair response): a nonzero reversible response of grade at most two. It is the
diagonal of a symmetric bilinear form, `F v = B v v`, with refinement character `t²` and the
parallelogram identity. -/
theorem quadratic_comparison_primitive {F : V → ℝ} (hF : Reversible F) (h2 : GradeLE 2 F) :
    (∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v) ∧
      (∀ t v, F (t • v) = t ^ 2 * F v) ∧
      ∀ u v, F (u + v) + F (u - v) - 2 * F u - 2 * F v = 0 := by
  have h3 : ∀ z u v w, thirdDiff F z u v w = 0 := fun z u v w => by
    have := h2 [u, v, w] rfl z; rwa [iterDiff_three] at this
  obtain ⟨B, hBs, hB⟩ := quadratic_comparison F hF.1 hF.2.1 hF.2.2 h3
  refine ⟨⟨B, hBs, hB⟩, quadratic_homogeneous F hF.1 hF.2.1 hF.2.2 h3, fun u v => ?_⟩
  rw [hB, hB, hB, hB, sub_eq_add_neg u v]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hBs v u]
  ring

/-- **Clause (d) of the principle: the primitive comparison.** The grade of a response is the
number of elementary changes it registers; the primitive comparison is a nonzero reversible
scalar response realized at a grade not exceeded by any nonzero reversible scalar response (the
first reversible grade of the sequential construction). -/
def PrimitiveComparison (F : V → ℝ) : Prop :=
  Reversible F ∧ F ≠ 0 ∧ ∃ k, GradeLE k F ∧
    ∀ k' (F' : V → ℝ), Reversible F' → GradeLE k' F' → F' ≠ 0 → k ≤ k'

/-- **The primitive comparison has grade two** (derived from (d) and the first reversible
grade). -/
theorem primitive_comparison_grade_two [Nontrivial V] {F : V → ℝ} (hF : PrimitiveComparison F) :
    GradeLE 2 F := by
  obtain ⟨-, -, k, hk, hmin⟩ := hF
  obtain ⟨F₂, hr, h2, hne⟩ := exists_reversible_grade_two (V := V)
  have hle : k ≤ 2 := hmin 2 F₂ hr h2 hne
  interval_cases k
  · exact hk.succ.succ
  · exact hk.succ
  · exact hk

/-- **Theorem «Quadratic comparison», from clause (d).** -/
theorem quadratic_comparison_from_d [Nontrivial V] {F : V → ℝ} (hF : PrimitiveComparison F) :
    (∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v) ∧
      (∀ t v, F (t • v) = t ^ 2 * F v) ∧
      ∀ u v, F (u + v) + F (u - v) - 2 * F u - 2 * F v = 0 :=
  quadratic_comparison_primitive hF.1 (primitive_comparison_grade_two hF)

/-! ## Stage-stability and unit relative normalization -/

/-- **Corollary «Stage-stability», (i).** A return that is an automorphism of the complete data,
which include the Hessian `H`, preserves `H`. -/
theorem stage_stable {G X : Type*} [Group G] [MulAction G X] (S : Stage G) {H : X}
    (hH : Physical S H) {R : G} (hR : R ∈ S.Aut) : R • H = H := hH R hR

/-- **Corollary «Stage-stability», (ii).** If `T = R₂⁻¹ R₁` is an `H`-isometry of the form
`T = λ U` with `λ > 0` and `U` an `H`-isometry, and `H ≠ 0`, then `λ = 1`. -/
theorem relative_unit {W : Type*} [AddCommGroup W] [Module ℝ W] (H : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hH : ∃ v w, H v w ≠ 0) (U : W →ₗ[ℝ] W) (hU : ∀ v w, H (U v) (U w) = H v w) {lam : ℝ}
    (hlam : 0 < lam) (hT : ∀ v w, H ((lam • U) v) ((lam • U) w) = H v w) : lam = 1 := by
  obtain ⟨v, w, hvw⟩ := hH
  have h := hT v w
  simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hU] at h
  have h2 : lam ^ 2 = 1 := by
    have h3 : (lam ^ 2 - 1) * H v w = 0 := by linear_combination h
    have := (mul_eq_zero.mp h3).resolve_right hvw
    linarith
  nlinarith [sq_nonneg (lam - 1)]

end QEG.PaperI
