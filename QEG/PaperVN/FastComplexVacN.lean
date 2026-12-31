module

public import QEG.PaperVN.FastComplexSN

/-!
# The vacuum vector at complex parameters (Paper V, Supplement, Lemma S1.44, step «Dependence on the block
parameters», fourth part)

In the fixed representation, at complex chart coordinates and complex amplitudes `α + iβ` (`|β_j| ≤ δα_j`), the
vacuum vector `V|0⟩` is the function `vertS` of `L²(std)`. Its norm is bounded as on the real lines, up to a factor
`1 + O(δ)`:

* `amp_law`, `cell_law_gen`: the cell field `fastEmb(α ⊙ g)_c` is a centred Gaussian with the variances
  `cellVarG α i = (1/8) Σ_k α²`;
* `moment8`: `E|y|⁸ ≤ 5760 w⁴` for variances at most `w`;
* `vertS_le`: the pointwise bound with the real and imaginary cell parts;
* `young4`: `(x + y)⁴ ≤ (1+η)³x⁴ + (1+1/η)³y⁴`.
-/

@[expose] public section

namespace QEG.PaperVN.FastComplexVac

open MeasureTheory ProbabilityTheory Matrix QEG.PaperVN.FastComplex QEG.PaperVN.FastComplexBound
  QEG.N.Gravity.QuarticBeta QEG.PaperVN.FastCell QEG.PaperVN.FastVertex QEG.PaperVN.FastComplexS
  QEG.PaperVN.FastStd QEG.PaperVN.FastComplexU QEG.Unification.Chain QEG.PaperVN.EtaRemainder
  QEG.PaperVN.FastTerm
open scoped NNReal

/-! ## The law of a cell field at general amplitudes -/

/-- the amplitudes squared, as variances -/
noncomputable def sqv (α : Fin 42 → ℝ) (j : Fin 42) : ℝ≥0 := ⟨α j ^ 2, sq_nonneg _⟩

/-- the cell variances of the amplitudes `α`: `(1/8) Σ_k α_{(k,i)}²` -/
noncomputable def cellVarG (α : Fin 42 → ℝ) (i : Fin 6) : ℝ≥0 :=
  (1 / 8) * ∑ k : Fin 7, sqv α (QEG.Unification.Chain.fastIndex.symm (k, i))

theorem cellVarG_coe (α : Fin 42 → ℝ) (i : Fin 6) :
    (cellVarG α i : ℝ) = 1 / 8 * ∑ k : Fin 7, α (QEG.Unification.Chain.fastIndex.symm (k, i)) ^ 2 := by
  rw [cellVarG, NNReal.coe_mul, NNReal.coe_sum]
  simp [sqv]
  rfl

theorem amp_law (α : Fin 42 → ℝ) : stdVac.map (amp α) = Measure.pi fun j => gaussianReal 0 (sqv α j) := by
  unfold stdVac amp
  rw [Measure.pi_map_pi (fun i => (measurable_const_mul _).aemeasurable)]
  congr 1; funext i
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  rfl

theorem var_eq_gen (v : Fin 42 → ℝ≥0) (c : Fin 8) (t : Fin 6 → ℝ) :
    ∑ j, (v j : ℝ) * (t (QEG.Unification.Chain.fastIndex j).2 *
      walshR (QEG.Unification.Chain.fastIndex j).1.succ c / √8) ^ 2 =
      ∑ i, ((1 / 8 : ℝ) * ∑ k : Fin 7, (v (QEG.Unification.Chain.fastIndex.symm (k, i)) : ℝ)) * t i ^ 2 := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  rw [← Equiv.sum_comp QEG.Unification.Chain.fastIndex.symm (fun j => (v j : ℝ) *
    (t (QEG.Unification.Chain.fastIndex j).2 * walshR (QEG.Unification.Chain.fastIndex j).1.succ c / √8) ^ 2),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply, Finset.mul_sum, Finset.sum_mul, div_pow, mul_pow, walsh_sq, h8]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The law of a cell field for any independent centred Gaussian modes.** -/
theorem cell_law_gen (v : Fin 42 → ℝ≥0) (c : Fin 8) :
    (Measure.pi fun j => gaussianReal 0 (v j)).map (fun z => fastEmb z c) =
      Measure.pi fun i => gaussianReal 0
        ((1 / 8) * ∑ k : Fin 7, v (QEG.Unification.Chain.fastIndex.symm (k, i))) := by
  have hm := fastEmb_measurable c
  have : IsProbabilityMeasure ((Measure.pi fun j => gaussianReal 0 (v j)).map (fun z => fastEmb z c)) :=
    Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.mpr inferInstance
  refine (charFun_eq_pi_iff).mp fun t => ?_
  set a : WithLp 2 (Fin 42 → ℝ) :=
    WithLp.toLp 2 (fun j => t (QEG.Unification.Chain.fastIndex j).2 *
      walshR (QEG.Unification.Chain.fastIndex j).1.succ c / √8)
  have hL : charFun (((Measure.pi fun j => gaussianReal 0 (v j)).map (fun z => fastEmb z c)).map
      (WithLp.toLp 2)) t = charFun ((Measure.pi fun j => gaussianReal 0 (v j)).map (WithLp.toLp 2)) a := by
    rw [charFun_apply, charFun_apply, Measure.map_map (by fun_prop) hm,
      integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 3
    rw [show (∑ i, t i * fastEmb z c i) = ∑ i, fastEmb z c i * t i by
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _, pair_eq]
    exact Finset.sum_congr rfl fun j _ => by simp only [a]; ring
  rw [hL, charFun_pi]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have key := var_eq_gen v c t
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div]
  congr 2
  have key' : ∑ j, (v j : ℝ) * a j ^ 2 = ∑ i, ((1 / 8 * ∑ k : Fin 7, v (fastIndex.symm (k, i)) : ℝ≥0) : ℝ) *
      t i ^ 2 := by
    rw [show (fun j => (v j : ℝ) * a j ^ 2) = fun j => (v j : ℝ) * (t (fastIndex j).2 *
      walshR (fastIndex j).1.succ c / √8) ^ 2 from rfl, key]
    push_cast; rfl
  exact_mod_cast key'

/-- **The law of a cell field at amplitudes `α`** under the standard Gaussian. -/
theorem amp_cell_law (α : Fin 42 → ℝ) (c : Fin 8) :
    stdVac.map (fun g => fastEmb (amp α g) c) = Measure.pi fun i => gaussianReal 0 (cellVarG α i) := by
  have hamp : Measurable (amp α) := by unfold amp; fun_prop
  rw [show (fun g => fastEmb (amp α g) c) = (fun z => fastEmb z c) ∘ amp α from rfl,
    ← Measure.map_map (fastEmb_measurable c) hamp, amp_law, cell_law_gen]
  rfl

/-! ## The eighth moment -/

theorem moment8 (v : Fin 6 → ℝ≥0) {w : ℝ} (hv : ∀ i, (v i : ℝ) ≤ w) (hχ : ChiSq6) :
    Integrable (fun y => nrm y ^ 8) (Measure.pi fun i => gaussianReal 0 (v i)) ∧
      ∫ y, nrm y ^ 8 ∂(Measure.pi fun i => gaussianReal 0 (v i)) ≤ 5760 * w ^ 4 := by
  obtain ⟨i4, e4, -, -⟩ := hχ
  have hw : 0 ≤ w := le_trans (v 0).2 (hv 0)
  have nrm8 : ∀ y : Fin 6 → ℝ, nrm y ^ 8 = (∑ i, y i ^ 2) ^ 4 := by
    intro y
    unfold nrm
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (QEG.PaperVN.FastSector.dot_self_nonneg y)]
    congr 1; simp [dotProduct, sq]
  set F : (Fin 6 → ℝ) → ℝ := fun y => nrm y ^ 8
  set sc : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun g i => Real.sqrt (v i) * g i
  have hsc : Measurable sc := by fun_prop
  have hF : Measurable F := by simp only [F]; unfold nrm; fun_prop
  set G : (Fin 6 → ℝ) → ℝ := fun g => w ^ 4 * (∑ i, g i ^ 2) ^ 4
  have hG : Integrable G stdCell := i4.const_mul _
  have pt : ∀ g, F (sc g) ≤ G g := by
    intro g
    have hS : ∑ i, sc g i ^ 2 ≤ w * ∑ i, g i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [sc, mul_pow]
      rw [Real.sq_sqrt (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)
    have hS0 : 0 ≤ ∑ i, sc g i ^ 2 := by positivity
    simp only [F, G, nrm8]
    rw [← mul_pow]
    exact pow_le_pow_left₀ hS0 hS 4
  have hFsc : Integrable (F ∘ sc) stdCell :=
    hG.mono' (hF.comp hsc).aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [Function.comp_apply, F]; positivity)]; exact pt g)
  rw [pi_gauss_eq_map v]
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hsc.aemeasurable).mpr hFsc, ?_⟩
  rw [integral_map hsc.aemeasurable hF.aestronglyMeasurable]
  refine (integral_mono hFsc hG pt).trans (le_of_eq ?_)
  simp only [G]
  rw [integral_const_mul, e4]; ring

/-! ## The pointwise bound -/

/-- `(x + y)⁴ ≤ (1+η)³x⁴ + (1+1/η)³y⁴` -/
theorem young4 {x y η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 < η) :
    (x + y) ^ 4 ≤ (1 + η) ^ 3 * x ^ 4 + (1 + 1 / η) ^ 3 * y ^ 4 := by
  -- convexity of `t ↦ t⁴` with the weights `1/(1+η)` and `η/(1+η)`
  have hp : 0 < 1 + η := by linarith
  set p := 1 / (1 + η)
  set q := η / (1 + η)
  have hpq : p + q = 1 := by simp only [p, q]; field_simp
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hconv : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (p * a + q * b) ^ 4 ≤ p * a ^ 4 + q * b ^ 4 := by
    intro a b ha hb
    have := (convexOn_pow 4).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) hp0 hq0 hpq
    simpa [smul_eq_mul] using this
  have e : x + y = p * ((1 + η) * x) + q * ((1 + η) / η * y) := by
    simp only [p, q]; field_simp
  rw [e]
  refine (hconv _ _ (by positivity) (by positivity)).trans (le_of_eq ?_)
  simp only [p, q]
  field_simp
  ring

/-- **The pointwise bound of the vertex at complex parameters**: with `|Re u_k| ≤ (9, 6, 1)·g`,
`|Im u_k| ≤ (9, 6, 1)·ε` and `|w| ≤ 1/√8`,
`|V| ≤ (9/4)(g + ε) Σ_c (|Re y_c| + |Im y_c| + 1/√8)⁴`. -/
theorem vertS_le {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε) (u : Fin 3 → ℂ)
    (h0 : |(u 0).re| ≤ 9 * g) (h1 : |(u 1).re| ≤ 6 * g) (h2 : |(u 2).re| ≤ g)
    (i0 : |(u 0).im| ≤ 9 * ε) (i1 : |(u 1).im| ≤ 6 * ε) (i2 : |(u 2).im| ≤ ε)
    (α β : Fin 42 → ℝ) {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) (gg : Fin 42 → ℝ) :
    ‖vertS u α β w gg‖ ≤ 9 / 4 * (g + ε) *
      ∑ c, (nrm (fastEmb (amp α gg) c) + nrm (fastEmb (amp β gg) c) + 1 / Real.sqrt 8) ^ 4 := by
  unfold vertS
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  set w' := w + Complex.I • cpx (fastEmb (amp β gg) c)
  have hxi : xiS α β w gg c = w' + cpx (fastEmb (amp α gg) c) := by
    simp only [xiS, w']; abel
  have hw' : nc w' ≤ nrm (fastEmb (amp β gg) c) + 1 / Real.sqrt 8 := by
    have := nc_add w (Complex.I • cpx (fastEmb (amp β gg) c))
    have hI : nc (Complex.I • cpx (fastEmb (amp β gg) c)) = nrm (fastEmb (amp β gg) c) := by
      rw [nc_smul_c, nc_cpx, Complex.norm_I, one_mul]
    simp only [w']; linarith
  rw [hxi]
  have A := cellc_le hg h0 h1 h2 w' (fastEmb (amp α gg) c)
  have B := cellc_le hε i0 i1 i2 w' (fastEmb (amp α gg) c)
  set S := nrm (fastEmb (amp α gg) c) + nrm (fastEmb (amp β gg) c) + 1 / Real.sqrt 8
  have hS : nrm (fastEmb (amp α gg) c) + nc w' ≤ S := by simp only [S]; linarith
  have hS4 : (nrm (fastEmb (amp α gg) c) + nc w') ^ 4 ≤ S ^ 4 :=
    pow_le_pow_left₀ (by have := nc_nonneg w'; have := QEG.PaperVN.FastVertex.nrm_nonneg (fastEmb (amp α gg) c); linarith) hS 4
  calc ‖(1 / 24 : ℂ) * T4c (Lam (u 0).re (u 1).re (u 2).re) (w' + cpx (fastEmb (amp α gg) c))
        (w' + cpx (fastEmb (amp α gg) c)) (w' + cpx (fastEmb (amp α gg) c)) (w' + cpx (fastEmb (amp α gg) c)) +
      Complex.I * ((1 / 24 : ℂ) * T4c (Lam (u 0).im (u 1).im (u 2).im) (w' + cpx (fastEmb (amp α gg) c))
        (w' + cpx (fastEmb (amp α gg) c)) (w' + cpx (fastEmb (amp α gg) c)) (w' + cpx (fastEmb (amp α gg) c)))‖
      ≤ 9 / 4 * g * (nrm (fastEmb (amp α gg) c) + nc w') ^ 4 +
          9 / 4 * ε * (nrm (fastEmb (amp α gg) c) + nc w') ^ 4 := by
        refine (norm_add_le _ _).trans (add_le_add A ?_)
        rw [norm_mul, Complex.norm_I, one_mul]; exact B
    _ ≤ 9 / 4 * (g + ε) * S ^ 4 := by nlinarith

/-! ## The norm of the vacuum vector -/

theorem cellVarG_le_sq {δ : ℝ} (hδ : 0 ≤ δ) {α β : Fin 42 → ℝ} (hβ : ∀ j, |β j| ≤ δ * α j) (i : Fin 6) :
    (cellVarG β i : ℝ) ≤ δ ^ 2 * cellVarG α i := by
  rw [cellVarG_coe, cellVarG_coe, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hb := hβ (fastIndex.symm (k, i))
  have : β (fastIndex.symm (k, i)) ^ 2 ≤ (δ * α (fastIndex.symm (k, i))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith

/-- the moments of the real and imaginary cell parts under the standard Gaussian -/
theorem cell_moments_std (hχ : ChiSq6) {δ w0 : ℝ} (hδ : 0 ≤ δ) (α β : Fin 42 → ℝ)
    (hβ : ∀ j, |β j| ≤ δ * α j) (hα : ∀ i, (cellVarG α i : ℝ) ≤ w0) (c : Fin 8) :
    Integrable (fun g => (nrm (fastEmb (amp α g) c) ^ 4 + 1 / 4) ^ 2) stdVac ∧
      ∫ g, (nrm (fastEmb (amp α g) c) ^ 4 + 1 / 4) ^ 2 ∂stdVac ≤ 5760 * w0 ^ 4 + 24 * w0 ^ 2 + 1 / 16 ∧
      Integrable (fun g => nrm (fastEmb (amp β g) c) ^ 8) stdVac ∧
      ∫ g, nrm (fastEmb (amp β g) c) ^ 8 ∂stdVac ≤ 5760 * (δ ^ 2 * w0) ^ 4 := by
  have hmα : Measurable fun g => fastEmb (amp α g) c := by unfold fastEmb amp; fun_prop
  have hmβ : Measurable fun g => fastEmb (amp β g) c := by unfold fastEmb amp; fun_prop
  have hF : Measurable fun y : Fin 6 → ℝ => (nrm y ^ 4 + 1 / 4) ^ 2 := by unfold nrm; fun_prop
  have hF8 : Measurable fun y : Fin 6 → ℝ => nrm y ^ 8 := by unfold nrm; fun_prop
  obtain ⟨i1, e1⟩ := cell_moment (cellVarG α) hα hχ
  have hβw : ∀ i, (cellVarG β i : ℝ) ≤ δ ^ 2 * w0 := fun i =>
    (cellVarG_le_sq hδ hβ i).trans (mul_le_mul_of_nonneg_left (hα i) (sq_nonneg δ))
  obtain ⟨i8, e8⟩ := moment8 (cellVarG β) hβw hχ
  rw [← amp_cell_law α c] at i1 e1
  rw [← amp_cell_law β c] at i8 e8
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hmα.aemeasurable).mp i1, ?_,
    (integrable_map_measure hF8.aestronglyMeasurable hmβ.aemeasurable).mp i8, ?_⟩
  · rwa [integral_map hmα.aemeasurable hF.aestronglyMeasurable] at e1
  · rwa [integral_map hmβ.aemeasurable hF8.aestronglyMeasurable] at e8

set_option maxHeartbeats 1000000 in
theorem vertS_measurable (u : Fin 3 → ℂ) (α β : Fin 42 → ℝ) (w : Fin 6 → ℂ) :
    Measurable (vertS u α β w) := by
  unfold vertS xiS T4c fastEmb amp cpx
  fun_prop

set_option maxHeartbeats 1000000 in
/-- **The vacuum vector at complex parameters.** With amplitudes `|β_j| ≤ δα_j`, `0 < δ ≤ 1`, cell variances of
`α` at most `w₀ ≤ 1`, and the bounds of `vertS_le`:
`∫|V|² ≤ (18(g+ε))²·64·((1+δ)⁷(5760w₀⁴ + 24w₀² + 1/16) + 11520δ)`. -/
theorem vacS_L2 (hχ : ChiSq6) {g ε δ w0 : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw0 : 0 ≤ w0) (hw1 : w0 ≤ 1) (u : Fin 3 → ℂ)
    (h0 : |(u 0).re| ≤ 9 * g) (h1 : |(u 1).re| ≤ 6 * g) (h2 : |(u 2).re| ≤ g)
    (i0 : |(u 0).im| ≤ 9 * ε) (i1 : |(u 1).im| ≤ 6 * ε) (i2 : |(u 2).im| ≤ ε)
    (α β : Fin 42 → ℝ) (hβ : ∀ j, |β j| ≤ δ * α j) (hα : ∀ i, (cellVarG α i : ℝ) ≤ w0)
    {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) :
    Integrable (fun g' => ‖vertS u α β w g'‖ ^ 2) stdVac ∧
      ∫ g', ‖vertS u α β w g'‖ ^ 2 ∂stdVac ≤
        (18 * (g + ε)) ^ 2 * 64 * ((1 + δ) ^ 7 * (5760 * w0 ^ 4 + 24 * w0 ^ 2 + 1 / 16) + 11520 * δ) := by
  set M := 5760 * w0 ^ 4 + 24 * w0 ^ 2 + 1 / 16
  set K := 18 * (g + ε)
  set xα : (Fin 42 → ℝ) → Fin 8 → ℝ := fun g' c => nrm (fastEmb (amp α g') c)
  set yβ : (Fin 42 → ℝ) → Fin 8 → ℝ := fun g' c => nrm (fastEmb (amp β g') c)
  set P : (Fin 42 → ℝ) → Fin 8 → ℝ := fun g' c =>
    (1 + δ) ^ 3 * (xα g' c ^ 4 + 1 / 4) + (1 + 1 / δ) ^ 3 / 8 * yβ g' c ^ 4
  set F : (Fin 42 → ℝ) → ℝ := fun g' => K ^ 2 * (8 * ∑ c, ((1 + δ) ^ 7 * (xα g' c ^ 4 + 1 / 4) ^ 2 +
    (1 + 1 / δ) ^ 7 / 64 * yβ g' c ^ 8))
  have hK : 0 ≤ K := by positivity
  -- the pointwise bound
  have pt : ∀ g', ‖vertS u α β w g'‖ ^ 2 ≤ F g' := by
    intro g'
    have b := vertS_le hg hε u h0 h1 h2 i0 i1 i2 α β hw g'
    have hcell : ∀ c, (nrm (fastEmb (amp α g') c) + nrm (fastEmb (amp β g') c) + 1 / Real.sqrt 8) ^ 4 ≤
        8 * P g' c := by
      intro c
      have hx := QEG.PaperVN.FastVertex.nrm_nonneg (fastEmb (amp α g') c)
      have hy := QEG.PaperVN.FastVertex.nrm_nonneg (fastEmb (amp β g') c)
      have ht : (0 : ℝ) ≤ 1 / Real.sqrt 8 := by positivity
      have Y := young4 (x := nrm (fastEmb (amp α g') c) + 1 / Real.sqrt 8)
        (y := nrm (fastEmb (amp β g') c)) (by positivity) hy hδ
      have Bs := QEG.PaperVN.FastVertex.binom_shift_le hx ht le_rfl
      have e : nrm (fastEmb (amp α g') c) + nrm (fastEmb (amp β g') c) + 1 / Real.sqrt 8 =
          (nrm (fastEmb (amp α g') c) + 1 / Real.sqrt 8) + nrm (fastEmb (amp β g') c) := by ring
      rw [e]
      refine Y.trans ?_
      simp only [P, xα, yβ]
      have h13 : 0 ≤ (1 + δ) ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left Bs h13]
    have hb2 : ‖vertS u α β w g'‖ ≤ K / 8 * (8 * ∑ c, P g' c) := by
      refine b.trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [K]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have := hcell c
      nlinarith [show (0 : ℝ) ≤ 9 / 4 * (g + ε) by positivity]
    have hP0 : ∀ c, 0 ≤ P g' c := fun c => by simp only [P]; positivity
    have hS0 : 0 ≤ ∑ c, P g' c := Finset.sum_nonneg fun c _ => hP0 c
    have hsq : (∑ c, P g' c) ^ 2 ≤ 8 * ∑ c, P g' c ^ 2 := sq_sum_le_eight _
    have hPsq : ∀ c, P g' c ^ 2 ≤ (1 + δ) ^ 7 * (xα g' c ^ 4 + 1 / 4) ^ 2 +
        (1 + 1 / δ) ^ 7 / 64 * yβ g' c ^ 8 := by
      intro c
      set p := (1 + δ) ^ 3 * (xα g' c ^ 4 + 1 / 4)
      set q := (1 + 1 / δ) ^ 3 / 8 * yβ g' c ^ 4
      have hpq : (p + q) ^ 2 ≤ (1 + δ) * p ^ 2 + (1 + 1 / δ) * q ^ 2 := by
        have h1 : 2 * p * q ≤ δ * p ^ 2 + 1 / δ * q ^ 2 := by
          have : 0 ≤ (δ * p - q) ^ 2 / δ := by positivity
          have e2 : (δ * p - q) ^ 2 / δ = δ * p ^ 2 - 2 * p * q + 1 / δ * q ^ 2 := by
            field_simp; ring
          linarith
        nlinarith
      have e1 : (1 + δ) * p ^ 2 = (1 + δ) ^ 7 * (xα g' c ^ 4 + 1 / 4) ^ 2 := by simp only [p]; ring
      have e2 : (1 + 1 / δ) * q ^ 2 = (1 + 1 / δ) ^ 7 / 64 * yβ g' c ^ 8 := by simp only [q]; ring
      simp only [P]; rw [← e1, ← e2]; exact hpq
    have hN0 : 0 ≤ ‖vertS u α β w g'‖ := norm_nonneg _
    calc ‖vertS u α β w g'‖ ^ 2 ≤ (K / 8 * (8 * ∑ c, P g' c)) ^ 2 := pow_le_pow_left₀ hN0 hb2 2
      _ = K ^ 2 * (∑ c, P g' c) ^ 2 := by ring
      _ ≤ K ^ 2 * (8 * ∑ c, P g' c ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg K)
      _ ≤ F g' := by
        simp only [F]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hPsq c) (by norm_num)
  -- the moments
  have hmom := fun c => cell_moments_std hχ hδ.le α β hβ hα c
  have hFi : Integrable F stdVac := by
    simp only [F]
    refine (Integrable.const_mul ?_ _)
    refine (Integrable.const_mul ?_ _)
    refine integrable_finsetSum _ fun c _ => ?_
    exact ((hmom c).1.const_mul _).add ((hmom c).2.2.1.const_mul _)
  have hmeas : AEStronglyMeasurable (fun g' => ‖vertS u α β w g'‖ ^ 2) stdVac :=
    ((vertS_measurable u α β w).norm.pow_const 2).aestronglyMeasurable
  have hint : Integrable (fun g' => ‖vertS u α β w g'‖ ^ 2) stdVac :=
    hFi.mono' hmeas (Filter.Eventually.of_forall fun g' => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pt g')
  refine ⟨hint, (integral_mono hint hFi pt).trans ?_⟩
  have hδ8 : (1 + 1 / δ) ^ 7 / 64 * (5760 * (δ ^ 2 * w0) ^ 4) ≤ 11520 * δ := by
    have h0 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have h1 : 1 + 1 / δ ≤ 2 / δ := by
      have : 2 / δ = 1 / δ + 1 / δ := by ring
      linarith
    have h2 : (1 + 1 / δ) ^ 7 ≤ (2 / δ) ^ 7 := pow_le_pow_left₀ (by positivity) h1 7
    have hw4 : w0 ^ 4 ≤ 1 := pow_le_one₀ hw0 hw1
    have e : (2 / δ) ^ 7 / 64 * (5760 * (δ ^ 2 * w0) ^ 4) = 11520 * δ * w0 ^ 4 := by
      field_simp; ring
    calc (1 + 1 / δ) ^ 7 / 64 * (5760 * (δ ^ 2 * w0) ^ 4)
        ≤ (2 / δ) ^ 7 / 64 * (5760 * (δ ^ 2 * w0) ^ 4) := by gcongr
      _ = 11520 * δ * w0 ^ 4 := e
      _ ≤ 11520 * δ := by nlinarith
  have hcell : ∀ c, ∫ g', ((1 + δ) ^ 7 * (xα g' c ^ 4 + 1 / 4) ^ 2 + (1 + 1 / δ) ^ 7 / 64 * yβ g' c ^ 8) ∂stdVac ≤
      (1 + δ) ^ 7 * M + 11520 * δ := by
    intro c
    rw [integral_add ((hmom c).1.const_mul _) ((hmom c).2.2.1.const_mul _), integral_const_mul,
      integral_const_mul]
    have A := mul_le_mul_of_nonneg_left (hmom c).2.1 (by positivity : (0 : ℝ) ≤ (1 + δ) ^ 7)
    have B := mul_le_mul_of_nonneg_left (hmom c).2.2.2 (by positivity : (0 : ℝ) ≤ (1 + 1 / δ) ^ 7 / 64)
    exact add_le_add A (B.trans hδ8)
  have hsumI : ∀ c ∈ Finset.univ, Integrable (fun a => (1 + δ) ^ 7 * (xα a c ^ 4 + 1 / 4) ^ 2 +
      (1 + 1 / δ) ^ 7 / 64 * yβ a c ^ 8) stdVac := fun c _ =>
    ((hmom c).1.const_mul _).add ((hmom c).2.2.1.const_mul _)
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hsumI]
  have hs := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hcell c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  nlinarith [mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 8)]

end QEG.PaperVN.FastComplexVac
