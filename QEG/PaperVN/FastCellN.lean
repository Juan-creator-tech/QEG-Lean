module

public import QEG.PaperVN.FastVertexN
public import QEG.PaperVN.PoleCellsN

/-!
# The fast vacuum of a step, cell by cell (Paper V, Supplement, Lemma S1.44, step «Rank-one Feshbach map»)

The free fast vacuum of a step with masses `μτ, μS` is the product of the ground-state laws of the 42 fast oscillators,
centred Gaussians of variances `1/(2ω_j)`, `ω_j = fastFreq μτ μS j` (`vac`; for the carrier block this is
`QEG.UnifN.fastVacuum`). The fast field of cell `c` is `y_{c,i} = 8^{-1/2} Σ_{σ ≠ 0} z_{σ,i} w_σ(c)` (`fastEmb`, the
embedding of `Unification/Chain/QGFastEmbed`, carried to this layer). This module derives the law of one cell:

* `walsh_sq`: every Walsh entry is `±1`;
* `cell_law`: under `vac`, the field `y_c` of one cell has independent centred Gaussian components, of variances
  `cellVar i = (1/8) Σ_{σ ≠ 0} 1/(2ω_{σ,i})` (characteristic functions: `charFun_pi`, `charFun_gaussianReal`,
  `charFun_eq_pi_iff`).
-/

@[expose] public section

namespace QEG.PaperVN.FastCell

open MeasureTheory ProbabilityTheory Complex QEG.UnifN QEG.Unification.Chain
open scoped NNReal

/-- the fast mode amplitudes as cell coordinates, `y_{c,i} = 8^{-1/2} Σ_{σ ≠ 0} z_{σ,i} w_σ(c)` -/
noncomputable def fastEmb (z : Fin 42 → ℝ) : Fin 8 → Fin 6 → ℝ := fun c i =>
  (1 / √8) * ∑ k : Fin 7, z (fastIndex.symm (k, i)) * walshR k.succ c

/-- every Walsh entry is `±1` -/
theorem walsh_sq (k c : Fin 8) : walshR k c ^ 2 = 1 := by
  fin_cases k <;> fin_cases c <;> simp [walshR, QEG.PaperIII.Cube.walshVec]

/-- the free fast vacuum of a step: the product of the oscillator ground-state laws -/
noncomputable def vac (μτ μS : ℝ) : Measure (Fin 42 → ℝ) :=
  Measure.pi fun j => gaussianReal 0 (oscVar (fastFreq μτ μS j)).toNNReal

instance (μτ μS : ℝ) : IsProbabilityMeasure (vac μτ μS) := by unfold vac; infer_instance

/-- for the carrier block the vacuum of the step is `fastVacuum` -/
theorem vac_eq_fastVacuum (mτ b : ℝ) : vac mτ b = fastVacuum 1 mτ b := by
  unfold vac fastVacuum; simp

/-- the variance of a fast mode -/
noncomputable def modeVar (μτ μS : ℝ) (j : Fin 42) : ℝ≥0 := (oscVar (fastFreq μτ μS j)).toNNReal

/-- the variance of a component of a cell field -/
noncomputable def cellVar (μτ μS : ℝ) (i : Fin 6) : ℝ≥0 :=
  (1 / 8) * ∑ k : Fin 7, modeVar μτ μS (fastIndex.symm (k, i))

theorem fastEmb_measurable (c : Fin 8) : Measurable fun z : Fin 42 → ℝ => fastEmb z c := by
  unfold fastEmb; fun_prop

/-- the pairing of a cell field with `t` is a pairing of the mode amplitudes -/
theorem pair_eq (c : Fin 8) (t : Fin 6 → ℝ) (z : Fin 42 → ℝ) :
    ∑ i, fastEmb z c i * t i =
      ∑ j, z j * (t (fastIndex j).2 * walshR (fastIndex j).1.succ c / √8) := by
  unfold fastEmb
  rw [← Equiv.sum_comp fastIndex.symm (fun j => z j * (t (fastIndex j).2 * walshR (fastIndex j).1.succ c / √8)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.apply_symm_apply]
  ring

/-- the variance identity behind the cell law -/
theorem var_eq (μτ μS : ℝ) (c : Fin 8) (t : Fin 6 → ℝ) :
    ∑ j, (modeVar μτ μS j : ℝ) * (t (fastIndex j).2 * walshR (fastIndex j).1.succ c / √8) ^ 2 =
      ∑ i, (cellVar μτ μS i : ℝ) * t i ^ 2 := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  rw [← Equiv.sum_comp fastIndex.symm (fun j => (modeVar μτ μS j : ℝ) *
    (t (fastIndex j).2 * walshR (fastIndex j).1.succ c / √8) ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply, cellVar, NNReal.coe_mul, NNReal.coe_sum]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow, mul_pow, walsh_sq, h8]
  push_cast; ring

/-- **The law of one cell.** Under the free vacuum of the step, the fast field of cell `c` has independent centred
Gaussian components with the variances `cellVar`. -/
theorem cell_law (μτ μS : ℝ) (c : Fin 8) :
    (vac μτ μS).map (fun z => fastEmb z c) = Measure.pi fun i => gaussianReal 0 (cellVar μτ μS i) := by
  have hm := fastEmb_measurable c
  have : IsProbabilityMeasure ((vac μτ μS).map (fun z => fastEmb z c)) :=
    Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.mpr inferInstance
  refine (charFun_eq_pi_iff).mp fun t => ?_
  set a : WithLp 2 (Fin 42 → ℝ) :=
    WithLp.toLp 2 (fun j => t (fastIndex j).2 * walshR (fastIndex j).1.succ c / √8)
  have hL : charFun (((vac μτ μS).map (fun z => fastEmb z c)).map (WithLp.toLp 2)) t =
      charFun ((vac μτ μS).map (WithLp.toLp 2)) a := by
    rw [charFun_apply, charFun_apply, Measure.map_map (by fun_prop) hm,
      integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 3
    rw [show (∑ i, t i * fastEmb z c i) = ∑ i, fastEmb z c i * t i by
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _, pair_eq]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hL]
  unfold vac
  rw [charFun_pi]
  simp only [charFun_gaussianReal, ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have key : ∑ j, (modeVar μτ μS j : ℝ) * (a j) ^ 2 = ∑ i, (cellVar μτ μS i : ℝ) * t i ^ 2 :=
    var_eq μτ μS c t
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div]
  congr 2
  simp only [modeVar] at key
  exact_mod_cast key

/-- the mass of the component `i`: the trace mass on `i = 0`, the shear mass on the others -/
noncomputable def compMass (μτ μS : ℝ) (i : Fin 6) : ℝ := if i = 0 then μτ else μS

theorem min_le_compMass (μτ μS : ℝ) (i : Fin 6) : min μτ μS ≤ compMass μτ μS i := by
  unfold compMass; split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- **The variance of a cell component is the cell variance `𝔳` of its mass** (the seven nonzero characters with
weights `1, 1, 2, 1, 2, 2, 3`, each with Haar weight `1/8`). -/
theorem cellVar_eq {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (i : Fin 6) :
    (cellVar μτ μS i : ℝ) = QEG.N.Gravity.CanonicalStep.fastVar (compMass μτ μS i) := by
  have hm := min_le_compMass μτ μS i
  have hfm : ∀ k : Fin 7, fastM μτ μS (fastIndex.symm (k, i)) = compMass μτ μS i := by
    intro k; unfold fastM compMass; simp
  have hfs : ∀ k : Fin 7, fastS (fastIndex.symm (k, i)) = charWeight k.succ := by
    intro k; unfold fastS; simp
  have hpos : ∀ k : Fin 7, 0 < fastFreq μτ μS (fastIndex.symm (k, i)) := by
    intro k
    unfold fastFreq
    rw [hfm, hfs]
    have := (fast_char_range k.succ (Fin.succ_ne_zero _)).1
    exact Real.sqrt_pos.2 (by linarith)
  have hmv : ∀ k : Fin 7, (modeVar μτ μS (fastIndex.symm (k, i)) : ℝ) =
      1 / (2 * Real.sqrt (charWeight k.succ + compMass μτ μS i)) := by
    intro k
    unfold modeVar
    rw [Real.coe_toNNReal _ (by unfold oscVar; have := hpos k; positivity)]
    unfold oscVar fastFreq
    rw [hfm, hfs]
  simp only [cellVar, NNReal.coe_mul, NNReal.coe_sum, hmv]
  unfold QEG.N.Gravity.CanonicalStep.fastVar
  simp [Fin.sum_univ_seven, charWeight, QEG.PaperIII.Cube.walshEig]
  norm_num
  ring

/-- **The variance bound**: every cell component has variance at most `𝔳(min μτ μS)`. -/
theorem cellVar_le {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (i : Fin 6) :
    (cellVar μτ μS i : ℝ) ≤ QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) := by
  rw [cellVar_eq hμ]
  exact QEG.PaperVN.PoleCells.fastVar_anti hμ (min_le_compMass μτ μS i)

/-- the standard Gaussian of the six components of a cell -/
noncomputable def stdCell : Measure (Fin 6 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure stdCell := by unfold stdCell; infer_instance

/-- a centred Gaussian vector with independent components is a rescaled standard one -/
theorem pi_gauss_eq_map (v : Fin 6 → ℝ≥0) :
    Measure.pi (fun i => gaussianReal 0 (v i)) =
      stdCell.map (fun g i => Real.sqrt (v i) * g i) := by
  unfold stdCell
  rw [Measure.pi_map_pi (fun i => (measurable_const_mul _).aemeasurable)]
  congr 1; funext i
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext; simp

/-- **The cell moments.** For a centred Gaussian vector of `ℝ⁶` with independent components of variances at most
`w`, `E(|y|⁴ + 1/4)² ≤ 5760 w⁴ + 24 w² + 1/16`, from the chi-square moments `E S² = 48`, `E S⁴ = 5760` of
`S = Σ g_i²` under the standard Gaussian (cited, `hχ`), since `|y|² = Σ v_i g_i² ≤ w S`. -/
theorem cell_moment (v : Fin 6 → ℝ≥0) {w : ℝ} (hv : ∀ i, (v i : ℝ) ≤ w)
    (hχ : Integrable (fun g : Fin 6 → ℝ => (∑ i, g i ^ 2) ^ 4) stdCell ∧
      ∫ g, (∑ i, g i ^ 2) ^ 4 ∂stdCell = 5760 ∧
      Integrable (fun g : Fin 6 → ℝ => (∑ i, g i ^ 2) ^ 2) stdCell ∧
      ∫ g, (∑ i, g i ^ 2) ^ 2 ∂stdCell = 48) :
    Integrable (fun y => (QEG.PaperVN.FastVertex.nrm y ^ 4 + 1 / 4) ^ 2) (Measure.pi fun i => gaussianReal 0 (v i)) ∧
      ∫ y, (QEG.PaperVN.FastVertex.nrm y ^ 4 + 1 / 4) ^ 2 ∂(Measure.pi fun i => gaussianReal 0 (v i)) ≤
        5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16 := by
  obtain ⟨i4, e4, i2, e2⟩ := hχ
  have hw : 0 ≤ w := le_trans (v 0).2 (hv 0)
  have nrm4 : ∀ y : Fin 6 → ℝ, QEG.PaperVN.FastVertex.nrm y ^ 4 = (∑ i, y i ^ 2) ^ 2 := by
    intro y
    unfold QEG.PaperVN.FastVertex.nrm
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (QEG.PaperVN.FastSector.dot_self_nonneg y)]
    congr 1; simp [dotProduct, sq]
  set F : (Fin 6 → ℝ) → ℝ := fun y => (QEG.PaperVN.FastVertex.nrm y ^ 4 + 1 / 4) ^ 2
  set sc : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun g i => Real.sqrt (v i) * g i
  have hsc : Measurable sc := by fun_prop
  have hF : Measurable F := by
    simp only [F]; unfold QEG.PaperVN.FastVertex.nrm; fun_prop
  set G : (Fin 6 → ℝ) → ℝ := fun g => w ^ 4 * (∑ i, g i ^ 2) ^ 4 + 1 / 2 * w ^ 2 * (∑ i, g i ^ 2) ^ 2 + 1 / 16
  have hG : Integrable G stdCell := ((i4.const_mul _).add (i2.const_mul _)).add (integrable_const _)
  have pt : ∀ g, F (sc g) ≤ G g := by
    intro g
    have hS : ∑ i, sc g i ^ 2 ≤ w * ∑ i, g i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [sc, mul_pow]
      rw [Real.sq_sqrt (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)
    have hS0 : 0 ≤ ∑ i, sc g i ^ 2 := by positivity
    have h2 := pow_le_pow_left₀ hS0 hS 2
    simp only [F, G, nrm4]
    have hT0 : 0 ≤ (∑ i, sc g i ^ 2) ^ 2 := sq_nonneg _
    nlinarith [pow_le_pow_left₀ (by positivity) h2 2, mul_pow w (∑ i, g i ^ 2) 2]
  have hFsc : Integrable (F ∘ sc) stdCell :=
    hG.mono' (hF.comp hsc).aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [Function.comp_apply, F]; positivity)]; exact pt g)
  rw [pi_gauss_eq_map v]
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hsc.aemeasurable).mpr hFsc, ?_⟩
  rw [integral_map hsc.aemeasurable hF.aestronglyMeasurable]
  refine (integral_mono hFsc hG pt).trans (le_of_eq ?_)
  simp only [G]
  rw [integral_add (by exact (i4.const_mul _).add (i2.const_mul _)) (integrable_const _),
    integral_add (i4.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e4, e2]
  simp; ring

/-- the chi-square moments of the six standard components of a cell (cited) -/
def ChiSq6 : Prop :=
  Integrable (fun g : Fin 6 → ℝ => (∑ i, g i ^ 2) ^ 4) stdCell ∧
    ∫ g, (∑ i, g i ^ 2) ^ 4 ∂stdCell = 5760 ∧
    Integrable (fun g : Fin 6 → ℝ => (∑ i, g i ^ 2) ^ 2) stdCell ∧
    ∫ g, (∑ i, g i ^ 2) ^ 2 ∂stdCell = 48

/-- **The cell moments under the vacuum of the step**: `E(|y_c|⁴ + 1/4)² ≤ 5760𝔳⁴ + 24𝔳² + 1/16` with
`𝔳 = 𝔳(min μτ μS)` (`cell_law`, `cellVar_le`, `cell_moment`). -/
theorem vac_cell_moment {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (hχ : ChiSq6) (c : Fin 8) :
    Integrable (fun z => (QEG.PaperVN.FastVertex.nrm (fastEmb z c) ^ 4 + 1 / 4) ^ 2) (vac μτ μS) ∧
      ∫ z, (QEG.PaperVN.FastVertex.nrm (fastEmb z c) ^ 4 + 1 / 4) ^ 2 ∂vac μτ μS ≤
        5760 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 4 +
          24 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 2 + 1 / 16 := by
  have hF : Measurable fun y : Fin 6 → ℝ => (QEG.PaperVN.FastVertex.nrm y ^ 4 + 1 / 4) ^ 2 := by
    unfold QEG.PaperVN.FastVertex.nrm; fun_prop
  have hm := fastEmb_measurable c
  obtain ⟨hi, hle⟩ := cell_moment (cellVar μτ μS) (cellVar_le hμ) hχ
  rw [← cell_law μτ μS c] at hi hle
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).mp hi, ?_⟩
  rwa [integral_map hm.aemeasurable hF.aestronglyMeasurable] at hle

/-- **The vacuum vector of the step, on the concrete vacuum.** In the factor-two window, for `|s| ≤ 1`,
`|v| ≤ 1/√8` and masses with `min μτ μS ≥ −1/4`, the vertex `V(s)` of the cell fields `fastEmb` is square integrable
under the free vacuum of the step, with `∫|V(s)|² ≤ (18g)² · 64 · (5760𝔳⁴ + 24𝔳² + 1/16)`, `𝔳 = 𝔳(min μτ μS)`:
the constant `a` of `StepRealization` (`vac_const_eq`), with every input derived but the chi-square moments. In the
scale window the masses obey `min μτ μS ≥ −5γ`, so `hμ` holds there. -/
theorem vac_vector_step {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (hχ : ChiSq6) {utt uts uss g : ℝ} (hg : 0 ≤ g)
    (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g) {v : Fin 6 → ℝ}
    (hv : QEG.PaperVN.FastVertex.nrm v ≤ 1 / Real.sqrt 8) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    Integrable (fun z => ‖QEG.PaperVN.FastVertex.vert (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v (fastEmb z) s‖ ^ 2)
        (vac μτ μS) ∧
      ∫ z, ‖QEG.PaperVN.FastVertex.vert (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v (fastEmb z) s‖ ^ 2 ∂vac μτ μS ≤
        (18 * g) ^ 2 * 64 * (5760 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 4 +
          24 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 2 + 1 / 16) := by
  refine QEG.PaperVN.FastVertex.vac_vector_le (vac μτ μS) hg h0 h1 h2 hv fastEmb hs ?_
    (fun c => (vac_cell_moment hμ hχ c).1) (fun c => (vac_cell_moment hμ hχ c).2)
  refine Measurable.aestronglyMeasurable ?_
  unfold QEG.PaperVN.FastVertex.vert QEG.PaperVN.FastSector.T4 fastEmb
  fun_prop

end QEG.PaperVN.FastCell
