module

public import QEG.PaperVN.FastPolyN

/-!
# The constant `b` of the explicit remainder (Paper V, Supplement, Lemma S1.44, step «Explicit remainder»)

For a vector `f` of `L²(vac)` with at most four quanta (as `R_E Q V(s)|0⟩`, `vac_vector_quanta`), the text bounds
`‖V(s) f‖` through the pointwise bound `|V(s)| ≤ 36γ Σ_c(|y_c|⁴ + 1/4)` and `‖y_j² ψ‖ ≤ (4M+8)‖ψ‖/(2ω_j)`:

* `walsh_orth`, `cells_sq`: `Σ_c |y_c|² = |z|²` (orthogonality of the nonzero Walsh characters);
* `zz`, `zz_deg`, `zz_norm`, `mul_zz`: multiplication by `|z|² = Σ_j z_j²` on vectors with at most `M` quanta is the
  Fock operator `Σ_j σ_j²(a_j + a_j†)²`, with at most `M + 2` quanta and norm at most `42(4M+8)/1.72` (every
  frequency is at least `0.86`);
* `vertex_on_four`: for `f` with at most four quanta,
  `‖V(s) f‖ ≤ 18g · 8 · ((42·24/1.72)(42·32/1.72) + 1/4) ‖f‖`; with `g = 2γ` this is the factor
  `36γ · 8 · ((42·24/1.72)(42·32/1.72) + 1/4)` of the text's bound on `b`.
-/

@[expose] public section

namespace QEG.PaperVN.FastB

open MeasureTheory QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite QEG.PaperVN.FastCell
  QEG.PaperVN.FastMult QEG.PaperVN.FastPoly QEG.Unification.Chain

/-- the nonzero Walsh characters are orthogonal with norm `8` -/
theorem walsh_orth (k k' : Fin 7) :
    ∑ c : Fin 8, walshR k.succ c * walshR k'.succ c = if k = k' then 8 else 0 := by
  fin_cases k <;> fin_cases k' <;>
    simp [walshR, QEG.PaperIII.Cube.walshVec, Fin.sum_univ_eight] <;> norm_num

/-- one component: `Σ_c y_{c,i}² = Σ_{σ≠0} z_{σ,i}²` -/
theorem cell_comp_sq (z : Fin 42 → ℝ) (i : Fin 6) :
    ∑ c, fastEmb z c i ^ 2 = ∑ k : Fin 7, z (fastIndex.symm (k, i)) ^ 2 := by
  set a : Fin 7 → ℝ := fun k => z (fastIndex.symm (k, i))
  have h8 : (1 / √8) ^ 2 = (1 / 8 : ℝ) := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc ∑ c, fastEmb z c i ^ 2
      = ∑ c, (1 / 8) * ∑ k, ∑ k', a k * a k' * (walshR k.succ c * walshR k'.succ c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [fastEmb]
        rw [mul_pow, h8, sq, Finset.sum_mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_)
        simp only [a]; ring
    _ = (1 / 8) * ∑ k, ∑ k', a k * a k' * ∑ c, walshR k.succ c * walshR k'.succ c := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ k, a k ^ 2 := by
        simp only [walsh_orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring

/-- **`Σ_c |y_c|² = |z|²`.** -/
theorem cells_sq (z : Fin 42 → ℝ) : ∑ c, ∑ i, fastEmb z c i ^ 2 = ∑ j, z j ^ 2 := by
  calc ∑ c, ∑ i, fastEmb z c i ^ 2 = ∑ i, ∑ c, fastEmb z c i ^ 2 := Finset.sum_comm
    _ = ∑ i, ∑ k : Fin 7, z (fastIndex.symm (k, i)) ^ 2 := Finset.sum_congr rfl fun i _ => cell_comp_sq z i
    _ = ∑ k : Fin 7, ∑ i, z (fastIndex.symm (k, i)) ^ 2 := Finset.sum_comm
    _ = ∑ p : Fin 7 × Fin 6, z (fastIndex.symm p) ^ 2 := (Fintype.sum_prod_type (fun p => z (fastIndex.symm p) ^ 2)).symm
    _ = ∑ j, z j ^ 2 := Equiv.sum_comp fastIndex.symm (fun j => z j ^ 2)

theorem HasDeg.sum {ι : Type*} (s : Finset ι) {M : ℕ} {c : ι → Fock} (h : ∀ i ∈ s, HasDeg M (c i)) :
    HasDeg M (∑ i ∈ s, c i) := by
  intro k hk
  rw [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi k hk

/-- the Fock operator of `|z|² = Σ_j z_j²`, with mode widths `σ` -/
noncomputable def zz (σ : Fin 42 → ℝ) {M : ℕ} {c : Fock} (hc : HasDeg M c) : Fock :=
  ∑ j, xop (xop_deg hc (σ j) j) (σ j) j

theorem zz_deg (σ : Fin 42 → ℝ) {M : ℕ} {c : Fock} (hc : HasDeg M c) : HasDeg (M + 2) (zz σ hc) :=
  HasDeg.sum _ fun j _ => xop_deg (xop_deg hc (σ j) j) (σ j) j

/-- `‖|z|² c‖ ≤ 42 (4M + 8) S ‖c‖` when every `σ_j² ≤ S` -/
theorem zz_norm {σ : Fin 42 → ℝ} (hσ : ∀ j, 0 ≤ σ j) {S : ℝ} (hS : ∀ j, σ j ^ 2 ≤ S) {M : ℕ} {c : Fock}
    (hc : HasDeg M c) : ‖zz σ hc‖ ≤ 42 * (4 * M + 8) * S * ‖c‖ := by
  unfold zz
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖xop (xop_deg hc (σ j) j) (σ j) j‖ ≤ ∑ _j : Fin 42, (4 * M + 8) * S * ‖c‖ :=
        Finset.sum_le_sum fun j _ => (xop2_norm hc (hσ j) j).trans (by
          gcongr; exact hS j)
    _ = 42 * (4 * M + 8) * S * ‖c‖ := by simp; ring

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

/-- the mode widths `σ_j = (2ω_j)^{-1/2}` -/
noncomputable def width (μτ μS : ℝ) (j : Fin 42) : ℝ := Real.sqrt (modeVar μτ μS j)

/-- **Multiplication by `|z|²` is `zz`.** -/
theorem mul_zz (hr : Rec b) {M : ℕ} {c : Fock} (hc : HasDeg M c) :
    ∀ᵐ z ∂vac μτ μS, ((∑ j, z j ^ 2 : ℝ) : ℂ) * (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z =
      (b.repr.symm (zz (width μτ μS) hc) : (Fin 42 → ℝ) → ℂ) z := by
  unfold zz
  rw [map_sum]
  have hS : ∀ᵐ z ∂vac μτ μS, ∀ j ∈ (Finset.univ : Finset (Fin 42)),
      (z j : ℂ) * (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z =
        (b.repr.symm (xop hc (width μτ μS j) j) : (Fin 42 → ℝ) → ℂ) z ∧
      (z j : ℂ) * (b.repr.symm (xop hc (width μτ μS j) j) : (Fin 42 → ℝ) → ℂ) z =
        (b.repr.symm (xop (xop_deg hc (width μτ μS j) j) (width μτ μS j) j) : (Fin 42 → ℝ) → ℂ) z := by
    rw [Filter.eventually_all_finset]
    intro j _
    filter_upwards [mul_mode b hr hc j, mul_mode b hr (xop_deg hc _ j) j] with z h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hS, Lp.coeFn_finsetSum Finset.univ fun j =>
    b.repr.symm (xop (xop_deg hc (width μτ μS j) j) (width μτ μS j) j)] with z hz hsum
  rw [hsum, Finset.sum_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := hz j hj
  rw [← h2, ← h1]; ring

theorem width_nonneg (j : Fin 42) : 0 ≤ width μτ μS j := Real.sqrt_nonneg _

/-- every mode width obeys `σ_j² ≤ 1/1.72` (`ω_j ≥ 0.86`) -/
theorem width_sq_le (hμ : -(1 / 4) ≤ min μτ μS) (j : Fin 42) : width μτ μS j ^ 2 ≤ 1 / 1.72 := by
  have hω : 0.86 ≤ QEG.UnifN.fastFreq μτ μS j := (QEG.UnifN.flow_gap hμ).trans (freq_min μτ μS j)
  unfold width modeVar
  rw [Real.sq_sqrt (NNReal.coe_nonneg _), Real.coe_toNNReal _ (by unfold QEG.UnifN.oscVar; positivity)]
  unfold QEG.UnifN.oscVar
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- the pointwise weight: `Σ_c (|y_c|⁴ + 1/4) ≤ |z|⁴ + 2` -/
theorem weight_le (z : Fin 42 → ℝ) :
    ∑ c, (QEG.PaperVN.FastVertex.nrm (fastEmb z c) ^ 4 + 1 / 4) ≤ (∑ j, z j ^ 2) ^ 2 + 2 := by
  have n4 : ∀ c, QEG.PaperVN.FastVertex.nrm (fastEmb z c) ^ 4 = (∑ i, fastEmb z c i ^ 2) ^ 2 := by
    intro c
    unfold QEG.PaperVN.FastVertex.nrm
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (QEG.PaperVN.FastSector.dot_self_nonneg _)]
    congr 1; simp [dotProduct, sq]
  simp only [n4, Finset.sum_add_distrib]
  rw [← cells_sq z]
  have : ∑ c : Fin 8, (∑ i, fastEmb z c i ^ 2) ^ 2 ≤ (∑ c : Fin 8, ∑ i, fastEmb z c i ^ 2) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun c _ => by positivity)
  simp; linarith

/-- **The vertex on a four-quanta vector.** In the factor-two window, for `|s| ≤ 1`, `|v| ≤ 1/√8` and masses with
`min μτ μS ≥ −1/4`, `V(s) b(c) = b(c')` with `c'` of at most eight quanta and
`‖c'‖ ≤ 18g · 8 · ((42·24/1.72)(42·32/1.72) + 1/4) ‖c‖` for every `c` with at most four quanta. -/
theorem vertex_on_four (hr : Rec b) (hμ : -(1 / 4) ≤ min μτ μS) {utt uts uss g : ℝ} (hg : 0 ≤ g)
    (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g) {v : Fin 6 → ℝ}
    (hv : QEG.PaperVN.FastVertex.nrm v ≤ 1 / Real.sqrt 8) {s : ℂ} (hs : ‖s‖ ≤ 1) {c : Fock} (hc : HasDeg 4 c) :
    ∃ c' : Fock, HasDeg 8 c' ∧
      (∀ᵐ z ∂vac μτ μS, vfun utt uts uss v s z * (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z =
        (b.repr.symm c' : (Fin 42 → ℝ) → ℂ) z) ∧
      ‖c'‖ ≤ 18 * g * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * ‖c‖ := by
  obtain ⟨c', hc', he⟩ := vfun_raises b hr utt uts uss v s 4 c hc
  refine ⟨c', hc', he, ?_⟩
  set S : ℝ := 1 / 1.72
  set d := zz (width μτ μS) (zz_deg (width μτ μS) hc)
  set G : L2vac μτ μS := ((18 * g : ℝ) : ℂ) • (b.repr.symm d + (2 : ℂ) • b.repr.symm c)
  have hG : ∀ᵐ z ∂vac μτ μS, (G : (Fin 42 → ℝ) → ℂ) z =
      ((18 * g : ℝ) : ℂ) * ((((∑ j, z j ^ 2) ^ 2 + 2 : ℝ)) : ℂ) * (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z := by
    filter_upwards [mul_zz b hr hc, mul_zz b hr (zz_deg (width μτ μS) hc),
      Lp.coeFn_smul ((18 * g : ℝ) : ℂ) (b.repr.symm d + (2 : ℂ) • b.repr.symm c),
      Lp.coeFn_add (b.repr.symm d) ((2 : ℂ) • b.repr.symm c), Lp.coeFn_smul (2 : ℂ) (b.repr.symm c)]
      with z m1 m2 a1 a2 a3
    rw [a1, Pi.smul_apply, a2, Pi.add_apply, a3, Pi.smul_apply, ← m2, ← m1]
    simp only [smul_eq_mul]; push_cast; ring
  have hle : ‖b.repr.symm c'‖ ≤ ‖G‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [he, hG] with z hz hgz
    rw [← hz, hgz, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 18 * g),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (∑ j, z j ^ 2) ^ 2 + 2)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := QEG.PaperVN.FastVertex.vert_le hg h0 h1 h2 hv (fastEmb z) hs
    have hw := weight_le z
    calc ‖vfun utt uts uss v s z‖ ≤ 18 * g * ∑ c, (QEG.PaperVN.FastVertex.nrm (fastEmb z c) ^ 4 + 1 / 4) := this
      _ ≤ 18 * g * ((∑ j, z j ^ 2) ^ 2 + 2) := by gcongr
  rw [LinearIsometryEquiv.norm_map] at hle
  have hσ := fun j => width_sq_le (μτ := μτ) (μS := μS) hμ j
  have n1 := zz_norm (width_nonneg (μτ := μτ) (μS := μS)) hσ hc
  have n2 := zz_norm (width_nonneg (μτ := μτ) (μS := μS)) hσ (zz_deg (width μτ μS) hc)
  have hGn : ‖G‖ ≤ 18 * g * (‖d‖ + 2 * ‖c‖) := by
    simp only [G]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; norm_num
  have hc0 := norm_nonneg c
  push_cast at n1 n2
  have hd : ‖d‖ ≤ 42 * (4 * 6 + 8) * (1 / 1.72) * (42 * (4 * 4 + 8) * (1 / 1.72) * ‖c‖) :=
    n2.trans (mul_le_mul_of_nonneg_left n1 (by norm_num))
  calc ‖c'‖ ≤ 18 * g * (‖d‖ + 2 * ‖c‖) := hle.trans hGn
    _ ≤ 18 * g * (42 * (4 * 6 + 8) * (1 / 1.72) * (42 * (4 * 4 + 8) * (1 / 1.72) * ‖c‖) + 2 * ‖c‖) := by
        gcongr
    _ ≤ 18 * g * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * ‖c‖ := by
        have : 0 ≤ 18 * g * ‖c‖ := by positivity
        nlinarith

end QEG.PaperVN.FastB
