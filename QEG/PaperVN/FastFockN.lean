module

public import QEG.UnifN.QGGap
public import QEG.PaperVN.EtaRemainderN

/-!
# The fast block in its Fock basis: the free resolvent (Paper V, Supplement, Lemma S1.44, step «Positivity»)

The quadratic part of the fast block is a sum of `42` harmonic oscillators, one for each fast coordinate, with the
frequencies `ω_j = (|σ_j| + m_j)^{1/2}` of `QEG.UnifN.fastFreq` (`|σ_j| ≥ 1` on the nonzero characters). In the
occupation-number basis `e_k`, `k : Fin 42 → ℕ`, of the Fock space `ℓ²` (the one-mode spectrum is
`QEG.PaperI.OscillatorSpectrum.one_mode_spectrum`, applied mode by mode; the unitary from `L²` of the free vacuum onto
this space, by product Hermite functions, is the pending step that joins it with `FastCellN`), the free block acts diagonally,
`h₀ e_k = (Σ_j ω_j k_j) e_k` after subtraction of the vacuum energy. This module constructs, on that space, the free
part of the Feshbach map of Lemma S1.44:

* `diagOp`, `diagOp_apply`: the bounded diagonal operator of a bounded real sequence on `ℓ²(ι)`;
* `diag_numrange`: if `0 ≤ d_k` and `m d_k ≤ 1`, then `m ‖D y‖² ≤ Re⟨D y, y⟩`;
* `Fock`, `level`, `level_ge`: the space `ℓ²(Fin 42 → ℕ)`, the excitation energy of `e_k`, and the bound
  `level ≥ ω_min` on every excited state;
* `R0`: the reduced free resolvent `Q h₀⁻¹ Q` (`0` on the vacuum, `1/level k` on `e_k`, `k ≠ 0`);
* `R0_numrange`, `R0_norm`: `ω_min ‖R₀ y‖² ≤ Re⟨R₀ y, y⟩` and `‖R₀‖ ≤ 1/ω_min`;
* `freq_min`, `R0_step`: for the fast block of a step with masses `μτ, μS`, every frequency is at least
  `√(1 + min μτ μS)`; hence the numerical-range field of `StepRealization` for `R₀`, and `‖R₀‖ ≤ 1/0.86` for
  masses `≥ −1/4`.
-/

@[expose] public section

namespace QEG.PaperVN.FastFock

open scoped ENNReal
open QEG.UnifN QEG.Unification.Chain

/-! ## Diagonal operators on `ℓ²` -/

section Diag

variable {ι : Type*}

/-- the `ℓ²` norm is monotone in the moduli of the entries -/
theorem lp2_norm_mono {f g : lp (fun _ : ι => ℂ) 2} (h : ∀ k, ‖f k‖ ≤ ‖g k‖) : ‖f‖ ≤ ‖g‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hf := lp.norm_rpow_eq_tsum hp f
  have hg := lp.norm_rpow_eq_tsum hp g
  have hs : ∑' k, ‖f k‖ ^ (2 : ℝ≥0∞).toReal ≤ ∑' k, ‖g k‖ ^ (2 : ℝ≥0∞).toReal :=
    Summable.tsum_le_tsum (fun k => Real.rpow_le_rpow (norm_nonneg _) (h k) hp.le)
      ((lp.memℓp f).summable hp) ((lp.memℓp g).summable hp)
  rw [← hf, ← hg] at hs
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp hs

theorem diag_mem (d : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, |d k| ≤ C) (y : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun k => (d k : ℂ) * y k) 2 := by
  refine Memℓp.mono' ((lp.memℓp y).const_smul (C : ℂ)) fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hd k) (norm_nonneg _)

/-- the diagonal operator of a bounded real sequence `d` on `ℓ²(ι)` -/
noncomputable def diagOp (d : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ k, |d k| ≤ C) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun k => (d k : ℂ) * y k, diag_mem d hC hd y⟩
      map_add' := fun y z => by ext k; simp [mul_add]; rfl
      map_smul' := fun c y => by ext k; simp; ring } C
    (fun y => by
      show ‖(⟨fun k => (d k : ℂ) * y k, diag_mem d hC hd y⟩ : lp (fun _ : ι => ℂ) 2)‖ ≤ C * ‖y‖
      have hle : ‖(⟨fun k => (d k : ℂ) * y k, diag_mem d hC hd y⟩ : lp (fun _ : ι => ℂ) 2)‖ ≤
          ‖(C : ℂ) • y‖ := by
        refine lp2_norm_mono fun k => ?_
        show ‖(d k : ℂ) * y k‖ ≤ ‖(C : ℂ) * y k‖
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hd k) (norm_nonneg _)
      rw [norm_smul, Complex.norm_of_nonneg hC] at hle
      exact hle)

theorem diagOp_apply (d : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ k, |d k| ≤ C) (y : lp (fun _ : ι => ℂ) 2)
    (k : ι) : (diagOp d C hC hd y) k = (d k : ℂ) * y k := rfl

/-- the real part of the `ℓ²` pairing is the sum of the real parts -/
theorem re_inner_eq_tsum (f g : lp (fun _ : ι => ℂ) 2) :
    (inner ℂ f g).re = ∑' k, (g k * (starRingEnd ℂ) (f k)).re := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner f g)]
  rfl

theorem re_summable (f g : lp (fun _ : ι => ℂ) 2) :
    Summable fun k => (g k * (starRingEnd ℂ) (f k)).re :=
  (Complex.reCLM.summable (lp.summable_inner f g) :)

/-- **Numerical range of a positive diagonal operator.** If `0 ≤ d_k` and `m d_k ≤ 1` for all `k`, then
`m ‖D y‖² ≤ Re⟨D y, y⟩`. -/
theorem diag_numrange (d : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, |d k| ≤ C) (h0 : ∀ k, 0 ≤ d k) {m : ℝ}
    (hm : ∀ k, m * d k ≤ 1) (y : lp (fun _ : ι => ℂ) 2) :
    m * ‖diagOp d C hC hd y‖ ^ 2 ≤ (inner ℂ (diagOp d C hC hd y) y).re := by
  set D := diagOp d C hC hd y
  have hn : ‖D‖ ^ 2 = (inner ℂ D D).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hn, re_inner_eq_tsum, re_inner_eq_tsum, ← tsum_mul_left]
  have pt : ∀ k, (D k * (starRingEnd ℂ) (D k)).re = d k ^ 2 * ‖y k‖ ^ 2 := by
    intro k
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [D, diagOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    norm_cast
  have pt' : ∀ k, (y k * (starRingEnd ℂ) (D k)).re = d k * ‖y k‖ ^ 2 := by
    intro k
    simp only [D, diagOp_apply, map_mul, Complex.conj_ofReal]
    rw [show y k * ((d k : ℂ) * (starRingEnd ℂ) (y k)) = (d k : ℂ) * (y k * (starRingEnd ℂ) (y k)) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.re_ofReal_mul _ _
  simp_rw [pt, pt']
  refine Summable.tsum_le_tsum (fun k => ?_) ?_ ?_
  · have := mul_le_mul_of_nonneg_right (hm k) (mul_nonneg (h0 k) (sq_nonneg ‖y k‖))
    nlinarith
  · have := (re_summable D D).mul_left m
    simpa [pt] using this
  · simpa [pt'] using re_summable D y

end Diag

/-! ## The Fock space of the fast block and its free resolvent -/

/-- the Fock space of the `42` fast oscillators, in the occupation-number basis -/
noncomputable abbrev Fock := lp (fun _ : (Fin 42 → ℕ) => ℂ) 2

/-- the excitation energy of the occupation numbers `k` for frequencies `w` -/
noncomputable def level (w : Fin 42 → ℝ) (k : Fin 42 → ℕ) : ℝ := ∑ j, w j * (k j : ℝ)

/-- **Every excited level is at least the least frequency.** -/
theorem level_ge {w : Fin 42 → ℝ} {m : ℝ} (hm : 0 ≤ m) (hw : ∀ j, m ≤ w j) {k : Fin 42 → ℕ} (hk : k ≠ 0) :
    m ≤ level w k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  have hkj : (1 : ℝ) ≤ k j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hnn : ∀ i, 0 ≤ w i * (k i : ℝ) := fun i => mul_nonneg (hm.trans (hw i)) (Nat.cast_nonneg _)
  have hsingle : w j * (k j : ℝ) ≤ level w k :=
    Finset.single_le_sum (f := fun i => w i * (k i : ℝ)) (fun i _ => hnn i) (Finset.mem_univ j)
  nlinarith [hw j]

/-- the entries of the reduced free resolvent: `0` on the vacuum, `1/level` on the excited states -/
noncomputable def r0d (w : Fin 42 → ℝ) (k : Fin 42 → ℕ) : ℝ := if k = 0 then 0 else 1 / level w k

theorem r0d_nonneg {w : Fin 42 → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) (k : Fin 42 → ℕ) :
    0 ≤ r0d w k := by
  unfold r0d; split_ifs with hk
  · exact le_rfl
  · exact one_div_nonneg.mpr (hm.le.trans (level_ge hm.le hw hk))

theorem r0d_mul_le {w : Fin 42 → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) (k : Fin 42 → ℕ) :
    m * r0d w k ≤ 1 := by
  unfold r0d; split_ifs with hk
  · simp
  · have hl := level_ge hm.le hw hk
    rw [mul_one_div, div_le_one (hm.trans_le hl)]; exact hl

theorem r0d_abs_le {w : Fin 42 → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) (k : Fin 42 → ℕ) :
    |r0d w k| ≤ 1 / m := by
  rw [abs_of_nonneg (r0d_nonneg hm hw k), le_div_iff₀ hm, mul_comm]; exact r0d_mul_le hm hw k

/-- **The reduced free resolvent** `R₀ = Q h₀⁻¹ Q` of the fast block with frequencies `w ≥ m > 0`. -/
noncomputable def R0 (w : Fin 42 → ℝ) {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) : Fock →L[ℂ] Fock :=
  diagOp (r0d w) (1 / m) (by positivity) (r0d_abs_le hm hw)

/-- `R₀` annihilates the vacuum and inverts the free block on the excited states. -/
theorem R0_apply (w : Fin 42 → ℝ) {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) (y : Fock) (k : Fin 42 → ℕ) :
    (R0 w hm hw y) k = (r0d w k : ℂ) * y k := rfl

/-- **Numerical range of `R₀`**: `m ‖R₀ y‖² ≤ Re⟨R₀ y, y⟩`. -/
theorem R0_numrange (w : Fin 42 → ℝ) {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) (y : Fock) :
    m * ‖R0 w hm hw y‖ ^ 2 ≤ (inner ℂ (R0 w hm hw y) y).re :=
  diag_numrange (r0d w) _ _ (r0d_nonneg hm hw) (r0d_mul_le hm hw) y

/-- `‖R₀‖ ≤ 1/m`. -/
theorem R0_norm (w : Fin 42 → ℝ) {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) : ‖R0 w hm hw‖ ≤ 1 / m :=
  QEG.PaperVN.EtaRemainder.resolvent_norm_le _ m hm (R0_numrange w hm hw)

/-! ## The fast block of a step -/

/-- **The least frequency of the step**: every fast frequency with masses `μτ, μS` is at least
`√(1 + min μτ μS)` (`|σ| ≥ 1` on the nonzero characters). -/
theorem freq_min (μτ μS : ℝ) (j : Fin 42) : Real.sqrt (1 + min μτ μS) ≤ fastFreq μτ μS j := by
  have hs := (fast_char_range (fastIndex j).1.succ (Fin.succ_ne_zero _)).1
  have hm : min μτ μS ≤ fastM μτ μS j := by
    unfold fastM; split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  unfold fastFreq
  exact Real.sqrt_le_sqrt (by unfold fastS; linarith)

theorem sqrt_pos_of_mass {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) : 0 < Real.sqrt (1 + min μτ μS) :=
  Real.sqrt_pos.mpr (by linarith)

/-- **The free resolvent of the step.** For masses with `min μτ μS ≥ −1/4`, the reduced free resolvent of the
fast block obeys the numerical-range field of `StepRealization`,
`√(1 + min μτ μS) ‖R₀ y‖² ≤ Re⟨R₀ y, y⟩`, and `‖R₀‖ ≤ 1/0.86`. -/
theorem R0_step {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) :
    (∀ y, Real.sqrt (1 + min μτ μS) *
      ‖R0 (fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS) y‖ ^ 2 ≤
      (inner ℂ (R0 (fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS) y) y).re) ∧
    ‖R0 (fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS)‖ ≤ 1 / 0.86 := by
  refine ⟨R0_numrange _ _ _, (R0_norm _ _ _).trans ?_⟩
  exact one_div_le_one_div_of_le (by norm_num) (flow_gap hμ)

end QEG.PaperVN.FastFock
