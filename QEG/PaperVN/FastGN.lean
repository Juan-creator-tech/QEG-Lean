module

public import QEG.PaperVN.FastREN

/-!
# The resolvent `G` of the full fast block: applicability of the sectorial resolvent
(Paper V, Supplement, Lemma S1.44, step «Positivity»)

The text: «`Re V(u) ≥ −7.6·10⁵γ`, … the real part of `QH(u)Q` dominates `h₀ + Re V(u)`, so `QH(u)Q` is m-sectorial
and holomorphic of type (B)». The existence of the resolvent `G = (QH(u)Q − E)⁻¹` of an m-sectorial operator, its
numerical-range bound and the resolvent identities are standard (Kato, *Perturbation Theory for Linear Operators*,
VI.2 and VII.4; cited, `SectorialResolvent`). What is proper to the block, and derived here, is the hypothesis of
that theorem on the concrete realization:

* `re_cell`: the real part of the cell polynomial at `s = α + iβ` is `q(x) + (−6T₄(x,x,w,w) + T₄(w,w,w,w))/24`
  with `x = αv + y`, `w = βv` (multilinearity and symmetry of the chart tensor);
* `re_vfun_lower`: in the window (`u ≥` half the source, `≤` twice the source), for `|s| ≤ 1` and `|v| ≤ 1/√8`,
  `Re V(s)(z) ≥ −7.6·10⁵γ` at every point (`chart_lower`, `re_shift_bound`, `cell_re_lower`, `re_V_lower`);
* `re_form_lower`: hence `Re⟨f, V(s) f⟩ ≥ −7.6·10⁵γ ‖f‖²` for every `f` with finitely many quanta (the core), and
  with the gap of `h₀`, `Re⟨f, (h₀ + V(s)) f⟩ ≥ (√(1 + min μ) − 7.6·10⁵γ)‖f‖²` on the range of `Q`.
-/

@[expose] public section

namespace QEG.PaperVN.FastG

open MeasureTheory QEG.PaperVN.FastSector QEG.PaperVN.QuarticStep QEG.N.Gravity.QuarticBeta

/-- **The real part of a cell polynomial.** -/
theorem re_cell {T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ} (hT : Sym4 T) (v y : Fin 6 → ℝ) (α β : ℝ) :
    (((T4 T y y y y / 24 : ℝ) : ℂ) + ((4 * T4 T v y y y / 24 : ℝ) : ℂ) * (α + β * Complex.I) +
      ((6 * T4 T v v y y / 24 : ℝ) : ℂ) * (α + β * Complex.I) ^ 2 +
      ((4 * T4 T v v v y / 24 : ℝ) : ℂ) * (α + β * Complex.I) ^ 3 +
      ((T4 T v v v v / 24 : ℝ) : ℂ) * (α + β * Complex.I) ^ 4).re =
    T4 T (α • v + y) (α • v + y) (α • v + y) (α • v + y) / 24 +
      (-6 * T4 T (α • v + y) (α • v + y) (β • v) (β • v) + T4 T (β • v) (β • v) (β • v) (β • v)) / 24 := by
  have e1 : T4 T y v v v = T4 T v v v y := by
    rw [T4_s12 hT, T4_s23 hT, T4_s34 hT]
  have e2 : T4 T v y v v = T4 T v v v y := by rw [T4_s23 hT, T4_s34 hT]
  have e3 : T4 T v v y v = T4 T v v v y := by rw [T4_s34 hT]
  have e4 : T4 T y y v v = T4 T v v y y := by
    rw [T4_s23 hT, T4_s12 hT, T4_s34 hT, T4_s23 hT]
  have e11 : T4 T v y v y = T4 T v v y y := by rw [T4_s23 hT]
  have e5 : T4 T y v y v = T4 T v v y y := by
    rw [T4_s12 hT, T4_s34 hT, e11]
  have e6 : T4 T v y y v = T4 T v v y y := by rw [T4_s34 hT, e11]
  have e7 : T4 T y v v y = T4 T v v y y := by rw [T4_s12 hT, e11]
  have e8 : T4 T y y v y = T4 T v y y y := (T4_s23 hT y y v y).trans (T4_s12 hT y v y y)
  have e9 : T4 T y v y y = T4 T v y y y := T4_s12 hT y v y y
  have e10 : T4 T y y y v = T4 T v y y y := (T4_s34 hT y y y v).trans e8
  simp only [T4_add1, T4_add2, T4_add3, T4_add4, T4_smul1, T4_smul2, T4_smul3, T4_smul4, e1, e2, e3, e4, e5,
    e6, e7, e8, e9, e10, e11]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pow_succ, pow_zero,
    Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im, one_mul, Complex.one_re, Complex.one_im]
  ring

theorem sqrt_dot_smul (β : ℝ) (v : Fin 6 → ℝ) :
    Real.sqrt ((β • v) ⬝ᵥ (β • v)) = |β| * Real.sqrt (v ⬝ᵥ v) := by
  rw [show (β • v) ⬝ᵥ (β • v) = β ^ 2 * (v ⬝ᵥ v) by simp [dotProduct_smul, smul_dotProduct]; ring,
    Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]

open QEG.PaperVN.FastHermite in
/-- **The real part of the vertex is bounded below pointwise.** In the factor-two window, for `|s| ≤ 1` and
`|v| ≤ 1/√8`, `Re V(s)(z) ≥ −7.6·10⁵γ` at every point of the fast space. -/
theorem re_vfun_lower {γ utt uts uss : ℝ} (hγ : 0 ≤ γ) (l0 : 9 * γ / 2 ≤ utt) (l1 : 6 * γ / 2 ≤ uts)
    (l2 : γ / 2 ≤ uss) (h0 : |utt| ≤ 9 * (2 * γ)) (h1 : |uts| ≤ 6 * (2 * γ)) (h2 : |uss| ≤ 2 * γ)
    {v : Fin 6 → ℝ} (hv : QEG.PaperVN.FastVertex.nrm v ≤ 1 / Real.sqrt 8) {s : ℂ} (hs : ‖s‖ ≤ 1)
    (z : Fin 42 → ℝ) : -(7.6e5 * γ) ≤ (vfun utt uts uss v s z).re := by
  unfold vfun QEG.PaperVN.FastVertex.vert
  rw [Complex.re_sum]
  refine QEG.PaperVN.EtaRemainder.re_V_lower γ _ fun c => ?_
  set y := QEG.PaperVN.FastCell.fastEmb z c
  rw [← Complex.re_add_im s, re_cell (Lam_sym4 utt uts uss)]
  set xv := s.re • v + y
  set wv := s.im • v
  have hW : Real.sqrt (wv ⬝ᵥ wv) ≤ 1 / Real.sqrt 8 := by
    simp only [wv]; rw [sqrt_dot_smul]
    have hb : |s.im| ≤ 1 := (Complex.abs_im_le_norm s).trans hs
    calc |s.im| * Real.sqrt (v ⬝ᵥ v) ≤ 1 * Real.sqrt (v ⬝ᵥ v) :=
          mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
      _ ≤ 1 / Real.sqrt 8 := by rw [one_mul]; exact hv
  refine QEG.PaperVN.EtaRemainder.cell_re_lower γ (Real.sqrt (xv ⬝ᵥ xv)) (Real.sqrt (wv ⬝ᵥ wv))
    (T4 (Lam utt uts uss) xv xv xv xv / 24) _ hγ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hW ?_ ?_
  · have := QEG.PaperVN.EtaRemainder.chart_lower hγ l0 l1 l2 xv
    rw [Qf_T4] at this; linarith
  · have := QEG.PaperVN.EtaRemainder.re_shift_bound (by linarith : (0 : ℝ) ≤ 2 * γ) h0 h1 h2 xv wv
    rw [add_sub_cancel_left]
    calc _ ≤ 9 / 4 * (2 * γ) * ((Real.sqrt (xv ⬝ᵥ xv) + Real.sqrt (wv ⬝ᵥ wv)) ^ 4 -
          Real.sqrt (xv ⬝ᵥ xv) ^ 4) := this
      _ = _ := by ring

open QEG.PaperVN.FastHermite in
/-- **The form bound on the core.** If `g = V(s) f` almost everywhere (as for every `f` with finitely many quanta,
`vfun_raises`), then `Re⟨f, g⟩ ≥ −7.6·10⁵γ ‖f‖²`: the hypothesis of the sectorial resolvent theorem, with the gap
`√(1 + min μ)` of `h₀` on the range of `Q` (`level_ge`). -/
theorem re_form_lower {μτ μS γ utt uts uss : ℝ} (hγ : 0 ≤ γ) (l0 : 9 * γ / 2 ≤ utt) (l1 : 6 * γ / 2 ≤ uts)
    (l2 : γ / 2 ≤ uss) (h0 : |utt| ≤ 9 * (2 * γ)) (h1 : |uts| ≤ 6 * (2 * γ)) (h2 : |uss| ≤ 2 * γ)
    {v : Fin 6 → ℝ} (hv : QEG.PaperVN.FastVertex.nrm v ≤ 1 / Real.sqrt 8) {s : ℂ} (hs : ‖s‖ ≤ 1)
    (f g : L2vac μτ μS)
    (hg : ∀ᵐ z ∂QEG.PaperVN.FastCell.vac μτ μS, (g : (Fin 42 → ℝ) → ℂ) z =
      vfun utt uts uss v s z * (f : (Fin 42 → ℝ) → ℂ) z) :
    -(7.6e5 * γ) * ‖f‖ ^ 2 ≤ (inner ℂ f g).re := by
  rw [L2.inner_def]
  have hre := (integral_re (L2.integrable_inner (𝕜 := ℂ) f g)).symm
  simp only [RCLike.re_to_complex] at hre
  rw [hre]
  have hf2 : ‖f‖ ^ 2 = ∫ z, ‖(f : (Fin 42 → ℝ) → ℂ) z‖ ^ 2 ∂QEG.PaperVN.FastCell.vac μτ μS := by
    have := norm_sq_toLp (Lp.memLp f)
    rwa [Lp.toLp_coeFn] at this
  rw [hf2, ← integral_const_mul]
  have hint : Integrable (fun z => ‖(f : (Fin 42 → ℝ) → ℂ) z‖ ^ 2) (QEG.PaperVN.FastCell.vac μτ μS) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  refine integral_mono_ae (hint.const_mul _) (L2.integrable_inner (𝕜 := ℂ) f g).re ?_
  filter_upwards [hg] with z hz
  simp only [RCLike.inner_apply, hz]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rw [← Complex.ofReal_pow]
  rw [Complex.re_mul_ofReal]
  exact mul_le_mul_of_nonneg_right (re_vfun_lower hγ l0 l1 l2 h0 h1 h2 hv hs z) (sq_nonneg _)

end QEG.PaperVN.FastG
