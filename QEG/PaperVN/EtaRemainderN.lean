module

public import Mathlib
public import QEG.PaperVN.QuarticWindowN
public import QEG.PaperVN.QuarticStep
public import QEG.PaperVN.CouplingMapDerivation
public import QEG.PaperVN.RunningVertex
public import QEG.UnifN.QGPoleCells
public import QEG.UnifN.QGRemainderCells
public import QEG.PaperVN.PoleCellsN

/-!
# Paper V (v68), Supplemental Lemma S1.44: the higher-order quartic remainder

The pieces of the proof of Lemma S1.44 that are not instantiations of standard operator theory:

* `coeff4_le`: the Cauchy estimate for the quartic Taylor coefficient on the unit disc.
* `cell_re_lower`: the cell-by-cell lower bound of `Re q(x + iw) ≥ -95000 γ`, giving
  `Re V ≥ -7.6·10⁵ γ` on the eight cells.
* `feshbach_contraction`: the rank-one Feshbach map is a self-map and a contraction of the disc
  `|E| ≤ 1/4`, with fixed point of size at most `a + 1.67 a²`.
* `remainder_le`: the explicit remainder from the two resolvent identities.
* `extract_le`: the extraction of the chart coordinates from directional coefficients (norm 192).
* constants: `a ≤ 3·10³γ`, `b < 6.5·10¹¹γ²`, `|r| ≤ 3.3·10¹⁵γ³`, `|R| < 6.4·10¹⁷γ³`,
  `η₃ < 2·10⁻¹⁷⁴`, `η < 3.6·10⁻¹⁷³`.
* `resolvent_norm_le`: the resolvent bounds from the numerical range.
-/

@[expose] public section

namespace QEG.PaperVN.EtaRemainder

open Complex Metric

/-! ## Cauchy estimate for the quartic coefficient -/

/-- **Cauchy estimate.** If `f` is holomorphic on the open unit disc, continuous on its closure and
bounded by `K` on the unit circle, its quartic Taylor coefficient `f⁽⁴⁾(0)/4!` is at most `K`. -/
theorem coeff4_le {f : ℂ → ℂ} {K : ℝ} (hf : DiffContOnCl ℂ f (ball 0 1))
    (hK : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ K) :
    ‖iteratedDeriv 4 f 0 / 24‖ ≤ K := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 4 one_pos hf hK
  rw [norm_div]
  have : ‖(24 : ℂ)‖ = 24 := by norm_num
  rw [this]
  have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf4] at h
  simp only [one_pow, div_one] at h
  linarith [div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 24)]

/-! ## Positivity: the cell lower bound -/

/-- The cell polynomial of the complex-shift estimate: with `w ≤ 1/√8 < 0.3536`, the lower bound
`q(x) ≥ (γ/8)|x|⁴` against the multilinear shift bound `(9/2)γ[(|x|+w)⁴ - |x|⁴]` (coefficients
between one half and two times the initial ones, Banach's theorem). -/
theorem cell_poly_lower (t : ℝ) (ht : 0 ≤ t) :
    -95000 ≤ t ^ 4 / 8 - 9 / 2 * ((t + 0.3536) ^ 4 - t ^ 4) := by
  nlinarith [sq_nonneg (t - 38.5), sq_nonneg (t ^ 2 - 1482), mul_nonneg ht (sq_nonneg (t - 38.5)),
    sq_nonneg (t + 0.3536)]

/-- **Cell-by-cell bound.** For `0 ≤ w ≤ 1/√8`, `x = |x_c| ≥ 0`, and any cell value with
`(γ/8) x⁴ ≤ Re q(x)` and `|q(x + iw) - q(x)| ≤ (9/2) γ [(x+w)⁴ - x⁴]`, one has
`Re q(x + iw) ≥ -95000 γ`; summed over the eight cells, `Re V ≥ -7.6·10⁵ γ`. -/
theorem cell_re_lower (γ x w qx qxw : ℝ) (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hw1 : w ≤ 1 / Real.sqrt 8) (hlow : γ / 8 * x ^ 4 ≤ qx)
    (hshift : |qxw - qx| ≤ 9 / 2 * γ * ((x + w) ^ 4 - x ^ 4)) :
    -(95000 * γ) ≤ qxw := by
  have hs8 : (2.8284 : ℝ) ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hw2 : w ≤ 0.3536 := by
    calc w ≤ 1 / Real.sqrt 8 := hw1
      _ ≤ 1 / 2.8284 := one_div_le_one_div_of_le (by norm_num) hs8
      _ ≤ 0.3536 := by norm_num
  have mono : (x + w) ^ 4 - x ^ 4 ≤ (x + 0.3536) ^ 4 - x ^ 4 := by
    have : (x + w) ^ 4 ≤ (x + 0.3536) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith
  have P := cell_poly_lower x hx
  have hab := (abs_le.mp hshift).1
  nlinarith [mul_le_mul_of_nonneg_left mono (show 0 ≤ 9 / 2 * γ by positivity),
    mul_le_mul_of_nonneg_left P hγ]

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.FastSector in
/-- **The complex-shift estimate, derived** (replaces the appeal to Banach's theorem). For the
chart tensor with `|u_ττ| ≤ 9g`, `|u_τS| ≤ 6g`, `|u_SS| ≤ g` (`T4_Lam_le`: quadrilinear norm
`≤ 54g`), the real part of the cell quartic at `x + i w`, minus its value at `x`, is
`(-6 T₄(x,x,w,w) + T₄(w,w,w,w))/24`, bounded by `(9g/4)[(|x|+|w|)⁴ - |x|⁴]`. With the factor-two
window `g = 2γ` this is the `(9/2)γ` shift bound of `cell_re_lower`. -/
theorem re_shift_bound {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g)
    (h2 : |uss| ≤ g) (x w : Fin 6 → ℝ) :
    |(-6 * T4 (Lam utt uts uss) x x w w + T4 (Lam utt uts uss) w w w w) / 24| ≤
      9 / 4 * g * ((Real.sqrt (x ⬝ᵥ x) + Real.sqrt (w ⬝ᵥ w)) ^ 4 - Real.sqrt (x ⬝ᵥ x) ^ 4) := by
  set X := Real.sqrt (x ⬝ᵥ x); set W := Real.sqrt (w ⬝ᵥ w)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have b1 := T4_Lam_le hg h0 h1 h2 x x w w
  have b2 := T4_Lam_le hg h0 h1 h2 w w w w
  have e : (X + W) ^ 4 - X ^ 4 = 4 * X ^ 3 * W + 6 * X ^ 2 * W ^ 2 + 4 * X * W ^ 3 + W ^ 4 := by ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), div_le_iff₀ (by norm_num)]
  calc |-6 * T4 (Lam utt uts uss) x x w w + T4 (Lam utt uts uss) w w w w|
      ≤ 6 * |T4 (Lam utt uts uss) x x w w| + |T4 (Lam utt uts uss) w w w w| := by
        refine le_trans (abs_add_le _ _) ?_; rw [abs_mul]; norm_num
    _ ≤ 6 * (54 * g * ((X * X) * (W * W))) + 54 * g * ((W * W) * (W * W)) := by gcongr
    _ ≤ 9 / 4 * g * (4 * X ^ 3 * W + 6 * X ^ 2 * W ^ 2 + 4 * X * W ^ 3 + W ^ 4) * 24 := by
        nlinarith [mul_nonneg hg (mul_nonneg (pow_nonneg hX 3) hW),
          mul_nonneg hg (mul_nonneg hX (pow_nonneg hW 3))]

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.FastSector QEG.PaperVN.QuarticStep in
/-- **The lower bound of the window quartic, derived.** If every chart coordinate is at least half
its source value (`9γ, 6γ, γ`), the cell quartic obeys `(1/24) Q(Λ(u))(x) ≥ (γ/8)|x|⁴`. -/
theorem chart_lower {γ utt uts uss : ℝ} (hγ : 0 ≤ γ) (h0 : 9 * γ / 2 ≤ utt) (h1 : 6 * γ / 2 ≤ uts)
    (h2 : γ / 2 ≤ uss) (x : Fin 6 → ℝ) :
    γ / 8 * Real.sqrt (x ⬝ᵥ x) ^ 4 ≤ 1 / 24 * Qf (Lam utt uts uss) x := by
  have hd : x ⬝ᵥ x = x 0 ^ 2 + sh x x := dot_split x
  have hs : 0 ≤ sh x x := sh_self_nonneg x
  have h4 : Real.sqrt (x ⬝ᵥ x) ^ 4 = (x 0 ^ 2 + sh x x) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (dotProduct_self_star_nonneg x |>.trans_eq (by simp)), hd]
  have hQ : 1 / 24 * Qf (Lam utt uts uss) x =
      1 / 4 * (utt * x 0 ^ 4 + uts * x 0 ^ 2 * sh x x + uss * sh x x ^ 2) := by
    rw [Qf_T4, T4_Lam]; simp only [Ppair, sh]; ring
  rw [h4, hQ]
  have a0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h0 (pow_nonneg a0 2), mul_le_mul_of_nonneg_right h1 (mul_nonneg a0 hs),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (sh x x)), mul_nonneg hγ (mul_nonneg a0 hs),
    mul_nonneg hγ (pow_nonneg a0 2)]

/-- Eight cells: `Re V ≥ -7.6·10⁵ γ`. -/
theorem re_V_lower (γ : ℝ) (q : Fin 8 → ℝ) (hq : ∀ c, -(95000 * γ) ≤ q c) :
    -(7.6e5 * γ) ≤ ∑ c, q c := by
  have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hq c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-- With `ω_min = 0.86` and `γ ≤ 5.228·10⁻⁹⁶`, the gap of the compressed fast block survives:
`0.86 - 7.6·10⁵ γ ≥ 0.85`; the resolvent bounds on `|E| ≤ 1/4` are `1/(0.85 - 1/4) < 1.67` and
`1/(0.86 - 1/4) < 1.64`. -/
theorem gap_and_resolvents (γ : ℝ) (hγ1 : γ ≤ 5.228e-96) :
    (0.85 : ℝ) ≤ 0.86 - 7.6e5 * γ ∧ 1 / ((0.85 : ℝ) - 1 / 4) < 1.67 ∧ 1 / ((0.86 : ℝ) - 1 / 4) < 1.64 := by
  refine ⟨by linarith, by norm_num, by norm_num⟩

/-! ## The rank-one Feshbach map -/

/-- **Self-map and contraction.** If `|⟨V⟩| ≤ a`, the second Feshbach term is bounded by
`1.67 a²` with `E`-derivative at most `1.67² a²`, and `a ≤ 3·10³ γ` with `γ ≤ 5.228·10⁻⁹⁶`, then
`F` maps `|E| ≤ 1/4` into itself and has Lipschitz constant below one. -/
theorem feshbach_contraction' (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1e-80) :
    a + 1.67 * a ^ 2 < 1 / 4 ∧ 1.67 ^ 2 * a ^ 2 < 1 := by
  constructor <;> nlinarith [sq_nonneg a]

theorem feshbach_contraction (γ a : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (ha0 : 0 ≤ a)
    (ha : a ≤ 3e3 * γ) :
    a + 1.67 * a ^ 2 < 1 / 4 ∧ 1.67 ^ 2 * a ^ 2 < 1 :=
  feshbach_contraction' a ha0 (by nlinarith)

/-- The unique fixed point in the disc, by the contraction mapping principle: for a map of a
complete metric space contracting with constant `K < 1`, there is exactly one fixed point. -/
theorem feshbach_fixed_unique {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {K : NNReal} {F : α → α} (hF : ContractingWith K F) :
    ∃! E, F E = E := by
  refine ⟨ContractingWith.fixedPoint F hF, ContractingWith.fixedPoint_isFixedPt hF, ?_⟩
  intro y hy
  exact ContractingWith.fixedPoint_unique hF hy

/-! ## Explicit remainder from the resolvent identities -/

/-- **Explicit remainder.** Let `ψ = V(u)†|0⟩`, `φ = QV(u)|0⟩` (norms `≤ a`) and
`χ = (R_E Q V Q)† ψ` (norm `≤ b`), with `‖R_E‖ ≤ 1.64`, `‖R₀‖ ≤ 1/0.86`, `‖G‖ ≤ 1.67`, the second
resolvent identity `⟪ψ, G φ⟫ = ⟪ψ, R_E φ⟫ - ⟪χ, G φ⟫` and the first `R_E - R₀ = E R_E R₀`. Then the
remainder `r = ⟪ψ, R₀ φ⟫ - ⟪ψ, G φ⟫` of `eq:qegquarticremainderfunction` obeys
`|r| ≤ |E| ‖R_E‖ ‖R₀‖ a² + ‖G‖ a b`. -/
theorem remainder_le {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (ψ φ χ : Hs) (R₀ RE G : Hs →L[ℂ] Hs) (E : ℂ) (a b : ℝ)
    (hψ : ‖ψ‖ ≤ a) (hφ : ‖φ‖ ≤ a) (hχ : ‖χ‖ ≤ b)
    (hRE : ‖RE‖ ≤ 1.64) (hR0 : ‖R₀‖ ≤ 1 / 0.86) (hG : ‖G‖ ≤ 1.67)
    (hres2 : inner ℂ ψ (G φ) = inner ℂ ψ (RE φ) - inner ℂ χ (G φ))
    (hres1 : RE - R₀ = E • (RE.comp R₀)) :
    ‖inner ℂ ψ (R₀ φ) - inner ℂ ψ (G φ)‖ ≤ ‖E‖ * 1.64 * (1 / 0.86) * a ^ 2 + 1.67 * a * b := by
  have ha : 0 ≤ a := le_trans (norm_nonneg _) hψ
  have hb : 0 ≤ b := le_trans (norm_nonneg _) hχ
  have hR : RE φ = R₀ φ + E • RE (R₀ φ) := by
    have := congrArg (fun T : Hs →L[ℂ] Hs => T φ) hres1
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply] at this
    rw [← this]; abel
  have key : inner ℂ ψ (R₀ φ) - inner ℂ ψ (G φ) =
      -(E * inner ℂ ψ (RE (R₀ φ))) + inner ℂ χ (G φ) := by
    rw [hres2, hR, inner_add_right, inner_smul_right]; ring
  rw [key]
  have t1 : ‖E * inner ℂ ψ (RE (R₀ φ))‖ ≤ ‖E‖ * 1.64 * (1 / 0.86) * a ^ 2 := by
    rw [norm_mul]
    have : ‖inner ℂ ψ (RE (R₀ φ))‖ ≤ 1.64 * (1 / 0.86) * a ^ 2 := by
      calc ‖inner ℂ ψ (RE (R₀ φ))‖ ≤ ‖ψ‖ * ‖RE (R₀ φ)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖RE‖ * (‖R₀‖ * ‖φ‖)) := by
            gcongr
            exact le_trans (RE.le_opNorm _) (by gcongr; exact R₀.le_opNorm _)
        _ ≤ a * (1.64 * (1 / 0.86 * a)) := by gcongr
        _ = 1.64 * (1 / 0.86) * a ^ 2 := by ring
    calc ‖E‖ * ‖inner ℂ ψ (RE (R₀ φ))‖ ≤ ‖E‖ * (1.64 * (1 / 0.86) * a ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : ‖inner ℂ χ (G φ)‖ ≤ 1.67 * a * b := by
    calc ‖inner ℂ χ (G φ)‖ ≤ ‖χ‖ * ‖G φ‖ := norm_inner_le_norm _ _
      _ ≤ ‖χ‖ * (‖G‖ * ‖φ‖) := by gcongr; exact G.le_opNorm _
      _ ≤ b * (1.67 * a) := by gcongr
      _ = 1.67 * a * b := by ring
  calc ‖-(E * inner ℂ ψ (RE (R₀ φ))) + inner ℂ χ (G φ)‖
      ≤ ‖E * inner ℂ ψ (RE (R₀ φ))‖ + ‖inner ℂ χ (G φ)‖ := by
        rw [← norm_neg (E * _)]; exact norm_add_le _ _
    _ ≤ _ := add_le_add t1 t2

/-! ## The constants -/

/-- **Vacuum constant.** With `𝔳 ≤ 0.357`, `E(|y_c|⁴ + 1/4)² = 5760𝔳⁴ + 24𝔳² + 1/16 ≤ 96.7`, and
Cauchy–Schwarz over the eight cells with `|V| ≤ 36γ Σ_c (|y_c|⁴ + 1/4)` gives
`a ≤ 36γ √(64 · 96.7) ≤ 3·10³ γ`. -/
theorem vacuum_const (v γ : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ 0.357) (hγ : 0 ≤ γ) :
    5760 * v ^ 4 + 24 * v ^ 2 + 1 / 16 ≤ 96.7 ∧
      36 * γ * Real.sqrt (64 * (5760 * v ^ 4 + 24 * v ^ 2 + 1 / 16)) ≤ 3e3 * γ := by
  have hm : 5760 * v ^ 4 + 24 * v ^ 2 + 1 / 16 ≤ 96.7 := by
    have h2 : v ^ 2 ≤ 0.357 ^ 2 := pow_le_pow_left₀ hv0 hv 2
    have h4 : v ^ 4 ≤ 0.357 ^ 4 := pow_le_pow_left₀ hv0 hv 4
    nlinarith
  refine ⟨hm, ?_⟩
  have hs : Real.sqrt (64 * (5760 * v ^ 4 + 24 * v ^ 2 + 1 / 16)) ≤ 79 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  nlinarith

/-- **Sector constant.** On at most `M` quanta `‖y_j² ψ‖ ≤ (4M+8)‖ψ‖/(2ω_j)`, `ω_j ≥ 0.86`, 42 modes,
`|y_c|² ≤ |y|²`: two applications (`M = 4`, then `M = 6`) give the factor
`(42·24/1.72)(42·32/1.72) + 1/4`, and `b ≤ 36γ · 8 · that · 1.64 a < 6.5·10¹¹ γ²` for `a ≤ 3·10³γ`. -/
theorem sector_const (γ a : ℝ) (hγ : 0 ≤ γ) (ha0 : 0 ≤ a) (ha : a ≤ 3e3 * γ) :
    36 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 * a ≤ 6.5e11 * γ ^ 2 := by
  have : 36 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 ≤ 2.1630e8 * γ := by
    norm_num; nlinarith
  nlinarith [mul_le_mul this ha ha0 (by positivity)]

/-- **Remainder constant.** With `|E| ≤ a + 1.67a²`, `a ≤ 3·10³γ`, `b ≤ 6.5·10¹¹γ²` and
`γ ≤ 5.228·10⁻⁹⁶`: `|E| · 1.64 · (1/0.86) · a² + 1.67 a b ≤ 3.3·10¹⁵ γ³`. -/
theorem remainder_const (γ a b e : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (ha0 : 0 ≤ a)
    (ha : a ≤ 3e3 * γ) (hb0 : 0 ≤ b) (hb : b ≤ 6.5e11 * γ ^ 2) (_he0 : 0 ≤ e)
    (he : e ≤ a + 1.67 * a ^ 2) :
    e * 1.64 * (1 / 0.86) * a ^ 2 + 1.67 * a * b ≤ 3.3e15 * γ ^ 3 := by
  have hγs : γ ≤ 1e-90 := by linarith
  have ha2 : a ^ 2 ≤ (3e3 * γ) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have he1 : e ≤ 3.1e3 * γ := by nlinarith
  have T1 : e * 1.64 * (1 / 0.86) * a ^ 2 ≤ 3.1e3 * γ * 1.64 * (1 / 0.86) * (3e3 * γ) ^ 2 := by
    gcongr
  have T2 : 1.67 * a * b ≤ 1.67 * (3e3 * γ) * (6.5e11 * γ ^ 2) := by gcongr
  nlinarith [pow_nonneg hγ 3]

/-- **Extraction.** The chart coordinates are `32 c_τ`, `32 c_S` and `32 (4 c_m - c_τ - c_S)`
(`4n = 32`); with every directional coefficient at most `K`, each coordinate is at most `192 K`. -/
theorem extract_le (cτ cS cm K : ℝ) (hτ : |cτ| ≤ K) (hS : |cS| ≤ K) (hm : |cm| ≤ K) :
    |32 * cτ| ≤ 192 * K ∧ |32 * cS| ≤ 192 * K ∧ |32 * (4 * cm - cτ - cS)| ≤ 192 * K := by
  have hK : 0 ≤ K := le_trans (abs_nonneg _) hτ
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]; norm_num; linarith
  · rw [abs_mul]; norm_num; linarith
  · have h6 : |4 * cm - cτ - cS| ≤ 6 * K := by
      calc |4 * cm - cτ - cS| ≤ |4 * cm| + |cτ| + |cS| := by
            have := abs_sub (4 * cm - cτ) cS; have := abs_sub (4 * cm) cτ; linarith
        _ ≤ 6 * K := by rw [abs_mul]; norm_num; linarith
    rw [abs_mul]; norm_num; linarith

/-- **The fractional remainders.** `|R| ≤ 192 · 3.3·10¹⁵ γ³ < 6.4·10¹⁷ γ³`; relative to
`U₀ = 9γ`, `η₃ < 2·10⁻¹⁷⁴`; relative to the smallest coordinate `≥ γ/2`, `η < 3.6·10⁻¹⁷³`. -/
theorem eta_values (γ : ℝ) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) :
    (192 : ℝ) * 3.3e15 < 6.4e17 ∧ 6.4e17 * γ ^ 3 / (9 * γ) < 2e-174 ∧
      6.4e17 * γ ^ 3 / (γ / 2) < 3.6e-173 := by
  have hγ0 : 0 < γ := by linarith
  have e1 : 6.4e17 * γ ^ 3 / (9 * γ) = 6.4e17 / 9 * γ ^ 2 := by field_simp
  have e2 : 6.4e17 * γ ^ 3 / (γ / 2) = 1.28e18 * γ ^ 2 := by field_simp; ring
  have hg2 : γ ^ 2 ≤ 5.228e-96 ^ 2 := pow_le_pow_left₀ hγ0.le hγ1 2
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith

/-! ## One block step: from the fast-block realization to the remainder bound -/

/-- **Resolvent bound from the numerical range.** If `m ‖G y‖² ≤ Re⟪G y, y⟫` for every `y` (the
numerical range of the compressed block, shifted by `E`, lies to the right of `m > 0`, applied at
`x = G y`), then `‖G‖ ≤ 1/m`. -/
theorem resolvent_norm_le {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (G : Hs →L[ℂ] Hs) (m : ℝ) (hm : 0 < m)
    (hnum : ∀ y, m * ‖G y‖ ^ 2 ≤ (inner ℂ (G y) y).re) : ‖G‖ ≤ 1 / m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  have h1 := hnum y
  have h2 : (inner ℂ (G y) y).re ≤ ‖G y‖ * ‖y‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (G y)) with h0 | hpos
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]
    nlinarith

/-- The quartic Taylor coefficient (real part) of a directional function. -/
noncomputable def c4 (f : ℂ → ℂ) : ℝ := (iteratedDeriv 4 f 0 / 24).re

theorem c4_add {f g : ℂ → ℂ} (hf : ContDiffAt ℂ 4 f 0) (hg : ContDiffAt ℂ 4 g 0) :
    c4 (fun s => f s + g s) = c4 f + c4 g := by
  unfold c4
  rw [iteratedDeriv_fun_add hf hg, add_div, Complex.add_re]

theorem c4_sub {f g : ℂ → ℂ} (hf : ContDiffAt ℂ 4 f 0) (hg : ContDiffAt ℂ 4 g 0) :
    c4 (fun s => f s - g s) = c4 f - c4 g := by
  unfold c4
  rw [iteratedDeriv_fun_sub hf hg, sub_div, Complex.sub_re]

/-- The quartic coefficient of an even quartic polynomial. -/
theorem c4_even_quartic (a b c : ℂ) :
    c4 (fun s => a + b * s ^ 2 + c * s ^ 4) = c.re := by
  unfold c4
  have h2 : ContDiffAt ℂ 4 (fun s : ℂ => c * s ^ 4) 0 := by fun_prop
  have h0 : ContDiffAt ℂ 4 (fun s : ℂ => a + b * s ^ 2) 0 := by fun_prop
  rw [iteratedDeriv_fun_add h0 h2, iteratedDeriv_const_add (by norm_num)]
  rw [iteratedDeriv_const_mul_field b (fun s : ℂ => s ^ 2),
    iteratedDeriv_const_mul_field c (fun s : ℂ => s ^ 4)]
  simp

open QEG.PaperVN.QuarticStep in
/-- Even part of a symmetric quartic form at the unit mixed points `(1/√2)(1, ±1)`. -/
theorem Qf_unit_mixed (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (hT : Sym4 T) :
    Qf T (pt (1 / Real.sqrt 2) (1 / Real.sqrt 2)) + Qf T (pt (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))) =
      (T 0 0 0 0 + 6 * T 0 0 1 1 + T 1 1 1 1) / 2 := by
  rw [Qf_pt T hT, Qf_pt T hT]
  have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : (1 / Real.sqrt 2) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  linear_combination (2 * T 0 0 0 0 + 12 * T 0 0 1 1 + 2 * T 1 1 1 1) * h4

/-- The complexification of a retained real field. -/
def cpx (X : Fin 6 → ℝ) : Fin 6 → ℂ := fun a => (X a : ℂ)

/-- The quartic part of the frozen-frame remainder `r` in the chart variables: the quartic Taylor
coefficient along `X`, times the frame factor `8` (`ξ_c = u/√8 + y_c` on eight cells: the chart
variable obeys `X⁴ = Σ_c (u/√8)⁴ = u⁴/8`). -/
noncomputable def r4 (r : (Fin 6 → ℂ) → ℂ) (X : Fin 6 → ℝ) : ℝ :=
  8 * c4 (fun s => r (s • cpx X))

/-- The shear reflection `S₁ ↦ -S₁`. -/
def flip1 (z : Fin 6 → ℂ) : Fin 6 → ℂ := fun a => if a = 1 then -z a else z a

/-- `r₄` is even in the shear when `r` is. -/
theorem r4_even (r : (Fin 6 → ℂ) → ℂ) (hpar : ∀ z, r (flip1 z) = r z) (x y : ℝ) :
    r4 r (QuarticStep.pt x (-y)) = r4 r (QuarticStep.pt x y) := by
  unfold r4
  congr 2
  funext s
  rw [← hpar]
  congr 1
  funext a
  simp only [flip1, cpx, Pi.smul_apply, smul_eq_mul, QuarticStep.pt]
  fin_cases a <;> simp

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- The chart has no component with an odd number of shear legs along the plane: `Λ₀₀₀₁ = Λ₀₁₁₁ = 0`. -/
theorem Lam_odd (utt uts uss : ℝ) : Lam utt uts uss 0 0 0 1 = 0 ∧ Lam utt uts uss 0 1 1 1 = 0 := by
  constructor <;> simp [Lam, S3, dl]

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- The same for the second-order correction of the chart, whatever the shell factors. -/
theorem dLam_odd (utt uts uss : ℝ) (J : Fin 6 → Fin 6 → ℝ) :
    dLam (Lam utt uts uss) J 0 0 0 1 = 0 ∧ dLam (Lam utt uts uss) J 0 1 1 1 = 0 := by
  constructor <;> simp [dLam, chan, Lam, S3, dl, Fin.sum_univ_six]

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- A symmetric quartic form without odd plane components is even in the shear. -/
theorem Qf_shear_even (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (hT : Sym4 T) (h1 : T 0 0 0 1 = 0)
    (h3 : T 0 1 1 1 = 0) (x y : ℝ) : Qf T (pt x (-y)) = Qf T (pt x y) := by
  rw [Qf_pt T hT, Qf_pt T hT, h1, h3]; ring

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep QEG.PaperVN.BlockBeta in
/-- **Step 1 of Lemma S1.44: identification of the remainder.** Let `E₄` be the quartic part of the
frozen-frame ground energy in the chart variables; by the definition of the block step (the
engineering eigenvalue of a quartic is one) it is `(1/24) Q(Λ(v))` for the new coordinates `v`. It
splits as the tree term `(1/24) Q(Λ(u))`, the free second Feshbach term (the second-order zero-point
shift `zp`, Prop S1.41, `block_beta_second_order`) and the quartic part `r₄` of the remainder
`r = E₀ - ⟨V⟩ + ⟨VQR₀QV⟩`. Then `r₄` is even in the shear (the three other terms are, since the chart and
its second-order correction have no odd plane components), and the step equation of Prop S1.41 holds
with the remainder given by the extraction `ρ = (32 c_τ, 32 (4 c_m - c_τ - c_S), 32 c_S)` of the
quartic coefficients `c_e` of `r` along the unit trace, shear and mixed directions. -/
theorem step_identification (u0 u1 u2 v0 v1 v2 μτ μS : ℝ) (r : (Fin 6 → ℂ) → ℂ)
    (E4 : (Fin 6 → ℝ) → ℝ)
    (hE : ∀ X, E4 X = 1 / 24 * Qf (Lam v0 v1 v2) X)
    (hdec : ∀ X, E4 X = 1 / 24 * Qf (Lam u0 u1 u2) X + zp u0 u1 u2 μτ μS X + r4 r X) :
    let cτ := c4 (fun s => r (s • cpx (pt 1 0)))
    let cS := c4 (fun s => r (s • cpx (pt 0 1)))
    let cm := c4 (fun s => r (s • cpx (pt (1 / Real.sqrt 2) (1 / Real.sqrt 2))))
    v0 = u0 + dLam (Lam u0 u1 u2) (shellJ μτ μS) 0 0 0 0 / 6 + 32 * cτ ∧
    v1 = u1 + dLam (Lam u0 u1 u2) (shellJ μτ μS) 0 0 1 1 + 32 * (4 * cm - cτ - cS) ∧
    v2 = u2 + dLam (Lam u0 u1 u2) (shellJ μτ μS) 1 1 1 1 / 6 + 32 * cS := by
  intro cτ cS cm
  have hz : ∀ X, zp u0 u1 u2 μτ μS X = 1 / 24 * Qf (dLam (Lam u0 u1 u2) (shellJ μτ μS)) X :=
    fun X => block_beta_second_order u0 u1 u2 μτ μS X
  have hD : Sym4 (dLam (Lam u0 u1 u2) (shellJ μτ μS)) :=
    dLam_sym4 _ _ (Lam_sym4 u0 u1 u2) (Lam_pair_symm u0 u1 u2)
  obtain ⟨a1, a2, -⟩ := Qf_even _ (Lam_sym4 v0 v1 v2)
  obtain ⟨b1, b2, -⟩ := Qf_even _ (Lam_sym4 u0 u1 u2)
  obtain ⟨c1, c2, -⟩ := Qf_even _ hD
  have a3 := Qf_unit_mixed _ (Lam_sym4 v0 v1 v2)
  have b3 := Qf_unit_mixed _ (Lam_sym4 u0 u1 u2)
  have c3 := Qf_unit_mixed _ hD
  obtain ⟨cv1, cv2, cv3⟩ := chart_values v0 v1 v2
  obtain ⟨cu1, cu2, cu3⟩ := chart_values u0 u1 u2
  have k : ∀ X, 1 / 24 * Qf (Lam v0 v1 v2) X =
      1 / 24 * Qf (Lam u0 u1 u2) X + 1 / 24 * Qf (dLam (Lam u0 u1 u2) (shellJ μτ μS)) X + r4 r X :=
    fun X => by rw [← hE, hdec, hz]
  set p := pt (1 / Real.sqrt 2) (1 / Real.sqrt 2) with hp
  set p' := pt (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)) with hp'
  have h10 : r4 r (pt 1 0) = 8 * cτ := rfl
  have h01 : r4 r (pt 0 1) = 8 * cS := rfl
  have h11 : r4 r p = 8 * cm := rfl
  have h1m : r4 r p' = 8 * cm := by
    have kp := k p; have kp' := k p'
    rw [hp', Qf_shear_even _ (Lam_sym4 v0 v1 v2) (Lam_odd v0 v1 v2).1 (Lam_odd v0 v1 v2).2,
      Qf_shear_even _ (Lam_sym4 u0 u1 u2) (Lam_odd u0 u1 u2).1 (Lam_odd u0 u1 u2).2,
      Qf_shear_even _ hD (dLam_odd u0 u1 u2 _).1 (dLam_odd u0 u1 u2 _).2] at kp'
    rw [← hp] at kp'
    rw [← h11]; linarith
  have k10 := k (pt 1 0); have k01 := k (pt 0 1); have k11 := k p; have k1m := k p'
  rw [a1, b1, c1, cv1, cu1, h10] at k10
  rw [a2, b2, c2, cv3, cu3, h01] at k01
  rw [h11] at k11
  rw [h1m] at k1m
  have ksum : 1 / 24 * (Qf (Lam v0 v1 v2) p + Qf (Lam v0 v1 v2) p') =
      1 / 24 * (Qf (Lam u0 u1 u2) p + Qf (Lam u0 u1 u2) p') +
      1 / 24 * (Qf (dLam (Lam u0 u1 u2) (shellJ μτ μS)) p +
        Qf (dLam (Lam u0 u1 u2) (shellJ μτ μS)) p') + 16 * cm := by linarith
  rw [a3, b3, c3, cv1, cv2, cv3, cu1, cu2, cu3] at ksum
  refine ⟨by linarith, by linarith, by linarith⟩

open MeasureTheory QEG.PaperVN.Blocking QEG.PaperVN.FastSector

/-- The vacuum polynomial of the step cell quartic `(1/24) Q(T)` along `v`: by the binomial
expansion of a symmetric quartic (`Qf_add`, from `PaperVN/RunningVertex`),
`Σ_c (1/24) Q(T)(s v + y_c) = Σ_k s^k Σ_c (binomial) T₄(v^k, y_c^{4-k})/24`, each coefficient
replaced by its vacuum expectation. For complex `s` this is `⟨0|V(sv)|0⟩` by linearity of the
integral (the coefficients are real functions of the fast fields). -/
noncomputable def vacPoly {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (Y : Ω → ι → Fin 6 → ℝ) (s : ℂ) : ℂ :=
  ((∫ ω, ∑ j, T4 T (Y ω j) (Y ω j) (Y ω j) (Y ω j) / 24 ∂P : ℝ) : ℂ) +
    ((∫ ω, ∑ j, 4 * T4 T v (Y ω j) (Y ω j) (Y ω j) / 24 ∂P : ℝ) : ℂ) * s +
    ((∫ ω, ∑ j, 6 * T4 T v v (Y ω j) (Y ω j) / 24 ∂P : ℝ) : ℂ) * s ^ 2 +
    ((∫ ω, ∑ j, 4 * T4 T v v v (Y ω j) / 24 ∂P : ℝ) : ℂ) * s ^ 3 +
    ((∫ _ω, ∑ _j : ι, T4 T v v v v / 24 ∂P : ℝ) : ℂ) * s ^ 4

/-- The real-`s` identity behind `vacPoly`: `(1/24) Q(T)(s v + y)` expands in powers of `s` with
the coefficients of `vacPoly` (`Qf_add` and the multilinearity of `T₄`). -/
theorem cell_expand (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (hT : QuarticStep.Sym4 T) (s : ℝ)
    (v y : Fin 6 → ℝ) :
    QuarticStep.Qf T (s • v + y) / 24 = T4 T y y y y / 24 + 4 * T4 T v y y y / 24 * s +
      6 * T4 T v v y y / 24 * s ^ 2 + 4 * T4 T v v v y / 24 * s ^ 3 + T4 T v v v v / 24 * s ^ 4 := by
  rw [Qf_add hT]
  simp only [T4_smul1, T4_smul2, T4_smul3, T4_smul4]
  ring

/-- The `s` coefficient has zero vacuum expectation: it is a cubic form in the fast field, and the
third Gaussian moments vanish (Wick). -/
theorem T4_cubic_expect_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (y : Ω → Fin 6 → ℝ)
    (K : Matrix (Fin 6) (Fin 6) ℝ) (hW : WickMoments P y K) :
    ∫ ω, T4 T v (y ω) (y ω) (y ω) ∂P = 0 := by
  have I : ∀ i j k l, Integrable (fun ω => T i j k l * v i * y ω j * y ω k * y ω l) P :=
    fun i j k l => by
      have := (hW.int3 j k l).const_mul (T i j k l * v i)
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_); simp only; ring
  simp only [T4]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => I i j k l]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => I i j k l]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => I i j k l]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => I i j k l]
  refine Finset.sum_eq_zero fun l _ => ?_
  have e : (fun ω => T i j k l * v i * y ω j * y ω k * y ω l) =
      fun ω => T i j k l * v i * (y ω j * y ω k * y ω l) := funext fun ω => by ring
  rw [e, integral_const_mul, hW.m3]; simp

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- **The tree term at every step, derived.** For eight cells with fast fields `Σ_c y_c = 0` and
vanishing third Gaussian moments (Wick), the vacuum polynomial of the step cell quartic
`(1/24) Q(Λ(u))` along `X/√8` is even in complex `s`, with `s⁴` coefficient
`(1/24) Q(Λ(u))(X)/8`: the `s³` coefficient is linear in `y` and sums to zero over the cells
(`T4_sum4`), the `s` coefficient is cubic with zero expectation (`T4_cubic_expect_zero`), and the
`s⁴` coefficient is `8 · T₄(v,v,v,v)/24` with `v = X/√8`. -/
theorem tree_running {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] (hι : Fintype.card ι = 8) (u0 u1 u2 : ℝ) (X : Fin 6 → ℝ)
    (Y : Ω → ι → Fin 6 → ℝ) (hsum : ∀ ω, ∑ j, Y ω j = 0)
    (hW : ∀ j, ∃ K, WickMoments P (fun ω => Y ω j) K) :
    ∃ p0 p2 : ℂ, ∀ s : ℂ, vacPoly P (Lam u0 u1 u2) ((1 / Real.sqrt 8) • X) Y s =
      p0 + p2 * s ^ 2 + ((1 / 24 * Qf (Lam u0 u1 u2) X / 8 : ℝ) : ℂ) * s ^ 4 := by
  set T := Lam u0 u1 u2
  set v := (1 / Real.sqrt 8) • X
  refine ⟨((∫ ω, ∑ j, T4 T (Y ω j) (Y ω j) (Y ω j) (Y ω j) / 24 ∂P : ℝ) : ℂ),
    ((∫ ω, ∑ j, 6 * T4 T v v (Y ω j) (Y ω j) / 24 ∂P : ℝ) : ℂ), fun s => ?_⟩
  have z3 : ∫ ω, ∑ j, 4 * T4 T v v v (Y ω j) / 24 ∂P = 0 := by
    have : ∀ ω, ∑ j, 4 * T4 T v v v (Y ω j) / 24 = 0 := fun ω => by
      rw [← Finset.sum_div, ← Finset.mul_sum, T4_sum4, hsum]; simp [T4]
    simp [this]
  have z1 : ∫ ω, ∑ j, 4 * T4 T v (Y ω j) (Y ω j) (Y ω j) / 24 ∂P = 0 := by
    have I : ∀ j, Integrable (fun ω => 4 * T4 T v (Y ω j) (Y ω j) (Y ω j) / 24) P := fun j => by
      obtain ⟨K, hK⟩ := hW j
      have I0 : ∀ i a b c, Integrable (fun ω => T i a b c * v i * Y ω j a * Y ω j b * Y ω j c) P :=
        fun i a b c => by
          have := (hK.int3 a b c).const_mul (T i a b c * v i)
          refine this.congr (Filter.Eventually.of_forall fun ω => ?_); simp only; ring
      refine (Integrable.const_mul ?_ 4).div_const 24
      simp only [T4]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => I0 i a b c
    rw [integral_finsetSum _ fun j _ => I j]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨K, hK⟩ := hW j
    rw [integral_div, integral_const_mul,
      T4_cubic_expect_zero T v (fun ω => Y ω j) K hK]
    simp
  have z4 : ∫ _ω, ∑ _j : ι, T4 T v v v v / 24 ∂P = 1 / 24 * Qf T X / 8 := by
    rw [integral_const, Finset.sum_const, Finset.card_univ, hι]
    simp only [probReal_univ, smul_eq_mul, one_mul, nsmul_eq_mul]
    have h8 : (1 / Real.sqrt 8) ^ 2 = 1 / 8 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hv : T4 T v v v v = 1 / 64 * Qf T X := by
      rw [Qf_T4]
      simp only [v, T4_smul1, T4_smul2, T4_smul3, T4_smul4]
      have : (1 / Real.sqrt 8) * ((1 / Real.sqrt 8) * ((1 / Real.sqrt 8) * (1 / Real.sqrt 8))) =
          1 / 64 := by
        have e : (1 / Real.sqrt 8) * ((1 / Real.sqrt 8) * ((1 / Real.sqrt 8) * (1 / Real.sqrt 8))) =
            ((1 / Real.sqrt 8) ^ 2) ^ 2 := by ring
        rw [e, h8]; norm_num
      rw [← this]; ring
    rw [hv]; push_cast; ring
  simp only [vacPoly, z1, z3, z4]
  push_cast
  ring

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- **Fast-block realization at one step** (the instantiation of Lemma S1.44; the operator facts
are the standard results listed in `CITED.md`, "Fast-block remainder (Paper V Lemma S1.44)").
The frozen-frame remainder `r` (a function of the complexified collective coordinate) is even in
the shear; along the three unit directions (trace, shear, mixed) it is holomorphic on the unit disc
and continuous on its closure (type (B) holomorphy and analytic fixed point), and at every point of
the unit circle it equals `⟪ψ, R₀ φ⟫ - ⟪ψ, G φ⟫` for fast-block data with: the vacuum moment bound
on `a` (`𝔳 ≤ 0.357`) and the sector bound on `b`; `E` the Feshbach fixed point in the disc
`|E| ≤ 1/4`, `E = ⟨0|V|0⟩ - ⟪ψ, G φ⟫` (Feshbach–Schur); the numerical ranges of `QH(u)Q - E`
(bounded below by `0.86 - 10⁷γ - |E|`), `Qh₀Q - E` and `Qh₀Q` evaluated on
the resolvents; and the two resolvent identities. The block step: the quartic part `E₄` of the
frozen-frame ground energy defines the new coordinates `v` and splits as tree term, free second
Feshbach term (`zp`) and the quartic part `r₄ r` of `r`. -/
def StepRealizationWith (γ : ℝ) (u v : Fin 3 → ℝ) (μτ μS : ℝ) (r : (Fin 6 → ℂ) → ℂ) : Prop :=
    (∀ e : Fin 3, DiffContOnCl ℂ (fun s : ℂ => r (s • cpx (![pt 1 0, pt 0 1,
        pt (1 / Real.sqrt 2) (1 / Real.sqrt 2)] e))) (ball (0 : ℂ) 1)) ∧
    (∀ e : Fin 3, ∀ z ∈ sphere (0 : ℂ) 1, ∃ (Hs : Type) (_ : NormedAddCommGroup Hs)
      (_ : InnerProductSpace ℂ Hs) (ψ φ χ : Hs) (R₀ RE G : Hs →L[ℂ] Hs) (E v0 : ℂ) (a b : ℝ),
      r (z • cpx (![pt 1 0, pt 0 1, pt (1 / Real.sqrt 2) (1 / Real.sqrt 2)] e)) =
        inner ℂ ψ (R₀ φ) - inner ℂ ψ (G φ) ∧
      0 ≤ a ∧ a ≤ 3e3 * γ ∧
      0 ≤ b ∧ b ≤ 36 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 * a ∧
      ‖ψ‖ ≤ a ∧ ‖φ‖ ≤ a ∧ ‖χ‖ ≤ b ∧ ‖v0‖ ≤ a ∧
      ‖E‖ ≤ 1 / 4 ∧ E = v0 - inner ℂ ψ (G φ) ∧
      (∀ y, (0.86 - 1e7 * γ - ‖E‖) * ‖G y‖ ^ 2 ≤ (inner ℂ (G y) y).re) ∧
      (∀ y, (0.86 - ‖E‖) * ‖RE y‖ ^ 2 ≤ (inner ℂ (RE y) y).re) ∧
      (∀ y, 0.86 * ‖R₀ y‖ ^ 2 ≤ (inner ℂ (R₀ y) y).re) ∧
      inner ℂ ψ (G φ) = inner ℂ ψ (RE φ) - inner ℂ χ (G φ) ∧ RE - R₀ = E • (RE.comp R₀)) ∧
    (∀ X, ContDiffAt ℂ 4 (fun s : ℂ => r (s • cpx X)) 0) ∧
    ∃ E0 Vexp S2 : (Fin 6 → ℂ) → ℂ,
      (∀ z, r z = E0 z - Vexp z + S2 z) ∧
      (∀ X, ContDiffAt ℂ 4 (fun s : ℂ => S2 (s • cpx X)) 0) ∧
      (∀ X, 8 * c4 (fun s => E0 (s • cpx X)) = 1 / 24 * Qf (Lam (v 0) (v 1) (v 2)) X) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : Ω → Fin 8 → Fin 6 → ℝ), (∀ ω, ∑ j, Y ω j = 0) ∧
        (∀ j, ∃ K, WickMoments P (fun ω => Y ω j) K) ∧
        ∀ X (s : ℂ), Vexp (s • cpx X) = vacPoly P (Lam (u 0) (u 1) (u 2)) ((1 / Real.sqrt 8) • X) Y s) ∧
      (∀ X, 8 * c4 (fun s => S2 (s • cpx X)) = -zp (u 0) (u 1) (u 2) μτ μS X)

/-- **A realization of one block step**: some frozen-frame remainder realizes it. -/
structure StepRealization (γ : ℝ) (u v : Fin 3 → ℝ) (μτ μS : ℝ) : Prop where
  out : ∃ r : (Fin 6 → ℂ) → ℂ, StepRealizationWith γ u v μτ μS r

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- **The decomposition of the block step, derived from the pieces of the remainder.** With
`r = E₀ - ⟨V⟩ + ⟨VQR₀QV⟩`, the quartic part of the ground energy along `X` is the tree term (the
`s⁴` coefficient of the vacuum expectation, an even quartic polynomial in `s`), plus `zp` (minus the
quartic part of the free second Feshbach term), plus `r₄`. -/
theorem block_decomposition (u : Fin 3 → ℝ) (μτ μS : ℝ) (r E0 Vexp S2 : (Fin 6 → ℂ) → ℂ)
    (hrX : ∀ X, ContDiffAt ℂ 4 (fun s : ℂ => r (s • cpx X)) 0)
    (hr : ∀ z, r z = E0 z - Vexp z + S2 z)
    (hS2 : ∀ X, ContDiffAt ℂ 4 (fun s : ℂ => S2 (s • cpx X)) 0)
    (hV : ∀ X, ∃ p0 p2 : ℂ, ∀ s : ℂ, Vexp (s • cpx X) =
      p0 + p2 * s ^ 2 + ((1 / 24 * Qf (Lam (u 0) (u 1) (u 2)) X / 8 : ℝ) : ℂ) * s ^ 4)
    (hS : ∀ X, 8 * c4 (fun s => S2 (s • cpx X)) = -zp (u 0) (u 1) (u 2) μτ μS X) (X : Fin 6 → ℝ) :
    8 * c4 (fun s => E0 (s • cpx X)) =
      1 / 24 * Qf (Lam (u 0) (u 1) (u 2)) X + zp (u 0) (u 1) (u 2) μτ μS X + r4 r X := by
  obtain ⟨p0, p2, hp⟩ := hV X
  have hVf : (fun s : ℂ => Vexp (s • cpx X)) = fun s => p0 + p2 * s ^ 2 +
      ((1 / 24 * Qf (Lam (u 0) (u 1) (u 2)) X / 8 : ℝ) : ℂ) * s ^ 4 := funext hp
  have hVc : ContDiffAt ℂ 4 (fun s : ℂ => Vexp (s • cpx X)) 0 := by rw [hVf]; fun_prop
  have hE : (fun s : ℂ => E0 (s • cpx X)) =
      fun s => (r (s • cpx X) + Vexp (s • cpx X)) - S2 (s • cpx X) := by
    funext s; rw [hr]; ring
  have hrv : ContDiffAt ℂ 4 (fun s : ℂ => r (s • cpx X) + Vexp (s • cpx X)) 0 :=
    (hrX X).add hVc
  rw [hE, c4_sub hrv (hS2 X), c4_add (hrX X) hVc, hVf, c4_even_quartic, Complex.ofReal_re]
  have := hS X
  unfold r4
  linarith

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta in
/-- The chart remainder of one step: the new coordinates minus the old ones and the second-order
beta of Prop S1.41. -/
noncomputable def rem (u v : Fin 3 → ℝ) (μτ μS : ℝ) : Fin 3 → ℝ :=
  ![v 0 - u 0 - dLam (Lam (u 0) (u 1) (u 2)) (shellJ μτ μS) 0 0 0 0 / 6,
    v 1 - u 1 - dLam (Lam (u 0) (u 1) (u 2)) (shellJ μτ μS) 0 0 1 1,
    v 2 - u 2 - dLam (Lam (u 0) (u 1) (u 2)) (shellJ μτ μS) 1 1 1 1 / 6]

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- **The chart remainder of a realized step is read off the remainder**: `rem` is `32` times the quartic
coefficients of `r` along the trace, shear and mixed directions, in the combinations of the step identification. -/
theorem rem_with {γ : ℝ} {u v : Fin 3 → ℝ} {μτ μS : ℝ} {r : (Fin 6 → ℂ) → ℂ}
    (h : StepRealizationWith γ u v μτ μS r) :
    rem u v μτ μS 0 = 32 * c4 (fun s => r (s • cpx (pt 1 0))) ∧
    rem u v μτ μS 1 = 32 * (4 * c4 (fun s => r (s • cpx (pt (1 / Real.sqrt 2) (1 / Real.sqrt 2)))) -
      c4 (fun s => r (s • cpx (pt 1 0))) - c4 (fun s => r (s • cpx (pt 0 1)))) ∧
    rem u v μτ μS 2 = 32 * c4 (fun s => r (s • cpx (pt 0 1))) := by
  obtain ⟨-, -, hrX, E0, Vexp, S2, hr, hS2, hE0, ⟨Ω, _, P, _, Y, hsum, hW, hVe⟩, hS⟩ := h
  have hV : ∀ X, ∃ p0 p2 : ℂ, ∀ s : ℂ, Vexp (s • cpx X) =
      p0 + p2 * s ^ 2 + ((1 / 24 * Qf (Lam (u 0) (u 1) (u 2)) X / 8 : ℝ) : ℂ) * s ^ 4 := by
    intro X
    obtain ⟨p0, p2, hp⟩ := tree_running (by simp) (u 0) (u 1) (u 2) X Y hsum hW
    exact ⟨p0, p2, fun s => by rw [hVe, hp]⟩
  obtain ⟨i0, i1, i2⟩ := step_identification (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) μτ μS r
    (fun X => 8 * c4 (fun s => E0 (s • cpx X))) hE0
    (block_decomposition u μτ μS r E0 Vexp S2 hrX hr hS2 hV hS)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> linarith

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- **The remainder at one point of the unit circle**, from fast-block data whose vacuum moments are
at most `3·10³γ` and whose free gap is any `m ≥ 0.86` (the real gap `√(1 + min μ)`, or the least real
part of complex frequencies): `|⟪ψ, R₀φ⟫ − ⟪ψ, Gφ⟫| ≤ 3.3·10¹⁵γ³`. -/
theorem remainder_sphere (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {Hs : Type*} [NormedAddCommGroup Hs]
    [InnerProductSpace ℂ Hs] (ψ φ χ : Hs) (R₀ RE G : Hs →L[ℂ] Hs) (E v0 : ℂ) (a b m : ℝ)
    (hom : 0.86 ≤ m) (ha0 : 0 ≤ a) (ha' : a ≤ 3e3 * γ) (hb0 : 0 ≤ b)
    (hb : b ≤ 36 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 * a)
    (hψ : ‖ψ‖ ≤ a) (hφ : ‖φ‖ ≤ a) (hχ : ‖χ‖ ≤ b) (_hv0n : ‖v0‖ ≤ a) (hE4 : ‖E‖ ≤ 1 / 4)
    (hfix : E = v0 - inner ℂ ψ (G φ))
    (hGn' : ∀ y, (m - 1e7 * γ - ‖E‖) * ‖G y‖ ^ 2 ≤ (inner ℂ (G y) y).re)
    (hREn' : ∀ y, (m - ‖E‖) * ‖RE y‖ ^ 2 ≤ (inner ℂ (RE y) y).re)
    (hR0n' : ∀ y, m * ‖R₀ y‖ ^ 2 ≤ (inner ℂ (R₀ y) y).re)
    (hr2 : inner ℂ ψ (G φ) = inner ℂ ψ (RE φ) - inner ℂ χ (G φ)) (hr1 : RE - R₀ = E • (RE.comp R₀)) :
    ‖inner ℂ ψ (R₀ φ) - inner ℂ ψ (G φ)‖ ≤ 3.3e15 * γ ^ 3 := by
  have hGn : ∀ y, (0.86 - 1e7 * γ - ‖E‖) * ‖G y‖ ^ 2 ≤ (inner ℂ (G y) y).re := fun y =>
    le_trans (by nlinarith [sq_nonneg ‖G y‖]) (hGn' y)
  have hREn : ∀ y, (0.86 - ‖E‖) * ‖RE y‖ ^ 2 ≤ (inner ℂ (RE y) y).re := fun y =>
    le_trans (by nlinarith [sq_nonneg ‖RE y‖]) (hREn' y)
  have hR0n : ∀ y, 0.86 * ‖R₀ y‖ ^ 2 ≤ (inner ℂ (R₀ y) y).re := fun y =>
    le_trans (by nlinarith [sq_nonneg ‖R₀ y‖]) (hR0n' y)
  have hγs : 1e7 * γ ≤ 0.01 := by linarith
  have hG : ‖G‖ ≤ 1.67 := by
    have := resolvent_norm_le G _ (by linarith) hGn
    refine le_trans this ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hRE : ‖RE‖ ≤ 1.64 := by
    have := resolvent_norm_le RE _ (by linarith) hREn
    refine le_trans this ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hR0 : ‖R₀‖ ≤ 1 / 0.86 := resolvent_norm_le R₀ _ (by norm_num) hR0n
  have hb' : b ≤ 6.5e11 * γ ^ 2 := le_trans hb (sector_const γ a hγ ha0 ha')
  have hEb : ‖E‖ ≤ a + 1.67 * a ^ 2 := by
    rw [hfix]
    have : ‖inner ℂ ψ (G φ)‖ ≤ 1.67 * a ^ 2 := by
      calc ‖inner ℂ ψ (G φ)‖ ≤ ‖ψ‖ * ‖G φ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖G‖ * ‖φ‖) := by gcongr; exact G.le_opNorm _
        _ ≤ a * (1.67 * a) := by gcongr
        _ = 1.67 * a ^ 2 := by ring
    exact le_trans (norm_sub_le _ _) (by linarith [norm_nonneg v0])
  exact le_trans (remainder_le ψ φ χ R₀ RE G E a b hψ hφ hχ hRE hR0 hG hr2 hr1)
    (remainder_const γ a b ‖E‖ hγ hγ1 ha0 ha' hb0 hb' (norm_nonneg _) hEb)

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep in
/-- **Lemma S1.44 at one step.** The remainder of the step obeys `|R⁽³⁾_i| < 6.4·10¹⁷ γ³`. -/
theorem step_bound (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (u v : Fin 3 → ℝ) (μτ μS : ℝ)
    (hμ : -(1 / 10 ^ 80) ≤ min μτ μS) (h : StepRealization γ u v μτ μS) : ∀ i, |rem u v μτ μS i| ≤ 6.4e17 * γ ^ 3 := by
  obtain ⟨r, hf, hdat, hrX, E0, Vexp, S2, hr, hS2, hE0, ⟨Ω, _, P, _, Y, hsum, hW, hVe⟩, hS⟩ :=
    h.out
  have hV : ∀ X, ∃ p0 p2 : ℂ, ∀ s : ℂ, Vexp (s • cpx X) =
      p0 + p2 * s ^ 2 + ((1 / 24 * Qf (Lam (u 0) (u 1) (u 2)) X / 8 : ℝ) : ℂ) * s ^ 4 := by
    intro X
    obtain ⟨p0, p2, hp⟩ := tree_running (by simp) (u 0) (u 1) (u 2) X Y hsum hW
    exact ⟨p0, p2, fun s => by rw [hVe, hp]⟩
  obtain ⟨i0, i1, i2⟩ := step_identification (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) μτ μS r
    (fun X => 8 * c4 (fun s => E0 (s • cpx X))) hE0
    (block_decomposition u μτ μS r E0 Vexp S2 hrX hr hS2 hV hS)
  set f : Fin 3 → ℂ → ℂ := fun e s => r (s • cpx (![QuarticStep.pt 1 0, QuarticStep.pt 0 1,
    QuarticStep.pt (1 / Real.sqrt 2) (1 / Real.sqrt 2)] e)) with hfdef
  have f0 : f 0 = fun s => r (s • cpx (QuarticStep.pt 1 0)) := rfl
  have f1 : f 1 = fun s => r (s • cpx (QuarticStep.pt 0 1)) := rfl
  have f2 : f 2 = fun s => r (s • cpx (QuarticStep.pt (1 / Real.sqrt 2) (1 / Real.sqrt 2))) := rfl
  replace i0 : v 0 = u 0 + dLam (Lam (u 0) (u 1) (u 2)) (shellJ μτ μS) 0 0 0 0 / 6 +
      32 * c4 (f 0) := i0
  replace i1 : v 1 = u 1 + dLam (Lam (u 0) (u 1) (u 2)) (shellJ μτ μS) 0 0 1 1 +
      32 * (4 * c4 (f 2) - c4 (f 0) - c4 (f 1)) := i1
  replace i2 : v 2 = u 2 + dLam (Lam (u 0) (u 1) (u 2)) (shellJ μτ μS) 1 1 1 1 / 6 +
      32 * c4 (f 1) := i2
  have sup : ∀ e, ∀ z ∈ sphere (0 : ℂ) 1, ‖f e z‖ ≤ 3.3e15 * γ ^ 3 := by
    intro e z hz
    obtain ⟨Hs, _, _, ψ, φ, χ, R₀, RE, G, E, v0, a, b, hfz, ha0, ha', hb0, hb, hψ, hφ,
      hχ, hv0n, hE4, hfix, hGn', hREn', hR0n', hr2, hr1⟩ := hdat e z hz
    have hfz' : f e z = inner ℂ ψ (R₀ φ) - inner ℂ ψ (G φ) := hfz
    rw [hfz']
    exact remainder_sphere γ hγ hγ1 ψ φ χ R₀ RE G E v0 a b 0.86 le_rfl ha0 ha' hb0 hb hψ hφ hχ hv0n hE4
      hfix hGn' hREn' hR0n' hr2 hr1
  have cb : ∀ e, |c4 (f e)| ≤ 3.3e15 * γ ^ 3 := fun e =>
    le_trans (Complex.abs_re_le_norm _) (coeff4_le (hf e) (sup e))
  obtain ⟨x0, x2, x1⟩ := extract_le _ _ _ _ (cb 0) (cb 1) (cb 2)
  have k : (192 : ℝ) * (3.3e15 * γ ^ 3) ≤ 6.4e17 * γ ^ 3 := by nlinarith [pow_nonneg hγ 3]
  have e0 : rem u v μτ μS 0 = 32 * c4 (f 0) := by simp [rem]; linarith
  have e1 : rem u v μτ μS 1 = 32 * (4 * c4 (f 2) - c4 (f 0) - c4 (f 1)) := by simp [rem]; linarith
  have e2 : rem u v μτ μS 2 = 32 * c4 (f 1) := by simp [rem]; linarith
  intro i; fin_cases i
  · simp only [Fin.zero_eta]; rw [e0]; linarith
  · simp only [Fin.mk_one]; rw [e1]; linarith
  · simp only [Fin.reduceFinMk]; rw [e2]; linarith

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticWindow in
set_option maxHeartbeats 1000000 in
/-- **Thm S1.43 (ii) on `n ≤ n_*` with the remainder derived.** As `carrier_window_nstar`, with the
step equation and the relative remainder hypothesis both replaced by the fast-block realization of
Lemma S1.44 at every step inside the window (`η = 3.6·10⁻¹⁷³`); the remainder of the step equation
is the chart remainder `rem` of the block step. -/
theorem carrier_window_derived (γ : ℝ) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96)
    (u : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ)
    (h0 : u 0 0 = 9 * γ ∧ u 1 0 = 6 * γ ∧ u 2 0 = γ)
    (hm : ∀ n < nstar γ, -(5 * γ) ≤ μτ n ∧ -(5 * γ) ≤ μS n)
    (hreal : ∀ n < nstar γ, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      StepRealization γ (fun i => u i n) (fun i => u i (n + 1)) (μτ n) (μS n)) :
    ∀ n ≤ nstar γ, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0 ∧
      u i 0 * (7 / 9 - 1e-24) ≤ u i n ∧ u i n ≤ u i 0 * (1 + 1e-24) ∧
      u i 0 * (1 - n * 1.1e-92) ≤ u i n ∧ u i n ≤ u i 0 * (1 + n * 1.1e-92) := by
  have hγ0 : 0 < γ := by linarith
  set ρ : Fin 3 → ℕ → ℝ := fun i n => rem (fun j => u j n) (fun j => u j (n + 1)) (μτ n) (μS n) i
    with hρdef
  refine carrier_window_nstar γ 3.6e-173 hγ hγ1 (by norm_num) (by norm_num) u ρ μτ μS h0 hm ?_ ?_
  · intro n hn hw i
    have hmin : -(1 / 10 ^ 80) ≤ min (μτ n) (μS n) := by
      obtain ⟨a1, a2⟩ := hm n hn
      exact le_min (by nlinarith) (by nlinarith)
    have hb := step_bound γ hγ0.le hγ1 _ _ _ _ hmin (hreal n hn hw) i
    have hlow : γ / 2 ≤ u i n := by
      have := (hw i).1
      obtain ⟨e0, e1, e2⟩ := h0
      fin_cases i <;> simp_all <;> linarith
    have hg2 : γ ^ 2 ≤ 5.228e-96 ^ 2 := pow_le_pow_left₀ hγ0.le hγ1 2
    have : 6.4e17 * γ ^ 3 ≤ 3.6e-173 * (γ / 2) := by nlinarith
    calc |ρ i n| ≤ 6.4e17 * γ ^ 3 := hb
      _ ≤ 3.6e-173 * (γ / 2) := this
      _ ≤ 3.6e-173 * u i n := by gcongr
  · intro n _
    refine ⟨?_, ?_, ?_⟩ <;> simp [hρdef, rem]


end QEG.PaperVN.EtaRemainder
