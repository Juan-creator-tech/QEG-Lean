module

public import Mathlib
public import QEG.PaperVN.QuarticWindowN

/-!
# Paper V (v68), Supplemental Lemma S1.44: the higher-order quartic remainder

The pieces of the proof of Lemma S1.44 that are not instantiations of standard operator theory:

* `coeff4_le`: the Cauchy estimate for the quartic Taylor coefficient on the unit disc.
* `cell_re_lower`: the cell-by-cell lower bound of `Re q(x + iw) ≥ -6250 γ`, giving
  `Re V ≥ -5·10⁴ γ` on the eight cells.
* `feshbach_contraction`: the rank-one Feshbach map is a self-map and a contraction of the disc
  `|E| ≤ 1/4`, with fixed point of size at most `a + 1.67 a²`.
* `remainder_le`: the explicit remainder from the two resolvent identities.
* `extract_le`: the extraction of the chart coordinates from directional coefficients (norm 192).
* constants: `a ≤ 1.5·10³γ`, `b < 1.7·10¹¹γ²`, `|r| ≤ 4.3·10¹⁴γ³`, `|R| < 8.3·10¹⁶γ³`,
  `η₃ < 2.6·10⁻¹⁷⁵`, `η < 4.6·10⁻¹⁷⁴`.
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
`q(x) ≥ (γ/8)|x|⁴` against the multilinear shift bound `(9/4)(1+10⁻²⁴)γ[(|x|+w)⁴ - |x|⁴]`. -/
theorem cell_poly_lower (t : ℝ) (ht : 0 ≤ t) :
    -6250 ≤ t ^ 4 / 8 - 9 / 4 * (1 + 1e-24) * ((t + 0.3536) ^ 4 - t ^ 4) := by
  nlinarith [sq_nonneg (t - 19.4), sq_nonneg (t ^ 2 - 376), mul_nonneg ht (sq_nonneg (t - 19.4)),
    sq_nonneg (t + 0.3536)]

/-- **Cell-by-cell bound.** For `0 ≤ w ≤ 1/√8`, `x = |x_c| ≥ 0`, and any cell value with
`(γ/8) x⁴ ≤ Re q(x)` and `|q(x + iw) - q(x)| ≤ (9/4)(1+10⁻²⁴) γ [(x+w)⁴ - x⁴]`, one has
`Re q(x + iw) ≥ -6250 γ`; summed over the eight cells, `Re V ≥ -5·10⁴ γ`. -/
theorem cell_re_lower (γ x w qx qxw : ℝ) (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hw1 : w ≤ 1 / Real.sqrt 8) (hlow : γ / 8 * x ^ 4 ≤ qx)
    (hshift : |qxw - qx| ≤ 9 / 4 * (1 + 1e-24) * γ * ((x + w) ^ 4 - x ^ 4)) :
    -(6250 * γ) ≤ qxw := by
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
  nlinarith [mul_le_mul_of_nonneg_left mono (show 0 ≤ 9 / 4 * (1 + 1e-24) * γ by positivity),
    mul_le_mul_of_nonneg_left P hγ]

/-- Eight cells: `Re V ≥ -5·10⁴ γ`. -/
theorem re_V_lower (γ : ℝ) (q : Fin 8 → ℝ) (hq : ∀ c, -(6250 * γ) ≤ q c) :
    -(5e4 * γ) ≤ ∑ c, q c := by
  have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hq c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-- With `ω_min = 0.86` and `γ ≤ 5.228·10⁻⁹⁶`, the gap of the compressed fast block survives:
`0.86 - 5·10⁴ γ ≥ 0.85`; the resolvent bounds on `|E| ≤ 1/4` are `1/(0.85 - 1/4) < 1.67` and
`1/(0.86 - 1/4) < 1.64`. -/
theorem gap_and_resolvents (γ : ℝ) (hγ1 : γ ≤ 5.228e-96) :
    (0.85 : ℝ) ≤ 0.86 - 5e4 * γ ∧ 1 / ((0.85 : ℝ) - 1 / 4) < 1.67 ∧ 1 / ((0.86 : ℝ) - 1 / 4) < 1.64 := by
  refine ⟨by linarith, by norm_num, by norm_num⟩

/-! ## The rank-one Feshbach map -/

/-- **Self-map and contraction.** If `|⟨V⟩| ≤ a`, the second Feshbach term is bounded by
`1.67 a²` with `E`-derivative at most `1.67² a²`, and `a ≤ 1.5·10³ γ` with `γ ≤ 5.228·10⁻⁹⁶`, then
`F` maps `|E| ≤ 1/4` into itself and has Lipschitz constant below one. -/
theorem feshbach_contraction (γ a : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (ha0 : 0 ≤ a)
    (ha : a ≤ 1.5e3 * γ) :
    a + 1.67 * a ^ 2 < 1 / 4 ∧ 1.67 ^ 2 * a ^ 2 < 1 := by
  have h1 : a ≤ 1e-90 := by nlinarith
  constructor <;> nlinarith [sq_nonneg a]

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
Cauchy–Schwarz over the eight cells with `|V| ≤ 18γ Σ_c (|y_c|⁴ + 1/4)` gives
`a ≤ 18γ √(64 · 96.7) ≤ 1.5·10³ γ`. -/
theorem vacuum_const (v γ : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ 0.357) (hγ : 0 ≤ γ) :
    5760 * v ^ 4 + 24 * v ^ 2 + 1 / 16 ≤ 96.7 ∧
      18 * γ * Real.sqrt (64 * (5760 * v ^ 4 + 24 * v ^ 2 + 1 / 16)) ≤ 1.5e3 * γ := by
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
`(42·24/1.72)(42·32/1.72) + 1/4`, and `b ≤ 18γ · 8 · that · 1.64 a < 1.7·10¹¹ γ²` for `a ≤ 1.5·10³γ`. -/
theorem sector_const (γ a : ℝ) (hγ : 0 ≤ γ) (ha0 : 0 ≤ a) (ha : a ≤ 1.5e3 * γ) :
    18 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 * a ≤ 1.7e11 * γ ^ 2 := by
  have : 18 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 ≤ 1.0816e8 * γ := by
    norm_num; nlinarith
  nlinarith [mul_le_mul this ha ha0 (by positivity)]

/-- **Remainder constant.** With `|E| ≤ a + 1.67a²`, `a ≤ 1.5·10³γ`, `b ≤ 1.7·10¹¹γ²` and
`γ ≤ 5.228·10⁻⁹⁶`: `|E| · 1.64 · (1/0.86) · a² + 1.67 a b ≤ 4.3·10¹⁴ γ³`. -/
theorem remainder_const (γ a b e : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (ha0 : 0 ≤ a)
    (ha : a ≤ 1.5e3 * γ) (hb0 : 0 ≤ b) (hb : b ≤ 1.7e11 * γ ^ 2) (_he0 : 0 ≤ e)
    (he : e ≤ a + 1.67 * a ^ 2) :
    e * 1.64 * (1 / 0.86) * a ^ 2 + 1.67 * a * b ≤ 4.3e14 * γ ^ 3 := by
  have hγs : γ ≤ 1e-90 := by linarith
  have ha2 : a ^ 2 ≤ (1.5e3 * γ) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have he1 : e ≤ 1.6e3 * γ := by nlinarith
  have T1 : e * 1.64 * (1 / 0.86) * a ^ 2 ≤ 1.6e3 * γ * 1.64 * (1 / 0.86) * (1.5e3 * γ) ^ 2 := by
    gcongr
  have T2 : 1.67 * a * b ≤ 1.67 * (1.5e3 * γ) * (1.7e11 * γ ^ 2) := by gcongr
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

/-- **The fractional remainders.** `|R| ≤ 192 · 4.3·10¹⁴ γ³ < 8.3·10¹⁶ γ³`; relative to
`U₀ = 9γ`, `η₃ < 2.6·10⁻¹⁷⁵`; relative to the smallest coordinate `≥ γ/2`, `η < 4.6·10⁻¹⁷⁴`. -/
theorem eta_values (γ : ℝ) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) :
    (192 : ℝ) * 4.3e14 < 8.3e16 ∧ 8.3e16 * γ ^ 3 / (9 * γ) < 2.6e-175 ∧
      8.3e16 * γ ^ 3 / (γ / 2) < 4.6e-174 := by
  have hγ0 : 0 < γ := by linarith
  have e1 : 8.3e16 * γ ^ 3 / (9 * γ) = 8.3e16 / 9 * γ ^ 2 := by field_simp
  have e2 : 8.3e16 * γ ^ 3 / (γ / 2) = 1.66e17 * γ ^ 2 := by field_simp; ring
  have hg2 : γ ^ 2 ≤ 5.228e-96 ^ 2 := pow_le_pow_left₀ hγ0.le hγ1 2
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith

/-! ## One block step: from the fast-block realization to the remainder bound -/

/-- The quartic Taylor coefficient (real part) of a directional function. -/
noncomputable def c4 (f : ℂ → ℂ) : ℝ := (iteratedDeriv 4 f 0 / 24).re

/-- **Fast-block realization at one step** (the instantiation of Lemma S1.44; the operator facts
are the standard results listed in `CITED.md`, "Fast-block remainder (Paper V Lemma S1.44)").
For each of the three directions `e` (trace, shear, mixed) the directional remainder
`f e (s) = r(s e)` is holomorphic on the unit disc and continuous on its closure, and at every
point of the unit circle it equals `⟪ψ, R₀ φ⟫ - ⟪ψ, G φ⟫` for fast-block data obeying the hypotheses
of `remainder_le`, with the vacuum moment bound (`𝔳 ≤ 0.357`), the sector bound, and the Feshbach
fixed point `|E| ≤ a + 1.67a²`. The chart coordinates `ρ` are the extraction of the quartic
coefficients. -/
structure StepRealization (γ : ℝ) (ρ : Fin 3 → ℝ) : Prop where
  out : ∃ f : Fin 3 → ℂ → ℂ,
    (∀ e, DiffContOnCl ℂ (f e) (ball 0 1)) ∧
    (∀ e, ∀ z ∈ sphere (0 : ℂ) 1, ∃ (Hs : Type) (_ : NormedAddCommGroup Hs)
      (_ : InnerProductSpace ℂ Hs) (ψ φ χ : Hs) (R₀ RE G : Hs →L[ℂ] Hs) (E : ℂ) (a b v : ℝ),
      f e z = inner ℂ ψ (R₀ φ) - inner ℂ ψ (G φ) ∧ 0 ≤ v ∧ v ≤ 0.357 ∧
      0 ≤ a ∧ a ≤ 18 * γ * Real.sqrt (64 * (5760 * v ^ 4 + 24 * v ^ 2 + 1 / 16)) ∧
      0 ≤ b ∧ b ≤ 18 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 * a ∧
      ‖ψ‖ ≤ a ∧ ‖φ‖ ≤ a ∧ ‖χ‖ ≤ b ∧ ‖RE‖ ≤ 1.64 ∧ ‖R₀‖ ≤ 1 / 0.86 ∧ ‖G‖ ≤ 1.67 ∧
      ‖E‖ ≤ a + 1.67 * a ^ 2 ∧
      inner ℂ ψ (G φ) = inner ℂ ψ (RE φ) - inner ℂ χ (G φ) ∧ RE - R₀ = E • (RE.comp R₀)) ∧
    ρ 0 = 32 * c4 (f 0) ∧ ρ 2 = 32 * c4 (f 1) ∧ ρ 1 = 32 * (4 * c4 (f 2) - c4 (f 0) - c4 (f 1))

/-- **Lemma S1.44 at one step.** `|R⁽³⁾_i| < 8.3·10¹⁶ γ³`. -/
theorem step_bound (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (ρ : Fin 3 → ℝ)
    (h : StepRealization γ ρ) : ∀ i, |ρ i| ≤ 8.3e16 * γ ^ 3 := by
  obtain ⟨f, hf, hdat, h0, h2, h1⟩ := h.out
  have sup : ∀ e, ∀ z ∈ sphere (0 : ℂ) 1, ‖f e z‖ ≤ 4.3e14 * γ ^ 3 := by
    intro e z hz
    obtain ⟨Hs, _, _, ψ, φ, χ, R₀, RE, G, E, a, b, v, hfz, hv0, hv, ha0, ha, hb0, hb, hψ, hφ, hχ,
      hRE, hR0, hG, hE, hr2, hr1⟩ := hdat e z hz
    have ha' : a ≤ 1.5e3 * γ := le_trans ha (vacuum_const v γ hv0 hv hγ).2
    have hb' : b ≤ 1.7e11 * γ ^ 2 := le_trans hb (sector_const γ a hγ ha0 ha')
    rw [hfz]
    exact le_trans (remainder_le ψ φ χ R₀ RE G E a b hψ hφ hχ hRE hR0 hG hr2 hr1)
      (remainder_const γ a b ‖E‖ hγ hγ1 ha0 ha' hb0 hb' (norm_nonneg _) hE)
  have cb : ∀ e, |c4 (f e)| ≤ 4.3e14 * γ ^ 3 := fun e =>
    le_trans (Complex.abs_re_le_norm _) (coeff4_le (hf e) (sup e))
  obtain ⟨x0, x2, x1⟩ := extract_le _ _ _ _ (cb 0) (cb 1) (cb 2)
  have k : (192 : ℝ) * (4.3e14 * γ ^ 3) ≤ 8.3e16 * γ ^ 3 := by nlinarith [pow_nonneg hγ 3]
  intro i; fin_cases i
  · simp only [Fin.zero_eta]; rw [h0]; linarith
  · simp only [Fin.mk_one]; rw [h1]; linarith
  · simp only [Fin.reduceFinMk]; rw [h2]; linarith

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticWindow in
set_option maxHeartbeats 1000000 in
/-- **Thm S1.43 (ii) on `n ≤ n_*` with the remainder derived.** As `carrier_window_nstar`, with the
relative remainder hypothesis replaced by the fast-block realization of Lemma S1.44 at every step
inside the window: `η = 4.6·10⁻¹⁷⁴`. -/
theorem carrier_window_derived (γ : ℝ) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96)
    (u ρ : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ)
    (h0 : u 0 0 = 9 * γ ∧ u 1 0 = 6 * γ ∧ u 2 0 = γ)
    (hm : ∀ n < nstar γ, -(5 * γ) ≤ μτ n ∧ -(5 * γ) ≤ μS n)
    (hreal : ∀ n < nstar γ, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      StepRealization γ (fun i => ρ i n))
    (hstep : ∀ n < nstar γ,
      u 0 (n + 1) = u 0 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 0 0 / 6 +
        ρ 0 n ∧
      u 1 (n + 1) = u 1 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 1 1 +
        ρ 1 n ∧
      u 2 (n + 1) = u 2 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 1 1 1 1 / 6 +
        ρ 2 n) :
    ∀ n ≤ nstar γ, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0 ∧
      u i 0 * (7 / 9 - 1e-24) ≤ u i n ∧ u i n ≤ u i 0 * (1 + 1e-24) ∧
      u i 0 * (1 - n * 2e-93) ≤ u i n ∧ u i n ≤ u i 0 * (1 + n * 2e-93) := by
  have hγ0 : 0 < γ := by linarith
  refine carrier_window_nstar γ 4.6e-174 hγ hγ1 (by norm_num) (by norm_num) u ρ μτ μS h0 hm ?_ hstep
  intro n hn hw i
  have hb := step_bound γ hγ0.le hγ1 _ (hreal n hn hw) i
  have hlow : γ / 2 ≤ u i n := by
    have := (hw i).1
    obtain ⟨e0, e1, e2⟩ := h0
    fin_cases i <;> simp_all <;> linarith
  have hg2 : γ ^ 2 ≤ 5.228e-96 ^ 2 := pow_le_pow_left₀ hγ0.le hγ1 2
  have : 8.3e16 * γ ^ 3 ≤ 4.6e-174 * (γ / 2) := by nlinarith
  calc |ρ i n| ≤ 8.3e16 * γ ^ 3 := hb
    _ ≤ 4.6e-174 * (γ / 2) := this
    _ ≤ 4.6e-174 * u i n := by gcongr

end QEG.PaperVN.EtaRemainder
