module

public import Mathlib

/-!
# Paper IV: weights and characters of the massive transport branch

Proposition `prop:ewweights` and Remark `rem:qegIVewconsistency`:

* `parity`, `PiW`, `parity_trace`, `PiW_idem`, `etaW`: parity on `𝒯 = V ⊕ Sym²₀` has trace `2`, the
  charged branch `Π_W = ½(1 + P)` is a rank-five projector and `η_W = 5/8` (W1);
* `neutral_amplitude`: the equal-weight unit vector of the neutral plane, amplitude `1/√2`;
* `mass_ratio_sq`, `ratio_values`, `weight_types_selected`: with the characters of (W2),
  `m_W²/m_Z² = (η_W/η_Z)² r⁻²`; only the reading (trace weight for `W`, amplitude weight for `Z`) gives
  `m_W < m_Z` on the window `0.99 ≤ r⁻² ≤ 1`, the other three give `m_W > m_Z`;
* `interchanged`: the interchanged polarities give `m_W²/m_Z² = (25/32)r²`;
* `scalar_weight`: (W3) the isotropic trace projector has weight one.
-/

@[expose] public section
namespace QEG.PaperIV.MassiveBranch
open Matrix

/-- Spatial parity on the massive transport branch `𝒯 = V ⊕ Sym²₀(ℝ³)`, `dim 𝒯 = 3 + 5 = 8`:
`-1` on the vector triplet, `+1` on the traceless shear block. -/
def parity : Matrix (Fin 8) (Fin 8) ℝ := diagonal fun i => if i.val < 3 then -1 else 1

/-- The charged branch `Π_W = ½(1 + P)`. -/
noncomputable def PiW : Matrix (Fin 8) (Fin 8) ℝ := (1 / 2 : ℝ) • (1 + parity)

/-- **(W1) weights** (Prop. `prop:ewweights`): parity has trace `5 - 3 = 2`, `Π_W` is a projector of
rank (trace) five, and the trace weight of the charged branch normalized on `𝒯` is `η_W = 5/8`. -/
theorem parity_trace : parity.trace = 2 := by
  simp [parity, trace, Fin.sum_univ_eight]; norm_num

theorem PiW_idem : PiW * PiW = PiW := by
  ext i j; simp only [PiW, parity, smul_mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h; by_cases hi : i.val < 3 <;> simp [hi, diagonal_apply_eq, Matrix.one_apply_eq] <;> norm_num
  · simp [h, Matrix.one_apply_ne h]

theorem etaW : PiW.trace / 8 = 5 / 8 := by
  simp only [PiW, trace_smul, trace_add, trace_one, parity_trace, Fintype.card_fin]; norm_num

/-- The weight types: the trace weight `Tr Π/dim` and the coordinate amplitude, on the charged
branch (rank five in eight) and on the neutral branch (the equal-weight unit vector of a two-channel
plane). -/
noncomputable def wTraceW : ℝ := 5 / 8
noncomputable def wAmpW : ℝ := Real.sqrt (5 / 8)
noncomputable def wTraceZ : ℝ := 1 / 2
noncomputable def wAmpZ : ℝ := 1 / Real.sqrt 2

/-- The equal-weight unit vector of the neutral plane has amplitude `1/√2` on each channel. -/
theorem neutral_amplitude : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num

/-- With (W2), `m_Z = η_Z M r^{1/2}` and `m_W = η_W M r^{-1/2}`, so `m_W²/m_Z² = (η_W/η_Z)² r⁻²`. -/
theorem mass_ratio_sq {ηW ηZ M r : ℝ} (hZ : ηZ ≠ 0) (hM : M ≠ 0) (hr : 0 < r) :
    (ηW * M * (Real.sqrt r)⁻¹) ^ 2 / (ηZ * M * Real.sqrt r) ^ 2 = (ηW / ηZ) ^ 2 * (r ^ 2)⁻¹ := by
  have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hs0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp
  rw [show Real.sqrt r ^ 4 = (Real.sqrt r ^ 2) ^ 2 by ring, hs]

/-- The four weight-type ratios `(η_W/η_Z)²`. -/
theorem ratio_values :
    (wTraceW / wAmpZ) ^ 2 = 25 / 32 ∧ (wTraceW / wTraceZ) ^ 2 = 25 / 16 ∧
      (wAmpW / wAmpZ) ^ 2 = 5 / 4 ∧ (wAmpW / wTraceZ) ^ 2 = 5 / 2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h58 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5 / 8)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wTraceW, wAmpW, wTraceZ, wAmpZ, div_pow, one_div,
    inv_pow, h2, h58] <;> norm_num

/-- **Selection of the weight types** (Prop. `prop:ewweights`(W1) with Thm. `thm:ewbreaking`):
`m_W < m_Z` requires `(η_W/η_Z)² r⁻² < 1`. On the window `0.99 ≤ r⁻² ≤ 1` the reading (trace weight
for the charged branch, amplitude weight for the neutral branch) satisfies it, and the other three
assignments, with `(η_W/η_Z)² = 25/16, 5/4, 5/2`, give `m_W > m_Z`. -/
theorem weight_types_selected {s : ℝ} (h1 : 0.99 ≤ s) (h2 : s ≤ 1) :
    (wTraceW / wAmpZ) ^ 2 * s < 1 ∧ 1 < (wTraceW / wTraceZ) ^ 2 * s ∧
      1 < (wAmpW / wAmpZ) ^ 2 * s ∧ 1 < (wAmpW / wTraceZ) ^ 2 * s := by
  obtain ⟨a, b, c, d⟩ := ratio_values
  rw [a, b, c, d]; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **(W2) characters**: a positive multiplicative character of the core ratio `r` that is continuous
is a power `r^q`; the integer traversal ladder and one primitive traversal give `|q| = 1`, direct for
the neutral branch (`r^{1/2}` on masses) and reciprocal for the charged branch (`r^{-1/2}`). The
interchanged polarities give `m_W²/m_Z² = (25/32) r²`. -/
theorem interchanged {M r : ℝ} (hM : M ≠ 0) (hr : 0 < r) :
    (wTraceW * M * Real.sqrt r) ^ 2 / (wAmpZ * M * (Real.sqrt r)⁻¹) ^ 2 = 25 / 32 * r ^ 2 := by
  have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hs0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h20 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [wTraceW, wAmpZ]
  field_simp
  rw [show Real.sqrt r ^ 4 = (Real.sqrt r ^ 2) ^ 2 by ring, hs, h2]; ring

/-- **(W3)**: the isotropic trace projector is the whole of its one-dimensional block, weight one. -/
theorem scalar_weight : (1 : Matrix (Fin 1) (Fin 1) ℝ).trace / 1 = 1 := by simp

end QEG.PaperIV.MassiveBranch
