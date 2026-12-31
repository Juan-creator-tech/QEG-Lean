module

public import QEG.PaperVN.FastComplexChiN

/-!
# The free resolvent at complex frequencies (Paper V, Supplement, Lemma S1.44, step «Dependence on the block
parameters», sixth part)

At complex masses the frequencies `ω_j(μ)` are complex, with `Re ω_j ≥ m > 0`. In the occupation basis, which is the
same for all masses (`FastStdN`), the free block is diagonal with the complex levels `Σ_j k_j ω_j`, and its reduced
resolvent `R_E = Q(h₀ − E)⁻¹Q` keeps the fields of the real lines:

* `levelC`, `levelC_re`: `Re Σ k_j ω_j ≥ m` on the excited states;
* `REc`, `REc_numrange`, `REc_norm`: `(m − |E|)‖R_E y‖² ≤ Re⟨R_E y, y⟩`, `‖R_E‖ ≤ 1/(m − |E|)`;
* `REc_sub`: the first resolvent identity `R_E − R₀ = E R_E R₀`;
* `REc_deg`: `R_E` keeps the number of quanta; `REc_ofReal`: at real frequencies `R_E` is the resolvent of the real
  lines.
-/

@[expose] public section

namespace QEG.PaperVN.FastComplexRE

open QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastRE

/-- the complex level `Σ_j k_j ω_j` -/
noncomputable def levelC (ω : Fin 42 → ℂ) (k : Fin 42 → ℕ) : ℂ := ∑ j, ω j * (k j : ℂ)

section REc

variable {ω : Fin 42 → ℂ} {m : ℝ} (hm : 0 < m) (hω : ∀ j, m ≤ (ω j).re) {E : ℂ} (hE : ‖E‖ < m)

include hm hω in
theorem levelC_re {k : Fin 42 → ℕ} (hk : k ≠ 0) : m ≤ (levelC ω k).re := by
  have hl := level_ge hm.le (w := fun j => (ω j).re) hω hk
  unfold level at hl
  unfold levelC
  rw [Complex.re_sum]
  refine hl.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  simp [Complex.mul_re]

include hm hω in
theorem levelC_sub_re {k : Fin 42 → ℕ} (hk : k ≠ 0) : m - ‖E‖ ≤ (levelC ω k - E).re := by
  have := levelC_re hm hω hk
  have : E.re ≤ ‖E‖ := Complex.re_le_norm E
  rw [Complex.sub_re]; linarith

/-- the entries of `R_E` at complex frequencies -/
noncomputable def reC (ω : Fin 42 → ℂ) (E : ℂ) (k : Fin 42 → ℕ) : ℂ :=
  if k = 0 then 0 else 1 / (levelC ω k - E)

include hm hω hE in
theorem reC_norm (k : Fin 42 → ℕ) : ‖reC ω E k‖ ≤ 1 / (m - ‖E‖) := by
  unfold reC; split_ifs with hk
  · rw [norm_zero]; exact div_nonneg zero_le_one (by linarith)
  · rw [norm_div, norm_one]
    refine one_div_le_one_div_of_le (by linarith) ?_
    exact (levelC_sub_re hm hω hk).trans (Complex.re_le_norm _)

include hm hω hE in
theorem reC_numrange (k : Fin 42 → ℕ) : (m - ‖E‖) * ‖reC ω E k‖ ^ 2 ≤ (reC ω E k).re := by
  unfold reC; split_ifs with hk
  · simp
  · set z : ℂ := levelC ω k - E
    have hre := levelC_sub_re hm hω (E := E) hk
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) (hre.trans (Complex.re_le_norm z))
    have hd : (1 / z).re = z.re / ‖z‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hd, norm_div, norm_one, div_pow, one_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right hre (by positivity)

include hm hω hE in
/-- **The free resolvent at complex frequencies**, `R_E = Q(h₀ − E)⁻¹Q`. -/
noncomputable def REc : Fock →L[ℂ] Fock :=
  diagC (reC ω E) (1 / (m - ‖E‖)) (one_div_pos.mpr (by linarith)).le (reC_norm hm hω hE)

theorem REc_apply (y : Fock) (k : Fin 42 → ℕ) : (REc hm hω hE y) k = reC ω E k * y k := rfl

/-- **Numerical range**: `(m − |E|)‖R_E y‖² ≤ Re⟨R_E y, y⟩`. -/
theorem REc_numrange (y : Fock) : (m - ‖E‖) * ‖REc hm hω hE y‖ ^ 2 ≤ (inner ℂ (REc hm hω hE y) y).re :=
  diagC_numrange _ _ _ (reC_numrange hm hω hE) y

theorem REc_norm : ‖REc hm hω hE‖ ≤ 1 / (m - ‖E‖) :=
  QEG.PaperVN.EtaRemainder.resolvent_norm_le _ _ (by linarith) (REc_numrange hm hω hE)

/-- **The first resolvent identity** `R_E − R₀ = E R_E R₀` at complex frequencies. -/
theorem REc_sub (h0 : ‖(0 : ℂ)‖ < m) :
    REc hm hω hE - REc hm hω h0 = E • (REc hm hω hE).comp (REc hm hω h0) := by
  ext y k
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, REc_apply, smul_eq_mul]
  unfold reC
  split_ifs with hk
  · simp
  · have h1 := levelC_sub_re hm hω (E := E) hk
    have h2 := levelC_sub_re hm hω (E := 0) hk
    have hz : levelC ω k - E ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1; linarith
    have hz0 : levelC ω k ≠ 0 := fun h => by
      rw [sub_zero, h, Complex.zero_re, norm_zero, sub_zero] at h2; linarith
    rw [sub_zero]
    field_simp
    ring

/-- `R_E` does not change the number of quanta. -/
theorem REc_deg {M : ℕ} {c : Fock} (hc : HasDeg M c) : HasDeg M (REc hm hω hE c) := by
  intro k hk; rw [REc_apply, hc k hk, mul_zero]

end REc

/-- **At real frequencies the resolvent is that of the real lines.** -/
theorem REc_ofReal {w : Fin 42 → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) {E : ℂ} (hE : ‖E‖ < m)
    (hω : ∀ j, m ≤ ((w j : ℂ)).re) :
    REc (ω := fun j => (w j : ℂ)) hm hω hE = RE hm hw hE := by
  ext y k
  rw [REc_apply, RE_apply]
  congr 1
  unfold reC reE levelC level
  push_cast
  rfl

end QEG.PaperVN.FastComplexRE
