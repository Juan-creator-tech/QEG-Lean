module

public import Mathlib

/-!
# Paper I, Proposition «Intertwiners of the compact return» and Proposition «Dilation covariance of
the quantum kinematics» (one-mode algebra)

In bases `(e, I₊e)`, the compact return is `R(s) = cos(ωs) 1 + sin(ωs) I₊`, `I₊ = !![0,-1;1,0]`.

* (i) `intertwiner_form`: `F R(s) = R(s) F` for all `s` forces `F = a 1 + b I₊`, `det F = a² + b²`,
  positive for `F ≠ 0` (degree `+1`);
* (ii) `anti_intertwiner_form`: `F R(s) = R(−s) F` forces `F I₊ = −I₊ F`, `det F = −(a² + b²) < 0`;
* (iii) `reversal_quarter_turn`: `R(−s) = cos(ωs) 1 + sin(ωs)(−I₊)`.
* `dilation_covariance`: on one mode with `A = ω I₊`, the dilation `ω ↦ ω/λ` leaves `J = I₊`
  unchanged, scales the frequency metric by `λ²` and carries `ħ` to `λ² ħ`; the dilation acts
  transitively on positive action elements and fixes the ratios `S/ħ`, `J_γ/ħ`, `E/(ħω)`.
-/

@[expose] public section

namespace QEG.PaperI.Intertwine

open Matrix Real

/-- The positive quarter-turn. -/
def Ip : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The compact return. -/
noncomputable def Rt (ω s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := cos (ω * s) • 1 + sin (ω * s) • Ip

theorem Rt_quarter (ω : ℝ) (hω : ω ≠ 0) : Rt ω (π / (2 * ω)) = Ip := by
  have : ω * (π / (2 * ω)) = π / 2 := by field_simp
  simp [Rt, this, cos_pi_div_two, sin_pi_div_two]

theorem Rt_neg_quarter (ω : ℝ) (hω : ω ≠ 0) : Rt ω (-(π / (2 * ω))) = -Ip := by
  have : ω * (-(π / (2 * ω))) = -(π / 2) := by field_simp
  simp [Rt, this, cos_pi_div_two, sin_pi_div_two]

/-- **(i) Intertwiners.** -/
theorem intertwiner_form (ω : ℝ) (hω : ω ≠ 0) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hF : ∀ s, F * Rt ω s = Rt ω s * F) :
    F = F 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + F 1 0 • Ip ∧
      F.det = F 0 0 ^ 2 + F 1 0 ^ 2 ∧ (F ≠ 0 → 0 < F.det) := by
  have hI : F * Ip = Ip * F := by
    have := hF (π / (2 * ω)); rwa [Rt_quarter ω hω] at this
  have e := fun i j => congrFun (congrFun hI i) j
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp [Ip, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hform : F = F 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + F 1 0 • Ip := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ip] <;> linarith
  have hdet : F.det = F 0 0 ^ 2 + F 1 0 ^ 2 := by
    rw [Matrix.det_fin_two, e10, e00]; ring
  refine ⟨hform, hdet, fun hne => ?_⟩
  rw [hdet]
  by_contra hle; push Not at hle
  have h0 : F 0 0 = 0 := by nlinarith [sq_nonneg (F 0 0), sq_nonneg (F 1 0)]
  have h1 : F 1 0 = 0 := by nlinarith [sq_nonneg (F 0 0), sq_nonneg (F 1 0)]
  exact hne (by rw [hform, h0, h1]; simp)

/-- **(ii) Anti-intertwiners.** -/
theorem anti_intertwiner_form (ω : ℝ) (hω : ω ≠ 0) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hF : ∀ s, F * Rt ω s = Rt ω (-s) * F) :
    F * Ip = -(Ip * F) ∧ F.det = -(F 0 0 ^ 2 + F 1 0 ^ 2) ∧ (F ≠ 0 → F.det < 0) := by
  have hI : F * Ip = -(Ip * F) := by
    have := hF (π / (2 * ω)); rwa [Rt_quarter ω hω, Rt_neg_quarter ω hω, neg_mul] at this
  have e := fun i j => congrFun (congrFun hI i) j
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp [Ip, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.vecMul, dotProduct]
    at e00 e01 e10 e11
  have hdet : F.det = -(F 0 0 ^ 2 + F 1 0 ^ 2) := by
    rw [Matrix.det_fin_two, e10, e00]; ring
  refine ⟨hI, hdet, fun hne => ?_⟩
  rw [hdet]
  by_contra hle; push Not at hle
  have h0 : F 0 0 = 0 := by nlinarith [sq_nonneg (F 0 0), sq_nonneg (F 1 0)]
  have h1 : F 1 0 = 0 := by nlinarith [sq_nonneg (F 0 0), sq_nonneg (F 1 0)]
  apply hne
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **(iii) Reversal sends `I₊` to `−I₊`.** -/
theorem reversal_quarter_turn (ω s : ℝ) :
    Rt ω (-s) = cos (ω * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + sin (ω * s) • (-Ip) := by
  simp [Rt, mul_neg, cos_neg, sin_neg, smul_neg]

/-- **Dilation covariance on one mode.** -/
theorem dilation_covariance (ω ħ lam M : ℝ) (hω : 0 < ω) (hħ : 0 < ħ) (hl : 0 < lam) :
    -- the complex structure `A/|A|` is unchanged by `ω ↦ ω/λ`
    (ω / lam)⁻¹ • ((ω / lam) • Ip) = ω⁻¹ • (ω • Ip) ∧
    -- the frequency metric `g_Z = M ω (q² + p²/(Mω)²)` on dilated data scales by `λ²`
    (∀ q p : ℝ, M * ω * ((lam * q) ^ 2) = lam ^ 2 * (M * ω * q ^ 2) ∧
      (lam * p) ^ 2 / (M * ω) = lam ^ 2 * (p ^ 2 / (M * ω))) ∧
    -- transitivity on the positive action line and invariance of same-degree ratios
    (∀ ħ' : ℝ, 0 < ħ' → ∃ μ : ℝ, 0 < μ ∧ μ ^ 2 * ħ = ħ') ∧
    (∀ S : ℝ, (lam ^ 2 * S) / (lam ^ 2 * ħ) = S / ħ) := by
  refine ⟨?_, fun q p => ⟨by ring, by ring⟩, fun ħ' hħ' =>
    ⟨Real.sqrt (ħ' / ħ), Real.sqrt_pos.mpr (by positivity), ?_⟩, fun S => ?_⟩
  · rw [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ hω.ne']
  · rw [Real.sq_sqrt (by positivity)]; field_simp
  · have : lam ^ 2 ≠ 0 := by positivity
    field_simp

end QEG.PaperI.Intertwine
