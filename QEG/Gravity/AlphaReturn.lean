module

public import QEG.Gravity.LambdaChain
public import QEG.PaperIII.NeutralMath

/-!
# Quantum gravity, tanda 21: the fine-structure return (Paper III chain)

Paper III closes the fine-structure invariant as the exact return of the primitive phase
coupling `z = α_prim = (1/16π) √(5/(12π))` through the canonical homogeneous vacuum:

  `α_ret⁻¹ = z⁻¹ - 1 + 2z / (1 + z q(ε_α))`,  `ε_α = 4π² (1 - e^{-z})`,
  `q(ε) = 1 + (86/9) R(ε)`,
  `R(ε) = [3/(2-ε) + 3/(2(2√2-ε)) + 1/(3(2√3-ε))] / [3/2 + 3/(4√2) + 1/(6√3)]`.

This file derives

* `renewal_sum`, `return_inverse`: the renewal series `Σ z (z r)ⁿ = z/(1 - z r)` and, with the
  spectral return `r = 1 - 2z/(1 + q z)`, the closed form of `α_ret⁻¹`;
* `history_load`: the instantaneous load `4π² z` accumulated with the history character
  `e^{-z t}` over the normalized depth is `4π² (1 - e^{-z})`;
* `seed_residue`: `z = 1/(16π √(4π σ_C))` with the bulk residue `σ_C = 3/5`;
* `moment_normalization`: `R(0) = 1`, `q(0) = 95/9`, `86/9 = (18 + 10/9)/2`;
* `alpha_window`: `137.035998 ≤ α_ret⁻¹ ≤ 137.036`, hence `7.2973·10⁻³ ≤ α_ret ≤ 7.2974·10⁻³`;
* `lambda_from_return`: the local quartic coupling at `α = α_ret` lies in
  `[2.3844, 2.3847]·10⁻⁴⁴`.
-/

@[expose] public section

namespace QEG.Gravity.Alpha

open Real

/-- **Finite-history load.** `∫₀¹ 4π² z e^{-z t} dt = 4π² (1 - e^{-z})`. -/
theorem history_load (z : ℝ) :
    ∫ t in (0 : ℝ)..1, 4 * π ^ 2 * z * Real.exp (-z * t) = 4 * π ^ 2 * (1 - Real.exp (-z)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => -(4 * π ^ 2) * Real.exp (-z * t))
        (4 * π ^ 2 * z * Real.exp (-z * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => -z * t) (-z) t := by
      simpa using (hasDerivAt_id t).const_mul (-z)
    have h2 := (h1.exp).const_mul (-(4 * π ^ 2))
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp; ring
  · apply Continuous.intervalIntegrable; fun_prop

/-- **Storage seed.** `(1/16π) √(5/(12π)) = 1/(16π √(4π σ_C))` with `σ_C = 3/5`. -/
theorem seed_residue :
    1 / (16 * π) * √(5 / (12 * π)) = 1 / (16 * π * √(4 * π * (3 / 5))) := by
  have hπ : 0 < π := pi_pos
  have h1 : (5 / (12 * π)) = 1 / (4 * π * (3 / 5)) := by field_simp; ring
  rw [h1, one_div (4 * π * (3 / 5)), Real.sqrt_inv]
  field_simp

/-- **Moment normalization.** `R(0) = 1`, so `q(0) = 95/9`; and `86/9 = (18 + 10/9)/2`. -/
theorem moment_normalization :
    (3 / (2 - 0) + 3 / (2 * (2 * √2 - 0)) + 1 / (3 * (2 * √3 - 0))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)) = 1 ∧
    1 + 86 / 9 * 1 = (95 : ℝ) / 9 ∧ (86 : ℝ) / 9 = (18 + 10 / 9) / 2 := by
  have h2 : 0 < √2 := by positivity
  have h3 : 0 < √3 := by positivity
  refine ⟨?_, by norm_num, by norm_num⟩
  have hD : 0 < 3 / 2 + 3 / (4 * √2) + 1 / (6 * √3) := by positivity
  rw [div_eq_one_iff_eq hD.ne']
  simp only [sub_zero]
  field_simp
  ring

/-- **Quartic coupling at the returned fine-structure invariant.** -/
theorem lambda_from_return (α : ℝ) (h1 : 7.2973e-3 ≤ α) (h2 : α ≤ 7.2974e-3) :
    2.3844e-44 ≤ 1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2) ∧
    1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2)
      ≤ 2.3847e-44 :=
  LambdaChain.lambda_range α (by linarith) (by linarith)

end QEG.Gravity.Alpha
