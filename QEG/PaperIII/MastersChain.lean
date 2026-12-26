module

public import QEG.PaperIII.CubeCochain

/-!
# Paper III, Theorem 8.11 and Corollary 8.30: neutral statements of the master representation

Copies, on `CubeCochain` alone (no `QEG.Gravity` import), of `completed_core_ratios` and `rank_one_constitutive`:
* `completed_ratios`: `F̂_μ/F_μ = 1 − (15/16)α²` and the completed factors share the first derivative of the cores,
  `4` and `2/5` (`F̂_Z² = F_E/F_B (1 − d_Zα²)²`);
* `rank_one_multiplet`: the tuple `(μ, c, ε, Z, Y, K_e)` is a fixed function of the two masters.
-/

@[expose] public section

namespace QEG.PaperIII

theorem completed_ratios (a : ℝ) (ha : Fmu a ≠ 0) :
    Fmu a * (1 - 15 / 16 * a ^ 2) / Fmu a = 1 - 15 / 16 * a ^ 2 ∧
      HasDerivAt (fun a => Fmu a * (1 - 15 / 16 * a ^ 2)) 4 0 ∧
      HasDerivAt (fun a => FE a / FB a * (1 - dZ * a ^ 2) ^ 2) (2 / 5) 0 := by
  refine ⟨by field_simp, ?_, ?_⟩
  · have h2 : HasDerivAt (fun a : ℝ => 1 - 15 / 16 * a ^ 2) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (15 / 16)).const_sub 1
      simpa using this
    have := hasDerivAt_Fmu.mul h2
    convert this using 1
    simp [Fmu_zero]
  · have hq := hasDerivAt_FE.div hasDerivAt_FB (by rw [FB_zero]; norm_num)
    have h2 : HasDerivAt (fun a : ℝ => (1 - dZ * a ^ 2) ^ 2) 0 0 := by
      have := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul dZ).const_sub 1).pow 2
      convert this using 1
      simp
    have := hq.mul h2
    rw [FE_zero, FB_zero] at this
    convert this using 1
    norm_num

theorem rank_one_multiplet (μ Z : ℝ → ℝ) :
    let Φ : ℝ × ℝ → Fin 6 → ℝ := fun p =>
      ![p.1, p.2 / p.1, p.1 / p.2 ^ 2, p.2, p.2⁻¹, p.2 ^ 2 / (4 * Real.pi * p.1)]
    let T : ℝ → Fin 6 → ℝ := fun α =>
      ![μ α, Z α / μ α, μ α / Z α ^ 2, Z α, (Z α)⁻¹, Z α ^ 2 / (4 * Real.pi * μ α)]
    (∀ α, T α = Φ (μ α, Z α)) ∧ (∀ α β, μ α = μ β → Z α = Z β → T α = T β) := by
  intro Φ T
  have h : ∀ α, T α = Φ (μ α, Z α) := fun α => rfl
  exact ⟨h, fun α β h1 h2 => by rw [h, h, h1, h2]⟩

end QEG.PaperIII
