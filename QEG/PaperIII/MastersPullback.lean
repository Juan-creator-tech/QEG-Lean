module

public import QEG.PaperIII.CubeCochain
public import QEG.Unification.Chain.PhaseFast
public import QEG.PaperIII.GravityExchange
public import QEG.PaperIII.ClosureAssembly

/-!
# Paper III, Theorem 8.12 and Corollaries 8.29, 8.31 at the derived normalizations

* `masters_pullback`: `pullback_identities` at `K_μ = π` (`Kmu_chain`) and `K_Z = √(12π/5) = √N_C`
  (rows 5542, 2712), with both implications discharged: `(3/5)K_e⁻¹ = μα²F̂_Z⁻²` and
  `1/c² = (5π/12)α⁸(F̂_μ/F̂_Z)²`;
* `return_ratio_zero`: at the primitive seed `z` (`PhaseCarrier.z_eq`, from the postulate),
  `R⁽⁰⁾ = 1/(K_μ K_Z² z) = 16/K_Z`.
-/

@[expose] public section

namespace QEG.PaperIII

open QEG.Unification.Chain QEG.PaperI

theorem KZ_sq : Real.sqrt (12 * Real.pi / 5) ^ 2 = 12 * Real.pi / 5 :=
  Real.sq_sqrt (by positivity)

theorem masters_pullback (α Fμ FZ : ℝ) (hα : 0 < α) (hFμ : 0 < Fμ) (hFZ : 0 < FZ) :
    let KZ := Real.sqrt (12 * Real.pi / 5)
    let μ := Real.pi * α ^ 3 * Fμ
    let Z := KZ * α⁻¹ * FZ
    let c := Z / μ
    let ε := μ / Z ^ 2
    let Ke := Z ^ 2 / (4 * Real.pi * μ)
    c = KZ / Real.pi * α⁻¹ ^ 4 * (FZ / Fμ) ∧
    ε = Real.pi / KZ ^ 2 * α ^ 5 * (Fμ / FZ ^ 2) ∧
    Z⁻¹ = KZ⁻¹ * α * FZ⁻¹ ∧
    Ke = KZ ^ 2 / (4 * Real.pi * Real.pi) * α⁻¹ ^ 5 * (FZ ^ 2 / Fμ) ∧
    c ^ 2 = 1 / (μ * ε) ∧ Z = μ * c ∧
    ε = μ ^ 2 * (1 / (Real.pi * KZ ^ 2 * α * Fμ * FZ ^ 2)) ∧
    3 / 5 * Ke⁻¹ = μ * α ^ 2 * FZ⁻¹ ^ 2 ∧
    1 / c ^ 2 = 5 * Real.pi / 12 * α ^ 8 * (Fμ / FZ) ^ 2 := by
  intro KZ μ Z c ε Ke
  have hKZ : 0 < KZ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    pullback_identities Real.pi KZ α Fμ FZ Real.pi_pos hKZ hα hFμ hFZ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8 KZ_sq, h9 rfl KZ_sq⟩

theorem return_ratio_zero {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate) :
    1 / (Real.pi * Real.sqrt (12 * Real.pi / 5) ^ 2 * P.z) = 16 / Real.sqrt (12 * Real.pi / 5) := by
  rw [P.z_eq h𝒲, KZ_sq]
  have hπ := Real.pi_pos
  have hs : Real.sqrt (5 / (12 * Real.pi)) = (Real.sqrt (12 * Real.pi / 5))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hK : 0 < Real.sqrt (12 * Real.pi / 5) := Real.sqrt_pos.2 (by positivity)
  rw [hs]
  have hsq := KZ_sq
  generalize Real.sqrt (12 * Real.pi / 5) = s at hK hsq ⊢
  have hs0 : s ≠ 0 := hK.ne'
  rw [div_eq_div_iff (by positivity) hs0]
  rw [← hsq]; field_simp

/-- Thm 10.15 at the derived normalizations: `four_readings` and `primitive_storage` with
`K_Z = √(12π/5)` (rows 5542, 2712) and `α_prim = 1/(16πK_Z)` (row 3789), both discharged. -/
theorem four_readings_chain (α Fμ FZ FL : ℝ) (hα : 0 < α) (hFμ : 0 < Fμ) (hFZ : 0 < FZ)
    (hFL : FL ≠ 0) :
    let KZ := Real.sqrt (12 * Real.pi / 5)
    let αp := 1 / (16 * Real.pi * KZ)
    let μ := Real.pi * α ^ 3 * Fμ
    let Z := KZ / α * FZ
    let c := Z / μ
    let ε := μ / Z ^ 2
    let Ke := Z ^ 2 / (4 * Real.pi * μ)
    let Y := Z⁻¹
    let Y0 := αp / KZ
    let Glong := Real.pi * α ^ 5 * Fμ * FL
    let G := 12 * Real.pi / 5 * ε
    G = 3 / 5 * Ke⁻¹ ∧ G = Real.pi * α ^ 5 * Fμ / FZ ^ 2 ∧
      G = 1 / 4 * (1 / (4 * Real.pi)) / c * (Y / Y0) ∧ G = μ * α ^ 2 / FZ ^ 2 ∧
      G = Glong / (FZ ^ 2 * FL) := by
  intro KZ αp
  have hKZ : 0 < KZ := Real.sqrt_pos.2 (by positivity)
  exact four_readings KZ α αp Fμ FZ FL hKZ hα hFμ hFZ hFL KZ_sq
    (by simp only [αp]; have := Real.pi_pos; field_simp)

theorem primitive_storage_chain :
    let KZ := Real.sqrt (12 * Real.pi / 5)
    let α := 1 / (16 * Real.pi * KZ)
    let μ0 := Real.pi * α ^ 3
    let Z0 := KZ / α
    let c0 := Z0 / μ0
    let ε0 := μ0 / Z0 ^ 2
    let Ke0 := Z0 ^ 2 / (4 * Real.pi * μ0)
    KZ ^ 2 * ε0 = Real.pi * α ^ 5 ∧ Real.pi * α ^ 5 = 1 / 4 * (1 / (4 * Real.pi)) / c0 := by
  intro KZ
  have hKZ : 0 < KZ := Real.sqrt_pos.2 (by positivity)
  exact ⟨(primitive_storage KZ hKZ KZ_sq).1, (primitive_storage KZ hKZ KZ_sq).2.1⟩

end QEG.PaperIII
