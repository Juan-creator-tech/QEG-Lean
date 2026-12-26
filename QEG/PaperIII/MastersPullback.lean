module

public import QEG.PaperIII.CubeCochain
public import QEG.Unification.Chain.PhaseFast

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

end QEG.PaperIII
