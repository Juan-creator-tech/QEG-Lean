module

public import Mathlib

/-!
# Paper IV, Supplement: the electron ground closure

* `envelope` (Supp. Prop. `prop:qegelectronnonuniqueness`): along a stationary family the derivative
  of the energy is the boundary datum `B₁`;
* `pair_invariant`, `pair_counts` (Supp. Thm. `thm:qegelectronsecondmoment`(ii)): a
  permutation-invariant function of ordered incidence pairs is `x e_Δ + y e_{Δᶜ}`; `18` diagonal and
  `306` off-diagonal pairs;
* `second_coefficient`, `electron_envelope` ((iii)): `c_{e,2} = 2c_{e,1}² = 1/(162π²)` and
  `D_e = 1 + α/(18π) + α²/(162π²)`;
* `shape_factor`, `coulomb_fraction`, `incidence_sum`, `excluded_readings` (Supp. Prop.
  `prop:qegelectronorderzero`): `3R⁻⁵∫₀^R r⁴ = 3/5 = 1/10 + 1/2`, the eighteen incidences of weight
  `1/5` give `18/5`, and the excluded readings give `12/5`, `18/25`, `3`, `9/5`, `27/5`;
* `action_relation` (Supp. Cor. `cor:qegelectronsecondnumeric`): `μq_*/ε = (4πα μ³c³ħ)^{1/2}`.
-/

@[expose] public section
namespace QEG.PaperIV.ElectronSector
open Real

/-- **The first-order coefficient is a boundary datum** (Supp. Prop.
`prop:qegelectronnonuniqueness`): if `E` is differentiable at `(0, Φ₀)` with zero derivative along
the field (stationarity) and derivative `B₁` along `α`, then along any differentiable stationary
family `Φ_α` through `Φ₀` the energy has derivative `B₁` at `α = 0`. -/
theorem envelope {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (E : ℝ × F → ℝ)
    (L : ℝ × F →L[ℝ] ℝ) (Φ : ℝ → F) (v : F) (B₁ : ℝ) (hE : HasFDerivAt E L (0, Φ 0))
    (hstat : ∀ w : F, L (0, w) = 0) (hα : L (1, 0) = B₁) (hΦ : HasDerivAt Φ v 0) :
    HasDerivAt (fun α => E (α, Φ α)) B₁ 0 := by
  have hp : HasDerivAt (fun α : ℝ => (α, Φ α)) ((1 : ℝ), v) 0 :=
    (hasDerivAt_id 0).prodMk hΦ
  have h := hE.comp_hasDerivAt (0:ℝ) hp
  have e : ((1 : ℝ), v) = (1, 0) + (0, v) := by simp
  rw [e, map_add, hstat, hα, add_zero] at h
  exact h

/-- **The ordered incidence pairs form two orbits** (Supp. Thm. `thm:qegelectronsecondmoment`(ii)):
a function on ordered pairs of the eighteen incidences invariant under all permutations depends only
on whether the pair is diagonal, so the invariant pair space is spanned by `e_Δ` and `e_{Δᶜ}`. -/
theorem pair_invariant {n : ℕ} (f : Fin n × Fin n → ℝ)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) a b, f (σ a, σ b) = f (a, b)) :
    ∃ x y : ℝ, ∀ a b, f (a, b) = if a = b then x else y := by
  by_cases hn : n ≤ 1
  · refine ⟨if h : 0 < n then f (⟨0, h⟩, ⟨0, h⟩) else 0, 0, fun a b => ?_⟩
    have ha := a.2; have hb := b.2
    have : a = b := Fin.ext (by omega)
    subst this
    have h0 : 0 < n := by omega
    have : a = ⟨0, h0⟩ := Fin.ext (by omega)
    simp [this, h0]
  · push Not at hn
    let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    refine ⟨f (i0, i0), f (i0, i1), fun a b => ?_⟩
    split_ifs with h
    · subst h
      have := hf (Equiv.swap i0 a) i0 i0
      simpa using this
    · -- choose a permutation sending i0 ↦ a and i1 ↦ b
      obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin n), σ i0 = a ∧ σ i1 = b := by
        let τ := Equiv.swap i0 a
        have hb : τ.symm b ≠ i0 := by
          intro hc; apply h
          have hb' : b = τ i0 := by rw [← hc, Equiv.apply_symm_apply]
          rw [hb']; simp [τ]
        refine ⟨τ * Equiv.swap i1 (τ.symm b), ?_, ?_⟩
        · simp only [Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hb)]; simp [τ]
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; simp [τ]
      rw [← h0, ← h1, hf]

theorem pair_counts :
    (Finset.univ : Finset (Fin 18)).diag.card = 18 ∧
      (Finset.univ : Finset (Fin 18)).offDiag.card = 306 := by
  simp [Finset.diag_card, Finset.offDiag_card]

/-- **Second-order electron coefficients** (Supp. Thm. `thm:qegelectronsecondmoment`(iii)): with
the one-event dilution `c_{e,1} = 1/(18π)` and two invariant pair modes, each with one unit return,
`c_{e,2} = 2c_{e,1}² = 1/(162π²)`, and the energy envelope
`E₀(1 + c_{e,1}α) + α²·2c_{e,1}²E₀ = E₀(1 + α/(18π) + α²/(162π²))`. -/
theorem second_coefficient : 2 * (1 / (18 * π)) ^ 2 = 1 / (162 * π ^ 2) := by
  have := pi_pos.ne'; field_simp; ring

theorem electron_envelope (E₀ α : ℝ) :
    E₀ * (1 + 1 / (18 * π) * α) + α ^ 2 * (2 * (1 / (18 * π)) ^ 2 * E₀) =
      E₀ * (1 + α / (18 * π) + α ^ 2 / (162 * π ^ 2)) := by
  have := pi_pos.ne'; field_simp; ring

/-- **Order-zero energy of the ground closure** (Supp. Prop. `prop:qegelectronorderzero`): the
shape factor of the uniformly filled closure is `3R⁻⁵∫₀^R r⁴ dr = 3/5`, which is also the Coulomb
fraction `1/10 + 1/2` of the uniformly filled ball; by isotropy each of the three filling directions
carries `1/5`, and the eighteen incidences give `Σ 1/5 = 3/5·6 = 18/5`. -/
theorem shape_factor {R : ℝ} (hR : 0 < R) : 3 * R⁻¹ ^ 5 * ∫ r in (0:ℝ)..R, r ^ 4 = 3 / 5 := by
  rw [integral_pow]; field_simp; ring

theorem coulomb_fraction : (1 / 10 : ℝ) + 1 / 2 = 3 / 5 := by norm_num

theorem incidence_sum : ∑ _a : Fin 18, (1 / 5 : ℝ) = 18 / 5 ∧ (3 / 5 : ℝ) * 6 = 18 / 5 := by
  constructor <;> norm_num [Finset.sum_const]

/-- **Excluded readings** (Supp. Prop. `prop:qegelectronorderzero`, Remark
`rem:electronalternativesize`): the symmetric incidence space (`12` incidences) gives `12/5`, a storage
moment on the embedding factor as well gives `18/25`, a surface filling gives `3`, and one or three
transverse channels give `9/5` and `27/5`; all differ from `18/5`. -/
theorem excluded_readings :
    (12 / 5 : ℝ) ≠ 18 / 5 ∧ (18 / 25 : ℝ) ≠ 18 / 5 ∧ 18 * (1 / 2) / 3 ≠ (18 / 5 : ℝ) ∧
      (9 / 5 : ℝ) ≠ 18 / 5 ∧ (27 / 5 : ℝ) ≠ 18 / 5 := by norm_num

/-- **Electron–action relation** (Supp. Cor. `cor:qegelectronsecondnumeric`): with the unit charge
`q_*² = 4παħc_V`, `c_V = εc`, and the vacuum chart `εμc² = 1`, the order-zero energy `μq_*/ε` equals
`(4πα μ³c³ħ)^{1/2}`. -/
theorem action_relation {μ c ε ħ α q : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hħ : 0 < ħ) (hα : 0 < α)
    (hε : ε * μ * c ^ 2 = 1) (hq : 0 < q) (hq2 : q ^ 2 = 4 * π * α * ħ * c * ε) :
    μ * q / ε = Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3 * ħ) := by
  have hεpos : 0 < ε := by
    have : 0 < μ * c ^ 2 := by positivity
    nlinarith [mul_pos this this]
  have hlhs : 0 ≤ μ * q / ε := by positivity
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) hlhs]
  have hε' : ε = 1 / (μ * c ^ 2) := by field_simp; linarith
  have : (μ * q / ε) * (μ * q / ε) = μ ^ 2 * q ^ 2 / ε ^ 2 := by ring
  rw [this, hq2, hε']; field_simp

end QEG.PaperIV.ElectronSector
