module

public import QEG.PaperIII.ThermalTrace
public import QEG.PaperI.NormalizationComposite

/-!
# Paper III, Section 9 and Supplement S10: the thermal trace chain

* `cone_kinetic` (S10.7, kinetic coefficient from the torsional mode): if the principal form
  `m ω² − μ k²` of the torsional mode has the common cone `ω² = c²k²` as its null set, then `m = μ/c²`;
* `trace_baseline` (S10.7, restriction): the kinetic form `m·1` (one modulus, `newton_hooke_scalars`)
  restricted through a unit vector `b` is `m`;
* `thermal_trace_factor` (Thm 9.2): `F_T = k_T(α)⁻¹/k_T(0)⁻¹ = k_T(0)/k_T(α)` and
  `k_tr = (μ/c²) F_T`;
* `storage_forms` (S10.6 (ii)): `B_Θ B_Θ* = P_Θ`, `D_Θ* D_Θ = ¾ P_Θ`;
* `schur_line_expansion`, `schur_first_derivative` (S10.8): with `P K₀ Q = 0` the exchange term of the
  trace Schur line is `α²⟨β₁, D(α)⁻¹β₁⟩`, so `k_T'(0) = ⟨b, V₁ b⟩`.
-/

@[expose] public section

namespace QEG.PaperIII

open Matrix Filter Asymptotics Topology

theorem cone_kinetic (m μ c : ℝ) (hc : c ≠ 0)
    (hcone : ∀ ω k : ℝ, m * ω ^ 2 - μ * k ^ 2 = 0 ↔ ω ^ 2 = c ^ 2 * k ^ 2) : m = μ / c ^ 2 := by
  have h := (hcone c 1).2 (by ring)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp; linarith

theorem trace_baseline {n : Type*} [Fintype n] [DecidableEq n] (m : ℝ) (b : n → ℝ) (hb : b ⬝ᵥ b = 1) :
    b ⬝ᵥ ((m • (1 : Matrix n n ℝ)) *ᵥ b) = m := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, hb, smul_eq_mul, mul_one]

theorem thermal_trace_factor (μ c k0 kα : ℝ) (h0 : k0 ≠ 0) (hα : kα ≠ 0) :
    kα⁻¹ / k0⁻¹ = k0 / kα ∧ μ / c ^ 2 * (kα⁻¹ / k0⁻¹) = μ / c ^ 2 * (k0 / kα) := by
  have := thermal_trace_ratio k0 kα h0 hα
  exact ⟨this, by rw [this]⟩

theorem storage_forms :
    let b : Fin 3 → ℝ := fun _ => (Real.sqrt 3)⁻¹
    let g : Fin 3 → ℝ := fun _ => 1 / 2
    vecMulVec g g = (3 / 4 : ℝ) • vecMulVec b b := by
  intro b g
  ext i j
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [b, g, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, h3]
  norm_num

/-- S10.8, exact form: on the split `P_Θ ⊕ Q_Θ` with `K(α) = K₀ + αV₁` and `P K₀ Q = 0`, the coupling
is `β(α) = αβ₁`, so the Schur line is `a₀ + αa₁ − α²⟨β₁, D(α)⁻¹β₁⟩`. -/
theorem schur_line_expansion {k : Type*} [Fintype k] [DecidableEq k] (a0 a1 α : ℝ) (β1 : k → ℝ)
    (D : Matrix k k ℝ) :
    (a0 + α * a1) - (α • β1) ⬝ᵥ (D⁻¹ *ᵥ (α • β1)) = a0 + α * a1 - α ^ 2 * (β1 ⬝ᵥ (D⁻¹ *ᵥ β1)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

theorem schur_first_derivative {k : Type*} [Fintype k] [DecidableEq k] (a0 a1 : ℝ) (β1 : k → ℝ)
    (D0 D1 : Matrix k k ℝ) (hD0 : IsUnit D0.det) :
    HasDerivAt (fun α : ℝ => a0 + α * a1 - α ^ 2 * (β1 ⬝ᵥ ((D0 + α • D1)⁻¹ *ᵥ β1))) a1 0 := by
  set f : ℝ → ℝ := fun α => β1 ⬝ᵥ ((D0 + α • D1)⁻¹ *ᵥ β1) with hf
  have hcont : ContinuousAt f 0 := by
    have hinv : ContinuousAt (fun α : ℝ => (D0 + α • D1)⁻¹) 0 := by
      have hA : ContinuousAt (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) (D0 + (0 : ℝ) • D1) := by
        apply continuousAt_matrix_inv
        rw [zero_smul, add_zero]
        exact NormedRing.inverse_continuousAt hD0.unit
      exact ContinuousAt.comp (g := Inv.inv) (f := fun α : ℝ => D0 + α • D1) hA (by fun_prop)
    have hv : ContinuousAt (fun M : Matrix k k ℝ => β1 ⬝ᵥ (M *ᵥ β1)) ((D0 + (0 : ℝ) • D1)⁻¹) := by
      fun_prop
    exact ContinuousAt.comp (g := fun M : Matrix k k ℝ => β1 ⬝ᵥ (M *ᵥ β1))
      (f := fun α : ℝ => (D0 + α • D1)⁻¹) hv hinv
  have hq : HasDerivAt (fun α : ℝ => α ^ 2 * f α) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      smul_eq_mul, mul_zero]
    have h1 : (fun h : ℝ => h * f h) =o[𝓝 0] (fun _ => (1 : ℝ)) := by
      rw [isLittleO_one_iff]
      have : Tendsto (fun h : ℝ => h * f h) (𝓝 0) (𝓝 (0 * f 0)) := (continuousAt_id.mul hcont).tendsto
      rwa [zero_mul] at this
    have h2 := (isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul_isLittleO h1
    refine (h2.congr_left fun h => by ring).trans_isBigO ?_
    simp only [mul_one]; exact isBigO_refl _ _
  have hlin : HasDerivAt (fun α : ℝ => a0 + α * a1) a1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a1).const_add a0
  have := hlin.sub hq
  rw [sub_zero] at this
  exact this

end QEG.PaperIII
