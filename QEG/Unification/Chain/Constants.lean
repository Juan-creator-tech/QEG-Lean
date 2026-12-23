module

public import QEG.Unification.Chain.Einstein

/-!
# The two constants of the joint action (Theorem 5.1)

**Starting point**: the selected density (`Selected`), with its two constants `c ≠ 0` and `z ≠ 0`.

The Newton coefficient and `α` are names of these two constants in the units `c_l`, `ħ`: `c = −s c_l³/(16π G_N)` and `z = −ħ/(16π α)`. The sign `s = ±1` is that of the
history direction; the scalar curvature of the paper is `−s` times the contraction `QEG.Connection.scalar`, so that the action has a plus sign in either convention of signature.

* `joint_action_constants`: the density is `c_l³/(16πG_N) R − ħ/(16πα) f_{μν}f^{μν}`, with no cosmological term;
* `stiffness`: `Z = ħ/(4πα)`; `ratio`: the ratio of the two coefficients is `ħ G_N/(α c_l³)`;
* `alpha_unit`: a change of unit of the response changes `ħ` and the stiffness together, and leaves `α` as it is;
* `einstein_constants`: the Einstein equations in these constants.

Conventions: `einU` is the Einstein tensor of the contraction `QEG.Connection.scalar`, whose sign is opposite to that of `scalarP`; `stressU` is the source `T^{μν}` with that sign. In `lorentz_force` the tensor `Td` is `−T^μ{}_ν`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

/-- the Newton coefficient of a joint density -/
noncomputable def newtonG (s c cl : ℝ) : ℝ := -s * cl ^ 3 / (16 * Real.pi * c)
/-- the phase constant of a joint density -/
noncomputable def alphaPh (z ħ : ℝ) : ℝ := -ħ / (16 * Real.pi * z)
/-- the scalar curvature in the convention of the paper -/
noncomputable def scalarP (s : ℝ) (G : X → M4) (x : X) : ℝ := -s * QEG.Connection.scalar G x
/-- the Hilbert stress of the phase, `T^{μν} = c_l Z (f^{μρ} f_ρ{}^ν + ¼ G^{μν} f²)` for the signature `(+,−,−,−)` -/
noncomputable def stressU (s cl Z : ℝ) (G F : M4) (i j : Fin 4) : ℝ := s * cl * Z * ((G⁻¹ * F * G⁻¹ * F * G⁻¹) i j + 1 / 4 * ffG G⁻¹ F * G⁻¹ i j)

variable {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ cl ħ : ℝ}

theorem newton_coeff (hs : s ^ 2 = 1) (hc : c ≠ 0) (hcl : cl ≠ 0) : newtonG s c cl ≠ 0 ∧ cl ^ 3 / (16 * Real.pi * newtonG s c cl) = -s * c := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hp := Real.pi_ne_zero
  refine ⟨by unfold newtonG; exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hs0) (pow_ne_zero 3 hcl)) (mul_ne_zero (mul_ne_zero (by norm_num) hp) hc), ?_⟩
  unfold newtonG
  field_simp
  linear_combination hs

theorem alpha_coeff (hz : z ≠ 0) (hħ : ħ ≠ 0) : alphaPh z ħ ≠ 0 ∧ ħ / (16 * Real.pi * alphaPh z ħ) = -z := by
  have hp := Real.pi_ne_zero
  refine ⟨by unfold alphaPh; exact div_ne_zero (neg_ne_zero.2 hħ) (mul_ne_zero (mul_ne_zero (by norm_num) hp) hz), ?_⟩
  unfold alphaPh; field_simp

/-- **The joint action in the constants of the paper**, equation (5.1). -/
theorem joint_action_constants (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hc : c ≠ 0) (hz : z ≠ 0) (hcl : cl ≠ 0) (hħ : ħ ≠ 0) {G : X → M4} (hG : SheetField s G)
    (a : Fin 4 → X → ℝ) (x : X) : 𝓛 (jpt N G a x) * Real.sqrt |(G x).det| =
      (cl ^ 3 / (16 * Real.pi * newtonG s c cl) * scalarP s G x - ħ / (16 * Real.pi * alphaPh z ħ) * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x := by
  rw [h G a hG x, (newton_coeff hs hc hcl).2, (alpha_coeff hz hħ).2, scalarP]
  linear_combination (-(c * QEG.Connection.scalar G x * Real.sqrt |(G x).det|)) * hs

/-- the stiffness of the phase -/
theorem stiffness (hz : z ≠ 0) (hħ : ħ ≠ 0) : -4 * z = ħ / (4 * Real.pi * alphaPh z ħ) := by
  have hp := Real.pi_ne_zero
  unfold alphaPh; field_simp; norm_num

/-- the ratio of the two coefficients is the Planck area over `α` -/
theorem ratio (hs : s ^ 2 = 1) (hc : c ≠ 0) (hz : z ≠ 0) (hcl : cl ≠ 0) (hħ : ħ ≠ 0) :
    ħ / (16 * Real.pi * alphaPh z ħ) / (cl ^ 3 / (16 * Real.pi * newtonG s c cl)) = ħ * newtonG s c cl / (alphaPh z ħ * cl ^ 3) := by
  have h1 := (newton_coeff hs hc hcl).1
  have h2 := (alpha_coeff hz hħ).1
  have hp := Real.pi_ne_zero
  field_simp

/-- **A change of unit of the response** multiplies every coefficient by the same factor, `ħ` included, and leaves `α` as it is: one modulus. -/
theorem alpha_unit (h : Selected 𝓛 s c z θ) {u : ℝ} (hu : u ≠ 0) :
    Selected (fun p => u * 𝓛 p) s (u * c) (u * z) (u * θ) ∧ alphaPh (u * z) (u * ħ) = alphaPh z ħ := by
  refine ⟨fun G a hG x => ?_, ?_⟩
  · rw [mul_assoc, h G a hG x]; ring
  · unfold alphaPh
    rw [show -(u * ħ) = u * -ħ by ring, show 16 * Real.pi * (u * z) = u * (16 * Real.pi * z) by ring, mul_div_mul_left _ _ hu]

/-- **The Einstein equations with the phase stress as source**, `R^{μν} − ½ G^{μν}R = (8πG_N/c_l⁴) T^{μν}`: the metric is stationary for the joint action exactly when they hold. -/
theorem einstein_constants (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hc : c ≠ 0) (hcl : cl ≠ 0) {G : X → M4} (hG : SheetField s G)
    {a : Fin 4 → X → ℝ} (ha : ∀ ν, ContDiff ℝ 2 (a ν)) :
    (∀ δ : X → M4, (∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun x => δ x i j) → (∀ x, (δ x)ᵀ = δ x) → HasCompactSupport δ → deriv (totalVar 𝓛 G δ a) 0 = 0) ↔
      ∀ x i j, einU G x i j = 8 * Real.pi * newtonG s c cl / cl ^ 4 * stressU s cl (-4 * z) (G x) (fMat a x) i j := by
  rw [einstein_iff h hs hG ha]
  have hp := Real.pi_ne_zero
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hr : ∀ x, Real.sqrt |(G x).det| ≠ 0 := fun x => (Real.sqrt_pos.2 (abs_pos.2 ((hG.sheet x).det_ne hs))).ne'
  have hk : 8 * Real.pi * newtonG s c cl / cl ^ 4 * (s * cl * (-4 * z)) = 2 * z / c := by
    unfold newtonG; field_simp; linear_combination (32 * z) * hs
  have e : ∀ x i j, c * (Real.sqrt |(G x).det| * einU G x i j) = phaseSource (-4 * z) (G x) (fMat a x) (i, j) ↔
      einU G x i j = 8 * Real.pi * newtonG s c cl / cl ^ 4 * stressU s cl (-4 * z) (G x) (fMat a x) i j := fun x i j => by
    rw [phaseSource_symm _ (hG.sheet x).symm (fMat_antisymm a x)]
    have h1 : 8 * Real.pi * newtonG s c cl / cl ^ 4 * stressU s cl (-4 * z) (G x) (fMat a x) i j =
        2 * z / c * (((G x)⁻¹ * fMat a x * (G x)⁻¹ * fMat a x * (G x)⁻¹) i j + 1 / 4 * ffG (G x)⁻¹ (fMat a x) * (G x)⁻¹ i j) := by
      rw [← hk]; unfold stressU; ring
    rw [h1]
    unfold phaseSource
    set B := ((G x)⁻¹ * fMat a x * (G x)⁻¹ * fMat a x * (G x)⁻¹) i j + 1 / 4 * ffG (G x)⁻¹ (fMat a x) * (G x)⁻¹ i j
    have h2 := hr x
    constructor
    · intro h3
      have h4 : Real.sqrt |(G x).det| * (c * einU G x i j) = Real.sqrt |(G x).det| * (2 * z * B) := by linear_combination h3
      have h5 := mul_left_cancel₀ h2 h4
      field_simp; linarith
    · intro h3
      rw [h3]; field_simp; ring
  exact ⟨fun h1 x i j => (e x i j).1 (h1 x (i, j)), fun h1 x b => (e x b.1 b.2).2 (h1 x b.1 b.2)⟩

/-- **The phase sector is read**: the response of the carrier changes at first order along some variation of the connection. Then its constant is not zero. -/
theorem phase_read (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {G : X → M4} (hG : SheetField s G) {a φ : Fin 4 → X → ℝ} (ha : ∀ ν, ContDiff ℝ 2 (a ν))
    (hφ : ∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) (hφc : ∀ ν, HasCompactSupport (φ ν)) (hne : deriv (phaseVar 𝓛 G (fun _ _ => 0) a φ) 0 ≠ 0) : z ≠ 0 := by
  rintro rfl
  refine hne ((maxwell_iff h hs hG ha fun _ => continuous_const).2 (fun ν x => ?_) φ hφ hφc)
  simp only [fdens_const, ← Finset.mul_sum]; ring

end QEG.Unification.Chain
