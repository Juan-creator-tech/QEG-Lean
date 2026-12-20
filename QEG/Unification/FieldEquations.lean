module

public import QEG.Unification.StressCovariant
public import QEG.Unification.LinearizedEinstein
public import QEG.Unification.PhaseStressField

/-!
# The field equations of the joint action (Theorems 5.1 and 6.1 (ii))

* `onshell_lorentz_force`, `action_lorentz_force`: on Maxwell's equations with a current, on a
  general Lorentzian metric, the covariant divergence of the phase stress `c Z_ph 𝔗`, with
  `Z_ph = ħ/(4πα)`, is the Lorentz force density `c ħ 𝔧^ρ f_{νρ}` (Theorem 6.1 (ii)); the second
  form takes Maxwell's equations as the Euler–Lagrange equations of the phase action.
* `phaseSource`, `Dph_eq_source`: the coefficient of `δ_{ρσ}` in the first variation of the phase
  action is the phase stress density.
* `einstein_phase_source`: about the flat background, the metric perturbation is stationary for the
  Fierz–Pauli action plus the linear coupling of the phase action exactly when the linearized
  Einstein equations with the phase stress as source hold (Theorem 5.1).
-/

@[expose] public section

namespace QEG.Unification

open MeasureTheory Matrix QEG.PaperII QEG.Unification.FP

local notation "X" => (Fin 4 → ℝ)
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

section LorentzForce

variable {g : X → Fin 4 → Fin 4 → ℝ} (hg : LorentzField g) {a : Fin 4 → X → ℝ}
  (ha : ∀ ν, ContDiff ℝ 2 (a ν))

include hg ha in
/-- **The phase stress on Maxwell's equations** (Theorem 6.1 (ii)). If the phase field satisfies
Maxwell's equations with current density `𝔧`, `∂_μ 𝔣^{μν} = 4πα 𝔧^ν`, on the Lorentzian metric `g`,
the covariant divergence of the phase stress `c Z_ph 𝔗^μ_ν`, `Z_ph = ħ/(4πα)`, is the Lorentz force
density `c ħ 𝔧^ρ f_{νρ}`. -/
theorem onshell_lorentz_force {ħ α c : ℝ} (hα : α ≠ 0) (𝔧 : Fin 4 → X → ℝ)
    (hmax : ∀ ν x, ∑ μ, dd (fd g a μ ν) μ x = 4 * Real.pi * α * 𝔧 ν x) (x : X) (ν : Fin 4) :
    c * (ħ / (4 * Real.pi * α)) * (∑ μ, dd (Td g a μ ν) μ x -
        ∑ μ, ∑ l, chris (invMet g x) (dgAt g x) l μ ν * Td g a μ l x) =
      c * ħ * ∑ ρ, 𝔧 ρ x * curv a ν ρ x := by
  rw [stress_covariant_divergence hg ha x ν]
  simp_rw [hmax]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

include hg ha in
/-- **The Lorentz force from the action** (Theorem 6.1 (ii)). If the phase field is stationary for
the phase action `-(1/4) ∫ √|g| f·f - ∫ 4πα 𝔧·a` on the metric `g` (Maxwell's equations as
Euler–Lagrange equations, `curved_maxwell_iff`), the covariant divergence of the phase stress
`c Z_ph 𝔗` is the Lorentz force density `c ħ 𝔧^ρ f_{νρ}`. -/
theorem action_lorentz_force {ħ α c : ℝ} (hα : α ≠ 0) (𝔧 : Fin 4 → X → ℝ)
    (hs : ContDiff ℝ 1 (sqrtDet g)) (hWc : ∀ μ ν, ContDiff ℝ 1 (fun y => invMet g y μ ν))
    (h𝔧 : ∀ ν, Continuous (𝔧 ν))
    (hEL : ∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) →
      deriv (vDeltaS (curvedC (sqrtDet g) (fun i j y => invMet g y i j))
        (fun ν y => 4 * Real.pi * α * 𝔧 ν y) a φ) 0 = 0) (x : X) (ν : Fin 4) :
    c * (ħ / (4 * Real.pi * α)) * (∑ μ, dd (Td g a μ ν) μ x -
        ∑ μ, ∑ l, chris (invMet g x) (dgAt g x) l μ ν * Td g a μ l x) =
      c * ħ * ∑ ρ, 𝔧 ρ x * curv a ν ρ x := by
  have hmax := (curved_maxwell_iff hs hWc (fun μ ν y => hg.inv_symm y μ ν) ha
    (fun ν => (continuous_const.mul (h𝔧 ν)))).mp hEL
  exact onshell_lorentz_force hg ha hα 𝔧 (fun ν y => hmax ν y) x ν

end LorentzForce

/-- The phase stress density as source of the metric: the coefficient of `δ_{ρσ}` in the first
variation of the phase action `∫ -(Z/4) f·f √|G|`. -/
noncomputable def phaseSource (Z : ℝ) (G F : M4) (b : Fin 4 × Fin 4) : ℝ :=
  -(Z / 2) * Real.sqrt |G.det| *
    ((G⁻¹ * F * G⁻¹ * F * G⁻¹) b.2 b.1 + (1 / 4) * ffG G⁻¹ F * G⁻¹ b.2 b.1)

theorem trace_mul_sum (P Q : M4) : trace (P * Q) = ∑ i, ∑ j, P i j * Q j i := by
  simp [trace, Matrix.mul_apply]

/-- The pointwise first variation of the phase density is `∑ δ_b T_b`. -/
theorem Dph_eq_source (Z : ℝ) (G δ F : M4) :
    Dph Z G δ F = ∑ b : Fin 4 × Fin 4, δ b.1 b.2 * phaseSource Z G F b := by
  rw [Fintype.sum_prod_type]
  simp only [Dph, Dph', phaseSource]
  rw [trace_mul_sum δ, trace_mul_sum G⁻¹ δ, Finset.sum_comm (f := fun i j => G⁻¹ i j * δ j i)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The flat background `diag(-1, 1, 1, 1)` of the Fierz–Pauli action. -/
noncomputable def flatG : M4 := Matrix.diagonal η

theorem flatG_det : flatG.det = -1 := by
  simp [flatG, Matrix.det_diagonal, η]

/-- **Einstein's equations with the phase stress as source** (Theorem 5.1, about the flat
background). For a phase curvature `f`:
(i) the first variation of the phase action along a metric perturbation `δ` is `∫ ∑ δ_b T_b`, with
`T = phaseSource` the phase stress density;
(ii) a metric perturbation `h` is stationary for the Fierz–Pauli action plus this linear coupling
with any coupling constant `κc` (the universal coupling of Theorem 6.1 (i)),
`L[h] = Bfp(∂h, ∂h) + κc ∑ T_b h_b`, exactly when the linearized Einstein equations with the phase
stress as source hold, `2 η_μ η_ν G¹_{μν} = κc T_{μν}`. -/
theorem einstein_phase_source (Z κc : ℝ) {f : X → M4} (hf : Continuous f)
    (hfa : ∀ x, (f x)ᵀ = -f x) {h : Fin 4 × Fin 4 → X → ℝ} (hh : ∀ b, ContDiff ℝ 2 (h b))
    (hsym : ∀ μ ν, h (ν, μ) = h (μ, ν)) :
    (∀ δ : X → M4, Continuous δ → (∀ x, (δ x)ᵀ = δ x) → HasCompactSupport δ →
      HasDerivAt (phaseDeltaS Z (fun _ => flatG) δ f)
        (∫ x, ∑ b : Fin 4 × Fin 4, δ x b.1 b.2 * phaseSource Z flatG (f x) b) 0) ∧
    ((∀ φ : Fin 4 × Fin 4 → X → ℝ, (∀ b, ContDiff ℝ (⊤ : ℕ∞) (φ b)) →
        (∀ b, HasCompactSupport (φ b)) →
        deriv (qDeltaS Cfp (fun b x => -(κc * phaseSource Z flatG (f x) b)) h φ) 0 = 0) ↔
      ∀ μ ν x, 2 * η μ * η ν * G1 (D2 h x) μ ν = κc * phaseSource Z flatG (f x) (μ, ν)) := by
  refine ⟨fun δ hδ hδs hδc => ?_, ?_⟩
  · have hu : IsUnit flatG.det := by rw [flatG_det]; exact isUnit_one.neg
    have hs : flatGᵀ = flatG := by simp [flatG]
    have := phase_field_variation Z continuous_const (fun _ => hu) (fun _ => hs) hδ hδs hδc hf hfa
    simpa only [Dph_eq_source] using this
  · have hJ : ∀ b, Continuous (fun x => -(κc * phaseSource Z flatG (f x) b)) := by
      intro b
      unfold phaseSource ffG
      fun_prop
    rw [linearized_einstein_iff hh hsym hJ]
    constructor
    · intro H μ ν x; have := H μ ν x; linarith
    · intro H μ ν x; have := H μ ν x; linarith

/-- The mixed phase stress at a point, `𝔗 = s W F Wᵀ Fᵀ - (1/4) s Φ(W, F) 𝟙`. -/
noncomputable def TdM (s : ℝ) (W F : M4) : M4 :=
  s • (W * F * Wᵀ * Fᵀ) - ((1 / 4) * s * ffG W F) • (1 : M4)

/-- The field stress `Td` of `PhaseStressCurved` is `TdM` at each point. -/
theorem Td_eq_TdM (g : X → Fin 4 → Fin 4 → ℝ) (a : Fin 4 → X → ℝ) (y : X) (μ ν : Fin 4) :
    Td g a μ ν y = TdM (sqrtDet g y) (Matrix.of fun i j => invMet g y i j)
      (Matrix.of fun i j => curv a i j y) μ ν := by
  simp only [Td, Qd, fd, fdens, TdM, ffG, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four]
  split_ifs <;> ring

/-- **The Hilbert source is the phase stress** (Theorem 6.1 (ii)). For a symmetric metric `G` and
an antisymmetric curvature `F`, the coefficient of `δ_{ρσ}` in the first variation of the phase
action is `(Z/2)` times the mixed phase stress `𝔗` with its lower index raised by `G⁻¹`: the
source of the metric equation and the tensor whose covariant divergence is the Lorentz force
density are one tensor. -/
theorem hilbert_source_eq_stress (Z : ℝ) (G F : M4) (hG : Gᵀ = G) (hF : Fᵀ = -F)
    (b : Fin 4 × Fin 4) :
    phaseSource Z G F b = (Z / 2) * (TdM (Real.sqrt |G.det|) G⁻¹ F * G⁻¹) b.2 b.1 := by
  have hW : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG]
  simp only [phaseSource, TdM, hW, hF, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul]
  ring

end QEG.Unification
