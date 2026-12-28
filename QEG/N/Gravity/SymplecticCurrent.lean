module

public import QEG.Unification.LinearizedEinstein
public import QEG.Unification.PhaseStressCurved

@[expose] public section

/-!
# Quantum gravity, tanda 2: the symplectic current of a quadratic field theory

For a quadratic action `½ ∑ C_{aρ bσ} ∂_ρ u_a ∂_σ u_b` with symmetric coefficients
(`C_{aρ bσ} = C_{bσ aρ}`; the Fierz–Pauli coefficients `Cfp` are of this form), the
Euler–Lagrange operator is `E(w)_a = ∑ C_{aρ bσ} ∂_ρ ∂_σ w_b` and the symplectic current of
two solutions is `ω^ρ(u, v) = ∑ C_{aρ bσ} (u_a ∂_σ v_b - v_a ∂_σ u_b)`.

* `symplectic_divergence`: `∂_ρ ω^ρ(u, v) = ∑_a (u_a E(v)_a - v_a E(u)_a)` for fields of
  class `C²`. 
* `symplectic_conserved`: on solutions the current is divergence free, so the symplectic
  form `∫_Σ ω` is independent of the Cauchy surface (Stokes).
* `cfp_symm`, `fp_symplectic_conserved`: the statement for the Fierz–Pauli action, whose
  solutions are the linearized Einstein fields.
-/

namespace QEG.N.Gravity

open QEG.PaperII QEG.Unification QEG.Unification.FP

local notation "X" => (Fin 4 → ℝ)

variable {ι : Type*} [Fintype ι]

/-- The Euler–Lagrange operator of the quadratic action. -/
noncomputable def EL (C : ι → Fin 4 → ι → Fin 4 → ℝ) (w : ι → X → ℝ) (a : ι) (x : X) : ℝ :=
  ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * dd (fun y => dd (w b) σ y) ρ x

/-- The symplectic current of two field configurations. -/
noncomputable def omega (C : ι → Fin 4 → ι → Fin 4 → ℝ) (u v : ι → X → ℝ) (ρ : Fin 4)
    (x : X) : ℝ :=
  ∑ a, ∑ b, ∑ σ, C a ρ b σ * (u a x * dd (v b) σ x - v a x * dd (u b) σ x)

/-- Exchange of the two index pairs in a fourfold sum. -/
theorem swap_pairs (F : ι → Fin 4 → ι → Fin 4 → ℝ) :
    ∑ ρ, ∑ a, ∑ b, ∑ σ, F a ρ b σ = ∑ ρ, ∑ a, ∑ b, ∑ σ, F b σ a ρ := by
  have key : ∀ G : ι → Fin 4 → ι → Fin 4 → ℝ,
      ∑ ρ, ∑ a, ∑ b, ∑ σ, G a ρ b σ = ∑ p : ι × Fin 4, ∑ q : ι × Fin 4, G p.1 p.2 q.1 q.2 := by
    intro G
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [key, key, Finset.sum_comm]

theorem symplectic_divergence (C : ι → Fin 4 → ι → Fin 4 → ℝ)
    (hC : ∀ a ρ b σ, C a ρ b σ = C b σ a ρ) {u v : ι → X → ℝ}
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (hv : ∀ a, ContDiff ℝ 2 (v a)) (x : X) :
    ∑ ρ, dd (omega C u v ρ) ρ x = ∑ a, (u a x * EL C v a x - v a x * EL C u a x) := by
  have du : ∀ a, Differentiable ℝ (u a) := fun a => (hu a).differentiable (by norm_num)
  have dv : ∀ a, Differentiable ℝ (v a) := fun a => (hv a).differentiable (by norm_num)
  have ddu : ∀ b σ, Differentiable ℝ (fun y => dd (u b) σ y) := fun b σ => dd_differentiable (hu b) σ
  have ddv : ∀ b σ, Differentiable ℝ (fun y => dd (v b) σ y) := fun b σ => dd_differentiable (hv b) σ
  -- pointwise derivative of one summand
  have term : ∀ ρ a b σ, dd (fun y => C a ρ b σ * (u a y * dd (v b) σ y - v a y * dd (u b) σ y)) ρ x =
      C a ρ b σ * (dd (u a) ρ x * dd (v b) σ x + u a x * dd (fun y => dd (v b) σ y) ρ x
        - (dd (v a) ρ x * dd (u b) σ x + v a x * dd (fun y => dd (u b) σ y) ρ x)) := by
    intro ρ a b σ
    rw [dd_cmul (u := fun y => u a y * dd (v b) σ y - v a y * dd (u b) σ y) _
        (((du a x).mul (ddv b σ x)).sub ((dv a x).mul (ddu b σ x))),
      dd_sub (u := fun y => u a y * dd (v b) σ y) (v := fun y => v a y * dd (u b) σ y)
        ((du a x).mul (ddv b σ x)) ((dv a x).mul (ddu b σ x)),
      dd_mul (u := u a) (v := fun y => dd (v b) σ y) (du a x) (ddv b σ x),
      dd_mul (u := v a) (v := fun y => dd (u b) σ y) (dv a x) (ddu b σ x)]
    ring
  have diffS : ∀ ρ a b σ, DifferentiableAt ℝ
      (fun y => C a ρ b σ * (u a y * dd (v b) σ y - v a y * dd (u b) σ y)) x := fun ρ a b σ =>
    (((du a x).mul (ddv b σ x)).sub ((dv a x).mul (ddu b σ x))).const_mul _
  have hdiv : ∀ ρ, dd (omega C u v ρ) ρ x = ∑ a, ∑ b, ∑ σ,
      C a ρ b σ * (dd (u a) ρ x * dd (v b) σ x + u a x * dd (fun y => dd (v b) σ y) ρ x
        - (dd (v a) ρ x * dd (u b) σ x + v a x * dd (fun y => dd (u b) σ y) ρ x)) := by
    intro ρ
    unfold omega
    rw [dd_sum (fun a y => ∑ b, ∑ σ, C a ρ b σ * (u a y * dd (v b) σ y - v a y * dd (u b) σ y))
      (fun a => DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun σ _ => diffS ρ a b σ)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dd_sum (fun b y => ∑ σ, C a ρ b σ * (u a y * dd (v b) σ y - v a y * dd (u b) σ y))
      (fun b => DifferentiableAt.fun_sum fun σ _ => diffS ρ a b σ)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dd_sum (fun σ y => C a ρ b σ * (u a y * dd (v b) σ y - v a y * dd (u b) σ y))
      (fun σ => diffS ρ a b σ)]
    exact Finset.sum_congr rfl fun σ _ => term ρ a b σ
  simp_rw [hdiv]
  -- the first-derivative terms cancel by the symmetry of `C`
  have hcancel : ∑ ρ, ∑ a, ∑ b, ∑ σ, C a ρ b σ * (dd (u a) ρ x * dd (v b) σ x) =
      ∑ ρ, ∑ a, ∑ b, ∑ σ, C a ρ b σ * (dd (v a) ρ x * dd (u b) σ x) := by
    rw [swap_pairs (fun a ρ b σ => C a ρ b σ * (dd (v a) ρ x * dd (u b) σ x))]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [hC b σ a ρ]; ring
  have hEv : ∑ ρ, ∑ a, ∑ b, ∑ σ, C a ρ b σ * (u a x * dd (fun y => dd (v b) σ y) ρ x) =
      ∑ a, u a x * EL C v a x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold EL
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hEu : ∑ ρ, ∑ a, ∑ b, ∑ σ, C a ρ b σ * (v a x * dd (fun y => dd (u b) σ y) ρ x) =
      ∑ a, v a x * EL C u a x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold EL
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have split : ∀ ρ a b σ, C a ρ b σ * (dd (u a) ρ x * dd (v b) σ x + u a x * dd (fun y => dd (v b) σ y) ρ x
        - (dd (v a) ρ x * dd (u b) σ x + v a x * dd (fun y => dd (u b) σ y) ρ x)) =
      C a ρ b σ * (dd (u a) ρ x * dd (v b) σ x) + C a ρ b σ * (u a x * dd (fun y => dd (v b) σ y) ρ x)
        - C a ρ b σ * (dd (v a) ρ x * dd (u b) σ x) - C a ρ b σ * (v a x * dd (fun y => dd (u b) σ y) ρ x) :=
    fun _ _ _ _ => by ring
  simp_rw [split, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcancel, hEv, hEu]
  ring

/-- **Conservation of the symplectic current on solutions.** -/
theorem symplectic_conserved (C : ι → Fin 4 → ι → Fin 4 → ℝ)
    (hC : ∀ a ρ b σ, C a ρ b σ = C b σ a ρ) {u v : ι → X → ℝ}
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (hv : ∀ a, ContDiff ℝ 2 (v a))
    (hEu : ∀ a x, EL C u a x = 0) (hEv : ∀ a x, EL C v a x = 0) (x : X) :
    ∑ ρ, dd (omega C u v ρ) ρ x = 0 := by
  rw [symplectic_divergence C hC hu hv x]
  simp [hEu, hEv]

/-- The Fierz–Pauli coefficients are symmetric under exchange of the index pairs. -/
theorem cfp_symm (a : Fin 4 × Fin 4) (ρ : Fin 4) (b : Fin 4 × Fin 4) (σ : Fin 4) :
    Cfp a ρ b σ = Cfp b σ a ρ := by
  unfold Cfp; ring

/-- **The graviton symplectic current is conserved** on solutions of the source-free
Fierz–Pauli (linearized Einstein) equations. -/
theorem fp_symplectic_conserved {u v : Fin 4 × Fin 4 → X → ℝ}
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (hv : ∀ a, ContDiff ℝ 2 (v a))
    (hEu : ∀ a x, EL Cfp u a x = 0) (hEv : ∀ a x, EL Cfp v a x = 0) (x : X) :
    ∑ ρ, dd (omega Cfp u v ρ) ρ x = 0 :=
  symplectic_conserved Cfp cfp_symm hu hv hEu hEv x

end QEG.N.Gravity
