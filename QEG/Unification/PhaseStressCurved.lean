module

public import QEG.Unification.InverseMetric
public import QEG.Unification.StressMetricPart
public import QEG.Unification.CurvedMaxwell

@[expose] public section

/-!
# Covariant conservation of the phase stress on a general metric

For a `C¹` Lorentzian metric `G` with `√(-G) = S`, inverse `W`, a `C²` connection `a`
with `f = curv a`, the field density `𝔣^{μν} = S W^{μρ} W^{νσ} f_{ρσ}` and the mixed stress
density `𝔗^μ{}_ν = 𝔣^{μρ} f_{νρ} - ¼ δ^μ_ν 𝔣^{αβ} f_{αβ}`,

`∂_μ 𝔗^μ{}_ν = (∂_μ 𝔣^{μρ}) f_{νρ} + ½ S ∂_ν G_{αβ} Θ^{αβ}`   (`stress_divergence`).

The last term is the Christoffel term of the covariant divergence of a symmetric tensor
density, so this is `∇_μ T^μ{}_ν = (∇_μ f^{μρ}) f_{νρ}`; on Maxwell's equations the right side
is the Lorentz force density `𝔧^ρ f_{νρ}`, and without a source the stress is conserved
(`stress_conserved`).
-/

namespace QEG.Unification

open QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

theorem dd_sum {ι : Type*} [Fintype ι] (f : ι → X → ℝ) {x : X}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (l : Fin 4) :
    dd (fun y => ∑ i, f i y) l x = ∑ i, dd (f i) l x := by
  unfold dd
  rw [show (fun y => ∑ i, f i y) = ∑ i, f i by funext y; simp, fderiv_sum (fun i _ => hf i)]
  simp

/-- **Bianchi identity** for `f = da`. -/
theorem bianchi {a : Fin 4 → X → ℝ} (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (x : X) (l μ ν : Fin 4) :
    dd (curv a μ ν) l x + dd (curv a ν l) μ x + dd (curv a l μ) ν x = 0 := by
  have hd : ∀ ν μ, DifferentiableAt ℝ (dd (a ν) μ) x := fun ν μ => dd_differentiable (ha ν) μ x
  unfold curv
  simp only [dd_sub (hd _ _) (hd _ _)]
  rw [dd_comm (ha ν) x μ l, dd_comm (ha μ) x ν l, dd_comm (ha l) x ν μ]
  ring

theorem dd_curv_antisymm (a : Fin 4 → X → ℝ) (x : X) (l μ ν : Fin 4) :
    dd (curv a μ ν) l x = - dd (curv a ν μ) l x := by
  have : curv a μ ν = fun y => - curv a ν μ y := by funext y; unfold curv; ring
  rw [this, dd_neg']

section Field

variable {g : X → Fin 4 → Fin 4 → ℝ} (hg : LorentzField g) {a : Fin 4 → X → ℝ}
  (ha : ∀ ν, ContDiff ℝ 2 (a ν))

/-- The field density with the inverse metric and density factor of `g`. -/
noncomputable def fd (g : X → Fin 4 → Fin 4 → ℝ) (a : Fin 4 → X → ℝ) (μ ν : Fin 4) (y : X) : ℝ :=
  fdens (sqrtDet g) (fun i j y => invMet g y i j) a μ ν y

/-- `𝔣^{αβ} f_{αβ}`. -/
noncomputable def Qd (g : X → Fin 4 → Fin 4 → ℝ) (a : Fin 4 → X → ℝ) (y : X) : ℝ :=
  ∑ α, ∑ β, fd g a α β y * curv a α β y

/-- The mixed stress density. -/
noncomputable def Td (g : X → Fin 4 → Fin 4 → ℝ) (a : Fin 4 → X → ℝ) (μ ν : Fin 4) (y : X) : ℝ :=
  ∑ ρ, fd g a μ ρ y * curv a ν ρ y - (1 / 4) * (if μ = ν then 1 else 0) * Qd g a y

include hg ha

omit hg in
theorem diff_curv (μ ν : Fin 4) : Differentiable ℝ (curv a μ ν) := by
  unfold curv
  exact (dd_differentiable (ha ν) μ).sub (dd_differentiable (ha μ) ν)

omit ha in
theorem diff_sqrtDet : Differentiable ℝ (sqrtDet g) := by
  intro x
  have hpos : 0 < - detA (g x) := by linarith [hg.neg x]
  unfold sqrtDet
  exact ((differentiable_detA _).comp x (hg.differentiable x)).neg.sqrt (ne_of_gt hpos)

theorem diff_fd (μ ν : Fin 4) : Differentiable ℝ (fd g a μ ν) := by
  have hs := diff_sqrtDet hg
  have hW := hg.differentiable_invMet
  have hc := diff_curv ha
  unfold fd fdens
  fun_prop

theorem diff_Qd : Differentiable ℝ (Qd g a) := by
  have := diff_fd hg ha
  have := diff_curv ha
  unfold Qd
  fun_prop

/-- Derivative of the field density. -/
theorem dd_fd (x : X) (ν α β : Fin 4) :
    dd (fd g a α β) ν x =
      (∑ ρ, ∑ σ, (dSA (sqrtDet g x) (invMet g x) (dgAt g x ν) * invMet g x α ρ * invMet g x β σ
        + sqrtDet g x * dWA (invMet g x) (dgAt g x ν) α ρ * invMet g x β σ
        + sqrtDet g x * invMet g x α ρ * dWA (invMet g x) (dgAt g x ν) β σ) * curv a ρ σ x)
      + sqrtDet g x * ∑ ρ, ∑ σ, invMet g x α ρ * invMet g x β σ * dd (curv a ρ σ) ν x := by
  have hs := diff_sqrtDet hg
  have hW := hg.differentiable_invMet
  have hc := diff_curv ha
  have hS : dd (sqrtDet g) ν x = dSA (sqrtDet g x) (invMet g x) (dgAt g x ν) := by
    rw [hg.dd_sqrtDet x ν, christoffel_contract (invMet g x) (dgAt g x) (hg.inv_symm x)
      (fun l i j => by unfold dgAt; congr 1; funext y; exact hg.symm y i j) ν]
    rfl
  have hWd : ∀ i k, dd (fun y => invMet g y i k) ν x = dWA (invMet g x) (dgAt g x ν) i k :=
    fun i k => hg.dd_invMet x ν i k
  unfold fd fdens
  rw [dd_mul (hs x) (by fun_prop)]
  rw [dd_sum _ (fun ρ => by fun_prop), Finset.sum_congr rfl (fun ρ _ => dd_sum
    (fun σ y => invMet g y α ρ * invMet g y β σ * curv a ρ σ y) (fun σ => by fun_prop) ν)]
  have hprod : ∀ ρ σ, dd (fun y => invMet g y α ρ * invMet g y β σ * curv a ρ σ y) ν x
      = dWA (invMet g x) (dgAt g x ν) α ρ * invMet g x β σ * curv a ρ σ x
        + invMet g x α ρ * dWA (invMet g x) (dgAt g x ν) β σ * curv a ρ σ x
        + invMet g x α ρ * invMet g x β σ * dd (curv a ρ σ) ν x := by
    intro ρ σ
    rw [dd_mul (by fun_prop) (hc ρ σ x), dd_mul (hW α ρ x) (hW β σ x), hWd, hWd]
    ring
  simp only [hprod, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring

/-- **Divergence of the phase stress density on a general metric.** -/
theorem stress_divergence (x : X) (ν : Fin 4) :
    ∑ μ, dd (Td g a μ ν) μ x =
      (∑ ρ, (∑ μ, dd (fd g a μ ρ) μ x) * curv a ν ρ x)
        + (1 / 2) * sqrtDet g x * ∑ α, ∑ β, dgAt g x ν α β *
            ThetaA (invMet g x) (fun i j => curv a i j x) α β := by
  have hf := diff_fd hg ha
  have hc := diff_curv ha
  have hQ := diff_Qd hg ha
  -- divergence of the first part
  have hT : ∀ μ, dd (Td g a μ ν) μ x =
      (∑ ρ, (dd (fd g a μ ρ) μ x * curv a ν ρ x + fd g a μ ρ x * dd (curv a ν ρ) μ x))
        - (1 / 4) * (if μ = ν then 1 else 0) * dd (Qd g a) μ x := by
    intro μ
    unfold Td
    rw [dd_sub (by fun_prop) (by fun_prop), dd_sum _ (fun ρ => by fun_prop),
      dd_cmul _ (hQ x)]
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => by rw [dd_mul (hf μ ρ x) (hc ν ρ x)]; ring
  simp only [hT, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hδ : ∑ μ, (1 / 4) * (if μ = ν then (1 : ℝ) else 0) * dd (Qd g a) μ x
      = (1 / 4) * dd (Qd g a) ν x := by
    simp [mul_ite, ite_mul, Finset.sum_ite_eq']
  rw [hδ]
  -- derivative of Q
  have hQd : dd (Qd g a) ν x = metricPart (sqrtDet g x) (invMet g x) (dgAt g x ν)
      (fun i j => curv a i j x) + 2 * ∑ ρ, ∑ σ, fd g a ρ σ x * dd (curv a ρ σ) ν x := by
    unfold Qd
    rw [dd_sum _ (fun α => by fun_prop), Finset.sum_congr rfl (fun α _ => dd_sum
      (fun β y => fd g a α β y * curv a α β y) (fun β => (hf α β x).mul (hc α β x)) ν)]
    simp only [dd_mul (hf _ _ x) (hc _ _ x), dd_fd hg ha x]
    have hsym : ∀ i j, invMet g x i j = invMet g x j i := hg.inv_symm x
    -- the two terms with derivatives of `f` are equal
    have hff : ∑ α, ∑ β, fd g a α β x * dd (curv a α β) ν x
        = ∑ α, ∑ β, (sqrtDet g x * ∑ ρ, ∑ σ, invMet g x α ρ * invMet g x β σ
            * dd (curv a ρ σ) ν x) * curv a α β x := by
      unfold fd fdens
      simp only [Fin.sum_univ_four]
      simp only [hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
      ring
    have hm : ∑ α, ∑ β, (∑ ρ, ∑ σ, (dSA (sqrtDet g x) (invMet g x) (dgAt g x ν)
          * invMet g x α ρ * invMet g x β σ
        + sqrtDet g x * dWA (invMet g x) (dgAt g x ν) α ρ * invMet g x β σ
        + sqrtDet g x * invMet g x α ρ * dWA (invMet g x) (dgAt g x ν) β σ) * curv a ρ σ x)
          * curv a α β x
        = metricPart (sqrtDet g x) (invMet g x) (dgAt g x ν) (fun i j => curv a i j x) := by
      unfold metricPart
      simp only [Finset.sum_mul]
    have hpq : ∀ p q r t : ℝ, p + (q + r) * t = p + q * t + r * t := fun p q r t => by ring
    rw [Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => hpq _ _ _ _))]
    simp only [Finset.sum_add_distrib]
    rw [← hff, hm]
    ring
  rw [hQd]
  -- Bianchi: ∑ 𝔣^{μρ} ∂_μ f_{νρ} = ½ ∑ 𝔣^{μρ} ∂_ν f_{μρ}
  have hB : ∑ μ, ∑ ρ, fd g a μ ρ x * dd (curv a ν ρ) μ x
      = (1 / 2) * ∑ μ, ∑ ρ, fd g a μ ρ x * dd (curv a μ ρ) ν x := by
    have hanti : ∀ μ ρ, fd g a μ ρ x = - fd g a ρ μ x := fun μ ρ => by
      unfold fd; exact congrFun (fdens_antisymm _ _ a μ ρ) x
    have hb : ∀ μ ρ, dd (curv a ν ρ) μ x
        = dd (curv a μ ρ) ν x - dd (curv a μ ν) ρ x := fun μ ρ => by
      have := bianchi ha x μ ν ρ
      rw [dd_curv_antisymm a x ν ρ μ] at this
      linarith
    have hX : ∑ μ, ∑ ρ, fd g a μ ρ x * dd (curv a μ ν) ρ x
        = ∑ μ, ∑ ρ, fd g a μ ρ x * dd (curv a ν ρ) μ x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [hanti μ ρ, dd_curv_antisymm a x ρ μ ν]
      ring
    have hY : ∑ μ, ∑ ρ, fd g a μ ρ x * dd (curv a ν ρ) μ x
        = ∑ μ, ∑ ρ, fd g a μ ρ x * dd (curv a μ ρ) ν x
          - ∑ μ, ∑ ρ, fd g a μ ρ x * dd (curv a μ ν) ρ x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by rw [hb]; ring
    rw [hX] at hY
    linarith
  -- the metric part
  have hM := stress_metric_part (sqrtDet g x) (invMet g x) (dgAt g x ν)
    (fun i j => curv a i j x) (hg.inv_symm x)
    (fun i j => by unfold dgAt; congr 1; funext y; exact hg.symm y i j)
    (fun i j => by unfold curv; ring)
  have hc2 : ∑ μ, ∑ ρ, dd (fd g a μ ρ) μ x * curv a ν ρ x
      = ∑ ρ, (∑ μ, dd (fd g a μ ρ) μ x) * curv a ν ρ x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => (Finset.sum_mul _ _ _).symm
  rw [hc2, hB, ← hM]
  ring

/-- **Conservation of the phase stress.** Off sources, `∂_μ 𝔣^{μρ} = 0`, the stress density
satisfies `∂_μ 𝔗^μ{}_ν = ½ S ∂_ν G_{αβ} Θ^{αβ}`, which is `∇_μ T^μ{}_ν = 0`. -/
theorem stress_conserved (hfree : ∀ ρ x, ∑ μ, dd (fd g a μ ρ) μ x = 0) (x : X) (ν : Fin 4) :
    ∑ μ, dd (Td g a μ ν) μ x =
      (1 / 2) * sqrtDet g x * ∑ α, ∑ β, dgAt g x ν α β *
        ThetaA (invMet g x) (fun i j => curv a i j x) α β := by
  rw [stress_divergence hg ha x ν]
  simp [hfree]

end Field

end QEG.Unification
