module

public import QEG.PaperII.Currents

@[expose] public section

/-!
# Paper II, Section 6: the phase stress is conserved on Maxwell's equations

In a flat chart with the carrier metric `η = diag(1,-1,-1,-1)` (weights `ew`), the phase
stress of the curvature `f = da` is
`T_{μν} = f_{μρ} f^ρ{}_ν + ¼ η_{μν} f_{αβ} f^{αβ}`.

* `dd_Tst`: product rule for `T`.
* `phase_stress_divergence`: for every `C²` connection,
  `∂^μ T_{μν} = (∂^μ f_{μρ}) f^ρ{}_ν`. The Bianchi identity, a consequence of the symmetry of
  second derivatives, cancels every other term.
* `phase_stress_conservation`: on Maxwell's equations `k ∂^μ f_{μρ} = j_ρ` the divergence is
  the Lorentz force density, `k ∂^μ T_{μν} = j^ρ f_{ρν}`; with no source the phase stress is
  conserved.
-/

namespace QEG.PaperII

/-- The weights of `η = diag(1,-1,-1,-1)`. -/
def ew : Fin 4 → ℝ := ![1, -1, -1, -1]

/-- The phase stress `T_{μν}`. -/
noncomputable def Tst (a : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ ν : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  (∑ ρ, ew ρ * (curv a μ ρ y * curv a ρ ν y)) +
    (if μ = ν then ew μ else 0) * ((1 / 4) * ∑ α, ∑ β, ew α * ew β * (curv a α β y * curv a α β y))

section

variable (a : Fin 4 → (Fin 4 → ℝ) → ℝ) (ha : ∀ i, ContDiff ℝ 2 (a i))
include ha

theorem curv_diff (μ ν : Fin 4) : Differentiable ℝ (fun y => curv a μ ν y) :=
  (dd_differentiable (ha ν) μ).sub (dd_differentiable (ha μ) ν)

theorem dd_curv (μ ν l : Fin 4) (x : Fin 4 → ℝ) :
    dd (fun y => curv a μ ν y) l x = dd (dd (a ν) μ) l x - dd (dd (a μ) ν) l x := by
  show dd (fun y => dd (a ν) μ y - dd (a μ) ν y) l x = _
  exact dd_sub ((dd_differentiable (ha ν) μ) x) ((dd_differentiable (ha μ) ν) x)

theorem dd_prod (μ ν α β l : Fin 4) (x : Fin 4 → ℝ) :
    dd (fun y => curv a μ ν y * curv a α β y) l x =
      curv a μ ν x * dd (fun y => curv a α β y) l x
        + dd (fun y => curv a μ ν y) l x * curv a α β x :=
  dd_mul ((curv_diff a ha μ ν) x) ((curv_diff a ha α β) x)

theorem dd_Tst (μ ν l : Fin 4) (x : Fin 4 → ℝ) :
    dd (Tst a μ ν) l x =
      (∑ ρ, ew ρ * (curv a μ ρ x * dd (fun y => curv a ρ ν y) l x
        + dd (fun y => curv a μ ρ y) l x * curv a ρ ν x)) +
      (if μ = ν then ew μ else 0) * ((1 / 4) * ∑ α, ∑ β, ew α * ew β *
        (curv a α β x * dd (fun y => curv a α β y) l x
          + dd (fun y => curv a α β y) l x * curv a α β x)) := by
  have hp : ∀ μ ν α β, Differentiable ℝ (fun y => curv a μ ν y * curv a α β y) :=
    fun μ ν α β => (curv_diff a ha μ ν).mul (curv_diff a ha α β)
  have h1 : ∀ ρ, Differentiable ℝ (fun y => ew ρ * (curv a μ ρ y * curv a ρ ν y)) :=
    fun ρ => (hp μ ρ ρ ν).const_mul _
  have h2 : ∀ α, Differentiable ℝ
      (fun y => ∑ β, ew α * ew β * (curv a α β y * curv a α β y)) :=
    fun α => Differentiable.fun_sum fun β _ => (hp α β α β).const_mul _
  have hS : Differentiable ℝ (fun y => ∑ α, ∑ β, ew α * ew β * (curv a α β y * curv a α β y)) :=
    Differentiable.fun_sum fun α _ => h2 α
  have hA : Differentiable ℝ (fun y => ∑ ρ, ew ρ * (curv a μ ρ y * curv a ρ ν y)) :=
    Differentiable.fun_sum fun ρ _ => h1 ρ
  have hB : Differentiable ℝ (fun y => (if μ = ν then ew μ else 0) *
      ((1 / 4) * ∑ α, ∑ β, ew α * ew β * (curv a α β y * curv a α β y))) :=
    (hS.const_mul _).const_mul _
  show dd (fun y => (∑ ρ, ew ρ * (curv a μ ρ y * curv a ρ ν y)) +
    (if μ = ν then ew μ else 0) *
      ((1 / 4) * ∑ α, ∑ β, ew α * ew β * (curv a α β y * curv a α β y))) l x = _
  rw [dd_add (hA x) (hB x), dd_sum (fun ρ => (h1 ρ) x), dd_cmul _ ((hS.const_mul _) x),
    dd_cmul _ (hS x), dd_sum (fun α => (h2 α) x)]
  congr 1
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [dd_cmul _ ((hp μ ρ ρ ν) x), dd_prod a ha]
  · congr 2
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [dd_sum (fun β => ((hp α β α β).const_mul _) x)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [dd_cmul _ ((hp α β α β) x), dd_prod a ha]

/-- **The divergence of the phase stress.** -/
theorem phase_stress_divergence (x : Fin 4 → ℝ) (ν : Fin 4) :
    ∑ μ, ew μ * dd (Tst a μ ν) μ x =
      ∑ ρ, (∑ μ, ew μ * dd (fun y => curv a μ ρ y) μ x) * ew ρ * curv a ρ ν x := by
  simp only [dd_Tst a ha, dd_curv a ha]
  set p : Fin 4 → Fin 4 → ℝ := fun i j => dd (a i) j x with hp
  set s : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j l => dd (dd (a i) j) l x with hs
  have hsym : s = fun i j l => (s i j l + s i l j) / 2 := by
    funext i j l
    have : s i j l = s i l j := dd_comm (ha i) x j l
    rw [← this]; ring
  have hcurv : ∀ i j, curv a i j x = p j i - p i j := fun i j => rfl
  have hdd : ∀ i j l, dd (dd (a i) j) l x = s i j l := fun i j l => rfl
  simp only [hcurv, hdd]
  rw [hsym]
  fin_cases ν <;>
    simp [Fin.sum_univ_four, ew] <;> ring

/-- **Conservation on Maxwell's equations.** With `k ∂^μ f_{μρ} = j_ρ`, the divergence of
`k T` is the force density `j^ρ f_{ρν}`; without a source the phase stress is conserved. -/
theorem phase_stress_conservation (k : ℝ) (j : Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (hj : ∀ ρ, k * ∑ μ, ew μ * dd (fun y => curv a μ ρ y) μ x = j ρ) (ν : Fin 4) :
    k * ∑ μ, ew μ * dd (Tst a μ ν) μ x = ∑ ρ, j ρ * ew ρ * curv a ρ ν x := by
  rw [phase_stress_divergence a ha x ν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← hj ρ]; ring

end

end QEG.PaperII
