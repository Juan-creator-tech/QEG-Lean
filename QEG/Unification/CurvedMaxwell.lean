module

public import QEG.Unification.VariableQuadraticField
public import QEG.Unification.CurvedConservation
public import QEG.PaperII.Currents

@[expose] public section

/-!
# Maxwell's equations on a general metric, at field level

For a symmetric inverse metric `W^{μν}(x)` and a density factor `s(x)` (`s = √(-G)`), the
Maxwell density is `-(1/4) s W^{μα} W^{νβ} f_{μν} f_{αβ} - J^ν a_ν`. It is the quadratic
density of `VariableQuadraticField` with the coefficients `curvedC s W`.

* `curved_density_eq`: the two densities agree;
* `curved_maxwell_iff`: the first variation vanishes for every smooth compactly supported
  variation if and only if `∑_μ ∂_μ 𝔣^{μν} = J^ν`, with `𝔣^{μν} = s W^{μρ} W^{νσ} f_{ρσ}`;
* `curved_maxwell_current`: the current of a solution is conserved, `∑_ν ∂_ν J^ν = 0`.
-/

set_option linter.unusedSectionVars false

namespace QEG.Unification

open QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

/-- The coefficients of the Maxwell density on a general metric. -/
noncomputable def curvedC (s : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ :=
  fun ν μ β α x => -s x * (W μ α x * W ν β x - W μ β x * W ν α x)

/-- The field density `𝔣^{μν} = s W^{μρ} W^{νσ} f_{ρσ}`. -/
noncomputable def fdens (s : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ) (a : Fin 4 → X → ℝ)
    (μ ν : Fin 4) (x : X) : ℝ :=
  s x * ∑ ρ, ∑ σ, W μ ρ x * W ν σ x * curv a ρ σ x

/-- The Maxwell density on a general metric. -/
noncomputable def curvedDens (s : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ) (J a : Fin 4 → X → ℝ)
    (x : X) : ℝ :=
  -(1 / 4) * (s x * ∑ μ, ∑ ν, ∑ α, ∑ β, W μ α x * W ν β x * curv a μ ν x * curv a α β x)
    - ∑ ν, J ν x * a ν x

theorem curved_density_eq (s : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ)
    (hW : ∀ μ ν x, W μ ν x = W ν μ x) (J a : Fin 4 → X → ℝ) (x : X) :
    curvedDens s W J a x = vDens (curvedC s W) J a x := by
  unfold curvedDens vDens curvedC curv
  congr 1
  simp only [Fin.sum_univ_four]
  simp only [hW 1 0, hW 2 0, hW 3 0, hW 2 1, hW 3 1, hW 3 2]
  ring

theorem flux1_curved (s : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ)
    (hW : ∀ μ ν x, W μ ν x = W ν μ x) (a : Fin 4 → X → ℝ) (c σ : Fin 4) :
    flux1 (curvedC s W) a c σ = fun x => - fdens s W a σ c x := by
  funext x
  unfold flux1 curvedC fdens curv
  simp only [Fin.sum_univ_four]
  have h1 : ∀ i, W i σ x = W σ i x := fun i => hW i σ x
  have h2 : ∀ i, W i c x = W c i x := fun i => hW i c x
  simp only [h1, h2]
  ring

theorem flux2_curved (s : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ)
    (_hW : ∀ μ ν x, W μ ν x = W ν μ x) (a : Fin 4 → X → ℝ) (c ρ : Fin 4) :
    flux2 (curvedC s W) a c ρ = fun x => - fdens s W a ρ c x := by
  funext x
  unfold flux2 curvedC fdens curv
  simp only [Fin.sum_univ_four]
  ring

theorem dd_neg' (f : X → ℝ) (μ : Fin 4) (x : X) : dd (fun y => - f y) μ x = - dd f μ x := by
  first
  | exact QEG.PaperII.dd_neg
  | apply QEG.PaperII.dd_neg <;> assumption

theorem vEL_curved (s : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ)
    (hW : ∀ μ ν x, W μ ν x = W ν μ x) (J a : Fin 4 → X → ℝ) (ν : Fin 4) (x : X) :
    vEL (curvedC s W) J a ν x = ∑ μ, dd (fdens s W a μ ν) μ x - J ν x := by
  unfold vEL
  simp only [flux1_curved s W hW, flux2_curved s W hW, dd_neg', Finset.sum_neg_distrib]
  ring

theorem contDiff_curvedC {s : X → ℝ} {W : Fin 4 → Fin 4 → X → ℝ} (hs : ContDiff ℝ 1 s)
    (hWc : ∀ μ ν, ContDiff ℝ 1 (W μ ν)) (ν μ β α : Fin 4) :
    ContDiff ℝ 1 (curvedC s W ν μ β α) := by
  unfold curvedC
  exact hs.neg.mul (((hWc μ α).mul (hWc ν β)).sub ((hWc μ β).mul (hWc ν α)))

/-- **Maxwell's equations on a general metric from the action, at field level.** -/
theorem curved_maxwell_iff {s : X → ℝ} {W : Fin 4 → Fin 4 → X → ℝ} {J a : Fin 4 → X → ℝ}
    (hs : ContDiff ℝ 1 s) (hWc : ∀ μ ν, ContDiff ℝ 1 (W μ ν))
    (hW : ∀ μ ν x, W μ ν x = W ν μ x)
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hJ : ∀ ν, Continuous (J ν)) :
    (∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) →
        deriv (vDeltaS (curvedC s W) J a φ) 0 = 0) ↔
      ∀ ν x, ∑ μ, dd (fdens s W a μ ν) μ x = J ν x := by
  rw [var_field_iff (contDiff_curvedC hs hWc) ha hJ]
  simp only [vEL_curved s W hW, sub_eq_zero]

theorem fdens_antisymm (s : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ) (a : Fin 4 → X → ℝ)
    (μ ν : Fin 4) : fdens s W a μ ν = fun x => - fdens s W a ν μ x := by
  funext x
  unfold fdens curv
  simp only [Fin.sum_univ_four]
  ring

theorem contDiff_fdens {s : X → ℝ} {W : Fin 4 → Fin 4 → X → ℝ} {a : Fin 4 → X → ℝ}
    (hs : ContDiff ℝ 2 s) (hWc : ∀ μ ν, ContDiff ℝ 2 (W μ ν)) (ha : ∀ ν, ContDiff ℝ 3 (a ν))
    (μ ν : Fin 4) : ContDiff ℝ 2 (fdens s W a μ ν) := by
  unfold fdens
  have hc : ∀ ρ σ, ContDiff ℝ 2 (curv a ρ σ) := fun ρ σ => by
    unfold curv
    exact (contDiff_dd (ha σ) (by norm_num) ρ).sub (contDiff_dd (ha ρ) (by norm_num) σ)
  exact hs.mul (ContDiff.sum fun ρ _ => ContDiff.sum fun σ _ =>
    ((hWc μ ρ).mul (hWc ν σ)).mul (hc ρ σ))

/-- **Conservation of the current on a general metric.** A current that solves Maxwell's
equations derived from the action on a general metric is conserved. -/
theorem curved_maxwell_current {s : X → ℝ} {W : Fin 4 → Fin 4 → X → ℝ} {J a : Fin 4 → X → ℝ}
    (hs : ContDiff ℝ 2 s) (hWc : ∀ μ ν, ContDiff ℝ 2 (W μ ν))
    (ha : ∀ ν, ContDiff ℝ 3 (a ν))
    (hmax : ∀ ν x, ∑ μ, dd (fdens s W a μ ν) μ x = J ν x) (x : X) :
    ∑ ν, dd (J ν) ν x = 0 :=
  current_density_conserved (fdens s W a) J (contDiff_fdens hs hWc ha)
    (fdens_antisymm s W a) (fun ν => funext fun y => (hmax ν y).symm) x

end QEG.Unification
