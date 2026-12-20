module

public import Mathlib
public import QEG.Unification.CurvedMaxwell
public import QEG.Unification.PhaseStressCurved
public import QEG.Generation

/-!
# Off-shell phase comparisons (Proposition 4.2)

For every point and covector there is a smooth compactly supported phase change with that
differential (`exists_phase_change`), so the changes of phase frame act transitively on the values
of the comparison at a point; an admissibility condition on values, nonempty and preserved by these
relabellings, holds for every connection (`every_connection_admissible`). The curvatures are the
exact two-forms and are closed (`admissible_curvatures`); a closed form given as `d b`, as the
Poincaré lemma provides on a contractible region, is a curvature (`closed_form_curvature`).
Connections of constant curvature, flat ones included, are stationary for the source-free phase
action at fixed metric (`constant_curvature_stationary`); `a = x¹ dx²` is an example with
`f ≠ 0` (`aEx_curv_ne`, `aEx_stationary`). With the admissible values a physical set at a stage
whose automorphisms realize the changes of phase frame, the invariance is derived from the
principle (`every_connection_admissible_physical`).
-/

@[expose] public section

namespace QEG.Unification

open QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

/-- The covector `ξ` as a linear form on the chart. -/
noncomputable def covL (ξ : Fin 4 → ℝ) : X →L[ℝ] ℝ :=
  ∑ i, ξ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

theorem covL_single (ξ : Fin 4 → ℝ) (l : Fin 4) : covL ξ (Pi.single l 1) = ξ l := by
  simp [covL, Pi.single_apply]

/-- **A phase change with prescribed differential at a point, supported near it.** For every
point `x` and covector `ξ` there is a smooth compactly supported function `θ` with
`∂_l θ(x) = ξ_l`. -/
theorem exists_phase_change (x : X) (ξ : Fin 4 → ℝ) :
    ∃ θ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ ∀ l, dd θ l x = ξ l := by
  let φ : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  let ℓ : X → ℝ := fun y => covL ξ (y - x)
  have hℓ : ∀ y, HasFDerivAt ℓ (covL ξ) y := fun y =>
    ((covL ξ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))
  refine ⟨fun y => φ y * ℓ y, ?_, ?_, fun l => ?_⟩
  · exact φ.contDiff.mul ((covL ξ).contDiff.comp (contDiff_id.sub contDiff_const))
  · exact φ.hasCompactSupport.mul_right
  · have hφx : φ x = 1 := φ.one_of_mem_closedBall (by simp [φ])
    have hℓx : ℓ x = 0 := by simp [ℓ]
    have hd := (φ.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp) x).hasFDerivAt.mul (hℓ x)
    unfold dd
    rw [show (fun y => φ y * ℓ y) = (φ : X → ℝ) * ℓ from rfl, hd.fderiv]
    simp [hφx, hℓx, covL_single]

/-- **Proposition 4.2 (admissibility off shell).** Let admissibility be a condition on the values
of the comparison at each point, nonempty at every point, and preserved by every smooth change of
phase frame `a ↦ a + dθ` (a relabelling that preserves every recorded datum). Then every
connection is admissible at every point. -/
theorem every_connection_admissible (Adm : X → (Fin 4 → ℝ) → Prop)
    (hne : ∀ x, ∃ v, Adm x v)
    (hinv : ∀ θ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      ∀ x v, Adm x v → Adm x (fun l => v l + dd θ l x))
    (a : Fin 4 → X → ℝ) (x : X) : Adm x (fun l => a l x) := by
  obtain ⟨v, hv⟩ := hne x
  obtain ⟨θ, hθ, hθc, hd⟩ := exists_phase_change x (fun l => a l x - v l)
  have := hinv θ hθ hθc x v hv
  simp only [hd, add_sub_cancel] at this
  exact this

/-- The curvatures of admissible connections are exactly the curvatures of smooth one-forms (the
exact two-forms), and every curvature is closed. -/
theorem admissible_curvatures (Adm : X → (Fin 4 → ℝ) → Prop) (hne : ∀ x, ∃ v, Adm x v)
    (hinv : ∀ θ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      ∀ x v, Adm x v → Adm x (fun l => v l + dd θ l x))
    (b : Fin 4 → X → ℝ) (hb : ∀ ν, ContDiff ℝ 2 (b ν)) :
    (∀ x, Adm x (fun l => b l x)) ∧
      ∀ x l μ ν, dd (curv b μ ν) l x + dd (curv b ν l) μ x + dd (curv b l μ) ν x = 0 :=
  ⟨every_connection_admissible Adm hne hinv b, fun x l μ ν => bianchi hb x l μ ν⟩

/-- **Closed two-forms on a contractible region** (Proposition 4.2). A closed two-form `f` that is
`d b` for a smooth one-form `b` — which the Poincaré lemma provides on a contractible region — is
the curvature of an admissible connection. -/
theorem closed_form_curvature (Adm : X → (Fin 4 → ℝ) → Prop) (hne : ∀ x, ∃ v, Adm x v)
    (hinv : ∀ θ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      ∀ x v, Adm x v → Adm x (fun l => v l + dd θ l x))
    (f : Fin 4 → Fin 4 → X → ℝ) (b : Fin 4 → X → ℝ) (hf : ∀ μ ν, f μ ν = curv b μ ν) :
    ∃ a : Fin 4 → X → ℝ, (∀ x, Adm x (fun l => a l x)) ∧ ∀ μ ν, curv a μ ν = f μ ν :=
  ⟨b, every_connection_admissible Adm hne hinv b, fun μ ν => (hf μ ν).symm⟩

/-- The one-form `a = x¹ dx²`. -/
def aEx : Fin 4 → X → ℝ := fun ν y => if ν = 2 then y 1 else 0

theorem aEx_curv : curv aEx 1 2 = fun _ => 1 := by
  funext y
  unfold curv aEx dd
  simp only [ite_true, show (1 : Fin 4) ≠ 2 by decide, ite_false]
  rw [show (fun y : X => y 1) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
    from rfl, ContinuousLinearMap.fderiv]
  simp

/-- **A connection with nonzero curvature on a flat chart** (`a = x¹ dx²`, `f = dx¹ ∧ dx²`). -/
theorem aEx_curv_ne : curv aEx 1 2 0 ≠ 0 := by
  rw [aEx_curv]; norm_num

theorem dd_const' (c : ℝ) (l : Fin 4) (x : X) : dd (fun _ => c) l x = 0 := by
  simp [dd]

/-- **Connections of constant curvature are stationary** (Section 4). On a chart with constant
metric coefficients, a connection whose curvature components are constant is a stationary point
of the source-free phase action at fixed metric; flat connections are the case `f = 0`. -/
theorem constant_curvature_stationary (s₀ : ℝ) (W₀ : Fin 4 → Fin 4 → ℝ)
    (hW₀ : ∀ μ ν, W₀ μ ν = W₀ ν μ) (a : Fin 4 → X → ℝ) (ha : ∀ ν, ContDiff ℝ 2 (a ν))
    (hc : ∀ μ ν, ∃ c : ℝ, curv a μ ν = fun _ => c) :
    ∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) →
      deriv (vDeltaS (curvedC (fun _ => s₀) (fun i j _ => W₀ i j)) (fun _ _ => 0) a φ) 0 = 0 := by
  choose c hc using hc
  rw [curved_maxwell_iff contDiff_const (fun _ _ => contDiff_const) (fun μ ν _ => hW₀ μ ν) ha
    (fun _ => continuous_const)]
  intro ν x
  have : ∀ μ, fdens (fun _ => s₀) (fun i j _ => W₀ i j) a μ ν =
      fun _ => s₀ * ∑ ρ, ∑ σ, W₀ μ ρ * W₀ ν σ * c ρ σ := by
    intro μ; funext y; unfold fdens; simp [hc]
  simp only [this, dd_const', Finset.sum_const_zero]

theorem dd_aEx (ν μ : Fin 4) (y : X) : dd (aEx ν) μ y = if ν = 2 ∧ μ = 1 then 1 else 0 := by
  unfold aEx dd
  by_cases h : ν = 2
  · subst h
    simp only [ite_true, true_and]
    rw [show (fun y : X => y 1) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
      from rfl, ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, eq_comm]
  · simp [h]

/-- The curvature of `x¹ dx²` is constant, so `a = x¹ dx²` is a stationary point of the
source-free phase action on Minkowski space with `f = dx¹ ∧ dx² ≠ 0`. -/
theorem aEx_curv_const (μ ν : Fin 4) : ∃ c : ℝ, curv aEx μ ν = fun _ => c :=
  ⟨(if ν = 2 ∧ μ = 1 then 1 else 0) - (if μ = 2 ∧ ν = 1 then 1 else 0), by
    funext y; unfold curv; rw [dd_aEx, dd_aEx]⟩

theorem aEx_contDiff (ν : Fin 4) : ContDiff ℝ 2 (aEx ν) := by
  unfold aEx
  by_cases h : ν = 2
  · simp only [h, ite_true]; exact contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (1 : Fin 4)
  · simp only [h, ite_false]; exact contDiff_const

theorem aEx_stationary (s₀ : ℝ) (W₀ : Fin 4 → Fin 4 → ℝ) (hW₀ : ∀ μ ν, W₀ μ ν = W₀ ν μ) :
    ∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) →
      deriv (vDeltaS (curvedC (fun _ => s₀) (fun i j _ => W₀ i j)) (fun _ _ => 0) aEx φ) 0 = 0 :=
  constant_curvature_stationary s₀ W₀ hW₀ aEx aEx_contDiff aEx_curv_const


section Principle

open Pointwise

/-- **Proposition 4.2 from the principle.** Let the admissible comparisons at each point form a
nonempty set `A x` of values that is physical at a stage (fixed by every automorphism of the
recorded data, acting on sets of values), and let every smooth compactly supported change of phase
frame `a_x ↦ a_x + dθ_x` be realized by an automorphism of the stage (a change of frame is a
relabelling that preserves every recorded datum, Lemma 4.1 (ii)). Then every connection is
admissible at every point. -/
theorem every_connection_admissible_physical {H : Type*} [Group H] [MulAction H (Fin 4 → ℝ)]
    (S : QEG.Stage H) (A : X → Set (Fin 4 → ℝ)) (hne : ∀ x, (A x).Nonempty)
    (hphys : ∀ x, QEG.Physical S (A x))
    (hshift : ∀ θ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → ∀ x, ∃ g ∈ S.Aut,
      ∀ v, g • v = fun l => v l + dd θ l x)
    (a : Fin 4 → X → ℝ) (x : X) : (fun l => a l x) ∈ A x := by
  refine every_connection_admissible (fun x v => v ∈ A x) hne (fun θ hθ hθc x v hv => ?_) a x
  obtain ⟨g, hg, hgv⟩ := hshift θ hθ hθc x
  have hfix : g • A x = A x := hphys x g hg
  rw [← hgv v, ← hfix]
  exact Set.smul_mem_smul_set hv

end Principle

end QEG.Unification
