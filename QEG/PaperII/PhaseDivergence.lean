module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 5: the topological density is a divergence

In a chart, a phase connection has components `a ν`, its curvature is
`f_{μν} = ∂_μ a_ν - ∂_ν a_μ` and `E·B = f₀₁f₂₃ + f₀₂f₃₁ + f₀₃f₁₂` is, up to a constant
factor, the density `f_{μν}(*f)^{μν}`.

* `dd_comm`: second partial derivatives of a `C²` function commute.
* `topological_divergence`: `E·B = ∂_μ K^μ` with `K^μ = ½ ε^{μνρσ} a_ν ∂_ρ a_σ`, for every
  `C²` connection. The density `f ∧ f` is a total divergence and carries no bulk
  dynamics, so the only bulk-active quadratic response is `f_{μν}f^{μν}`.
-/

namespace QEG.PaperII

/-- Partial derivative along the coordinate `μ`. -/
noncomputable def dd (F : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single μ 1)

section Rules

variable {u v : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {μ : Fin 4}

theorem dd_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dd (fun y => u y + v y) μ x = dd u μ x + dd v μ x := by
  simp [dd, fderiv_fun_add hu hv]

theorem dd_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dd (fun y => u y - v y) μ x = dd u μ x - dd v μ x := by
  simp [dd, fderiv_fun_sub hu hv]

theorem dd_mul (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dd (fun y => u y * v y) μ x = u x * dd v μ x + dd u μ x * v x := by
  simp [dd, fderiv_fun_mul hu hv]; ring

theorem dd_const (c : ℝ) : dd (fun _ => c) μ x = 0 := by simp [dd]

theorem dd_cmul (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    dd (fun y => c * u y) μ x = c * dd u μ x := by
  simp [dd, fderiv_const_mul hu c]

end Rules

theorem dd_differentiable {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 4) :
    Differentiable ℝ (fun y => dd f i y) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (h1.clm_apply contDiff_const).differentiable (by norm_num)

/-- **Second derivatives commute.** -/
theorem dd_comm {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) (i j : Fin 4) :
    dd (dd f i) j x = dd (dd f j) i x := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  have key : ∀ k l : Fin 4, dd (dd f k) l x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single l 1) (Pi.single k 1) := by
    intro k l
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single k 1)) x (Pi.single l 1) = _
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  rw [key, key, hs]

/-- The curvature of the connection. -/
noncomputable def curv (a : Fin 4 → (Fin 4 → ℝ) → ℝ) (m n : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  dd (a n) m y - dd (a m) n y

/-- **The topological density is a total divergence.** -/
theorem topological_divergence (a : Fin 4 → (Fin 4 → ℝ) → ℝ) (ha : ∀ i, ContDiff ℝ 2 (a i))
    (x : Fin 4 → ℝ) :
    curv a 0 1 x * curv a 2 3 x + curv a 0 2 x * curv a 3 1 x + curv a 0 3 x * curv a 1 2 x =
      dd (fun y => 1/2 * (a 1 y * curv a 2 3 y + a 2 y * curv a 3 1 y + a 3 y * curv a 1 2 y)) 0 x
      + dd (fun y => -(1/2) * (a 0 y * curv a 2 3 y + a 2 y * curv a 3 0 y
          + a 3 y * curv a 0 2 y)) 1 x
      + dd (fun y => 1/2 * (a 0 y * curv a 1 3 y + a 1 y * curv a 3 0 y
          + a 3 y * curv a 0 1 y)) 2 x
      + dd (fun y => -(1/2) * (a 0 y * curv a 1 2 y + a 1 y * curv a 2 0 y
          + a 2 y * curv a 0 1 y)) 3 x := by
  have h0 : Differentiable ℝ (a 0) := (ha 0).differentiable (by norm_num)
  have h1 : Differentiable ℝ (a 1) := (ha 1).differentiable (by norm_num)
  have h2 : Differentiable ℝ (a 2) := (ha 2).differentiable (by norm_num)
  have h3 : Differentiable ℝ (a 3) := (ha 3).differentiable (by norm_num)
  have h00 : Differentiable ℝ (fun y => dd (a 0) 0 y) := dd_differentiable (ha 0) 0
  have h01 : Differentiable ℝ (fun y => dd (a 0) 1 y) := dd_differentiable (ha 0) 1
  have h02 : Differentiable ℝ (fun y => dd (a 0) 2 y) := dd_differentiable (ha 0) 2
  have h03 : Differentiable ℝ (fun y => dd (a 0) 3 y) := dd_differentiable (ha 0) 3
  have h10 : Differentiable ℝ (fun y => dd (a 1) 0 y) := dd_differentiable (ha 1) 0
  have h11 : Differentiable ℝ (fun y => dd (a 1) 1 y) := dd_differentiable (ha 1) 1
  have h12 : Differentiable ℝ (fun y => dd (a 1) 2 y) := dd_differentiable (ha 1) 2
  have h13 : Differentiable ℝ (fun y => dd (a 1) 3 y) := dd_differentiable (ha 1) 3
  have h20 : Differentiable ℝ (fun y => dd (a 2) 0 y) := dd_differentiable (ha 2) 0
  have h21 : Differentiable ℝ (fun y => dd (a 2) 1 y) := dd_differentiable (ha 2) 1
  have h22 : Differentiable ℝ (fun y => dd (a 2) 2 y) := dd_differentiable (ha 2) 2
  have h23 : Differentiable ℝ (fun y => dd (a 2) 3 y) := dd_differentiable (ha 2) 3
  have h30 : Differentiable ℝ (fun y => dd (a 3) 0 y) := dd_differentiable (ha 3) 0
  have h31 : Differentiable ℝ (fun y => dd (a 3) 1 y) := dd_differentiable (ha 3) 1
  have h32 : Differentiable ℝ (fun y => dd (a 3) 2 y) := dd_differentiable (ha 3) 2
  have h33 : Differentiable ℝ (fun y => dd (a 3) 3 y) := dd_differentiable (ha 3) 3
  simp only [curv]
  simp (disch := fun_prop) only [dd_add, dd_sub, dd_mul, dd_cmul, dd_const]
  simp only [dd_comm (ha 0) x 1 0, dd_comm (ha 0) x 2 0, dd_comm (ha 0) x 2 1, dd_comm (ha 0) x 3 0, dd_comm (ha 0) x 3 1, dd_comm (ha 0) x 3 2, dd_comm (ha 1) x 1 0, dd_comm (ha 1) x 2 0, dd_comm (ha 1) x 2 1, dd_comm (ha 1) x 3 0, dd_comm (ha 1) x 3 1, dd_comm (ha 1) x 3 2, dd_comm (ha 2) x 1 0, dd_comm (ha 2) x 2 0, dd_comm (ha 2) x 2 1, dd_comm (ha 2) x 3 0, dd_comm (ha 2) x 3 1, dd_comm (ha 2) x 3 2, dd_comm (ha 3) x 1 0, dd_comm (ha 3) x 2 0, dd_comm (ha 3) x 2 1, dd_comm (ha 3) x 3 0, dd_comm (ha 3) x 3 1, dd_comm (ha 3) x 3 2]
  ring

end QEG.PaperII
