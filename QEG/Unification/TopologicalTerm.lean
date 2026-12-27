module

public import QEG.Unification.CurvedMaxwell
public import QEG.Unification.SelectedDensity
public import QEG.PaperII.PhaseDivergence

/-!
# The pseudoscalar term of the selected density carries no field equations

The selected phase density is the Maxwell density plus a multiple of `E·B`
(`Joint.selected_phase_density`). In coordinates the second term has constant coefficients
`K a ρ b σ` antisymmetric under `ρ ↔ σ` (a multiple of the Levi-Civita symbol, whose density is
independent of the metric). Its Euler–Lagrange expression vanishes identically by the symmetry of
second derivatives (`vEL_add_top`).

* `selected_flat_density`: on the flat carrier the selected density, written in the components of
  `f = da`, is the variable-coefficient density with the Maxwell coefficients of modulus
  `Z = -2 q₃₃` plus the Levi-Civita coefficients of weight `2 q₀₃`.
* `curved_selected_iff`: on any metric, the stationarity of the Maxwell density plus any constant
  term antisymmetric in the derivative slots is equivalent to Maxwell's equations.
* `selected_flat_field_iff`: the field equations of the selected density are Maxwell's equations of
  modulus `Z = -2 q₃₃`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QEG.Unification

open QEG.PaperII QEG.Principle

local notation "X" => (Fin 4 → ℝ)

/-- Constant coefficients. -/
def topC (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ :=
  fun a ρ b σ _ => K a ρ b σ

/-- The sum of two coefficient families. -/
def addC (C D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ :=
  fun a ρ b σ x => C a ρ b σ x + D a ρ b σ x

/-- The Levi-Civita symbol of four indices, `ε₀₁₂₃ = 1`. -/
noncomputable def lc (a b c d : Fin 4) : ℝ :=
  ((b : ℝ) - a) * ((c : ℝ) - a) * ((d : ℝ) - a) * ((c : ℝ) - b) * ((d : ℝ) - b) * ((d : ℝ) - c) / 12

theorem lc_swap24 (a b c d : Fin 4) : lc a b c d = - lc a d c b := by
  unfold lc; ring

/-- A double sum of an antisymmetric array vanishes. -/
theorem sum_antisymm_zero (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ i j, G i j = - G j i) :
    ∑ i, ∑ j, G i j = 0 := by
  have h : ∑ i, ∑ j, G i j = ∑ i, ∑ j, -G i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hG j i
  simp only [Finset.sum_neg_distrib] at h
  linarith

theorem flux1_addC (C D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ) (u : Fin 4 → X → ℝ) (b σ : Fin 4) :
    flux1 (addC C D) u b σ = fun x => flux1 C u b σ x + flux1 D u b σ x := by
  funext x; simp only [flux1, addC, add_mul, Finset.sum_add_distrib]

theorem flux2_addC (C D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ) (u : Fin 4 → X → ℝ) (a ρ : Fin 4) :
    flux2 (addC C D) u a ρ = fun x => flux2 C u a ρ x + flux2 D u a ρ x := by
  funext x; simp only [flux2, addC, add_mul, Finset.sum_add_distrib]

/-- **The divergence of the first flux of an antisymmetric constant term vanishes.** -/
theorem div_flux1_top (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hK : ∀ a ρ b σ, K a ρ b σ = - K a σ b ρ) {u : Fin 4 → X → ℝ} (hu : ∀ a, ContDiff ℝ 2 (u a))
    (c : Fin 4) (x : X) : ∑ σ, dd (flux1 (topC K) u c σ) σ x = 0 := by
  have hd : ∀ a ρ, DifferentiableAt ℝ (dd (u a) ρ) x := fun a ρ => dd_differentiable (hu a) ρ x
  have e : ∀ σ, dd (flux1 (topC K) u c σ) σ x =
      ∑ a, ∑ ρ, K a ρ c σ * dd (dd (u a) ρ) σ x := by
    intro σ
    rw [show flux1 (topC K) u c σ = fun y => ∑ a, ∑ ρ, K a ρ c σ * dd (u a) ρ y from rfl]
    rw [dd_sum (fun a => ?_)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [dd_sum (fun ρ => ((hd a ρ).const_mul _))]
      exact Finset.sum_congr rfl fun ρ _ => dd_cmul _ (hd a ρ)
    · exact DifferentiableAt.fun_sum fun ρ _ => (hd a ρ).const_mul _
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  exact sum_antisymm_zero (fun ρ σ => K a ρ c σ * dd (dd (u a) ρ) σ x)
    (fun ρ σ => by rw [hK a ρ c σ, dd_comm (hu a)]; ring)

/-- **The divergence of the second flux of an antisymmetric constant term vanishes.** -/
theorem div_flux2_top (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hK : ∀ a ρ b σ, K a ρ b σ = - K a σ b ρ) {u : Fin 4 → X → ℝ} (hu : ∀ a, ContDiff ℝ 2 (u a))
    (c : Fin 4) (x : X) : ∑ ρ, dd (flux2 (topC K) u c ρ) ρ x = 0 := by
  have hd : ∀ a ρ, DifferentiableAt ℝ (dd (u a) ρ) x := fun a ρ => dd_differentiable (hu a) ρ x
  have e : ∀ ρ, dd (flux2 (topC K) u c ρ) ρ x =
      ∑ b, ∑ σ, K c ρ b σ * dd (dd (u b) σ) ρ x := by
    intro ρ
    rw [show flux2 (topC K) u c ρ = fun y => ∑ b, ∑ σ, K c ρ b σ * dd (u b) σ y from rfl]
    rw [dd_sum (fun b => ?_)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [dd_sum (fun σ => ((hd b σ).const_mul _))]
      exact Finset.sum_congr rfl fun σ _ => dd_cmul _ (hd b σ)
    · exact DifferentiableAt.fun_sum fun σ _ => (hd b σ).const_mul _
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  exact sum_antisymm_zero (fun ρ σ => K c ρ b σ * dd (dd (u b) σ) ρ x)
    (fun ρ σ => by rw [hK c ρ b σ, dd_comm (hu b)]; ring)

/-- **An antisymmetric constant term does not change the Euler–Lagrange expression.** -/
theorem vEL_add_top {C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ}
    (hC : ∀ a ρ b σ, ContDiff ℝ 1 (C a ρ b σ)) (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hK : ∀ a ρ b σ, K a ρ b σ = - K a σ b ρ) {J u : Fin 4 → X → ℝ}
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (c : Fin 4) (x : X) :
    vEL (addC C (topC K)) J u c x = vEL C J u c x := by
  have hT : ∀ a ρ b σ, ContDiff ℝ 1 (topC K a ρ b σ) := fun _ _ _ _ => contDiff_const
  have d1 : ∀ σ, dd (flux1 (addC C (topC K)) u c σ) σ x =
      dd (flux1 C u c σ) σ x + dd (flux1 (topC K) u c σ) σ x := fun σ => by
    rw [flux1_addC]
    exact dd_add ((contDiff_flux1 hC hu c σ).differentiable (by norm_num) x)
      ((contDiff_flux1 hT hu c σ).differentiable (by norm_num) x)
  have d2 : ∀ ρ, dd (flux2 (addC C (topC K)) u c ρ) ρ x =
      dd (flux2 C u c ρ) ρ x + dd (flux2 (topC K) u c ρ) ρ x := fun ρ => by
    rw [flux2_addC]
    exact dd_add ((contDiff_flux2 hC hu c ρ).differentiable (by norm_num) x)
      ((contDiff_flux2 hT hu c ρ).differentiable (by norm_num) x)
  unfold vEL
  simp only [d1, d2, Finset.sum_add_distrib, div_flux1_top K hK hu, div_flux2_top K hK hu,
    add_zero]

/-- **Maxwell's equations from the Maxwell density plus a pseudoscalar term, on any metric.** -/
theorem curved_selected_iff {s : X → ℝ} {W : Fin 4 → Fin 4 → X → ℝ} {J a : Fin 4 → X → ℝ}
    (hs : ContDiff ℝ 1 s) (hWc : ∀ μ ν, ContDiff ℝ 1 (W μ ν))
    (hW : ∀ μ ν x, W μ ν x = W ν μ x) (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hK : ∀ a ρ b σ, K a ρ b σ = - K a σ b ρ)
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hJ : ∀ ν, Continuous (J ν)) :
    (∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) →
        deriv (vDeltaS (addC (curvedC s W) (topC K)) J a φ) 0 = 0) ↔
      ∀ ν x, ∑ μ, dd (fdens s W a μ ν) μ x = J ν x := by
  have hC := contDiff_curvedC hs hWc
  have hC' : ∀ a ρ b σ, ContDiff ℝ 1 (addC (curvedC s W) (topC K) a ρ b σ) :=
    fun _ _ _ _ => (hC _ _ _ _).add contDiff_const
  rw [var_field_iff hC' ha hJ]
  simp only [vEL_add_top hC K hK ha, vEL_curved s W hW, sub_eq_zero]

/-- The Minkowski metric `diag(1, -1, -1, -1)` as constant coefficients. -/
def etaW : Fin 4 → Fin 4 → X → ℝ := fun μ ν _ => if μ = ν then (if μ = 0 then 1 else -1) else 0

theorem etaW_symm (μ ν : Fin 4) (x : X) : etaW μ ν x = etaW ν μ x := by
  unfold etaW; by_cases h : μ = ν
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The field strength of `a` at `x` as a matrix. -/
noncomputable def fieldAt (a : Fin 4 → X → ℝ) (x : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m n => curv a m n x

theorem fieldAt_antisymm (a : Fin 4 → X → ℝ) (x : X) : Matrix.transpose (fieldAt a x) = -fieldAt a x := by
  ext m n; simp only [fieldAt, curv, Matrix.transpose_apply, Matrix.neg_apply]; ring

set_option maxHeartbeats 4000000 in
/-- **The selected density on the flat carrier in coordinates.** -/
theorem selected_flat_density {n : ℕ} (hn : 1 ≤ n) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : ∀ a b, q a b = q b a)
    (hinv : QEG.Unification.LorentzInv2 (fun A => quad q (coords A)))
    (J a : Fin 4 → X → ℝ) (x : X) :
    quad q (coords (fieldAt a x)) - ∑ ν, J ν x * a ν x =
      vDens (addC (curvedC (fun _ => -2 * q 3 3) etaW) (topC fun i j k l => 2 * q 0 3 * lc i j k l))
        J a x := by
  rw [Joint.selected_phase_density hn q hs hinv _ (fieldAt_antisymm a x)]
  simp only [vDens, addC, curvedC, topC, etaW, Joint.ffEta, Joint.eDotB, fieldAt, curv, lc,
    Fin.sum_univ_four]
  norm_num
  ring

/-- **The field equations of the selected density are Maxwell's equations** of modulus
`Z = -2 q₃₃`, whatever the weight of the pseudoscalar term. -/
theorem selected_flat_field_iff (q : Matrix (Fin 6) (Fin 6) ℝ) {J a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hJ : ∀ ν, Continuous (J ν)) :
    (∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) →
        deriv (vDeltaS (addC (curvedC (fun _ => -2 * q 3 3) etaW)
          (topC fun i j k l => 2 * q 0 3 * lc i j k l)) J a φ) 0 = 0) ↔
      ∀ ν x, ∑ μ, dd (fdens (fun _ => -2 * q 3 3) etaW a μ ν) μ x = J ν x :=
  curved_selected_iff contDiff_const (fun _ _ => contDiff_const) etaW_symm _
    (fun i j k l => by rw [lc_swap24]; ring) ha hJ

section Transport
open Matrix

/-! ## Transport of the frame density to coordinates -/

/-- The Minkowski matrix `η = diag(1, -1, -1, -1)`. -/
def etaMat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- `Σ W^{μα} W^{νβ} f_{μν} f_{αβ}`. -/
def sumForm (W f : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ α, ∑ β, W μ α * W ν β * f μ ν * f α β

theorem sumForm_trace (W f : Matrix (Fin 4) (Fin 4) ℝ) :
    sumForm W f = Matrix.trace (f * W * fᵀ * Wᵀ) := by
  simp only [sumForm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four]
  ring

/-- `f_{μν} f^{μν}` in the frame is `Σ η^{ab} η^{cd} f_{ac} f_{bd}` for an antisymmetric `f`. -/
theorem ffEta_sumForm (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    Joint.ffEta f = sumForm etaMat f := by
  have e : ∀ i j, f j i = -f i j := fun i j => by
    have := congrFun (congrFun hf i) j; simpa [Matrix.transpose_apply] using this
  have d : ∀ i, f i i = 0 := fun i => by have := e i i; linarith
  simp only [Joint.ffEta, sumForm, etaMat, Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_four]
  simp [d, e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3]
  ring

/-- **Transport of the selected density from the frame to coordinates.** With the inverse metric
`W = e η eᵀ` built from a frame `e` and the frame components `f̂ = eᵀ f e` of the field strength,
`f̂_{ab} f̂^{ab} = W^{μα} W^{νβ} f_{μν} f_{αβ}`: the frame Maxwell density is the coordinate one. -/
theorem frame_transport (e f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    Joint.ffEta (eᵀ * f * e) = sumForm (e * etaMat * eᵀ) f := by
  have hf' : (eᵀ * f * e)ᵀ = -(eᵀ * f * e) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hf]; noncomm_ring
  have hη : etaMatᵀ = etaMat := by
    simp [etaMat, Matrix.diagonal_transpose]
  rw [ffEta_sumForm _ hf', sumForm_trace, sumForm_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hη, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm eᵀ]
  simp only [Matrix.mul_assoc]

/-- **The coordinate Maxwell density from the frame**: with `s = Z √-G` and `W = e η eᵀ`, the frame
density `√-G · (-(Z/4) f̂_{ab} f̂^{ab})` is the coordinate density `-(1/4) s W W f f`. -/
theorem frame_density_coordinates (Z sqrtG : ℝ) (e f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    sqrtG * (-(Z / 4) * Joint.ffEta (eᵀ * f * e)) =
      -(1 / 4) * ((Z * sqrtG) * sumForm (e * etaMat * eᵀ) f) := by
  rw [frame_transport e f hf]; ring

/-- **The hypothesis of the selected density is satisfiable with `q₃₃ ≠ 0`**: the Maxwell form
`|B|² - |E|²` is invariant under the Lorentz automorphisms on the field strengths. -/
theorem maxwell_form_inv2 :
    QEG.Unification.LorentzInv2 (fun A =>
      quad (Matrix.diagonal ![-1, -1, -1, 1, 1, 1]) (coords A)) := by
  have key : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ = -A →
      quad (Matrix.diagonal ![-1, -1, -1, 1, 1, 1]) (coords A) = (1 / 2) * phaseInv A := by
    intro A hA
    have e : ∀ i j, A j i = -A i j := fun i j => by
      have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
    have d : ∀ i, A i i = 0 := fun i => by have := e i i; linarith
    simp only [quad, coords, phaseInv, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, QEG.PaperII.gmat, Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_six,
      Fin.sum_univ_four]
    simp [d, e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3]
    ring
  intro g hg _ _ t ht
  have hgt : (g * t * gᵀ)ᵀ = -(g * t * gᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ht]
    noncomm_ring
  simp only
  rw [key _ hgt, key _ ht, phaseInv_invariant _ hg]

end Transport

end QEG.Unification
