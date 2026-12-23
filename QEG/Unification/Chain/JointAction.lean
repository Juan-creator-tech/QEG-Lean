module

public import QEG.Unification.Chain.JointForm
public import QEG.Compat
public import QEG.Unification.CurvedMaxwell

/-!
# The joint action of a metric field and a phase connection

**Starting point**: the joint response `𝓛` of `JointDensity`. For a metric field `G` and a one-form `a` on a chart, `jpt G a x` is the
presentation of the configuration at `x`: the metric, the connection and its symmetrized covariant derivative, and the covariant jets
`∇^k f` (`f = da`) and `∇^k Riem` built with the Levi-Civita connection of `G`. The action is `S[G, a] = ∫ 𝓛(jpt G a) √|det G|`
(`jointAction`).

`jpt_refine`: refining the chart by `λ` refines the presentation; hence `action_refine`:
`S[G(λ·), a(λ·)] = χ(λ) λ⁻⁴ S[G, a]`, with the refinement character `χ` of `dens_character`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperI QEG.PaperII QEG.Connection MeasureTheory

local notation "X" => (Fin 4 → ℝ)

variable {N : ℕ}

/-- **The covariant derivative of a tensor field**; the first index is that of the derivative. -/
noncomputable def cov {r : ℕ} (G : X → M4) (T : X → Ten r) (x : X) : Ten (r + 1) := fun I =>
  pd (fun y => T y (Fin.tail I)) (I 0) x -
    ∑ i, ∑ e, christoffel G x e (I 0) (Fin.tail I i) * T x (Function.update (Fin.tail I) i e)

/-- `∇^k f`. -/
noncomputable def dF (G : X → M4) (a : Fin 4 → X → ℝ) : (k : ℕ) → X → Ten (k + 2)
  | 0 => fun x I => curv a (I 0) (I 1) x
  | k + 1 => cov G (dF G a k)

/-- The curvature with its first index lowered. -/
noncomputable def lowR (G : X → M4) (x : X) : Ten 4 := fun I => ∑ e, G x (I 0) e * riemann G x e (I 1) (I 2) (I 3)

/-- `∇^k Riem`. -/
noncomputable def dR (G : X → M4) : (k : ℕ) → X → Ten (k + 4)
  | 0 => lowR G
  | k + 1 => cov G (dR G k)

/-- The symmetrized covariant derivative of the connection. -/
noncomputable def symD (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) : SymM :=
  ⟨Matrix.of fun μ ν => (pd (a ν) μ x + pd (a μ) ν x) / 2 - ∑ e, (christoffel G x e μ ν + christoffel G x e ν μ) / 2 * a e x, by
    show Matrix.transpose _ = _
    ext μ ν
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [add_comm (pd (a μ) ν x)]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [add_comm (christoffel G x e ν μ)]⟩

/-- **The presentation of `(G, a)` at `x`.** -/
noncomputable def jpt (N : ℕ) (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) : JPt N where
  g := G x
  pot := fun μ => a μ x
  sdp := symD G a x
  jets := (fun k => dF G a k x, fun k => dR G k x)

/-- **The joint action.** -/
noncomputable def jointAction (𝓛 : JPt N → ℝ) (G : X → M4) (a : Fin 4 → X → ℝ) : ℝ :=
  ∫ x, 𝓛 (jpt N G a x) * Real.sqrt |(G x).det|

/-! ### refinement of the chart -/

theorem pd_comp_smul (F : X → ℝ) (lam : ℝ) (μ : Fin 4) (x : X) : pd (fun y => F (lam • y)) μ x = lam * pd F μ (lam • x) := by
  unfold pd
  rw [fderiv_comp_smul]; rfl

theorem pd_mul_left (c : ℝ) (F : X → ℝ) (μ : Fin 4) (x : X) : pd (fun y => c * F y) μ x = c * pd F μ x := pd_smul c F μ x

/-- the refined metric field -/
def refG (lam : ℝ) (G : X → M4) : X → M4 := fun x => G (lam • x)
/-- the refined connection -/
def refA (lam : ℝ) (a : Fin 4 → X → ℝ) : Fin 4 → X → ℝ := fun μ x => a μ (lam • x)

theorem christoffel_refine (lam : ℝ) (G : X → M4) (x : X) (ρ μ ν : Fin 4) :
    christoffel (refG lam G) x ρ μ ν = lam * christoffel G (lam • x) ρ μ ν := by
  have h : ∀ a b m, pd (fun y => refG lam G y a b) m x = lam * pd (fun y => G y a b) m (lam • x) := fun a b m =>
    pd_comp_smul (fun y => G y a b) lam m x
  unfold christoffel
  simp only [h]
  show 1 / 2 * ∑ σ, (G (lam • x))⁻¹ ρ σ * _ = _
  rw [mul_left_comm]
  congr 1
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem cov_refine {r : ℕ} (lam c : ℝ) (G : X → M4) (T T' : X → Ten r) (h : ∀ x, T' x = c • T (lam • x)) (x : X) :
    cov (refG lam G) T' x = (lam * c) • cov G T (lam • x) := by
  funext I
  show pd (fun y => T' y (Fin.tail I)) (I 0) x - _ = lam * c * (_ - _)
  have e : (fun y => T' y (Fin.tail I)) = fun y => c * T (lam • y) (Fin.tail I) := funext fun y => by rw [h y]; rfl
  rw [e, pd_mul_left, pd_comp_smul (fun y => T y (Fin.tail I)), mul_sub, Finset.mul_sum]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [christoffel_refine, h x]
  show lam * christoffel G (lam • x) e (I 0) (Fin.tail I i) * (c * T (lam • x) _) = _
  ring

theorem dF_refine (lam : ℝ) (G : X → M4) (a : Fin 4 → X → ℝ) (k : ℕ) : ∀ x, dF (refG lam G) (refA lam a) k x = lam ^ (k + 1) • dF G a k (lam • x) := by
  induction k with
  | zero =>
    intro x; funext I
    show curv (refA lam a) (I 0) (I 1) x = lam ^ (0 + 1) * curv a (I 0) (I 1) (lam • x)
    have h : ∀ m n, dd (refA lam a n) m x = lam * dd (a n) m (lam • x) := fun m n => pd_comp_smul (a n) lam m x
    unfold curv; rw [h, h]; ring
  | succ k ih =>
    intro x
    refine (cov_refine lam (lam ^ (k + 1)) G _ _ ih x).trans ?_
    rw [← pow_succ']; rfl

theorem riemann_refine (lam : ℝ) (G : X → M4) (x : X) (ρ σ μ ν : Fin 4) :
    riemann (refG lam G) x ρ σ μ ν = lam ^ 2 * riemann G (lam • x) ρ σ μ ν := by
  have h : ∀ a b c m, pd (fun y => christoffel (refG lam G) y a b c) m x = lam ^ 2 * pd (fun y => christoffel G y a b c) m (lam • x) := by
    intro a b c m
    simp only [christoffel_refine]
    rw [pd_mul_left lam (fun y => christoffel G (lam • y) a b c), pd_comp_smul (fun y => christoffel G y a b c)]; ring
  unfold riemann
  rw [h, h, mul_add, mul_sub, Finset.mul_sum]
  simp only [christoffel_refine]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

theorem dR_refine (lam : ℝ) (G : X → M4) (k : ℕ) : ∀ x, dR (refG lam G) k x = lam ^ (k + 2) • dR G k (lam • x) := by
  induction k with
  | zero =>
    intro x; funext I
    show ∑ e, refG lam G x (I 0) e * riemann (refG lam G) x e (I 1) (I 2) (I 3) =
      lam ^ (0 + 2) * ∑ e, G (lam • x) (I 0) e * riemann G (lam • x) e (I 1) (I 2) (I 3)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [riemann_refine]
    show G (lam • x) (I 0) e * _ = _
    ring
  | succ k ih =>
    intro x
    refine (cov_refine lam (lam ^ (k + 2)) G _ _ ih x).trans ?_
    rw [← pow_succ']; rfl

/-- **Refining the chart refines the presentation.** -/
theorem jpt_refine (lam : ℝ) (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) :
    jpt N (refG lam G) (refA lam a) x = (jpt N G a (lam • x)).refine lam := by
  have h1 : symD (refG lam G) (refA lam a) x = lam • symD G a (lam • x) := by
    refine Subtype.ext ?_
    show Matrix.of _ = lam • Matrix.of _
    ext μ ν
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have h : ∀ m n, pd (refA lam a n) m x = lam * pd (a n) m (lam • x) := fun m n => pd_comp_smul (a n) lam m x
    rw [h, h, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [christoffel_refine, christoffel_refine]
    show _ * a e (lam • x) = _
    ring
  simp only [jpt, JPt.refine, h1, JPt.mk.injEq, true_and]
  refine ⟨rfl, rfl, Prod.ext (funext fun k => dF_refine lam G a k x) (funext fun k => dR_refine lam G k x)⟩

/-- **The action under a refinement of the chart.** -/
theorem action_refine {𝓛 : JPt N → ℝ} {χ : ℝ → ℝ} (hχ : ∀ t, 0 < t → ∀ p, 𝓛 (p.refine t) = χ t * 𝓛 p) {lam : ℝ} (hl : 0 < lam)
    (G : X → M4) (a : Fin 4 → X → ℝ) :
    jointAction 𝓛 (refG lam G) (refA lam a) = χ lam * (lam ^ 4)⁻¹ * jointAction 𝓛 G a := by
  unfold jointAction
  have e : (fun x => 𝓛 (jpt N (refG lam G) (refA lam a) x) * Real.sqrt |(refG lam G x).det|) =
      fun x => (fun y => χ lam * (𝓛 (jpt N G a y) * Real.sqrt |(G y).det|)) (lam • x) := by
    funext x
    rw [jpt_refine, hχ lam hl, mul_assoc]; rfl
  rw [e, Measure.integral_comp_smul_of_nonneg volume (fun y => χ lam * (𝓛 (jpt N G a y) * Real.sqrt |(G y).det|)) lam (hR := hl.le),
    integral_const_mul, Module.finrank_fin_fun, smul_eq_mul]
  ring

end QEG.Unification.Chain
