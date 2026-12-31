module

public import QEG.PaperVN.FastParamSetN
public import QEG.PaperVN.CoupledOrbitN

/-!
# The chart remainder of the block step on discs around the box (Paper V, Supplement, Lemma S1.44, step «Dependence
on the block parameters», twelfth part)

`chart_discs`: from the cited interacting resolvent at complex block parameters on `UP γ`, the chart remainder `FP`
of the block step, along the fixed point `EfixP`, is holomorphic along each coordinate on the closed discs of radius
`10²⁰γ²` (quartics) and `10²⁰γ` (masses) around every real point of the box `0.7 ≤ u/src ≤ 1.1`, `0 ≤ μτ ≤ M`,
`−5γ ≤ μS ≤ 0`, and bounded there by `10¹⁹γ³`: the hypothesis `hH` of `coupled_orbit`.
-/

@[expose] public section

namespace QEG.PaperVN.FastParamChart

open Complex Metric QEG.PaperVN.FastParam QEG.PaperVN.FastParamSet QEG.PaperVN.FastParamRem
  QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastComplexBound QEG.PaperVN.FastHermite
  QEG.PaperVN.EtaRemainder QEG.PaperVN.Coupled QEG.PaperVN.FastMult QEG.PaperVN.FastComplex

/-- the box of real block parameters -/
noncomputable def loB (γ : ℝ) : Fin 5 → ℝ := ![0.7 * (9 * γ), 0.7 * (6 * γ), 0.7 * γ, 0, -(5 * γ)]

/-- the box of real block parameters -/
noncomputable def hiB (γ M : ℝ) : Fin 5 → ℝ := ![1.1 * (9 * γ), 1.1 * (6 * γ), 1.1 * γ, M, 0]

/-- the radii of the discs -/
noncomputable def radB (γ : ℝ) : Fin 5 → ℝ := ![1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ, 1e20 * γ]

/-- **The closed discs around the box lie in `UP γ`.** -/
theorem disc_mem {γ M : ℝ} (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {x : Fin 5 → ℝ}
    (hx : ∀ j, loB γ j ≤ x j ∧ x j ≤ hiB γ M j) (j : Fin 5) {w : ℂ} (hw : ‖w - (x j : ℂ)‖ ≤ radB γ j) :
    Function.update (cpxN x) j w ∈ UP γ := by
  have hre : |w.re - x j| ≤ radB γ j := by
    have := abs_re_le_norm (w - (x j : ℂ)); simpa using this.trans hw
  have him : |w.im| ≤ radB γ j := by
    have := abs_im_le_norm (w - (x j : ℂ)); simpa using this.trans hw
  have hg2 : γ ^ 2 ≤ 5.228e-96 * γ := by nlinarith
  have hq : 1e20 * γ ^ 2 ≤ γ / 1e12 := by nlinarith
  have hm : 1e20 * γ ≤ 1e-75 := by nlinarith
  obtain ⟨a0, b0⟩ := hx 0; obtain ⟨a1, b1⟩ := hx 1; obtain ⟨a2, b2⟩ := hx 2
  obtain ⟨a3, -⟩ := hx 3; obtain ⟨a4, b4⟩ := hx 4
  simp only [loB, hiB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four] at a0 b0 a1 b1 a2 b2 a3 a4 b4
  rw [abs_le] at hre
  fin_cases j <;>
    simp only [radB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three,
      Matrix.cons_val_four] at hre him <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update, cpxN] <;>
    first
    | linarith
    | (rw [abs_lt]; constructor <;> linarith [abs_le.mp him])
    | (have := abs_le.mp him; rw [abs_lt]; constructor <;> linarith)
    | positivity
    | (norm_num; positivity)

variable {γ : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (QEG.PaperVN.FastHermite.L2vac m0τ (m0S γ)))
  (hb0 : b 0 = QEG.PaperVN.FastHermite.vacOne m0τ (m0S γ)) (hr : Rec b)

set_option allowUnsafeReducibility true in
attribute [local irreducible] REP REPa psiP phiP v0P S2P TofP EfixP vertP in
set_option maxHeartbeats 2000000 in
include hb0 hr in
/-- **The hypothesis `hH` of `coupled_orbit`, derived.** -/
theorem chart_discs (hχ : QEG.PaperVN.FastCell.ChiSq6) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (M : ℝ)
    (hFP : FeshbachFamilyP b hb0 hr (UP γ) (1e7 * γ)) :
    ∃ G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock,
      FeshbachOut b hb0 hr (UP γ) (1e7 * γ) G ∧ IsFixP b hb0 hr G (EfixP b hb0 hr G) (UP γ) ∧
      ∀ i, ∀ x : Fin 5 → ℝ, (∀ j, loB γ j ≤ x j ∧ x j ≤ hiB γ M j) → ∀ j,
        DiffContOnCl ℂ (fun w => FP b hb0 hr G (EfixP b hb0 hr G) i (Function.update (cpxN x) j w))
          (ball (x j : ℂ) (radB γ j)) ∧
        ∀ w ∈ sphere (x j : ℂ) (radB γ j),
          ‖FP b hb0 hr G (EfixP b hb0 hr G) i (Function.update (cpxN x) j w)‖ ≤ 1e19 * γ ^ 3 := by
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨G, hout⟩ := FeshbachOut_of b hb0 hr hFP (fun p hp z hz y => vertP_lower hγ0 hγ1 hp hz y)
    (fun p hp j => omg_ge hγ0 hγ1 hp j)
  obtain ⟨hnum, hres, hres2, hT, hS, -⟩ := id hout
  have hmin : -(1 / 4) ≤ min m0τ (m0S γ) := by unfold m0τ m0S; refine le_min ?_ ?_ <;> nlinarith
  have hvac : ∀ p ∈ UP γ, ∀ z, nc z ≤ 1 → ‖psiP b hb0 hr p z‖ ≤ 3e3 * γ ∧ ‖phiP b hb0 hr p z‖ ≤ 3e3 * γ ∧
      ‖v0P b hb0 hr p z‖ ≤ 3e3 * γ := by
    intro p hp z hz
    obtain ⟨a, c, d, -⟩ := QEG.PaperVN.FastParamVac.vacP_bounds b hb0 hr p z (vacP_UP hχ hγ0 hγ1 hp hz)
      (by positivity)
    exact ⟨a, c, d⟩
  have hfix := EfixP_spec b hb0 hr hγ0 hγ1 (by positivity) le_rfl (by linarith) hvac G hnum hres
  refine ⟨G, hout, hfix, ?_⟩
  have hK : ∀ p ∈ UP γ, ∀ (X : Fin 6 → ℝ) (s : ℂ), nc (s • cpx X) ≤ 1 →
      ‖rP b hb0 hr G (EfixP b hb0 hr G) p (s • cpx X)‖ ≤ 3.3e15 * γ ^ 3 := by
    intro p hp X s hs
    refine sphereP b hb0 hr hmin (κ := 1) (δ := 1e-74) (ε := γ / 1e9) hγ0 hγ1 (by positivity) le_rfl
      (by positivity) (by nlinarith) (by norm_num) zero_le_one (by norm_num) G hnum hres hres2 hvac
      (fun p hp j => omg_ge hγ0 hγ1 hp j) ?_ (fun p hp j => kapP_bounds hγ0 hγ1 hp j) hp X s hs
    intro p hp
    obtain ⟨l0, u0, l1, u1, l2, u2, i0, i1, i2, -⟩ := hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      first | linarith | linarith [abs_le.mp i0.le] | linarith [abs_le.mp i1.le] | linarith [abs_le.mp i2.le]
  intro i x hx j
  have hmem : ∀ w ∈ closedBall (x j : ℂ) (radB γ j), Function.update (cpxN x) j w ∈ UP γ := by
    intro w hw; rw [mem_closedBall, dist_eq_norm] at hw; exact disc_mem hγ hγ1 hx j hw
  have han := FP_analytic b hb0 hr (isOpen_UP γ) G (EfixP b hb0 hr G) (hT _ hfix) (hS) i
  have hupd : Differentiable ℂ (fun w : ℂ => Function.update (cpxN x) j w) :=
    (contDiff_update 1 (cpxN x) j).differentiable (by norm_num)
  have hr0 : 0 < radB γ j := by fin_cases j <;> simp [radB] <;> positivity
  refine ⟨DifferentiableOn.diffContOnCl fun w hw => ?_, fun w hw => ?_⟩
  · rw [closure_ball _ hr0.ne'] at hw
    exact ((han _ (hmem w hw)).differentiableAt.comp w (hupd w)).differentiableWithinAt
  · have hw' : w ∈ closedBall (x j : ℂ) (radB γ j) := sphere_subset_closedBall hw
    have hb := FP_bound b hb0 hr G (EfixP b hb0 hr G) (hT _ hfix) hS hK (hmem w hw') i
    refine hb.trans ?_
    have : (0 : ℝ) ≤ γ ^ 3 := by positivity
    have e : 192 * (3.3e15 * γ ^ 3 / (9 / 10) ^ 4) = (192 * 3.3e15 / (9 / 10) ^ 4) * γ ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by norm_num) this

end QEG.PaperVN.FastParamChart
