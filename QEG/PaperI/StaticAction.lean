module

public import QEG.PaperI.GreenTailComposed
public import QEG.FierzPauli

/-!
# Paper I, Proposition «Universal infrared static Green tail»: the static Euler–Lagrange equations

The leading static action of the scalar sector (proof of Proposition «Universal infrared static
Green tail», (ii), in position space):
`S[φ, τ] = ∫ z(¼|∇τ|² − ∇τ·∇φ) + ρ φ + ½ J_⊥ τ`, `ρ = J^{uu}`, `J_⊥ = γ_{ij}J^{ij}`.

* `ibp_dir`, `ibp_grad`: `∫ ∇u·∇f = −∫ u Δf` for `u ∈ C¹` and a compactly supported `f ∈ C²`.
* `staticAction_var_φ`, `staticAction_var_τ`: the variation of the action under a compactly supported
  `C²` variation of `φ` (resp. `τ`) is `ε V` (resp. `ε V + ε² W`), with `V` the first variation.
* `static_EL`: stationarity of the action under every such variation (zero derivative at `ε = 0`)
  gives the weak static field equations `hEφ`, `hEτ` of `universal_green_tail_EL`.
* `universal_green_tail_action`: the universal tail from the stationarity of the static action.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory QEG.Green

local notation "e" i => EuclideanSpace.single (i : Fin 3) (1 : ℝ)


/-- One integration by parts along `v` against a compactly supported `C²` test function. -/
theorem ibp_dir (u f : EuclideanSpace ℝ (Fin 3) → ℝ) (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ x, fderiv ℝ u x v * fderiv ℝ f x v =
      -∫ x, u x * fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  set G := fun y => fderiv ℝ f y v
  have hG : ContDiff ℝ 1 G := by
    have : ContDiff ℝ 1 (fun y => fderiv ℝ f y) := hf.fderiv_right (by norm_num)
    exact this.clm_apply contDiff_const
  have hGcs : HasCompactSupport G := hcs.fderiv_apply (𝕜 := ℝ) v
  have hcu : Continuous fun x => fderiv ℝ u x v :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcG' : Continuous fun x => fderiv ℝ G x v :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h1 : Integrable fun x => fderiv ℝ u x v * G x :=
    (hcu.mul hG.continuous).integrable_of_hasCompactSupport hGcs.mul_left
  have h2 : Integrable fun x => u x * fderiv ℝ G x v :=
    (hu.continuous.mul hcG').integrable_of_hasCompactSupport (hGcs.fderiv_apply (𝕜 := ℝ) v).mul_left
  have h3 : Integrable fun x => u x * G x :=
    (hu.continuous.mul hG.continuous).integrable_of_hasCompactSupport hGcs.mul_left
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => hu.differentiable (by norm_num) x) (fun x _ => hG.differentiable (by norm_num) x)
  rw [this, neg_neg]

/-- `∇u·∇w` in the orthonormal coordinates. -/
noncomputable def gradDot (u w : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ u x (e i) * fderiv ℝ w x (e i)

/-- **`∫ ∇u·∇f = −∫ u Δf`.** -/
theorem ibp_grad (u f : E3 → ℝ) (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) : ∫ x, gradDot u f x = -∫ x, u x * lap f x := by
  have hint : ∀ i : Fin 3, Integrable fun x => fderiv ℝ u x (e i) * fderiv ℝ f x (e i) := by
    intro i
    have hcu : Continuous fun x => fderiv ℝ u x (e i) :=
      (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcf : Continuous fun x => fderiv ℝ f x (e i) :=
      (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hcu.mul hcf).integrable_of_hasCompactSupport (hcs.fderiv_apply (𝕜 := ℝ) (e i)).mul_left
  have hint2 : ∀ i : Fin 3,
      Integrable fun x => u x * fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) := by
    intro i
    have hG : ContDiff ℝ 1 (fun y => fderiv ℝ f y (e i)) :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hc : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) :=
      (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hu.continuous.mul hc).integrable_of_hasCompactSupport
      ((hcs.fderiv_apply (𝕜 := ℝ) (e i)).fderiv_apply (𝕜 := ℝ) (e i)).mul_left
  simp only [gradDot, lap]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hint2 i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp_dir u f hu hf hcs (e i)

/-- The leading static Lagrangian density of the scalar sector. -/
noncomputable def staticL (z : ℝ) (ρ JT φ τ : E3 → ℝ) (x : E3) : ℝ :=
  z * ((1 / 4) * gradDot τ τ x - gradDot τ φ x) + ρ x * φ x + (1 / 2) * JT x * τ x

theorem gradDot_add_right (u w f : E3 → ℝ) (hw : Differentiable ℝ w) (hf : Differentiable ℝ f)
    (ε : ℝ) (x : E3) : gradDot u (fun y => w y + ε * f y) x = gradDot u w x + ε * gradDot u f x := by
  have h : fderiv ℝ (fun y => w y + ε * f y) x = fderiv ℝ w x + ε • fderiv ℝ f x := by
    rw [fderiv_fun_add (hw x) ((hf x).const_mul ε), fderiv_const_mul (hf x)]
  simp only [gradDot, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem gradDot_comm (u w : E3 → ℝ) (x : E3) : gradDot u w x = gradDot w u x := by
  simp only [gradDot]; exact Finset.sum_congr rfl fun i _ => by ring

theorem gradDot_add_left (u w f : E3 → ℝ) (hu : Differentiable ℝ u) (hf : Differentiable ℝ f)
    (ε : ℝ) (x : E3) : gradDot (fun y => u y + ε * f y) w x = gradDot u w x + ε * gradDot f w x := by
  rw [gradDot_comm, gradDot_add_right w u f hu hf, gradDot_comm w u, gradDot_comm w f]

/-- Continuity of `∇u·∇f` for `C¹` fields. -/
theorem gradDot_continuous (u w : E3 → ℝ) (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    Continuous (gradDot u w) := by
  unfold gradDot
  exact continuous_finsetSum _ fun i _ =>
    ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const)

theorem gradDot_compact (u f : E3 → ℝ) (hcs : HasCompactSupport f) :
    HasCompactSupport (gradDot u f) := by
  unfold gradDot
  refine HasCompactSupport.intro' (K := tsupport f) hcs (isClosed_tsupport f) fun x hx => ?_
  have h0 : fderiv ℝ f x = 0 := by
    apply HasFDerivAt.fderiv
    have : f =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact (hasFDerivAt_const 0 x).congr_of_eventuallyEq this
  simp [h0]

/-- **Stationarity of the static action ⇒ the weak static field equations.** -/
theorem static_EL {z : ℝ} {ρ JT φ τ : E3 → ℝ} (hρ : Continuous ρ) (hJ : Continuous JT)
    (hφ : ContDiff ℝ 1 φ) (hτ : ContDiff ℝ 1 τ)
    (hstatφ : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      HasDerivAt (fun ε : ℝ => ∫ x, staticL z ρ JT (fun y => φ y + ε * f y) τ x -
        staticL z ρ JT φ τ x) 0 0)
    (hstatτ : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      HasDerivAt (fun ε : ℝ => ∫ x, staticL z ρ JT φ (fun y => τ y + ε * f y) x -
        staticL z ρ JT φ τ x) 0 0) :
    (∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      z * (∫ x, τ x * lap f x) + (∫ x, ρ x * f x) = 0) ∧
    (∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      -(1 / 2) * z * (∫ x, τ x * lap f x) + z * (∫ x, φ x * lap f x) +
        (1 / 2) * (∫ x, JT x * f x) = 0) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hτd : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  constructor
  · intro f hf hcs
    have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    set V := ∫ x, (-(z * gradDot τ f x) + ρ x * f x)
    have hfun : (fun ε : ℝ => ∫ x, staticL z ρ JT (fun y => φ y + ε * f y) τ x -
        staticL z ρ JT φ τ x) = fun ε => ε * V := by
      funext ε
      rw [← integral_const_mul]; congr 1; funext x
      simp only [staticL, gradDot_add_right τ φ f hφd hfd]; ring
    have hd := hstatφ f hf hcs
    rw [hfun] at hd
    have hV : V = 0 := by
      have := (hasDerivAt_id (0 : ℝ)).mul_const V
      simp only [id, one_mul] at this
      exact this.unique hd
    have i1 : Integrable fun x => z * gradDot τ f x :=
      ((gradDot_continuous τ f hτ hf1).const_mul z).integrable_of_hasCompactSupport
        (gradDot_compact τ f hcs).mul_left
    have i2 : Integrable fun x => ρ x * f x :=
      (hρ.mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
    have hVe : V = z * (∫ x, τ x * lap f x) + ∫ x, ρ x * f x := by
      simp only [V]
      have i1n : Integrable fun x => -(z * gradDot τ f x) := i1.neg
      rw [integral_add i1n i2, integral_neg, integral_const_mul, ibp_grad τ f hτ hf hcs]
      ring
    linarith
  · intro f hf hcs
    have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    set V := ∫ x, (z * ((1 / 2) * gradDot τ f x - gradDot φ f x) + (1 / 2) * JT x * f x)
    set Wq := ∫ x, z * (1 / 4) * gradDot f f x
    have iV : Integrable fun x =>
        z * ((1 / 2) * gradDot τ f x - gradDot φ f x) + (1 / 2) * JT x * f x := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (continuous_const.mul ((continuous_const.mul (gradDot_continuous τ f hτ hf1)).sub
          (gradDot_continuous φ f hφ hf1))).add ((continuous_const.mul hJ).mul hf.continuous)
      · exact (((gradDot_compact τ f hcs).mul_left.sub (gradDot_compact φ f hcs)).mul_left).add
          hcs.mul_left
    have iW : Integrable fun x => z * (1 / 4) * gradDot f f x :=
      ((gradDot_continuous f f hf1 hf1).const_mul _).integrable_of_hasCompactSupport
        (gradDot_compact f f hcs).mul_left
    have hfun : (fun ε : ℝ => ∫ x, staticL z ρ JT φ (fun y => τ y + ε * f y) x -
        staticL z ρ JT φ τ x) = fun ε => ε * V + ε ^ 2 * Wq := by
      funext ε
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iV.const_mul ε)
        (iW.const_mul _)]
      congr 1; funext x
      simp only [staticL, gradDot_add_right (fun y => τ y + ε * f y) τ f hτd hfd,
        gradDot_add_left τ τ f hτd hfd, gradDot_add_left τ φ f hτd hfd, gradDot_add_left τ f f hτd hfd,
        gradDot_comm f τ x, gradDot_comm f φ x]
      ring
    have hd := hstatτ f hf hcs
    rw [hfun] at hd
    have hV : V = 0 := by
      have hder : HasDerivAt (fun ε : ℝ => ε * V + ε ^ 2 * Wq) V 0 := by
        have h := ((hasDerivAt_id' (0 : ℝ)).mul_const V).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const Wq)
        convert h using 1; simp
      exact hder.unique hd
    have i1 : Integrable fun x => z * ((1 / 2) * gradDot τ f x) :=
      ((continuous_const.mul (gradDot_continuous τ f hτ hf1)).const_mul z).integrable_of_hasCompactSupport
        (gradDot_compact τ f hcs).mul_left.mul_left
    have i2 : Integrable fun x => z * gradDot φ f x :=
      ((gradDot_continuous φ f hφ hf1).const_mul z).integrable_of_hasCompactSupport
        (gradDot_compact φ f hcs).mul_left
    have i3 : Integrable fun x => (1 / 2) * JT x * f x :=
      ((continuous_const.mul hJ).mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
    have hVe : V = -(1 / 2) * z * (∫ x, τ x * lap f x) + z * (∫ x, φ x * lap f x) +
        (1 / 2) * (∫ x, JT x * f x) := by
      have hsplit : V = (∫ x, z * ((1 / 2) * gradDot τ f x)) - (∫ x, z * gradDot φ f x) +
          ∫ x, (1 / 2) * JT x * f x := by
        have i12 : Integrable fun a => z * ((1 / 2) * gradDot τ f a) - z * gradDot φ f a := i1.sub i2
        rw [← integral_sub i1 i2, ← integral_add i12 i3]
        simp only [V]; congr 1; funext x; ring
      rw [hsplit, integral_const_mul, integral_const_mul, integral_const_mul,
        ibp_grad τ f hτ hf hcs, ibp_grad φ f hφ hf hcs]
      have e3 : ∫ x, (1 / 2) * JT x * f x = (1 / 2) * ∫ x, JT x * f x := by
        rw [← integral_const_mul]; congr 1; funext x; ring
      rw [e3]; ring
    linarith

/-- **The static scalar action is the Fierz–Pauli action on the static scalar block** (proof of
Proposition «Universal infrared static Green tail», (ii)). At static `k = (0, 0, 0, κ)`, on the
scalar block in the chart `b = ψ = 0` (`h_uu = φ`, transverse trace part `½τ δ_AB`, `h_nn = h_un = 0`),
the Fierz–Pauli Lagrangian with coefficients `(−1, 2, −2, 1)` is `2κ²(¼τ² − τφ)`; with the static
normalization `z/2` and `κ² ↔ |∇|²` this is the gradient part of `staticL`. -/
theorem fp_static_scalar (κ φ τ : ℝ) :
    QEG.FP.Lag ![0, 0, 0, κ] ![-1, 2, -2, 1]
      (fun μ ν => if μ = ν then ![φ, τ / 2, τ / 2, 0] μ else 0) =
      2 * κ ^ 2 * ((1 / 4) * τ ^ 2 - τ * φ) := by
  simp [QEG.FP.Lag, QEG.FP.k2, QEG.FP.hh, QEG.FP.hk2, QEG.FP.hkk, QEG.FP.hK, QEG.FP.tr,
    QEG.FP.raise, QEG.FP.η, Fin.sum_univ_four]
  ring

/-- **Proposition «Universal infrared static Green tail», from the stationarity of the static
action.** The weak field equations are not assumed: they are the first variations of the leading
static action of the scalar sector (`static_EL`). -/
theorem universal_green_tail_action (hWL : Cited.WeylLiouville) {K : Set (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} (hS : Tail.StaticStress K S) {ρ : (Fin 3 → ℝ) → ℝ}
    (hρ : Continuous ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : Fin 3 → ℝ, R < ‖WithLp.toLp 2 x‖ → ρ x = 0 ∧ ∀ i, S x i i = 0)
    {z : ℝ} (hz : 0 < z) {φ τ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hτ : ContDiff ℝ 1 τ)
    (hdec : ∃ C R' : ℝ, ∀ x : E3, R' ≤ ‖x‖ → |φ x| ≤ C / ‖x‖)
    (hstatφ : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      HasDerivAt (fun ε : ℝ => ∫ x, staticL z (fun y => ρ (WithLp.ofLp y))
        (fun y => ∑ i, S (WithLp.ofLp y) i i) (fun y => φ y + ε * f y) τ x -
        staticL z (fun y => ρ (WithLp.ofLp y)) (fun y => ∑ i, S (WithLp.ofLp y) i i) φ τ x) 0 0)
    (hstatτ : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      HasDerivAt (fun ε : ℝ => ∫ x, staticL z (fun y => ρ (WithLp.ofLp y))
        (fun y => ∑ i, S (WithLp.ofLp y) i i) φ (fun y => τ y + ε * f y) x -
        staticL z (fun y => ρ (WithLp.ofLp y)) (fun y => ∑ i, S (WithLp.ofLp y) i i) φ τ x) 0 0) :
    ∀ᵐ x, 2 * R ≤ ‖x‖ →
      |φ x - (∫ y, ρ y) / (8 * Real.pi * z * ‖x‖)| ≤
        2 * R * (∫ y : E3, |ρ (WithLp.ofLp y) + ∑ i, S (WithLp.ofLp y) i i|) /
          (8 * Real.pi * z * ‖x‖ ^ 2) := by
  have h0 : Continuous fun y : E3 => WithLp.ofLp y := PiLp.continuous_ofLp 2 _
  have hρ' : Continuous fun y : E3 => ρ (WithLp.ofLp y) := hρ.comp h0
  have hJ' : Continuous fun y : E3 => ∑ i, S (WithLp.ofLp y) i i :=
    continuous_finsetSum _ fun i _ => ((hS.smooth i i).continuous).comp h0
  obtain ⟨hEφ, hEτ⟩ := static_EL hρ' hJ' hφ hτ hstatφ hstatτ
  exact universal_green_tail_EL hWL hS hρ hR hsupp hz hφ.continuous.locallyIntegrable hdec hEφ hEτ

end QEG.PaperI
