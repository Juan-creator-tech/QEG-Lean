module

public import QEG.PaperI.HelicityBlock
public import QEG.Unification.RayCircle
public import QEG.Unification.RadiativeContent

/-!
# The return of the strain polarization is a circle (Lemma 4.1 (i), the strain of Theorem 4.3)

**Starting points**: the joint realization of Paper I (on the chain, `ChainData.toReturnJoint`): the return `Rr` of the transverse traceless block at a
transverse covector, its generator, which commutes with the rotations (`tt_gen_comm`) and squares to `−ω²` (`tt_gen_sq`), and `dimension_four`.

* `return_circle`: the return of the carrier at the history parameter `t` is `exp(β t I)`, `β ≠ 0`, with `I` the multiplication by `i` in the coordinate
  `p + i q` of the polarization plane: the return orbits are circles.
* `returnOp_circle`: the returns form the circle `AddCircle (2π)`, acting faithfully: the structure group of the phase frames of `PhaseOrigin`.
* `rotation_double`: the rotation by `θ` about the momentum is the element `2θ` of that circle: the strain has weight two.
* `return_on_ray`: the same circle on the tensors of space about the ray (`RayCircle.circleOp`), which the rotations carry from ray to ray with the same angle.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperI QEG.TT QEG.PaperI.Hist QEG.PaperI.PrimitiveRealization

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- **The element of angle `θ` of the return circle**, `exp(θ I)`, on the polarization plane. -/
noncomputable def circ2 (θ : ℝ) (s : sym0) : sym0 := sym0Equiv.symm (Complex.exp (θ * Complex.I) * sym0Equiv s)

/-- the quarter-turn -/
noncomputable def quarter (s : sym0) : sym0 := sym0Equiv.symm (Complex.I * sym0Equiv s)

theorem circ2_eq (θ : ℝ) (s : sym0) : circ2 θ s = Real.cos θ • s + Real.sin θ • quarter s := by
  apply sym0Equiv.injective
  rw [circ2, LinearEquiv.apply_symm_apply, map_add, map_smul, map_smul, quarter, LinearEquiv.apply_symm_apply, Complex.exp_mul_I]
  simp only [Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

theorem circ2_add (θ θ' : ℝ) (s : sym0) : circ2 (θ + θ') s = circ2 θ (circ2 θ' s) := by
  unfold circ2
  rw [LinearEquiv.apply_symm_apply, ← mul_assoc, ← Complex.exp_add]
  congr 3; push_cast; ring

theorem circ2_zero (s : sym0) : circ2 0 s = s := by simp [circ2]

theorem circ2_period (s : sym0) : circ2 (2 * Real.pi) s = s := by
  unfold circ2
  rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I, one_mul, LinearEquiv.symm_apply_apply]

/-- the return by the angle `θ` is trivial exactly when `θ` is a multiple of `2π` -/
theorem circ2_trivial_iff (θ : ℝ) : (∀ s, circ2 θ s = s) ↔ ∃ m : ℤ, θ = m * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 := congrArg sym0Equiv (h (sym0Equiv.symm 1))
    rw [circ2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_one] at h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨m, ?_⟩
    have h2 : (θ : ℂ) = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hm.trans ?_)
      push_cast; ring
    exact_mod_cast h2
  · rintro ⟨m, rfl⟩ s
    unfold circ2
    have : Complex.exp (((m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := Complex.exp_eq_one_iff.2 ⟨m, by push_cast; ring⟩
    rw [this, one_mul, LinearEquiv.symm_apply_apply]

/-- **The circle of the returns**: the action of `AddCircle (2π)` on the polarization plane, `θ ↦ exp(θ I)`. -/
noncomputable def returnOp : AddCircle (2 * Real.pi) → sym0 → sym0 :=
  Quotient.lift (s := QuotientAddGroup.leftRel _) circ2 fun a b h => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 h)
    have hb : b = a + m * (2 * Real.pi) := by rw [zsmul_eq_mul] at hm; linarith
    funext s
    rw [hb, circ2_add, (circ2_trivial_iff _).2 ⟨m, rfl⟩]

theorem returnOp_coe (θ : ℝ) (s : sym0) : returnOp (θ : AddCircle (2 * Real.pi)) s = circ2 θ s := rfl

/-- **The returns of the strain polarization form the circle `AddCircle (2π)`**, the structure group of the phase frames of `PhaseOrigin`: the action is by a group and it is faithful. -/
theorem returnOp_circle : (∀ s, returnOp 0 s = s) ∧ (∀ x y s, returnOp (x + y) s = returnOp x (returnOp y s)) ∧ Function.Injective returnOp := by
  have h0 : ∀ s, returnOp 0 s = s := circ2_zero
  have hadd : ∀ x y s, returnOp (x + y) s = returnOp x (returnOp y s) := by
    intro x y s
    induction x using QuotientAddGroup.induction_on with | _ a
    induction y using QuotientAddGroup.induction_on with | _ b
    exact circ2_add a b s
  refine ⟨h0, hadd, fun x y h => ?_⟩
  have h1 : ∀ s, returnOp (x - y) s = s := fun s => by
    have h2 := hadd (x - y) y (returnOp (-y) s)
    rw [sub_add_cancel, h, ← hadd, add_neg_cancel, h0] at h2
    exact h2.symm
  have h3 : x - y = 0 := by
    generalize x - y = w at h1
    induction w using QuotientAddGroup.induction_on with | _ a
    obtain ⟨m, hm⟩ := (circ2_trivial_iff a).1 h1
    exact (AddCircle.coe_eq_zero_iff (2 * Real.pi)).2 ⟨m, by rw [zsmul_eq_mul, hm]⟩
  exact sub_eq_zero.1 h3

/-- **The rotation by `θ` about the momentum is the element `2θ` of the return circle.** -/
theorem rotation_double (θ : ℝ) (s : sym0) : rotS θ s = circ2 (2 * θ) s := by
  apply sym0Equiv.injective
  rw [strain_weight_two, circ2, LinearEquiv.apply_symm_apply, rot]
  congr 2

/-- a polarization of the plane as a polarization of the block of the carrier -/
def toBlock (hn : n = 2) (s : sym0) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (s : Fin 2 → Fin 2 → ℝ) (Fin.cast hn a) (Fin.cast hn b)

theorem toBlock_tt (hn : n = 2) (s : sym0) : IsTT (toBlock hn s) := by
  subst hn
  obtain ⟨s, h1, h2⟩ := s
  refine ⟨?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [toBlock, h1]
  · simpa [toBlock, Matrix.trace, Fin.sum_univ_two] using h2

/-- every polarization of the block is of this form -/
theorem toBlock_surj (hn : n = 2) (h : Matrix (Fin n) (Fin n) ℝ) (hh : IsTT h) : ∃ s, toBlock hn s = h := by
  subst hn
  refine ⟨⟨fun a b => h a b, congrFun (congrFun hh.1 1) 0, by simpa [Matrix.trace, Fin.sum_univ_two] using hh.2⟩, ?_⟩
  ext a b; rfl

theorem toBlock_add (hn : n = 2) (s t : sym0) : toBlock hn (s + t) = toBlock hn s + toBlock hn t := rfl
theorem toBlock_smul (hn : n = 2) (c : ℝ) (s : sym0) : toBlock hn (c • s) = c • toBlock hn s := rfl

/-- **The generator of the return of the carrier is `β I`.** -/
theorem return_generator (R : JointRealization hODE M n) (hSF : PaperI.Cited.SchurFrobenius) (hSO : PaperI.Cited.SOConnected)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ hn : n = 2, ∃ β : ℝ, β ≠ 0 ∧ β ^ 2 = -(R.toPrimitiveRealization.Gb R.ξ₀ R.ξ₀ / R.toPrimitiveRealization.Gb R.ds R.ds) ∧
      ∀ s : sym0, R.tt.Ag (toBlock hn s) = β • toBlock hn (quarter s) := by
  obtain ⟨hn, -⟩ := R.dimension_four hSF hSO hFFT hU
  obtain ⟨w, hw0, hw2, hsq⟩ := R.tt_gen_sq hSF hSO hFFT hU
  refine ⟨hn, ?_⟩
  subst hn
  obtain ⟨β, hβ, e1, e2⟩ := helicity_generator (R.tt.Ag : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] _)
    (fun h hs ht => let t := R.tt.Apres h ⟨hs, ht⟩; ⟨t.1, t.2⟩) (R.tt_gen_comm hSO) w hw0 hsq
  refine ⟨β, fun h0 => hw0 (by rw [h0] at hβ; nlinarith [sq_nonneg w]), hβ.trans hw2, fun s => ?_⟩
  have hs := tt2_coords (toBlock rfl s) (toBlock_tt rfl s).1 (toBlock_tt rfl s).2
  have hq : toBlock rfl (quarter s) = (toBlock rfl s) 0 0 • !![(0 : ℝ), 1; 1, 0] - (toBlock rfl s) 0 1 • !![(1 : ℝ), 0; 0, -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [toBlock, quarter, sym0Equiv]
  have h1 : R.tt.Ag !![1, 0; 0, -1] = β • !![0, 1; 1, 0] := e1
  have h2 : R.tt.Ag !![0, 1; 1, 0] = (-β) • !![1, 0; 0, -1] := e2
  rw [hq]
  conv_lhs => rw [hs]
  rw [map_add, map_smul, map_smul, h1, h2]
  module

/-- **The return of the strain polarization is a circle**: at the history parameter `t` it is `exp(β t I)`. -/
theorem return_circle (R : JointRealization hODE M n) (hSF : PaperI.Cited.SchurFrobenius) (hSO : PaperI.Cited.SOConnected)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ hn : n = 2, ∃ β : ℝ, β ≠ 0 ∧ β ^ 2 = -(R.toPrimitiveRealization.Gb R.ξ₀ R.ξ₀ / R.toPrimitiveRealization.Gb R.ds R.ds) ∧
      ∀ (t : ℝ) (s : sym0), R.tt.Rr t (toBlock hn s) = toBlock hn (circ2 (β * t) s) := by
  obtain ⟨hn, β, h0, h2, hA⟩ := return_generator R hSF hSO hFFT hU
  refine ⟨hn, β, h0, h2, fun t s => ?_⟩
  have hqq : ∀ s : sym0, quarter (quarter s) = -s := fun s => by
    apply sym0Equiv.injective
    rw [quarter, quarter, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_neg, ← mul_assoc, Complex.I_mul_I]; ring
  -- the return undone by the circle is constant
  have key : ∀ (s : sym0) (t : ℝ), R.tt.Rr t (toBlock hn (circ2 (-(β * t)) s)) = toBlock hn s := by
    intro s t
    let F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Real.cos (β * t) • R.tt.Rr t (toBlock hn s) - Real.sin (β * t) • R.tt.Rr t (toBlock hn (quarter s))
    have hF : ∀ t, F t = R.tt.Rr t (toBlock hn (circ2 (-(β * t)) s)) := fun t => by
      rw [circ2_eq, Real.cos_neg, Real.sin_neg, toBlock_add, toBlock_smul, toBlock_smul, map_add, map_smul, map_smul]
      simp only [F]; module
    have hd : ∀ t, HasDerivAt F 0 t := fun t => by
      have hβ : HasDerivAt (fun t : ℝ => β * t) β t := by simpa using (hasDerivAt_id t).const_mul β
      have h3 := ((Real.hasDerivAt_cos (β * t)).comp t hβ).smul (R.tt.hgen t (toBlock hn s))
      have h4 := ((Real.hasDerivAt_sin (β * t)).comp t hβ).smul (R.tt.hgen t (toBlock hn (quarter s)))
      refine (h3.sub h4).congr_deriv ?_
      rw [hA, hA, hqq, map_smul, map_smul, show toBlock hn (-s) = -toBlock hn s from rfl, map_neg]
      simp only [Function.comp]
      module
    have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    rw [← hF, hconst]
    simp [F, R.tt.hR0]
  have h5 := key (circ2 (β * t) s) t
  rwa [← circ2_add, neg_add_cancel, circ2_zero] at h5

/-- **The circle about the ray**: on the tensors of space transverse to the ray the element of angle `θ` is conjugation by the rotation of angle `θ/2`. The
rotations carry it from ray to ray with the same angle (`RayCircle.circle_identified`, `circle_identified_indep`, `one_circle_rays`). -/
theorem return_on_ray (θ : ℝ) (s : sym0) : RayCircle.circleOp RayCircle.e₃ θ (RayCircle.embT s) = RayCircle.embT (circ2 θ s) := by
  rw [(RayCircle.circleOp_weight θ s).1, rotation_double]
  congr 3; ring

end QEG.Unification.Chain
