module

public import QEG.PaperI.Spectral
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Paper I, §4: persistence, the Lorentzian signature, the frame groups

* Theorem «Persistence is the recurrence of the primitive return».
  - (c) ⇒ (b): `persistent_bounded` (energy of each normal mode is conserved);
  - every history is a sum of normal modes: `persistent_normal_modes` (energy uniqueness);
  - (c) ⇒ (a): `persistent_recurrent` (`simultaneous_return`, compactness of the torus);
  - (b) ⇒ (c): `Cited.BoundedOrbitsDiagonal` (Paper I, reciprocity), (a) ⇒ (b):
    `Cited.RecurrentLinearBounded` (Jordan form);
  - the return on the retained block: `return_period`, `return_no_dilation`,
    `return_nontrivial`, `pole_content_single`, `orbits_are_histories`,
    `persistence_return` (`K = ω² M`, `ω² > 0`).
* Theorem «Lorentzian signature and timelike history direction»: `hyperbolic_return_excluded`,
  `negdef_of_semidef_nondeg`, `characteristic_sign`, `real_roots`.
* Corollary «Derived local Lorentz and spatial frame groups»: `spatial_metric`.
-/

@[expose] public section

namespace QEG.PaperI

open Filter Topology

/-! ## Normal modes -/

/-- **Energy of a normal mode is conserved.** -/
theorem mode_energy {v v' : ℝ → ℝ} {d : ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (-(d * v t)) t) (t : ℝ) :
    v' t ^ 2 + d * v t ^ 2 = v' 0 ^ 2 + d * v 0 ^ 2 := by
  have hE : ∀ t, HasDerivAt (fun t => v' t ^ 2 + d * v t ^ 2) 0 t := fun t => by
    have := ((hv' t).pow 2).add (((hv t).pow 2).const_mul d)
    convert this using 1; push_cast; ring
  exact is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
    (fun t => (hE t).deriv) t 0

/-- A positive normal mode is bounded. -/
theorem mode_bounded {v v' : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (-(d * v t)) t) (t : ℝ) :
    |v t| ≤ Real.sqrt ((v' 0 ^ 2 + d * v 0 ^ 2) / d) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ hd, ← mode_energy hv hv' t]
  nlinarith [sq_nonneg (v' t)]

/-- A positive normal mode with vanishing Cauchy data vanishes. -/
theorem mode_unique {v v' : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (-(d * v t)) t) (h0 : v 0 = 0) (h0' : v' 0 = 0) (t : ℝ) :
    v t = 0 := by
  have := mode_bounded hd hv hv' t
  rw [h0, h0'] at this
  simpa using this

/-- The explicit normal mode `A cos(√d t) + (B/√d) sin(√d t)`. -/
noncomputable def modeFun (d A B : ℝ) (t : ℝ) : ℝ :=
  A * Real.cos (Real.sqrt d * t) + B / Real.sqrt d * Real.sin (Real.sqrt d * t)

/-- Its velocity. -/
noncomputable def modeVel (d A B : ℝ) (t : ℝ) : ℝ :=
  -A * Real.sqrt d * Real.sin (Real.sqrt d * t) + B * Real.cos (Real.sqrt d * t)

theorem modeFun_deriv {d : ℝ} (hd : 0 < d) (A B t : ℝ) :
    HasDerivAt (modeFun d A B) (modeVel d A B t) t ∧
      HasDerivAt (modeVel d A B) (-(d * modeFun d A B t)) t := by
  have hr : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
  have hl := (hasDerivAt_id t).const_mul (Real.sqrt d)
  simp only [id, mul_one] at hl
  constructor
  · convert ((hl.cos.const_mul A).add (hl.sin.const_mul (B / Real.sqrt d))) using 1
    · funext y; rfl
    · show -A * Real.sqrt d * Real.sin (Real.sqrt d * t) + B * Real.cos (Real.sqrt d * t) = _
      field_simp
  · convert (((hl.sin.const_mul (-A * Real.sqrt d))).add (hl.cos.const_mul B)) using 1
    · funext y; rfl
    show _ = -A * Real.sqrt d * (Real.cos (Real.sqrt d * t) * Real.sqrt d) +
      B * (-Real.sin (Real.sqrt d * t) * Real.sqrt d)
    show -(d * (A * Real.cos (Real.sqrt d * t) + B / Real.sqrt d * Real.sin (Real.sqrt d * t))) = _
    field_simp
    linear_combination (A * Real.cos (Real.sqrt d * t) * Real.sqrt d +
      B * Real.sin (Real.sqrt d * t)) * hsq

theorem modeFun_zero (d A B : ℝ) : modeFun d A B 0 = A := by
  rw [modeFun, mul_zero, Real.cos_zero, Real.sin_zero]; ring
theorem modeVel_zero (d A B : ℝ) : modeVel d A B 0 = B := by
  rw [modeVel, mul_zero, Real.cos_zero, Real.sin_zero]; ring

/-- **Every positive normal mode is the explicit one with its Cauchy data.** -/
theorem mode_eq_explicit {v v' : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (-(d * v t)) t) (t : ℝ) :
    v t = modeFun d (v 0) (v' 0) t ∧ v' t = modeVel d (v 0) (v' 0) t := by
  have hm := fun t => modeFun_deriv hd (v 0) (v' 0) t
  have hw : ∀ t, HasDerivAt (fun t => v t - modeFun d (v 0) (v' 0) t)
      (v' t - modeVel d (v 0) (v' 0) t) t := fun t => (hv t).sub (hm t).1
  have hw' : ∀ t, HasDerivAt (fun t => v' t - modeVel d (v 0) (v' 0) t)
      (-(d * (v t - modeFun d (v 0) (v' 0) t))) t := fun t => by
    convert (hv' t).sub (hm t).2 using 1; ring
  have h1 := mode_unique hd hw hw' (by simp [modeFun_zero]) (by simp [modeVel_zero]) t
  -- velocity: the difference has zero energy at every time
  have hE := mode_energy hw hw' t
  simp only [modeFun_zero, modeVel_zero, sub_self] at hE
  rw [h1] at hE
  have h2 : v' t - modeVel d (v 0) (v' 0) t = 0 := by
    have : (v' t - modeVel d (v 0) (v' 0) t) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  exact ⟨by linarith, by linarith⟩

/-! ## The normal-mode decomposition of the persistent block -/

section Persistent

variable {n : ℕ}

open Matrix

/-- `P u` along a history: derivative of a linear image. -/
theorem mulVec_hasDerivAt (P : Matrix (Fin n) (Fin n) ℝ) {u : ℝ → Fin n → ℝ} {u' : Fin n → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) : HasDerivAt (fun t => P *ᵥ u t) (P *ᵥ u') t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp hu j).const_mul (P i j)

/-- Normal coordinates of a history of `ü + W u = 0`, `W = P⁻¹ D P`: each component solves
`v̈_i + d_i v_i = 0`. -/
theorem normal_coordinates {W P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hP : P.det ≠ 0)
    (hW : W = P⁻¹ * Matrix.diagonal d * P) {u u' : ℝ → Fin n → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (-(W *ᵥ u t)) t) (i : Fin n) :
    (∀ t, HasDerivAt (fun t => (P *ᵥ u t) i) ((P *ᵥ u' t) i) t) ∧
      ∀ t, HasDerivAt (fun t => (P *ᵥ u' t) i) (-(d i * (P *ᵥ u t) i)) t := by
  have hPW : P * W = Matrix.diagonal d * P := by
    rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP), Matrix.one_mul]
  refine ⟨fun t => hasDerivAt_pi.mp (mulVec_hasDerivAt P (hu t)) i, fun t => ?_⟩
  have := hasDerivAt_pi.mp (mulVec_hasDerivAt P (hu' t)) i
  convert this using 1
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hPW, ← Matrix.mulVec_mulVec, Pi.neg_apply,
    Matrix.mulVec_diagonal]

/-- **(c) ⇒ (b).** If `M⁻¹K = P⁻¹ D P` with `D > 0`, every history is bounded. -/
theorem persistent_bounded {W P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hP : P.det ≠ 0)
    (hd : ∀ i, 0 < d i) (hW : W = P⁻¹ * Matrix.diagonal d * P) {u u' : ℝ → Fin n → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (-(W *ᵥ u t)) t) :
    ∃ B, ∀ t, ‖u t‖ ≤ B := by
  set C : Fin n → ℝ := fun i => Real.sqrt (((P *ᵥ u' 0) i ^ 2 + d i * (P *ᵥ u 0) i ^ 2) / d i)
  have hv : ∀ t i, |(P *ᵥ u t) i| ≤ C i := fun t i =>
    mode_bounded (hd i) (normal_coordinates hP hW hu hu' i).1
      (normal_coordinates hP hW hu hu' i).2 t
  have hinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP)
  refine ⟨∑ j, ∑ i, |P⁻¹ j i| * C i, fun t => ?_⟩
  have hu_eq : u t = P⁻¹ *ᵥ (P *ᵥ u t) := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hS : 0 ≤ ∑ j, ∑ i, |P⁻¹ j i| * C i :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hS).mpr fun j => ?_
  rw [hu_eq, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ i, P⁻¹ j i * (P *ᵥ u t) i| ≤ ∑ i, |P⁻¹ j i * (P *ᵥ u t) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |P⁻¹ j i| * C i := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv t i) (abs_nonneg _)
    _ ≤ ∑ j, ∑ i, |P⁻¹ j i| * C i :=
        Finset.single_le_sum (f := fun j => ∑ i, |P⁻¹ j i| * C i)
          (fun j _ => Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
            (Real.sqrt_nonneg _)) (Finset.mem_univ j)

/-- The state of the persistent block as a continuous function of the mode phases. -/
noncomputable def modeState (P : Matrix (Fin n) (Fin n) ℝ) (d A B : Fin n → ℝ)
    (θ : Fin n → Real.Angle) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (P⁻¹ *ᵥ fun i => A i * Real.Angle.cos (θ i) + B i / Real.sqrt (d i) * Real.Angle.sin (θ i),
   P⁻¹ *ᵥ fun i => -A i * Real.sqrt (d i) * Real.Angle.sin (θ i) + B i * Real.Angle.cos (θ i))

theorem modeState_continuous (P : Matrix (Fin n) (Fin n) ℝ) (d A B : Fin n → ℝ) :
    Continuous (modeState P d A B) := by
  have hL : ∀ f : (Fin n → Real.Angle) → Fin n → ℝ, Continuous f →
      Continuous fun θ => P⁻¹ *ᵥ f θ := fun f hf =>
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' P⁻¹)).comp hf
  refine Continuous.prodMk (hL _ ?_) (hL _ ?_) <;>
  refine continuous_pi fun i => ?_
  · exact (continuous_const.mul (Real.Angle.continuous_cos.comp (continuous_apply i))).add
      (continuous_const.mul (Real.Angle.continuous_sin.comp (continuous_apply i)))
  · exact (continuous_const.mul (Real.Angle.continuous_sin.comp (continuous_apply i))).add
      (continuous_const.mul (Real.Angle.continuous_cos.comp (continuous_apply i)))

/-- **Every history of the persistent block is a sum of normal modes**: its Cauchy data at `t` are
the mode state at the phases `√d_i t`. -/
theorem persistent_normal_modes {W P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hP : P.det ≠ 0)
    (hd : ∀ i, 0 < d i) (hW : W = P⁻¹ * Matrix.diagonal d * P) {u u' : ℝ → Fin n → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (-(W *ᵥ u t)) t) (t : ℝ) :
    (u t, u' t) = modeState P d (P *ᵥ u 0) (P *ᵥ u' 0)
      (fun i => ((Real.sqrt (d i) * t : ℝ) : Real.Angle)) := by
  have hinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP)
  have hback : ∀ x : Fin n → ℝ, x = P⁻¹ *ᵥ (P *ᵥ x) := fun x => by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hm := fun i => mode_eq_explicit (hd i) (normal_coordinates hP hW hu hu' i).1
    (normal_coordinates hP hW hu hu' i).2 t
  simp only [modeState, Real.Angle.cos_coe, Real.Angle.sin_coe, Prod.mk.injEq]
  constructor
  · conv_lhs => rw [hback (u t)]
    congr 1; funext i; rw [(hm i).1]; rfl
  · conv_lhs => rw [hback (u' t)]
    congr 1; funext i; rw [(hm i).2]; rfl

end Persistent

/-- **Simultaneous return of finitely many phases** (compactness of the torus): for every
neighbourhood `U` of `0` and every `T`, some `t ≥ T` puts all phases `ω_i t` in `U`. -/
theorem simultaneous_return {k : ℕ} (ω : Fin k → ℝ) {U : Set (Fin k → Real.Angle)}
    (hU : U ∈ 𝓝 0) (T : ℝ) : ∃ t ≥ T, (fun i => ((ω i * t : ℝ) : Real.Angle)) ∈ U := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  set T' := max T 1
  set x : ℕ → Fin k → Real.Angle := fun m i => ((m * T' * ω i : ℝ) : Real.Angle)
  obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) (fun _ => Set.mem_univ _)
  have hdiff : Tendsto (fun m => x (φ (m + 1)) - x (φ m)) atTop (𝓝 0) := by
    have := ((hlim.comp (tendsto_add_atTop_nat 1)).sub hlim)
    rwa [sub_self] at this
  obtain ⟨m, hm⟩ := (hdiff.eventually hU).exists
  have hlt : φ m < φ (m + 1) := hφ (Nat.lt_succ_self m)
  refine ⟨((φ (m + 1) - φ m : ℕ) : ℝ) * T', ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ ((φ (m + 1) - φ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt)
    have hT : T ≤ T' := le_max_left _ _
    have hT1 : (0 : ℝ) ≤ T' := le_trans zero_le_one (le_max_right _ _)
    nlinarith
  · have e : (fun i => ((ω i * (((φ (m + 1) - φ m : ℕ) : ℝ) * T') : ℝ) : Real.Angle)) =
        x (φ (m + 1)) - x (φ m) := by
      funext i
      simp only [x, Pi.sub_apply, ← Real.Angle.coe_sub]
      congr 1
      rw [Nat.cast_sub hlt.le]; ring
    rw [e]; exact hm

/-- **(c) ⇒ (a).** Every history of the persistent block returns arbitrarily close to its Cauchy
datum, at arbitrarily late times, in both history directions. -/
theorem persistent_recurrent {n : ℕ} {W P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hP : P.det ≠ 0) (hd : ∀ i, 0 < d i) (hW : W = P⁻¹ * Matrix.diagonal d * P)
    {u u' : ℝ → Fin n → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (-(W.mulVec (u t))) t) {V : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (hV : V ∈ 𝓝 (u 0, u' 0)) (T : ℝ) :
    (∃ t ≥ T, (u t, u' t) ∈ V) ∧ ∃ t ≤ -T, (u t, u' t) ∈ V := by
  have h0 : modeState P d (P.mulVec (u 0)) (P.mulVec (u' 0)) 0 = (u 0, u' 0) := by
    rw [show (0 : Fin n → Real.Angle) = fun i => ((Real.sqrt (d i) * 0 : ℝ) : Real.Angle) by
      funext i; simp]
    exact (persistent_normal_modes hP hd hW hu hu' 0).symm
  have hpre : modeState P d (P.mulVec (u 0)) (P.mulVec (u' 0)) ⁻¹' V ∈
      𝓝 (0 : Fin n → Real.Angle) :=
    (modeState_continuous _ _ _ _).continuousAt.preimage_mem_nhds (by rw [h0]; exact hV)
  constructor
  · obtain ⟨t, ht, hmem⟩ := simultaneous_return (fun i => Real.sqrt (d i)) hpre T
    exact ⟨t, ht, by rw [persistent_normal_modes hP hd hW hu hu' t]; exact hmem⟩
  · obtain ⟨t, ht, hmem⟩ := simultaneous_return (fun i => -Real.sqrt (d i)) hpre T
    refine ⟨-t, by linarith, ?_⟩
    rw [persistent_normal_modes hP hd hW hu hu' (-t)]
    have e : (fun i => ((Real.sqrt (d i) * -t : ℝ) : Real.Angle)) =
        fun i => ((-Real.sqrt (d i) * t : ℝ) : Real.Angle) := by funext i; ring_nf
    rw [e]; exact hmem

/-- **(a) ⇒ (b)** (linear differential equations, Jordan normal form; cited): a linear history
system `ü + W u = 0` all of whose histories return arbitrarily close to their Cauchy data at
arbitrarily late times has only bounded histories. -/
def Cited.RecurrentLinearBounded : Prop :=
  ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ),
    (∀ u u' : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt u' (-(W.mulVec (u t))) t) →
      ∀ V ∈ 𝓝 (u 0, u' 0), ∀ T, ∃ t ≥ T, (u t, u' t) ∈ V) →
    ∀ u u' : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt u' (-(W.mulVec (u t))) t) → ∃ B, ∀ t, ‖u t‖ ≤ B

/-! ## The return on the retained block -/

/-- **The return is periodic when its generator has a nonzero imaginary part**: at the period
`2π/|Im B|` it is the real scalar `e^{2π Re B/|Im B|}`. -/
theorem return_period (q : Quaternion ℝ) (hq : q.im ≠ 0) :
    NormedSpace.exp ((2 * Real.pi / ‖q.im‖) • q) =
      ((Real.exp (2 * Real.pi / ‖q.im‖ * q.re) : ℝ) : Quaternion ℝ) := by
  have hn : 0 < ‖q.im‖ := norm_pos_iff.mpr hq
  have hT : 0 < 2 * Real.pi / ‖q.im‖ := div_pos (by positivity) hn
  rw [Quaternion.exp_eq]
  have hre : ((2 * Real.pi / ‖q.im‖) • q).re = 2 * Real.pi / ‖q.im‖ * q.re := by
    simp
  have him : ‖((2 * Real.pi / ‖q.im‖) • q).im‖ = 2 * Real.pi := by
    rw [Quaternion.im_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hT]; field_simp
  rw [hre, him, Real.cos_two_pi, Real.sin_two_pi, zero_div, zero_smul, add_zero,
    ← Real.exp_eq_exp_ℝ]
  ext <;> simp

/-- **The return does not dilate the inertia form.** If a scalar `λ > 0` returned by the history
preserves a nonzero recorded form, `λ = 1`. -/
theorem return_no_dilation {W : Type*} [AddCommGroup W] [Module ℝ W] (M : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hM : M ≠ 0) (lam : ℝ) (hlam : 0 < lam) (hinv : ∀ v w, M (lam • v) (lam • w) = M v w) :
    lam = 1 := by
  obtain ⟨v, w, hvw⟩ : ∃ v w, M v w ≠ 0 := by
    by_contra h; push Not at h; exact hM (LinearMap.ext₂ h)
  have := hinv v w
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  have h2 : lam * lam = 1 := by
    have : (lam * lam - 1) * M v w = 0 := by linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hvw)
  nlinarith

/-- **The return is not the identity.** The block symbol is `Φ(q_G)` with `Φ(q) = q U(q)`,
`U` zero-free; a constant history would make the symbol vanish at frequency zero, i.e.
`Φ(q_G(ξ)) = 0`, which fails when `ξ` is not null. -/
theorem return_nontrivial (Φ U : ℝ → ℝ) (hΦ : ∀ q, Φ q = q * U q) (hU : ∀ q, U q ≠ 0)
    {qξ : ℝ} (hξ : qξ ≠ 0) : Φ qξ ≠ 0 := by
  rw [hΦ]; exact mul_ne_zero hξ (hU qξ)

/-- **Pole content one makes the block irreducible**: isotypic components contribute their
multiplicities `r_i ≥ 1` to the pole content, which is one. -/
theorem pole_content_single {ι : Type*} (s : Finset ι) (r : ι → ℕ) (hr : ∀ i ∈ s, 1 ≤ r i)
    (hsum : ∑ i ∈ s, r i = 1) : ∃ i, s = {i} ∧ r i = 1 := by
  have hcard : s.card ≤ 1 := by
    calc s.card = ∑ _i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, r i := Finset.sum_le_sum hr
      _ = 1 := hsum
  have hne : s.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum
  obtain ⟨i, hi⟩ := hne
  have hs : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hi, fun x hx => Finset.card_le_one.mp hcard x hx i hi⟩
  refine ⟨i, hs, ?_⟩
  rw [hs, Finset.sum_singleton] at hsum; exact hsum

/-- Irreducibility of a linear action. -/
def IrreducibleUnder {G W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : G → W →ₗ[ℝ] W) : Prop :=
  ∀ S : Submodule ℝ W, (∀ g, ∀ w ∈ S, ρ g w ∈ S) → S = ⊥ ∨ S = ⊤

/-- **Every orbit of the return is a history.** The data whose return orbit is a history form a
subspace (the history equation is linear), invariant under the unmarked automorphisms (which
commute with the return and map histories to histories), containing the returned datum; by
irreducibility it is everything. -/
theorem orbits_are_histories {G W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : G → W →ₗ[ℝ] W)
    (hirr : IrreducibleUnder ρ) (R : ℝ → W →ₗ[ℝ] W) (IsHist : (ℝ → W) → Prop)
    (h0 : IsHist fun _ => 0) (hadd : ∀ f g, IsHist f → IsHist g → IsHist (f + g))
    (hsmul : ∀ (c : ℝ) f, IsHist f → IsHist (c • f))
    (hcomm : ∀ g s w, R s (ρ g w) = ρ g (R s w))
    (hmap : ∀ g f, IsHist f → IsHist fun s => ρ g (f s))
    {u₀ : W} (hu₀ : u₀ ≠ 0) (hhist : IsHist fun s => R s u₀) (w : W) :
    IsHist fun s => R s w := by
  let S : Submodule ℝ W :=
    { carrier := {w | IsHist fun s => R s w}
      zero_mem' := by simpa using h0
      add_mem' := fun {a b} ha hb => by
        show IsHist fun s => R s (a + b)
        simp only [map_add]; exact hadd _ _ ha hb
      smul_mem' := fun c a ha => by
        show IsHist fun s => R s (c • a)
        simp only [map_smul]; exact hsmul c _ ha }
  have hinv : ∀ g, ∀ w ∈ S, ρ g w ∈ S := fun g w hw => by
    show IsHist fun s => R s (ρ g w)
    simp_rw [hcomm]; exact hmap g _ hw
  rcases hirr S hinv with h | h
  · exact absurd ((Submodule.eq_bot_iff S).mp h u₀ hhist) hu₀
  · have : w ∈ S := h ▸ Submodule.mem_top
    exact this

/-- The square of a purely imaginary quaternion is `−‖q‖²`. -/
theorem imaginary_sq (q : Quaternion ℝ) (hq : q.re = 0) : q * q = ((-(‖q‖ ^ 2) : ℝ) : Quaternion ℝ) := by
  rw [← sq, Quaternion.sq_eq_neg_normSq.mpr hq, Quaternion.normSq_eq_norm_mul_self]
  push_cast; rw [sq]

/-- **Theorem «Persistence is the recurrence of the primitive return», the return.** The
generator `B` of the return lies in a real division algebra (Schur, Frobenius; inside `ℍ`). If
the return preserves the nonzero inertia form (`R(s) = e^{sB}` at each real value), and the
return is not trivial (the block symbol at frequency zero does not vanish), then `Re B = 0`,
`Im B ≠ 0`, the return is periodic, and the normal form is `K = ω² M` with
`ω² = ‖B‖² > 0`. -/
theorem persistence_return {W : Type*} [AddCommGroup W] [Module ℝ W] (M : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hM : M ≠ 0) (q : Quaternion ℝ)
    (hinv : ∀ s : ℝ, ∀ lam : ℝ, 0 < lam → NormedSpace.exp (s • q) = (lam : Quaternion ℝ) →
      ∀ v w, M (lam • v) (lam • w) = M v w)
    (hnontriv : q ≠ 0) :
    q.re = 0 ∧ 0 < ‖q‖ ^ 2 ∧ q * q = ((-(‖q‖ ^ 2) : ℝ) : Quaternion ℝ) := by
  have hre : q.re = 0 := by
    by_cases him : q.im = 0
    · -- `q` real: `exp(sq) = e^{s q.re}` for `s = 1`
      have hq : q = (q.re : Quaternion ℝ) := by rw [← Quaternion.re_add_im q, him, add_zero]; simp
      have hexp : NormedSpace.exp ((1 : ℝ) • q) = ((Real.exp q.re : ℝ) : Quaternion ℝ) := by
        rw [one_smul, hq, Quaternion.exp_coe, Real.exp_eq_exp_ℝ]; simp
      have := return_no_dilation M hM _ (Real.exp_pos _) (hinv 1 _ (Real.exp_pos _) hexp)
      exact Real.exp_eq_one_iff _ |>.mp this
    · have := return_no_dilation M hM _ (Real.exp_pos _)
        (hinv _ _ (Real.exp_pos _) (return_period q him))
      have h := Real.exp_eq_one_iff _ |>.mp this
      have hn : 0 < ‖q.im‖ := norm_pos_iff.mpr him
      have : 2 * Real.pi / ‖q.im‖ ≠ 0 := div_ne_zero (by positivity) hn.ne'
      exact (mul_eq_zero.mp h).resolve_left this
  exact ⟨hre, by positivity, imaginary_sq q hre⟩

/-- **The normal-form frequency.** Each `e^{sB} u(0)` solves `M ü + K u = 0`, so
`M B² + K = 0`; with `B² = −ω²`, `K = ω² M`. -/
theorem normal_form_frequency {W : Type*} [AddCommGroup W] [Module ℝ W]
    (M K B : W →ₗ[ℝ] W) (ω2 : ℝ) (hB : B ∘ₗ B = (-ω2) • LinearMap.id)
    (heq : M ∘ₗ (B ∘ₗ B) + K = 0) : K = ω2 • M := by
  rw [hB] at heq
  refine LinearMap.ext fun w => ?_
  have := LinearMap.congr_fun heq w
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, LinearMap.zero_apply] at this
  rw [LinearMap.smul_apply]
  linear_combination (norm := module) this

/-! ## Lorentzian signature -/

/-- **Exclusion of hyperbolic dilation.** If `a B² = c` with `c/a > 0`, then `B = ±√(c/a)` is
real and the return `e^{sB}` dilates the inertia form, contrary to the reflexive clause. -/
theorem hyperbolic_return_excluded {W : Type*} [AddCommGroup W] [Module ℝ W]
    (M : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hM : M ≠ 0) (q : Quaternion ℝ) (r : ℝ) (hr : 0 < r)
    (hsq : q * q = (r : Quaternion ℝ))
    (hinv : ∀ s : ℝ, ∀ lam : ℝ, 0 < lam → NormedSpace.exp (s • q) = (lam : Quaternion ℝ) →
      ∀ v w, M (lam • v) (lam • w) = M v w) : False := by
  have hI := congrArg (fun x : Quaternion ℝ => x.imI) hsq
  have hJ := congrArg (fun x : Quaternion ℝ => x.imJ) hsq
  have hK := congrArg (fun x : Quaternion ℝ => x.imK) hsq
  have hR := congrArg (fun x : Quaternion ℝ => x.re) hsq
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul,
    Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_coe] at hI hJ hK hR
  have hre : q.re ≠ 0 := by
    intro h0; rw [h0] at hR; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have hi : q.imI = 0 := by
    have : 2 * q.re * q.imI = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre)
  have hj : q.imJ = 0 := by
    have : 2 * q.re * q.imJ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre)
  have hk : q.imK = 0 := by
    have : 2 * q.re * q.imK = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre)
  have hq : q = (q.re : Quaternion ℝ) := by ext <;> simp [hi, hj, hk]
  have hexp : NormedSpace.exp ((1 : ℝ) • q) = ((Real.exp q.re : ℝ) : Quaternion ℝ) := by
    rw [one_smul, hq, Quaternion.exp_coe, Real.exp_eq_exp_ℝ]; simp
  have := return_no_dilation M hM _ (Real.exp_pos _) (hinv 1 _ (Real.exp_pos _) hexp)
  exact hre (Real.exp_eq_one_iff _ |>.mp this)

/-- **The characteristic sign on `ds^⊥`.** By the return on each mode block, `c(ξ)/a < 0` when
`c(ξ) ≠ 0`; hence `a c(ξ) ≤ 0` for every `ξ`. -/
theorem characteristic_sign {V : Type*} (c : V → ℝ) (a : ℝ)
    (hret : ∀ ξ, c ξ ≠ 0 → c ξ / a < 0) (ξ : V) : a * c ξ ≤ 0 := by
  by_cases h : c ξ = 0
  · rw [h, mul_zero]
  · have := hret ξ h
    have ha : a ≠ 0 := by rintro rfl; simp at this
    have : c ξ * a < 0 := by
      have h2 := mul_neg_of_neg_of_pos this (mul_self_pos.mpr ha)
      rwa [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ ha] at h2
    linarith [mul_comm a (c ξ)]

/-- **Semidefinite and nondegenerate is definite.** -/
theorem negdef_of_semidef_nondeg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, B x y = B y x) (hsemi : ∀ x, B x x ≤ 0)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (x : V) (hx : x ≠ 0) : B x x < 0 := by
  refine lt_of_le_of_ne (hsemi x) fun h0 => hx (hnd x fun y => ?_)
  have key : ∀ t : ℝ, 2 * t * B x y + t ^ 2 * B y y ≤ 0 := fun t => by
    have := hsemi (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm y x] at this
    nlinarith [this, h0]
  by_contra hne
  have hByy := hsemi y
  -- choose `t` with the sign of `B x y` and small modulus
  set b := B x y
  have hb2 : 0 < b ^ 2 := by positivity
  have := key (b / (1 - B y y))
  have hden : 0 < 1 - B y y := by linarith
  have : 2 * (b / (1 - B y y)) * b + (b / (1 - B y y)) ^ 2 * B y y ≤ 0 := this
  have e : 2 * (b / (1 - B y y)) * b + (b / (1 - B y y)) ^ 2 * B y y =
      b ^ 2 * (2 * (1 - B y y) + B y y) / (1 - B y y) ^ 2 := by field_simp
  rw [e] at this
  have : 0 < b ^ 2 * (2 * (1 - B y y) + B y y) / (1 - B y y) ^ 2 := by
    apply div_pos _ (by positivity)
    exact mul_pos hb2 (by linarith)
  linarith

/-- **Real roots.** With `a > 0` and `c(ξ) ≤ 0`, the roots of `a(ω + β)² + c(ξ) = 0` are
`−β ± √(−c/a)`, real. -/
theorem real_roots {a c β : ℝ} (ha : 0 < a) (hc : c ≤ 0) (ω : ℝ) :
    a * (ω + β) ^ 2 + c = 0 ↔ ω = -β + Real.sqrt (-c / a) ∨ ω = -β - Real.sqrt (-c / a) := by
  have hs : Real.sqrt (-c / a) ^ 2 = -c / a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
  constructor
  · intro h
    have : (ω + β) ^ 2 = Real.sqrt (-c / a) ^ 2 := by rw [hs]; field_simp; linarith
    rcases sq_eq_sq'' this with h1 | h1
    · left; linarith
    · right; linarith
  · have hc' : a * (-c / a) + c = 0 := by field_simp; ring
    rintro (h | h)
    · rw [h, show -β + Real.sqrt (-c / a) + β = Real.sqrt (-c / a) by ring, hs]; exact hc'
    · rw [h, show -β - Real.sqrt (-c / a) + β = -Real.sqrt (-c / a) by ring, neg_sq, hs]
      exact hc'
where sq_eq_sq'' {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := sq_eq_sq_iff_eq_or_eq_neg.mp h

/-! ## The spatial metric -/

/-- **Corollary «Derived local Lorentz and spatial frame groups».** With `G(u,u) = 1` and `G`
negative definite on `u^⊥`, `γ = u⊗u − G` annihilates `u`, is positive on `u^⊥`, and is preserved
by every isometry of `G` fixing `u`. The hypotheses on `G` are Theorem «Lorentzian signature» (l. 2648,
`HistoryRealization.lorentzian`, clause 3 of `paperI_one_postulate`). -/
theorem spatial_metric {V : Type*} [AddCommGroup V] [Module ℝ V] (G : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, G x y = G y x) (u : V) (hu : G u u = 1)
    (hneg : ∀ v, G u v = 0 → v ≠ 0 → G v v < 0) :
    let γ : V → V → ℝ := fun x y => G u x * G u y - G x y
    (∀ x, γ x u = 0) ∧ (∀ v, G u v = 0 → v ≠ 0 → 0 < γ v v) ∧
      ∀ g : V ≃ₗ[ℝ] V, (∀ x y, G (g x) (g y) = G x y) → g u = u →
        ∀ x y, γ (g x) (g y) = γ x y := by
  intro γ
  refine ⟨fun x => by simp [γ, hu, hsymm x u], fun v hv hv0 => ?_, fun g hg hgu x y => ?_⟩
  · simp only [γ, hv, mul_zero, zero_sub]; linarith [hneg v hv hv0]
  · have h1 : ∀ z, G u (g z) = G u z := fun z => by
      conv_lhs => rw [← hgu]
      exact hg u z
    simp only [γ]
    rw [h1, h1, hg]

/-- **Corollary «Derived local Lorentz and spatial frame groups», stabilizer.** An isometry of the
carrier comparison fixing the history direction `u` maps the slice `u^⊥` onto itself and is an
isometry of the positive spatial metric `γ` there: the stabilizer of `u` is the orthogonal group of
the positive form `γ` on `u^⊥` (`O(d)`). -/
theorem spatial_stabilizer {V : Type*} [AddCommGroup V] [Module ℝ V] (G : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, G x y = G y x) (u : V) (hu : G u u = 1)
    (hneg : ∀ v, G u v = 0 → v ≠ 0 → G v v < 0) (g : V ≃ₗ[ℝ] V)
    (hg : ∀ x y, G (g x) (g y) = G x y) (hgu : g u = u) :
    (∀ v, G u v = 0 → G u (g v) = 0) ∧
      ∀ v, G u v = 0 → v ≠ 0 → 0 < G u (g v) * G u (g v) - G (g v) (g v) ∧
        G u (g v) * G u (g v) - G (g v) (g v) = G u v * G u v - G v v := by
  have h1 : ∀ v, G u (g v) = G u v := fun v => by rw [← hg u v, hgu]
  refine ⟨fun v hv => by rw [h1, hv], fun v hv hv0 => ?_⟩
  rw [h1, hg, hv]
  refine ⟨?_, rfl⟩
  linarith [hneg v hv hv0]

/-- **Corollary «Local Lorentz and spatial frame groups», the stabilizer is `O(d)`.** Conversely to
`spatial_stabilizer`, a linear map fixing `u`, preserving `u^⊥` and preserving `G` (equivalently
the spatial metric `γ = −G`) on `u^⊥` is a `G`-isometry: the stabilizer of `u` is exactly the
isometry group of `(u^⊥, γ)`. -/
theorem stabilizer_of_spatial {V : Type*} [AddCommGroup V] [Module ℝ V] (G : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, G x y = G y x) (u : V) (hu : G u u = 1) (T : V →ₗ[ℝ] V) (hTu : T u = u)
    (hperp : ∀ v, G u v = 0 → G u (T v) = 0)
    (hγ : ∀ v w, G u v = 0 → G u w = 0 → G (T v) (T w) = G v w) :
    ∀ x y, G (T x) (T y) = G x y := by
  intro x y
  -- split along `u` and `u^⊥`
  have hsplit : ∀ z, G u (z - G u z • u) = 0 := fun z => by
    simp [map_sub, map_smul, hu]
  have hx : x = G u x • u + (x - G u x • u) := by abel
  have hy : y = G u y • u + (y - G u y • u) := by abel
  set x' := x - G u x • u
  set y' := y - G u y • u
  have hTx : T x = G u x • u + T x' := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, hTu]
  have hTy : T y = G u y • u + T y' := by
    conv_lhs => rw [hy]
    rw [map_add, map_smul, hTu]
  have e1 : G u (T x') = 0 := hperp x' (hsplit x)
  have e2 : G u (T y') = 0 := hperp y' (hsplit y)
  have e3 := hγ x' y' (hsplit x) (hsplit y)
  have e4 : G (T x') u = 0 := by rw [hsymm]; exact e1
  have e5 : G x' u = 0 := by rw [hsymm]; exact hsplit x
  rw [hTx, hTy]
  conv_rhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have e6 : G u y' = 0 := hsplit y
  rw [e2, e3, e4, e5, e6, hu]

open Matrix in
/-- **The unmarked linear frame group is `O(η)`**: in a frame `F` with `FᵀGF = η`, `g` is a
`G`-isometry exactly when `F⁻¹ g F` preserves `η` (for the Lorentzian `η = diag(1, −1, …, −1)` of
master theorem 5, `O(1, D−1)`). -/
theorem frame_group {m : Type*} [Fintype m] [DecidableEq m] (G F Eη : Matrix m m ℝ)
    (hF : IsUnit F.det) (hEη : Fᵀ * G * F = Eη) (g : Matrix m m ℝ) :
    gᵀ * G * g = G ↔ (F⁻¹ * g * F)ᵀ * Eη * (F⁻¹ * g * F) = Eη := by
  have hFF : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F hF
  have hFF' : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hF
  have hFt : (F⁻¹)ᵀ * Fᵀ = 1 := by rw [← Matrix.transpose_mul, hFF, Matrix.transpose_one]
  have hFt' : Fᵀ * (F⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hFF', Matrix.transpose_one]
  have key : (F⁻¹ * g * F)ᵀ * Eη * (F⁻¹ * g * F) = Fᵀ * (gᵀ * G * g) * F := by
    rw [← hEη]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (F⁻¹)ᵀ Fᵀ, hFt, Matrix.one_mul, ← Matrix.mul_assoc F F⁻¹, hFF,
      Matrix.one_mul]
  rw [key]
  constructor
  · intro h; rw [h, hEη]
  · intro h
    calc gᵀ * G * g = ((F⁻¹)ᵀ * Fᵀ) * (gᵀ * G * g) * (F * F⁻¹) := by
          rw [hFt, hFF, Matrix.one_mul, Matrix.mul_one]
      _ = (F⁻¹)ᵀ * (Fᵀ * (gᵀ * G * g) * F) * F⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (F⁻¹)ᵀ * (Fᵀ * G * F) * F⁻¹ := by rw [h, hEη]
      _ = G := by
          simp only [Matrix.mul_assoc]
          rw [hFF, Matrix.mul_one, ← Matrix.mul_assoc, hFt, Matrix.one_mul]

end QEG.PaperI
