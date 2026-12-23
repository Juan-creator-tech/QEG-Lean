module

public import QEG.Unification.Chain.StaticConstants

/-!
# A static field of the joint action

For every selected density with `z ≠ 0` and every `q ≠ 0` there is a static connection as in `LineResponse`: the potential `K χ(t)/√t`, with `χ` a smooth step from `0` to `1` between `t = 1/2` and `t = 1` and `K = q/(4πZ)`,
and the charge density that Maxwell's equations give for it (`static_exists`).
-/

@[expose] public section

namespace QEG.Unification.Chain.Example

open MeasureTheory Matrix QEG.PaperI QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

/-- the potential, as a function of the square of the distance -/
noncomputable def pot (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1) * (Real.sqrt t)⁻¹

theorem pot_out {t : ℝ} (ht : 1 ≤ t) : pot t = (Real.sqrt t)⁻¹ := by
  unfold pot; rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem pot_smooth : ContDiff ℝ (⊤ : ℕ∞) pot := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (1 / 2) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with u hu
    unfold pot; rw [Real.smoothTransition.zero_of_nonpos (by have : u < 1 / 2 := hu; linarith), zero_mul]
  · have ht : t ≠ 0 := by linarith
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition (2 * t - 1)) t :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
    exact h1.mul ((Real.contDiffAt_sqrt ht).inv (Real.sqrt_ne_zero'.2 (by linarith)))

/-- the density that the potential `K pot` asks for -/
noncomputable def chg (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * (6 * deriv pot t + 4 * t * deriv (deriv pot) t)

theorem pot_d1 : ∀ t, HasDerivAt pot (deriv pot t) t := fun t => (pot_smooth.differentiable (by simp) t).hasDerivAt
theorem pot_d : ContDiff ℝ (⊤ : ℕ∞) (deriv pot) := (contDiff_infty_iff_deriv.1 pot_smooth).2
theorem pot_d2 : ∀ t, HasDerivAt (deriv pot) (deriv (deriv pot) t) t := fun t => (pot_d.differentiable (by simp) t).hasDerivAt
theorem pot_dd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv pot)) := (contDiff_infty_iff_deriv.1 pot_d).2

/-- `8π r³ Ψ'(r²)` is constant outside -/
theorem pot_flux (r : ℝ) : HasDerivAt (fun r : ℝ => -(2 * r ^ 3 * deriv pot (r ^ 2))) (4 * Real.pi * r ^ 2 * chg (r ^ 2)) r := by
  have hπ := Real.pi_ne_zero
  have k1 : HasDerivAt (fun r : ℝ => deriv pot (r ^ 2)) (deriv (deriv pot) (r ^ 2) * (2 * r)) r := by
    refine ((pot_d2 (r ^ 2)).comp r (hasDerivAt_pow 2 r)).congr_deriv ?_; simp
  refine ((((hasDerivAt_pow 3 r).const_mul 2).mul k1).neg).congr_deriv ?_
  unfold chg; simp only [Nat.cast_ofNat]; field_simp; ring

theorem pot_deriv_out {t : ℝ} (ht : 1 < t) : deriv pot t = -(1 / 2) * (t * Real.sqrt t)⁻¹ := by
  have h0 : 0 < t := by linarith
  have h1 : pot =ᶠ[nhds t] fun t => (Real.sqrt t)⁻¹ := by filter_upwards [Ioi_mem_nhds ht] with u hu using pot_out (le_of_lt hu)
  have h2 : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹) _ t := (Real.hasDerivAt_sqrt h0.ne').inv (Real.sqrt_ne_zero'.2 h0)
  rw [h1.deriv_eq, h2.deriv]
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt h0.le
  have hs0 : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.2 h0
  rw [hs]; field_simp

theorem pot_deriv_ge {t : ℝ} (ht : 1 ≤ t) : deriv pot t = -(1 / 2) * (t * Real.sqrt t)⁻¹ := by
  rcases ht.eq_or_lt with h | h
  · subst h
    have hc : Filter.Tendsto (deriv pot) (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv pot 1)) := (pot_d.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
    have hf : ContinuousAt (fun t : ℝ => -(1 / 2) * (t * Real.sqrt t)⁻¹) 1 := by
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by simp))
    have hc' : Filter.Tendsto (deriv pot) (nhdsWithin 1 (Set.Ioi 1)) (nhds (-(1 / 2) * ((1 : ℝ) * Real.sqrt 1)⁻¹)) :=
      (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using (pot_deriv_out hu).symm)
    exact tendsto_nhds_unique hc hc'
  · exact pot_deriv_out h

theorem flux_out {r : ℝ} (hr : 1 ≤ r) : -(2 * r ^ 3 * deriv pot (r ^ 2)) = 1 := by
  have h0 : 0 < r := by linarith
  rw [pot_deriv_ge (by nlinarith), Real.sqrt_sq h0.le]; field_simp

theorem chg_out {r : ℝ} (hr : 1 ≤ r) : chg (r ^ 2) = 0 := by
  have h0 : 0 < r := by linarith
  have hπ := Real.pi_pos
  have key : 4 * Real.pi * r ^ 2 * chg (r ^ 2) = 0 := by
    have h1 := (pot_flux r).hasDerivWithinAt (s := Set.Ici r)
    have h2 : HasDerivWithinAt (fun r : ℝ => -(2 * r ^ 3 * deriv pot (r ^ 2))) 0 (Set.Ici r) r :=
      (hasDerivWithinAt_const r (Set.Ici r) (1 : ℝ)).congr (fun u hu => flux_out (hr.trans hu)) (flux_out hr)
    exact (uniqueDiffWithinAt_Ici r).eq_deriv _ h1 h2
  exact (mul_eq_zero.1 key).resolve_left (by positivity)

theorem chg_cont : Continuous chg := by
  unfold chg
  exact continuous_const.mul ((continuous_const.mul pot_d.continuous).add ((continuous_const.mul continuous_id).mul pot_dd.continuous))

theorem chg_total : ∫ r in (0 : ℝ)..1, 4 * Real.pi * r ^ 2 * chg (r ^ 2) = 1 := by
  have := chg_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => pot_flux r) (Continuous.intervalIntegrable (by fun_prop) _ _), flux_out le_rfl]; simp

theorem pot_decay (K : ℝ) : Filter.Tendsto (fun t => K * pot t) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h2 : Filter.Tendsto pot Filter.atTop (nhds 0) := h.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with t ht using (pot_out ht).symm)
  simpa using h2.const_mul K

/-- the potential of the charge `q` for the stiffness `−4z` -/
noncomputable def potK (z q t : ℝ) : ℝ := q / (4 * Real.pi * (-4 * z)) * pot t

theorem potK_out (z q : ℝ) {r : ℝ} (hr : 1 ≤ r) : potK z q (r ^ 2) = q / (4 * Real.pi * (-4 * z)) / r := by
  have h0 : 0 < r := by linarith
  unfold potK; rw [pot_out (by nlinarith), Real.sqrt_sq h0.le, div_eq_mul_inv _ r]

/-- **Every selected action has the static field of every charge**: the premises of `static_response` hold together. -/
theorem static_exists {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) (q : ℝ) :
    ∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 (fun _ => s • eta) (staticJ q chg) (staticA (potK z q)) φ) 0 = 0 := by
  have hπ := Real.pi_ne_zero
  refine (static_equation h hs (contDiff_const.mul (by exact_mod_cast contDiff_infty.1 pot_smooth 2)) (Ψ' := fun t => q / (4 * Real.pi * (-4 * z)) * deriv pot t) (Ψ'' := fun t => q / (4 * Real.pi * (-4 * z)) * deriv (deriv pot) t)
    (fun t => (pot_d1 t).const_mul _) (fun t => (pot_d2 t).const_mul _) chg_cont q).2 fun t _ => ?_
  unfold chg; field_simp; ring

/-- **The response of the phase line in the example**: with the source `q = 4πZ α_ret` the field of the action and that of the passes are both `α_ret/r`. -/
noncomputable def responseEx {𝒲 : World} (A : PhaseCarrier 𝒲) {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0)
    (P : (responseWorld 𝒲.B (ι := {r : ℝ // 1 ≤ r}) (fun r => A.returned / r.1) fun r => A.returned / r.1).Part 𝒲) : LineResponse 𝒲 A 𝓛 s (4 * Real.pi * (-4 * z) * A.returned) where
  Ψ := potK z (4 * Real.pi * (-4 * z) * A.returned)
  σ := chg
  r₀ := 1
  smooth := contDiff_const.mul (by exact_mod_cast contDiff_infty.1 pot_smooth 2)
  cont := chg_cont
  pos := one_pos
  outside _ hr := chg_out hr
  total := chg_total
  decay := pot_decay _
  stationary := static_exists h hs hz _
  one := by
    have hπ := Real.pi_ne_zero
    have h1 : (fun r : {r : ℝ // 1 ≤ r} => potK z (4 * Real.pi * (-4 * z) * A.returned) (r.1 ^ 2)) = fun r => A.returned / r.1 := funext fun r => by
      rw [potK_out _ _ r.2, mul_div_cancel_left₀]; exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) (mul_ne_zero (by norm_num) hz)
    have h2 : (fun r : {r : ℝ // 1 ≤ r} => A.field r.1) = fun r => A.returned / r.1 := funext fun r => A.field_eq (one_pos.trans_le r.2)
    rw [h1, h2]; exact P

end QEG.Unification.Chain.Example
