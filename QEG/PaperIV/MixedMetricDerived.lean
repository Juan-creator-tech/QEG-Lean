module

public import Mathlib
public import QEG.PaperIV.MixedMetric

/-!
# Paper IV: variation of the inverse metric and Jacobi's formula, proved

Prop. `prop:qegIVR0MixedMetric`: the two standard inputs of `raise_deriv` are derived.

* `det_one_add_smul_eval`, `hasDerivAt_det_one_add`, `hasDerivAt_det_add`: Jacobi's formula
  `d/dt det(G + th)|₀ = det G · tr(G⁻¹h)`, from the polynomial `det(1 + X M)`.
* `hasDerivAt_inv_add`: `d/dt (G + th)⁻¹|₀ = -G⁻¹ h G⁻¹`, from the derivative of the ring inverse.
* `raise_deriv_metric`: `raise_deriv` with that variation discharged.
* `volume_variation`: `δμ_G = ½ tr_G(h) μ_G` for `μ_G = √|det G|`.
-/

@[expose] public section

open Matrix Polynomial

namespace QEG.PaperIV.MixedMetric

/-- `det (1 + t M)` is the evaluation at `t` of the polynomial `det (1 + X M)`. -/
theorem det_one_add_smul_eval {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (t : ℝ) :
    (det (1 + (X : ℝ[X]) • M.map C)).eval t = det (1 + t • M) := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite]
  ring

/-- **Jacobi's formula at the identity**: `d/dt det(1 + tM)|₀ = tr M`. -/
theorem hasDerivAt_det_one_add {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => det (1 + t • M)) (trace M) 0 := by
  have h := (det (1 + (X : ℝ[X]) • M.map C)).hasDerivAt 0
  rw [derivative_det_one_add_X_smul] at h
  simpa only [det_one_add_smul_eval] using h

/-- **Jacobi's formula**: for invertible `G`, `d/dt det(G + th)|₀ = det G · tr(G⁻¹ h)`. -/
theorem hasDerivAt_det_add {n : Type*} [Fintype n] [DecidableEq n] (G h : Matrix n n ℝ)
    (hG : IsUnit G.det) :
    HasDerivAt (fun t : ℝ => det (G + t • h)) (det G * trace (G⁻¹ * h)) 0 := by
  have e : ∀ t : ℝ, G + t • h = G * (1 + t • (G⁻¹ * h)) := fun t => by
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, mul_nonsing_inv G hG, one_mul]
  simp_rw [e, det_mul]
  exact (hasDerivAt_det_one_add (G⁻¹ * h)).const_mul (det G)

/-- **Variation of the inverse metric**: for invertible `G`,
`d/dt (G + th)⁻¹|₀ = -G⁻¹ h G⁻¹`, entrywise. This is the hypothesis `hinv` of `raise_deriv`. -/
theorem hasDerivAt_inv_add {n : Type*} [Fintype n] [DecidableEq n] (G h : Matrix n n ℝ)
    (hG : IsUnit G.det) (i j : n) :
    HasDerivAt (fun t : ℝ => (G + t • h)⁻¹ i j) (-(G⁻¹ * h * G⁻¹) i j) 0 := by
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  have hu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr hG
  obtain ⟨u, hu⟩ := hu
  have hR := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hl : HasDerivAt (fun t : ℝ => G + t • h) h 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const h).const_add G
    simp only [one_smul] at this
    exact this
  have hc : HasDerivAt (fun t : ℝ => Ring.inverse (G + t • h))
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) ↑u⁻¹ ↑u⁻¹) h) 0 := by
    have : (G + (0:ℝ) • h) = ↑u := by simp [hu]
    rw [← this] at hR
    exact hR.comp_hasDerivAt 0 hl
  have hinvu : (↑u⁻¹ : Matrix n n ℝ) = G⁻¹ := by
    rw [← hu]; exact (Matrix.inv_eq_left_inv (Units.inv_mul u)).symm
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hinvu] at hc
  let E : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hE := (LinearMap.toContinuousLinearMap E).hasFDerivAt.comp_hasDerivAt (0:ℝ) hc
  have hinv : ∀ t : ℝ, Ring.inverse (G + t • h) = (G + t • h)⁻¹ := fun t =>
    (Matrix.nonsing_inv_eq_ringInverse _).symm
  simp only [hinv] at hE
  exact hE

/-- **Variation of the raised field strength, without assumed data**: for an invertible metric `G`
and the metric path `G + th`, the variation of `f^♯ = G⁻¹ f G⁻¹` (`raise_deriv`) holds with
`δ(G⁻¹) = -G⁻¹ h G⁻¹` derived (`hasDerivAt_inv_add`). -/
theorem raise_deriv_metric (G h F : M4) (hG : IsUnit G.det) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => raise (G + t • h)⁻¹ F μ ν)
      ((-(G⁻¹ * h) * raise G⁻¹ F - raise G⁻¹ F * (h * G⁻¹)) μ ν) 0 := by
  have := raise_deriv (fun t : ℝ => (G + t • h)⁻¹) F h (fun i j => by
    simpa using hasDerivAt_inv_add G h hG i j) μ ν
  simp only [zero_smul, add_zero] at this
  convert this using 1

/-- **Jacobi's formula for the volume element**: for `det G ≠ 0`,
`d/dt √|det(G + th)||₀ = ½ tr(G⁻¹h) √|det G|`, i.e. `δμ_G = ½ tr_G(h) μ_G`. -/
theorem volume_variation {n : Type*} [Fintype n] [DecidableEq n] (G h : Matrix n n ℝ)
    (hG : G.det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sqrt |det (G + t • h)|)
      (1 / 2 * trace (G⁻¹ * h) * Real.sqrt |det G|) 0 := by
  have hd := hasDerivAt_det_add G h (isUnit_iff_ne_zero.mpr hG)
  have h0 : det (G + (0:ℝ) • h) = det G := by simp
  have ha : HasDerivAt (fun t : ℝ => |det (G + t • h)|)
      ((SignType.sign (det G) : ℝ) * (det G * trace (G⁻¹ * h))) 0 := by
    have := (hasDerivAt_abs (x := det (G + (0:ℝ) • h)) (by rw [h0]; exact hG)).comp (0:ℝ) hd
    rw [h0] at this
    exact this
  have hpos : 0 < |det G| := abs_pos.mpr hG
  have hs := ha.sqrt (by simp [hpos.ne'])
  convert hs using 1
  simp only [zero_smul, add_zero]
  have hsg : (SignType.sign (det G) : ℝ) * det G = |det G| := by
    rcases lt_or_gt_of_ne hG with hl | hl
    · simp [sign_neg hl, abs_of_neg hl]
    · simp [sign_pos hl, abs_of_pos hl]
  have hsq : Real.sqrt |det G| ^ 2 = |det G| := Real.sq_sqrt hpos.le
  have hsq0 : 0 < Real.sqrt |det G| := Real.sqrt_pos.mpr hpos
  rw [← mul_assoc, hsg]
  field_simp
  rw [hsq]

end QEG.PaperIV.MixedMetric
