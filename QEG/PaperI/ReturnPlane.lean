module

public import QEG.PaperI.QuadraticCharacterizations

/-!
# Paper I, Supplement, Lemma «Closed return on a plane», spectrum of the generator

A nonzero generator `A` whose flow preserves a positive comparison `|T v|²` of the plane satisfies
`A² = −ω²` with `ω ≠ 0` (`return_plane_spectrum`): in the coordinates `T v` it is skew. So it has no
real eigenvalue, its eigenvalues are `±iω`, and with `return_plane_quadratic` the closed return on a
plane is a rotation of a quadratic comparison (`return_plane_closed`).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.Operator

namespace QEG.PaperI

open QuadChar


theorem return_plane_spectrum (A T : Matrix (Fin 2) (Fin 2) ℝ) (hT : IsUnit T.det) (hA : A ≠ 0)
    (hinv : ∀ (t : ℝ) v, (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) ⬝ᵥ (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v))
      = (T *ᵥ v) ⬝ᵥ (T *ᵥ v)) :
    ∃ ω : ℝ, ω ≠ 0 ∧ A * A = -(ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  -- derivative at `t = 0`: `(Tv)·(TAv) = 0` for all `v`
  have hd : ∀ v, (T *ᵥ v) ⬝ᵥ (T *ᵥ (A *ᵥ v)) = 0 := by
    intro v
    have hE : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) (NormedSpace.exp ((0 : ℝ) • A) * A) 0 :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hE
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => T *ᵥ (M *ᵥ v)
          map_add' := fun a b => by rw [add_mulVec, mulVec_add]
          map_smul' := fun c a => by rw [smul_mulVec, mulVec_smul]; rfl }
    have hw : HasDerivAt (fun t : ℝ => T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) (T *ᵥ (A *ᵥ v)) 0 := by
      exact L.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hE
    have hq : HasDerivAt (fun t : ℝ => (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) ⬝ᵥ
        (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)))
        ((T *ᵥ v) ⬝ᵥ (T *ᵥ (A *ᵥ v)) + (T *ᵥ (A *ᵥ v)) ⬝ᵥ (T *ᵥ v)) 0 := by
      have hcomp : ∀ i, HasDerivAt (fun t : ℝ => (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i)
          ((T *ᵥ (A *ᵥ v)) i) 0 := fun i => (hasDerivAt_pi.mp hw) i
      have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hcomp i).fun_mul (hcomp i))
      have e1 : (fun t : ℝ => ∑ i ∈ Finset.univ, (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i *
          (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i) = fun t => (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) ⬝ᵥ
          (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) := by funext t; rfl
      rw [e1] at hs
      refine hs.congr_deriv ?_
      simp only [NormedSpace.exp_zero, zero_smul, Matrix.one_mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hc : HasDerivAt (fun t : ℝ => (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) ⬝ᵥ
        (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v))) 0 0 := by
      have : (fun t : ℝ => (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) ⬝ᵥ
          (T *ᵥ (NormedSpace.exp (t • A) *ᵥ v))) = fun _ => (T *ᵥ v) ⬝ᵥ (T *ᵥ v) :=
        funext fun t => hinv t v
      rw [this]; exact hasDerivAt_const _ _
    have := hq.unique hc
    rw [dotProduct_comm (T *ᵥ (A *ᵥ v))] at this
    linarith
  have hTi : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
  have hTi' : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  set B := T * A * T⁻¹ with hBd
  have hB : ∀ u, u ⬝ᵥ (B *ᵥ u) = 0 := by
    intro u
    have := hd (T⁻¹ *ᵥ u)
    rw [mulVec_mulVec, hTi, one_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    exact this
  have b00 := hB (Pi.single 0 1)
  have b11 := hB (Pi.single 1 1)
  have b01 := hB (Pi.single 0 1 + Pi.single 1 1)
  simp [mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] at b00 b11 b01
  have hBB : B * B = -(B 1 0 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h01 : B 0 1 = -B 1 0 := by linarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, b00, b11, h01] <;> ring
  refine ⟨B 1 0, fun h0 => hA ?_, ?_⟩
  · have hB0 : B = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    have : A = T⁻¹ * B * T := by
      rw [hBd]; simp only [← Matrix.mul_assoc, hTi', Matrix.one_mul]
      rw [Matrix.mul_assoc, hTi', Matrix.mul_one]
    rw [this, hB0]; simp
  · have : A * A = T⁻¹ * (B * B) * T := by
      rw [hBd]
      calc A * A = (T⁻¹ * T) * A * (T⁻¹ * T) * A * (T⁻¹ * T) := by
            rw [hTi']; simp
        _ = T⁻¹ * (T * A * T⁻¹ * (T * A * T⁻¹)) * T := by simp only [Matrix.mul_assoc]
    rw [this, hBB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hTi']

/-- **Supplement, Lemma «Closed return on a plane», composed.** A nonzero generator of
automorphisms of a positive homogeneous comparison of the plane makes the comparison quadratic,
`F = c |T v|²`, and squares to `−ω²`, `ω ≠ 0`. -/
theorem return_plane_closed (hII : Cited.InvariantInnerProduct) (F : (Fin 2 → ℝ) → ℝ)
    (hc : Continuous F) (hpos : ∀ v, v ≠ 0 → 0 < F v)
    (hhom : ∀ c : ℝ, 0 < c → ∀ v, F (c • v) = c ^ 2 * F v)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ≠ 0)
    (hinv : ∀ (t : ℝ) v, F (NormedSpace.exp (t • A) *ᵥ v) = F v) :
    (∃ T : Matrix (Fin 2) (Fin 2) ℝ, IsUnit T.det ∧ ∃ c : ℝ, 0 < c ∧
      ∀ v, F v = c * ((T *ᵥ v) ⬝ᵥ (T *ᵥ v))) ∧
    ∃ ω : ℝ, ω ≠ 0 ∧ A * A = -(ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨T, hT, c, hc0, hF⟩ := return_plane_quadratic hII F hc hpos hhom A hA hinv
  refine ⟨⟨T, hT, c, hc0, hF⟩, return_plane_spectrum A T hT hA fun t v => ?_⟩
  have := hinv t v
  rw [hF, hF] at this
  exact mul_left_cancel₀ hc0.ne' this

end QEG.PaperI
