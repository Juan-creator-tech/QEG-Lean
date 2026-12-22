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

/-- **Supplement, Proposition «Pair neutrality from plane-wise reflexivity»: every generator lies in
the orthogonal algebra of the comparison.** If the flow of `A` preserves the quadratic comparison
`vᵀ S v` (`S` symmetric), then `Aᵀ S + S A = 0`. -/
theorem generator_orthogonal {n : Type} [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ)
    (hS : Sᵀ = S)
    (hinv : ∀ (t : ℝ) v, (NormedSpace.exp (t • A) *ᵥ v) ⬝ᵥ (S *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) =
      v ⬝ᵥ (S *ᵥ v)) :
    Aᵀ * S + S * A = 0 := by
  have hd : ∀ v, v ⬝ᵥ ((Aᵀ * S + S * A) *ᵥ v) = 0 := by
    intro v
    have hE : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) (NormedSpace.exp ((0 : ℝ) • A) * A) 0 :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hE
    let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => M *ᵥ v
          map_add' := fun a b => by rw [add_mulVec]
          map_smul' := fun c a => by rw [smul_mulVec]; rfl }
    have hw : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ v) (A *ᵥ v) 0 :=
      L.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hE
    let Ls : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin S)
    have hSw : HasDerivAt (fun t : ℝ => S *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) (S *ᵥ (A *ᵥ v)) 0 :=
      Ls.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hw
    have hcomp : ∀ i, HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A) *ᵥ v) i * (S *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i)
        ((A *ᵥ v) i * (S *ᵥ v) i + v i * (S *ᵥ (A *ᵥ v)) i) 0 := by
      intro i
      have h1 := (hasDerivAt_pi.mp hw) i
      have h2 := (hasDerivAt_pi.mp hSw) i
      have := h1.fun_mul h2
      simpa using this
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hcomp i)
    have hc : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.univ, (NormedSpace.exp (t • A) *ᵥ v) i *
        (S *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i) 0 0 := by
      have : (fun t : ℝ => ∑ i ∈ Finset.univ, (NormedSpace.exp (t • A) *ᵥ v) i *
          (S *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i) = fun _ => v ⬝ᵥ (S *ᵥ v) :=
        funext fun t => hinv t v
      rw [this]; exact hasDerivAt_const _ _
    have e := hs.unique hc
    rw [Finset.sum_add_distrib] at e
    have e1 : ∑ i, (A *ᵥ v) i * (S *ᵥ v) i = v ⬝ᵥ ((Aᵀ * S) *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
    have e2 : ∑ i, v i * (S *ᵥ (A *ᵥ v)) i = v ⬝ᵥ ((S * A) *ᵥ v) := by
      rw [← mulVec_mulVec]; rfl
    rw [add_mulVec, dotProduct_add, ← e1, ← e2]; linarith
  -- a matrix with `vᵀ M v = 0` for all `v` and `Mᵀ = M` vanishes
  set M := Aᵀ * S + S * A
  have hMs : Mᵀ = M := by simp [M, Matrix.transpose_add, Matrix.transpose_mul, hS, add_comm]
  have hent : ∀ i j, (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
    intro i j; simp [mulVec_single, single_dotProduct]
  ext i j
  show M i j = 0
  have hij := hd (Pi.single i 1 + Pi.single j 1)
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hent, hent, hent, hent] at hij
  have hii := hd (Pi.single i 1)
  have hjj := hd (Pi.single j 1)
  rw [hent] at hii hjj
  have hsym : M j i = M i j := by
    have := congrFun (congrFun hMs i) j; simpa [Matrix.transpose_apply] using this
  by_cases h : i = j
  · subst h; exact hii
  · linarith

end QEG.PaperI

namespace QEG.PaperI

open Matrix
open scoped Matrix.Norms.Operator

/-- **No real eigenvalue**: if `A² = −ω²` with `ω ≠ 0`, then `A v = λ v` forces `v = 0`. -/
theorem return_no_real_eigenvalue {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (ω : ℝ) (hω : ω ≠ 0) (hA : A * A = -(ω ^ 2) • (1 : Matrix n n ℝ)) (lam : ℝ) (v : n → ℝ)
    (hv : A *ᵥ v = lam • v) : v = 0 := by
  have h := congrArg (fun M => M *ᵥ v) hA
  simp only [← mulVec_mulVec, hv, mulVec_smul, smul_mulVec, one_mulVec, smul_smul] at h
  have hc : (lam * lam + ω ^ 2) • v = 0 := by rw [add_smul, h]; simp
  have hω2 : 0 < ω ^ 2 := by positivity
  have hp : lam * lam + ω ^ 2 ≠ 0 := by nlinarith [mul_self_nonneg lam]
  exact (smul_eq_zero.mp hc).resolve_left hp

/-- **The return is the rotation `exp(tA) = cos(ωt) 1 + (sin(ωt)/ω) A`** when `A² = −ω²`. -/
theorem return_exp_rotation {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (ω : ℝ) (hω : ω ≠ 0) (hA : A * A = -(ω ^ 2) • (1 : Matrix n n ℝ)) (t : ℝ) :
    NormedSpace.exp (t • A) = Real.cos (ω * t) • (1 : Matrix n n ℝ) + (Real.sin (ω * t) / ω) • A := by
  set f : ℝ → Matrix n n ℝ := fun s => Real.cos (ω * s) • (1 : Matrix n n ℝ) + (Real.sin (ω * s) / ω) • A
  have hf : ∀ s, HasDerivAt f (A * f s) s := by
    intro s
    have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * s) * ω) s := by
      have := ((hasDerivAt_id s).const_mul ω).cos; simp only [id, mul_one] at this; exact this
    have hs : HasDerivAt (fun s => Real.sin (ω * s) / ω) (Real.cos (ω * s) * ω / ω) s := by
      have := ((hasDerivAt_id s).const_mul ω).sin; simp only [id, mul_one] at this
      exact this.div_const ω
    have h2 := (hc.smul_const (1 : Matrix n n ℝ)).add (hs.smul_const A)
    refine h2.congr_deriv ?_
    simp only [f, mul_add, Matrix.mul_smul, mul_one, hA, smul_smul]
    rw [mul_div_cancel_right₀ _ hω]
    match_scalars <;> field_simp <;> ring
  have hg : ∀ s, HasDerivAt (fun s => NormedSpace.exp (s • (-A)) * f s) 0 s := by
    intro s
    have he := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
    have h2 := he.mul (hf s)
    refine h2.congr_deriv ?_
    noncomm_ring
  have hconst : ∀ s, NormedSpace.exp (s • (-A)) * f s = 1 := by
    intro s
    have := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) s 0
    rw [this]; simp [f]
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).neg_right.smul_left t).smul_right t)]
    simp
  calc NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * (NormedSpace.exp (t • (-A)) * f t) := by
        rw [hconst t, mul_one]
    _ = f t := by rw [← mul_assoc, hinv, one_mul]

/-- **The return is periodic** with period `2π/ω`. -/
theorem return_periodic {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (ω : ℝ) (hω : ω ≠ 0) (hA : A * A = -(ω ^ 2) • (1 : Matrix n n ℝ)) :
    NormedSpace.exp ((2 * Real.pi / ω) • A) = 1 := by
  rw [return_exp_rotation A ω hω hA, show ω * (2 * Real.pi / ω) = 2 * Real.pi by field_simp]
  simp

end QEG.PaperI

namespace QEG.PaperI

open Matrix

/-- **Proposition «Pair neutrality from plane-wise reflexivity», generators.** A pair-neutral
comparison `F` (continuous, `F(0) = 0`, parallelogram identity) is the quadratic form `vᵀSv` of a
symmetric `S` (`pair_neutral_quadratic`), and every generator `A` of carrier automorphisms
(`F(exp(tA)v) = F(v)`) lies in its orthogonal algebra, `AᵀS + SA = 0` (`generator_orthogonal`). -/
theorem pair_neutral_generators {n : Type} [Fintype n] [DecidableEq n] (F : (n → ℝ) → ℝ)
    (hc : Continuous F) (h0 : F 0 = 0)
    (hP : ∀ u v, F (u + v) + F (u - v) = 2 * F u + 2 * F v) :
    ∃ S : Matrix n n ℝ, Sᵀ = S ∧ (∀ v, F v = v ⬝ᵥ (S *ᵥ v)) ∧
      ∀ A : Matrix n n ℝ, (∀ (t : ℝ) v, F (NormedSpace.exp (t • A) *ᵥ v) = F v) →
        Aᵀ * S + S * A = 0 := by
  obtain ⟨B, -, hBs, hFB, -⟩ := Pair.pair_neutral_quadratic F hc h0 hP
  set S := LinearMap.toMatrix₂' ℝ B
  have hB : ∀ u v, B u v = u ⬝ᵥ (S *ᵥ v) := fun u v => by
    rw [← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  have hS : Sᵀ = S := by
    ext i j
    simp only [S, transpose_apply, LinearMap.toMatrix₂'_apply]
    exact hBs _ _
  refine ⟨S, hS, fun v => by rw [hFB, hB], fun A hA => generator_orthogonal A S hS fun t v => ?_⟩
  rw [← hB, ← hB, ← hFB, ← hFB, hA]
end QEG.PaperI
