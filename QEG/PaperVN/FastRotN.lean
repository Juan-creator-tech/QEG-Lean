module

public import QEG.PaperVN.FastSecondN

/-!
# Rotations of the shear components and the fast block (Paper V, Supplement, Lemma S1.44, step
«Frozen collective coordinate»: «the quartic depends on the shear only through `|S|²` and the fast frequencies
distinguish only trace and shear, so `r` is invariant under rotations of the five shear components»)

Part 1: the chart and the vertex are invariant.

* `IsShearRot`: an orthogonal `6 × 6` matrix fixing the trace axis;
* `rot_zero`, `rot_sh`: it fixes the trace component and preserves the shear product `sh`;
* `T4_Lam_rot`: the chart tensor is invariant, `Λ(Qa, Qb, Qc, Qd) = Λ(a, b, c, d)` (from `T4_Lam`);
* `Rmode`, `fastEmb_rot`: the rotation acts on the 42 fast modes, character by character, and the cell fields
  rotate with it;
* `vfun_rot`: the vertex of the step is invariant, `V_{Qv}(s)(R z) = V_v(s)(z)`.
-/

@[expose] public section

namespace QEG.PaperVN.FastRot

open Matrix QEG.PaperVN.FastSector QEG.N.Gravity.QuarticBeta QEG.Unification.Chain QEG.PaperVN.FastCell
  QEG.PaperVN.FastHermite

/-- an orthogonal matrix of the retained components that fixes the trace axis -/
structure IsShearRot (Q : Matrix (Fin 6) (Fin 6) ℝ) : Prop where
  orth : Qᵀ * Q = 1
  row0 : ∀ i, Q 0 i = if i = 0 then 1 else 0
  col0 : ∀ i, Q i 0 = if i = 0 then 1 else 0

variable {Q : Matrix (Fin 6) (Fin 6) ℝ}

theorem rot_zero (hQ : IsShearRot Q) (x : Fin 6 → ℝ) : (Q *ᵥ x) 0 = x 0 := by
  simp [mulVec, dotProduct, hQ.row0, Fin.sum_univ_six]

theorem rot_dot (hQ : IsShearRot Q) (x y : Fin 6 → ℝ) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_mulVec, ← mulVec_transpose, hQ.orth, transpose_one, one_mulVec]

theorem sh_eq (x y : Fin 6 → ℝ) : sh x y = x ⬝ᵥ y - x 0 * y 0 := by
  simp [sh, dotProduct, Fin.sum_univ_six]; ring

theorem rot_sh (hQ : IsShearRot Q) (x y : Fin 6 → ℝ) : sh (Q *ᵥ x) (Q *ᵥ y) = sh x y := by
  rw [sh_eq, sh_eq, rot_dot hQ, rot_zero hQ, rot_zero hQ]

/-- **The chart tensor is invariant under rotations of the shear.** -/
theorem T4_Lam_rot (hQ : IsShearRot Q) (utt uts uss : ℝ) (a b c d : Fin 6 → ℝ) :
    T4 (Lam utt uts uss) (Q *ᵥ a) (Q *ᵥ b) (Q *ᵥ c) (Q *ᵥ d) = T4 (Lam utt uts uss) a b c d := by
  simp only [T4_Lam, Ppair, rot_zero hQ, rot_sh hQ]

/-- the rotation acting on the 42 fast modes: the six components of every character are rotated by `Q` -/
noncomputable def Rmode (Q : Matrix (Fin 6) (Fin 6) ℝ) (z : Fin 42 → ℝ) : Fin 42 → ℝ := fun j =>
  ∑ e, Q (fastIndex j).2 e * z (fastIndex.symm ((fastIndex j).1, e))

/-- the cell fields rotate with the modes -/
theorem fastEmb_rot (Q : Matrix (Fin 6) (Fin 6) ℝ) (z : Fin 42 → ℝ) (c : Fin 8) :
    fastEmb (Rmode Q z) c = Q *ᵥ fastEmb z c := by
  funext i
  simp only [fastEmb, Rmode, mulVec, dotProduct, Equiv.apply_symm_apply]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The vertex of the step is invariant**: rotating the retained direction and the fast modes together. -/
theorem vfun_rot (hQ : IsShearRot Q) (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ) (z : Fin 42 → ℝ) :
    vfun utt uts uss (Q *ᵥ v) s (Rmode Q z) = vfun utt uts uss v s z := by
  unfold vfun QEG.PaperVN.FastVertex.vert
  simp only [fastEmb_rot, T4_Lam_rot hQ]

/-! ## Part 2: the free vacuum is invariant -/

section Vacuum

open MeasureTheory ProbabilityTheory Complex

theorem rot_orth' (hQ : IsShearRot Q) : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ.orth

/-- a quadratic form with one weight on the trace and one on the shear is invariant -/
theorem two_weight (hQ : IsShearRot Q) (A B : ℝ) (x : Fin 6 → ℝ) :
    ∑ e, (if e = 0 then A else B) * (Qᵀ *ᵥ x) e ^ 2 = ∑ e, (if e = 0 then A else B) * x e ^ 2 := by
  have key : ∀ y : Fin 6 → ℝ, ∑ e, (if e = 0 then A else B) * y e ^ 2 = (A - B) * y 0 ^ 2 + B * (y ⬝ᵥ y) := by
    intro y; simp [Fin.sum_univ_six, dotProduct]; ring
  have h0 : (Qᵀ *ᵥ x) 0 = x 0 := by simp [mulVec, dotProduct, transpose_apply, hQ.col0, Fin.sum_univ_six]
  have hd : (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, vecMul_mulVec, ← mulVec_transpose, transpose_transpose, transpose_mul,
      transpose_transpose, rot_orth' hQ, one_mulVec]
  rw [key, key, h0, hd]

/-- the variance of a fast mode depends on its character and on trace versus shear only -/
theorem modeVar_split (μτ μS : ℝ) (k : Fin 7) (e : Fin 6) :
    (modeVar μτ μS (fastIndex.symm (k, e)) : ℝ) =
      if e = 0 then (modeVar μτ μS (fastIndex.symm (k, 0)) : ℝ) else modeVar μτ μS (fastIndex.symm (k, 1)) := by
  by_cases he : e = 0
  · subst he; simp
  · rw [if_neg he]
    simp only [modeVar, QEG.UnifN.fastFreq, QEG.UnifN.fastM, fastS, Equiv.apply_symm_apply]
    rw [if_neg he, if_neg (by decide)]

/-- the pairing with the rotated modes is the pairing with the counter-rotated vector -/
theorem pair_rot (t z : Fin 42 → ℝ) :
    ∑ i, t i * Rmode Q z i =
      ∑ j, z j * (Qᵀ *ᵥ (fun e => t (fastIndex.symm ((fastIndex j).1, e)))) (fastIndex j).2 := by
  simp only [Rmode, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp fastIndex.symm, ← Equiv.sum_comp fastIndex.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  ring

/-- **The free fast vacuum is invariant under the rotations of the shear**: the shear components of a character
have one frequency, hence one variance. -/
theorem vac_rot (hQ : IsShearRot Q) (μτ μS : ℝ) : (vac μτ μS).map (Rmode Q) = vac μτ μS := by
  have hm : Measurable (Rmode Q) := by unfold Rmode; fun_prop
  have : IsProbabilityMeasure ((vac μτ μS).map (Rmode Q)) :=
    Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.mpr inferInstance
  show _ = Measure.pi _
  refine (charFun_eq_pi_iff).mp fun t => ?_
  set a : WithLp 2 (Fin 42 → ℝ) := WithLp.toLp 2 (fun j =>
    (Qᵀ *ᵥ (fun e => t (fastIndex.symm ((fastIndex j).1, e)))) (fastIndex j).2)
  have hL : charFun (((vac μτ μS).map (Rmode Q)).map (WithLp.toLp 2)) t =
      charFun ((vac μτ μS).map (WithLp.toLp 2)) a := by
    rw [charFun_apply, charFun_apply, Measure.map_map (by fun_prop) hm,
      integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 3
    rw [pair_rot]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hL]
  unfold vac
  rw [charFun_pi]
  simp only [charFun_gaussianReal, ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have key : ∑ j, (modeVar μτ μS j : ℝ) * (a j) ^ 2 = ∑ j, (modeVar μτ μS j : ℝ) * t j ^ 2 := by
    rw [← Equiv.sum_comp fastIndex.symm, ← Equiv.sum_comp fastIndex.symm]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs : ∀ f : Fin 6 → ℝ, ∑ e, (modeVar μτ μS (fastIndex.symm (k, e)) : ℝ) * f e =
        ∑ e, (if e = 0 then (modeVar μτ μS (fastIndex.symm (k, 0)) : ℝ)
          else modeVar μτ μS (fastIndex.symm (k, 1))) * f e :=
      fun f => Finset.sum_congr rfl fun e _ => by rw [modeVar_split μτ μS k e]
    simp only [a, Equiv.apply_symm_apply]
    rw [hs (fun e => (Qᵀ *ᵥ fun e' => t (fastIndex.symm (k, e'))) e ^ 2), hs (fun e => t (fastIndex.symm (k, e)) ^ 2)]
    exact two_weight hQ _ _ (fun e => t (fastIndex.symm (k, e)))
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div]
  congr 2
  simp only [modeVar] at key
  exact_mod_cast key

end Vacuum

/-! ## Part 3: the rotation as a unitary of `L²` of the free vacuum -/

section Unitary

open MeasureTheory

theorem IsShearRot.transpose (hQ : IsShearRot Q) : IsShearRot Qᵀ where
  orth := by rw [transpose_transpose]; exact rot_orth' hQ
  row0 := fun i => by rw [transpose_apply]; exact hQ.col0 i
  col0 := fun i => by rw [transpose_apply]; exact hQ.row0 i

theorem Rmode_mul (Q Q' : Matrix (Fin 6) (Fin 6) ℝ) (z : Fin 42 → ℝ) :
    Rmode Q (Rmode Q' z) = Rmode (Q * Q') z := by
  funext j
  simp only [Rmode, Equiv.apply_symm_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => ?_
  ring

theorem Rmode_one (z : Fin 42 → ℝ) : Rmode 1 z = z := by
  funext j
  simp only [Rmode, Matrix.one_apply]
  rw [Finset.sum_eq_single (fastIndex j).2 (fun e _ he => by simp [Ne.symm he]) (by simp)]
  simp

theorem Rmode_inv (hQ : IsShearRot Q) (z : Fin 42 → ℝ) : Rmode Q (Rmode Qᵀ z) = z := by
  rw [Rmode_mul, rot_orth' hQ, Rmode_one]

theorem mp_rot (hQ : IsShearRot Q) (μτ μS : ℝ) : MeasurePreserving (Rmode Q) (vac μτ μS) (vac μτ μS) :=
  ⟨by unfold Rmode; fun_prop, vac_rot hQ μτ μS⟩

/-- **The rotation of the fast block as a unitary of `L²(vac)`**: `(U f)(z) = f(Qᵀ z)`. -/
noncomputable def Urot (hQ : IsShearRot Q) (μτ μS : ℝ) : L2vac μτ μS →ₗᵢ[ℂ] L2vac μτ μS :=
  Lp.compMeasurePreservingₗᵢ ℂ (Rmode Qᵀ) (mp_rot hQ.transpose μτ μS)

theorem Urot_ae (hQ : IsShearRot Q) {μτ μS : ℝ} (f : L2vac μτ μS) :
    (Urot hQ μτ μS f : (Fin 42 → ℝ) → ℂ) =ᵐ[vac μτ μS] fun z => (f : (Fin 42 → ℝ) → ℂ) (Rmode Qᵀ z) :=
  Lp.coeFn_compMeasurePreserving f (mp_rot hQ.transpose μτ μS)

/-- the rotation fixes the vacuum -/
theorem Urot_vac (hQ : IsShearRot Q) (μτ μS : ℝ) : Urot hQ μτ μS (vacOne μτ μS) = vacOne μτ μS := by
  apply Lp.ext
  have h1 := (memLp_const (1 : ℂ) (p := 2) (μ := vac μτ μS)).coeFn_toLp
  have h1' := (mp_rot hQ.transpose μτ μS).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [Urot_ae hQ (vacOne μτ μS), h1, h1'] with z a b c
  rw [a]; unfold vacOne at *; rw [b]; exact c

/-- **The rotation carries the vertex along `v` to the vertex along `Qv`.** -/
theorem Urot_vfun (hQ : IsShearRot Q) {μτ μS : ℝ} (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ)
    (hm : MemLp (vfun utt uts uss v s) 2 (vac μτ μS)) (hm' : MemLp (vfun utt uts uss (Q *ᵥ v) s) 2 (vac μτ μS)) :
    Urot hQ μτ μS (hm.toLp _) = hm'.toLp _ := by
  apply Lp.ext
  have h1 := (mp_rot hQ.transpose μτ μS).quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp
  filter_upwards [Urot_ae hQ (hm.toLp _), h1, hm'.coeFn_toLp] with z a b c
  rw [a, c]
  simp only [Function.comp_apply] at b
  rw [b, ← vfun_rot hQ utt uts uss v s (Rmode Qᵀ z), Rmode_inv hQ]

/-- and its adjoint (the complex conjugate function) likewise -/
theorem Urot_conj (hQ : IsShearRot Q) {μτ μS : ℝ} (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ)
    (hm : MemLp (vfun utt uts uss v s) 2 (vac μτ μS)) (hm' : MemLp (vfun utt uts uss (Q *ᵥ v) s) 2 (vac μτ μS)) :
    Urot hQ μτ μS ((memLp_conj hm).toLp _) = (memLp_conj hm').toLp _ := by
  apply Lp.ext
  have h1 := (mp_rot hQ.transpose μτ μS).quasiMeasurePreserving.ae_eq_comp (memLp_conj hm).coeFn_toLp
  filter_upwards [Urot_ae hQ ((memLp_conj hm).toLp _), h1, (memLp_conj hm').coeFn_toLp] with z a b c
  rw [a, c]
  simp only [Function.comp_apply] at b
  rw [b, ← vfun_rot hQ utt uts uss v s (Rmode Qᵀ z), Rmode_inv hQ]

end Unitary

end QEG.PaperVN.FastRot
