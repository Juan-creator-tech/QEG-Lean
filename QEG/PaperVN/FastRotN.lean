module

public import QEG.PaperVN.FastSecondN
public import QEG.PaperIV.UnitSphere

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

/-! ## Part 4: a quartic form invariant under the rotations of the shear lies in the chart -/

section Chart

open QEG.PaperVN.QuarticStep

/-- the Householder reflection along `n` (the general one of `PaperIV/UnitSphere`, in the six retained
components) -/
noncomputable abbrev hh (n : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := QEG.PaperIV.ChargedFactors.hh n

theorem hh_mulVec (n X : Fin 6 → ℝ) : hh n *ᵥ X = X - (2 * (n ⬝ᵥ X) / (n ⬝ᵥ n)) • n :=
  QEG.PaperIV.ChargedFactors.hh_apply n X

/-- a Householder reflection along a shear vector is a rotation of the shear -/
theorem hh_rot (n : Fin 6 → ℝ) (hn0 : n 0 = 0) (hnn : n ⬝ᵥ n ≠ 0) : IsShearRot (hh n) where
  orth := by rw [QEG.PaperIV.ChargedFactors.hh_transpose]; exact QEG.PaperIV.ChargedFactors.hh_mul_self n hnn
  row0 := fun i => by
    by_cases h : i = 0 <;> simp [hh, QEG.PaperIV.ChargedFactors.hh, vecMulVec, hn0, h, Matrix.one_apply, eq_comm]
  col0 := fun i => by
    by_cases h : i = 0 <;> simp [hh, QEG.PaperIV.ChargedFactors.hh, vecMulVec, hn0, h, Matrix.one_apply]

/-- **Every retained vector can be rotated into the trace–shear plane**: `QY = (Y₀, |S|, 0, 0, 0, 0)`. -/
theorem exists_align (Y : Fin 6 → ℝ) :
    ∃ Q, IsShearRot Q ∧ Q *ᵥ Y = pt (Y 0) (Real.sqrt (QEG.PaperVN.FastSector.sh Y Y)) := by
  set t := Real.sqrt (QEG.PaperVN.FastSector.sh Y Y) with ht
  have ht2 : t ^ 2 = QEG.PaperVN.FastSector.sh Y Y := Real.sq_sqrt (QEG.PaperVN.FastSector.sh_self_nonneg Y)
  set n : Fin 6 → ℝ := fun i => if i = 0 then 0 else Y i - (if i = 1 then t else 0) with hn
  have hn0 : n 0 = 0 := by simp [n]
  have hnn : n ⬝ᵥ n = 2 * (t ^ 2 - t * Y 1) := by
    simp only [n, dotProduct, Fin.sum_univ_six, QEG.PaperVN.FastSector.sh] at ht2 ⊢
    simp
    linear_combination (-1 : ℝ) * ht2
  have hnY : n ⬝ᵥ Y = t ^ 2 - t * Y 1 := by
    simp only [n, dotProduct, Fin.sum_univ_six, QEG.PaperVN.FastSector.sh] at ht2 ⊢
    simp
    linear_combination (-1 : ℝ) * ht2
  by_cases h0 : n ⬝ᵥ n = 0
  · refine ⟨1, ⟨by simp, fun i => by simp [Matrix.one_apply, eq_comm], fun i => by simp [Matrix.one_apply]⟩, ?_⟩
    have hz : ∀ i, n i = 0 := by
      intro i
      have : ∑ k, n k * n k = 0 := h0
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (n k))).mp this i
        (Finset.mem_univ _)
      exact mul_self_eq_zero.mp hsq
    rw [one_mulVec]
    funext i
    have hi := hz i
    fin_cases i <;> simp [n, pt] at hi ⊢ <;> linarith
  · refine ⟨hh n, hh_rot n hn0 h0, ?_⟩
    rw [hh_mulVec, hnY, hnn]
    have hc : 2 * (t ^ 2 - t * Y 1) / (2 * (t ^ 2 - t * Y 1)) = 1 := by
      rw [hnn] at h0; exact div_self h0
    rw [hc, one_smul]
    funext i
    fin_cases i <;> simp [n, pt]

/-- **A symmetric quartic form invariant under the rotations of the shear is a chart form.** -/
theorem invariant_chart (K : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (hK : Sym4 K)
    (hinv : ∀ Q, IsShearRot Q → ∀ X, Qf K (Q *ᵥ X) = Qf K X) (X : Fin 6 → ℝ) :
    Qf K X = Qf (Lam (K 0 0 0 0 / 6) (K 0 0 1 1) (K 1 1 1 1 / 6)) X := by
  obtain ⟨Q, hQ, hY⟩ := exists_align X
  set x := X 0
  set t := Real.sqrt (QEG.PaperVN.FastSector.sh X X)
  have hflip : IsShearRot (hh (pt 0 1)) := hh_rot _ (by simp [pt]) (by simp [pt, dotProduct, Fin.sum_univ_six])
  have hfl : hh (pt 0 1) *ᵥ pt x t = pt x (-t) := by
    rw [hh_mulVec]; funext i; fin_cases i <;> simp [pt, dotProduct, Fin.sum_univ_six] <;> ring
  have hKe : Qf K (pt x t) = K 0 0 0 0 * x ^ 4 + 6 * K 0 0 1 1 * x ^ 2 * t ^ 2 + K 1 1 1 1 * t ^ 4 := by
    have h1 := hinv _ hflip (pt x t)
    rw [hfl, Qf_pt K hK, Qf_pt K hK] at h1
    rw [Qf_pt K hK]; linarith
  have hLinv : ∀ Q', IsShearRot Q' → ∀ Y, Qf (Lam (K 0 0 0 0 / 6) (K 0 0 1 1) (K 1 1 1 1 / 6)) (Q' *ᵥ Y) =
      Qf (Lam (K 0 0 0 0 / 6) (K 0 0 1 1) (K 1 1 1 1 / 6)) Y := fun Q' hQ' Y => T4_Lam_rot hQ' _ _ _ Y Y Y Y
  rw [← hinv Q hQ X, ← hLinv Q hQ X, hY, hKe, Qf_pt _ (Lam_sym4 _ _ _)]
  obtain ⟨c0, c1, c2⟩ := chart_values (K 0 0 0 0 / 6) (K 0 0 1 1) (K 1 1 1 1 / 6)
  obtain ⟨o1, o3⟩ := QEG.PaperVN.EtaRemainder.Lam_odd (K 0 0 0 0 / 6) (K 0 0 1 1) (K 1 1 1 1 / 6)
  rw [c0, c1, c2, o1, o3]
  ring

end Chart

/-! ## Part 5: the quartic coefficient of an invariant analytic function lies in the chart -/

section Analytic

open QEG.PaperVN.QuarticStep QEG.PaperVN.EtaRemainder

/-- the quartic coefficient along a line of an analytic function is the fourth term of its power series -/
theorem c4_series {f : (Fin 6 → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin 6 → ℂ) ℂ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p 0 r) (z : Fin 6 → ℂ) :
    c4 (fun s => f (s • z)) = (p 4 (fun _ => z)).re := by
  set L : ℂ →L[ℂ] (Fin 6 → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hL : ∀ s, L s = s • z := fun s => rfl
  have h0 : L 0 = 0 := by simp [hL]
  rw [← h0] at hp
  have hg := hp.compContinuousLinearMap
  have hfac := hg.factorial_smul 1 4
  have e : (fun s : ℂ => f (s • z)) = f ∘ L := by funext s; simp [hL]
  unfold c4
  rw [e, iteratedDeriv_eq_iteratedFDeriv, ← hfac]
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_apply, hL, one_smul,
    Nat.factorial, nsmul_eq_mul]
  have hc : (⇑L ∘ fun _ : Fin 4 => (1 : ℂ)) = fun _ => z := by funext i; simp [hL]
  push_cast
  rw [hc]
  congr 1
  ring

/-- a multilinear quartic restricted to the trace–shear plane is a binary quartic -/
theorem plane_quartic (q : ContinuousMultilinearMap ℂ (fun _ : Fin 4 => Fin 6 → ℂ) ℂ) :
    ∃ a b c d e : ℝ, ∀ x t : ℝ, (q (fun _ => cpx (pt x t))).re =
      a * x ^ 4 + b * x ^ 3 * t + c * x ^ 2 * t ^ 2 + d * x * t ^ 3 + e * t ^ 4 := by
  classical
  set e0 : Fin 6 → ℂ := cpx (pt 1 0)
  set e1 : Fin 6 → ℂ := cpx (pt 0 1)
  have hsplit : ∀ x t : ℝ, (fun _ : Fin 4 => cpx (pt x t)) = (fun _ => (x : ℂ) • e0) + (fun _ => (t : ℂ) • e1) := by
    intro x t; funext i a; fin_cases a <;> simp [e0, e1, cpx, pt]
  set D : Finset (Fin 4) → ℝ := fun S => (q (S.piecewise (fun _ => e0) (fun _ => e1))).re
  set A : ℕ → ℝ := fun k => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k), D S
  refine ⟨A 4, A 3, A 2, A 1, A 0, fun x t => ?_⟩
  rw [hsplit, q.map_add_univ]
  have hterm : ∀ S : Finset (Fin 4), q (S.piecewise (fun _ => (x : ℂ) • e0) (fun _ => (t : ℂ) • e1)) =
      ((x : ℂ) ^ S.card * (t : ℂ) ^ (4 - S.card)) * q (S.piecewise (fun _ => e0) (fun _ => e1)) := by
    intro S
    have : S.piecewise (fun _ => (x : ℂ) • e0) (fun _ => (t : ℂ) • e1) =
        fun i => (if i ∈ S then (x : ℂ) else t) • S.piecewise (fun _ => e0) (fun _ => e1) i := by
      funext i; by_cases h : i ∈ S <;> simp [Finset.piecewise, h]
    rw [this, q.map_smul_univ, smul_eq_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 2
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [hterm, Complex.re_sum]
  have hre : ∀ S : Finset (Fin 4), (((x : ℂ) ^ S.card * (t : ℂ) ^ (4 - S.card)) *
      q (S.piecewise (fun _ => e0) (fun _ => e1))).re = x ^ S.card * t ^ (4 - S.card) * D S := by
    intro S; simp only [D]; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
  simp only [hre]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin 4) => S.card) (t := Finset.range 5)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, A]
  have hk : ∀ k : ℕ, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k),
      x ^ S.card * t ^ (4 - S.card) * D S = x ^ k * t ^ (4 - k) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k), D S := by
    intro k; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  simp only [hk]
  ring

/-- the general form of `invariant_chart`: an invariant function that is a binary quartic on the plane -/
theorem invariant_chart_gen (g : (Fin 6 → ℝ) → ℝ) (hinv : ∀ Q, IsShearRot Q → ∀ X, g (Q *ᵥ X) = g X)
    {a b c d e : ℝ} (hpl : ∀ x t : ℝ, g (pt x t) = a * x ^ 4 + b * x ^ 3 * t + c * x ^ 2 * t ^ 2 +
      d * x * t ^ 3 + e * t ^ 4) (X : Fin 6 → ℝ) :
    g X = Qf (Lam (a / 6) (c / 6) (e / 6)) X := by
  obtain ⟨Q, hQ, hY⟩ := exists_align X
  set x := X 0
  set t := Real.sqrt (QEG.PaperVN.FastSector.sh X X)
  have hflip : IsShearRot (hh (pt 0 1)) := hh_rot _ (by simp [pt]) (by simp [pt, dotProduct, Fin.sum_univ_six])
  have hfl : hh (pt 0 1) *ᵥ pt x t = pt x (-t) := by
    rw [hh_mulVec]; funext i; fin_cases i <;> simp [pt, dotProduct, Fin.sum_univ_six] <;> ring
  have hge : g (pt x t) = a * x ^ 4 + c * x ^ 2 * t ^ 2 + e * t ^ 4 := by
    have h1 := hinv _ hflip (pt x t)
    rw [hfl, hpl, hpl] at h1
    rw [hpl]; linarith
  have hLinv : Qf (Lam (a / 6) (c / 6) (e / 6)) (Q *ᵥ X) = Qf (Lam (a / 6) (c / 6) (e / 6)) X :=
    T4_Lam_rot hQ _ _ _ X X X X
  rw [← hinv Q hQ X, ← hLinv, hY, hge, Qf_pt _ (Lam_sym4 _ _ _)]
  obtain ⟨c0, c1, c2⟩ := chart_values (a / 6) (c / 6) (e / 6)
  obtain ⟨o1, o3⟩ := Lam_odd (a / 6) (c / 6) (e / 6)
  rw [c0, c1, c2, o1, o3]
  ring

/-- the complexified rotation -/
noncomputable def Qc (Q : Matrix (Fin 6) (Fin 6) ℝ) (z : Fin 6 → ℂ) : Fin 6 → ℂ := Q.map (↑) *ᵥ z

theorem Qc_cpx (Q : Matrix (Fin 6) (Fin 6) ℝ) (s : ℂ) (X : Fin 6 → ℝ) :
    Qc Q (s • cpx X) = s • cpx (Q *ᵥ X) := by
  funext i
  simp only [Qc, mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, cpx]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The quartic coefficient of an analytic function whose quartic coefficients along real lines are
rotation invariant lies in the chart**: `8c₄(f(s·X)) = (1/24) Q(Λ(ρ))(X)` for every real `X`. -/
theorem quartic_in_chart_c4 {f : (Fin 6 → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hinv : ∀ Q, IsShearRot Q → ∀ X, c4 (fun s => f (s • cpx (Q *ᵥ X))) = c4 (fun s => f (s • cpx X))) :
    ∃ ρ : Fin 3 → ℝ, ∀ X, 8 * c4 (fun s => f (s • cpx X)) = 1 / 24 * Qf (Lam (ρ 0) (ρ 1) (ρ 2)) X := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨a, b, c, d, e, hpl⟩ := plane_quartic (p 4)
  set g : (Fin 6 → ℝ) → ℝ := fun X => (p 4 (fun _ => cpx X)).re
  have hgc : ∀ X, c4 (fun s => f (s • cpx X)) = g X := fun X => c4_series hp (cpx X)
  have hginv : ∀ Q, IsShearRot Q → ∀ X, g (Q *ᵥ X) = g X := by
    intro Q hQ X
    rw [← hgc, ← hgc, hinv Q hQ X]
  have hch := invariant_chart_gen g hginv hpl
  refine ⟨![192 * (a / 6), 192 * (c / 6), 192 * (e / 6)], fun X => ?_⟩
  rw [hgc, hch]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hlin : ∀ (k : ℝ) (u0 u1 u2 : ℝ), Qf (Lam (k * u0) (k * u1) (k * u2)) X = k * Qf (Lam u0 u1 u2) X := by
    intro k u0 u1 u2
    simp only [Qf, Lam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [hlin 192 (a / 6) (c / 6) (e / 6)]
  ring

/-- **The quartic coefficient of a rotation-invariant analytic function lies in the chart**. -/
theorem quartic_in_chart {f : (Fin 6 → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hinv : ∀ Q, IsShearRot Q → ∀ z, f (Qc Q z) = f z) :
    ∃ ρ : Fin 3 → ℝ, ∀ X, 8 * c4 (fun s => f (s • cpx X)) = 1 / 24 * Qf (Lam (ρ 0) (ρ 1) (ρ 2)) X :=
  quartic_in_chart_c4 hf fun Q hQ X => by
    congr 1; funext s; rw [← Qc_cpx, hinv Q hQ]

/-- **From real points to the quartic coefficient** (identity theorem in one variable): if `f` is analytic at `0`
and `f(t·Y) = f(t·X)` for all real `t` in an interval about `0`, the quartic coefficients of `f` along the lines of
`X` and `Y` agree. -/
theorem c4_eq_of_real {f : (Fin 6 → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (X Y : Fin 6 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, |t| < ε → f ((t : ℂ) • cpx Y) = f ((t : ℂ) • cpx X)) :
    c4 (fun s => f (s • cpx Y)) = c4 (fun s => f (s • cpx X)) := by
  have hl : ∀ W : Fin 6 → ℝ, AnalyticAt ℂ (fun s : ℂ => f (s • cpx W)) 0 := fun W => by
    have h1 : AnalyticAt ℂ f ((fun s : ℂ => s • cpx W) 0) := by
      show AnalyticAt ℂ f ((0 : ℂ) • cpx W); rw [zero_smul]; exact hf
    have h2 : AnalyticAt ℂ (fun s : ℂ => s • cpx W) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp (g := f) (f := fun s : ℂ => s • cpx W) h1 h2
  have hfr : ∃ᶠ s in nhdsWithin (0 : ℂ) {0}ᶜ, f (s • cpx Y) = f (s • cpx X) := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    set t : ℝ := min (δ / 2) (ε / 2)
    have ht : 0 < t := by positivity
    refine ⟨(t : ℂ), hball ⟨?_, ?_⟩, h t ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; exact ht.ne'
    · rw [abs_of_pos ht]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hev := ((hl Y).frequently_eq_iff_eventually_eq (hl X)).mp hfr
  have hE : (fun s => f (s • cpx Y)) =ᶠ[nhds (0 : ℂ)] fun s => f (s • cpx X) := hev
  unfold c4
  rw [hE.iteratedDeriv_eq]

end Analytic

end QEG.PaperVN.FastRot
