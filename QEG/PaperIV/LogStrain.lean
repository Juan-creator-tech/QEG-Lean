module

public import Mathlib

/-!
# Paper IV: the finite-strain comparison chart

Theorem `thm:logstrain`, Proposition `lem:finitestrainrecord`, Theorem `thm:strainpotential`.

* `refinement_semigroup`: when the refinement step from a stage equals the step from the base (the
  stage is not a datum of the pair, Paper I Prop. 3.2(b)), the relative operators form a semigroup;
* `semigroup_exp`: a differentiable one-parameter semigroup is `exp(tA)`;
* `homline_conj`: in the original presentation the line is `Ḡ^{1/2}exp(tḠ^{-1/2}XḠ^{-1/2})Ḡ^{1/2}`;
* `strain`, `strain_line`, `strain_exp`, `strain_of_exp`, `strain_symm`: the logarithmic strain
  (continuous functional calculus) is a bijection from positive forms to symmetric matrices and is
  exactly linear on comparison lines;
* `chart_unique`: a chart exactly homogeneous on the lines with the prescribed first differential is
  the logarithmic strain;
* `Qsrc`, `Qsrc_smul`, `record_line`, `quartic_line`: the generated record `I₁² + tr S²` and its
  stored quartic are homogeneous of degree two and four on every comparison line.
-/

@[expose] public section

namespace QEG.PaperIV.LogStrain
open NormedSpace

/-- **Refinement composes as a semigroup** (Prop. `lem:finitestrainrecord`): if the refinement step
from stage `s` to `s + t` equals the step from the base `Ḡ` (the stage is not a datum of the pair,
Paper I Prop. 3.2(b)), the relative operators `R_t = Ḡ⁻¹G_t` obey `R_{s+t} = R_sR_t`, `R_0 = 1`. -/
theorem refinement_semigroup {𝔸 : Type*} [Monoid 𝔸] (G : ℝ → 𝔸ˣ) (Gb : 𝔸ˣ) (h0 : G 0 = Gb)
    (hstage : ∀ s t, ((G s)⁻¹ * G (s + t) : 𝔸ˣ) = Gb⁻¹ * G t) :
    (Gb⁻¹ * G 0 : 𝔸ˣ) = 1 ∧ ∀ s t, (Gb⁻¹ * G (s + t) : 𝔸ˣ) = (Gb⁻¹ * G s) * (Gb⁻¹ * G t) := by
  refine ⟨by rw [h0, inv_mul_cancel], fun s t => ?_⟩
  rw [← hstage s t]; group

/-- **Differentiable homogeneous lines are exponential** (Thm. `thm:logstrain`): a one-parameter
semigroup `R_{s+t} = R_sR_t`, `R_0 = 1`, differentiable at `0` with `R'(0) = A`, is `exp(tA)`. -/
theorem semigroup_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (R : ℝ → 𝔸) (A : 𝔸) (h0 : R 0 = 1) (hadd : ∀ s t, R (s + t) = R s * R t)
    (hd : HasDerivAt R A 0) (t : ℝ) : R t = exp (t • A) := by
  have hdt : ∀ u, HasDerivAt R (R u * A) u := by
    intro u
    have h1 : HasDerivAt (fun h => R u * R h) (R u * A) (u - u) := by
      rw [sub_self]; exact hd.const_mul (R u)
    have h2 := h1.comp_sub_const u u
    have he : (fun x => R u * R (x - u)) = R := by
      funext x; rw [← hadd]; congr 1; ring
    rwa [he] at h2
  have hcomm : ∀ u, R u * A = A * R u := by
    intro u
    have h1 : HasDerivAt (fun h => R u * R h) (R u * A) 0 := hd.const_mul (R u)
    have h2 : HasDerivAt (fun h => R h * R u) (A * R u) 0 := hd.mul_const (R u)
    have he : (fun h => R h * R u) = fun h => R u * R h := by
      funext h; rw [← hadd, ← hadd, add_comm]
    rw [he] at h2
    exact h1.unique h2
  set F : ℝ → 𝔸 := fun u => exp (u • (-A)) * R u with hF
  have hFd : ∀ u, HasDerivAt F 0 u := by
    intro u
    have h := (hasDerivAt_exp_smul_const' (-A) u).mul (hdt u)
    have hc : Commute A (exp (u • (-A))) :=
      ((Commute.refl A).neg_right.smul_right u).exp_right
    convert h using 1
    rw [hcomm u, ← mul_assoc, ← hc.eq, neg_mul, neg_mul, neg_add_cancel]
  have hconst : ∀ u, F u = F 0 := fun u =>
    is_const_of_deriv_eq_zero (fun x => (hFd x).differentiableAt) (fun x => (hFd x).deriv) u 0
  have hF0 : F 0 = 1 := by simp [hF, h0]
  have hinv : exp (t • A) * exp (t • (-A)) = 1 := by
    have hb : ∀ x : 𝔸, x ∈ Metric.eball (0 : 𝔸) (expSeries ℝ 𝔸).radius := fun x =>
      (expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _
    rw [← exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      ((Commute.refl A).neg_right.smul_left t |>.smul_right t) (hb _) (hb _)]
    simp
  calc R t = exp (t • A) * F t := by rw [hF]; simp only; rw [← mul_assoc, hinv, one_mul]
    _ = exp (t • A) := by rw [hconst, hF0, mul_one]

/-- **The chart is unique** (Thm. `thm:logstrain`): a chart that is exactly homogeneous on a line,
`Ψ(G_t) = tΨ(G_1)` for `t > 0`, and has first differential `D` on it, takes the value `D` at `G_1`. -/
theorem chart_unique {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ψ : ℝ → V) {D : V}
    (hhom : ∀ t > 0, ψ t = t • ψ 1)
    (hdiff : Filter.Tendsto (fun t => t⁻¹ • ψ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds D)) : ψ 1 = D := by
  have h : Filter.Tendsto (fun t => t⁻¹ • ψ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hhom t ht, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
  exact tendsto_nhds_unique h hdiff

end QEG.PaperIV.LogStrain

namespace QEG.PaperIV.LogStrain
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The logarithmic strain in the whitened frame: `E = log A`, `A = Ḡ^{-1/2} G Ḡ^{-1/2}`. -/
noncomputable def strain (A : Matrix n n ℝ) : Matrix n n ℝ := CFC.log A

/-- **Exact homogeneity on comparison lines** (Thm. `thm:logstrain`): on the homogeneous line
`A_t = exp(tX)` with `X` symmetric, `E(A_t) = tX`. -/
theorem strain_line (X : Matrix n n ℝ) (hX : X.IsHermitian) (t : ℝ) :
    strain (NormedSpace.exp (t • X)) = t • X := by
  have : IsSelfAdjoint (t • X) := IsSelfAdjoint.smul (IsSelfAdjoint.all t) hX
  exact CFC.log_exp (t • X) this

end QEG.PaperIV.LogStrain

namespace QEG.PaperIV.LogStrain
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The strain is a bijection** from positive forms to symmetric matrices: `exp (E A) = A` for
`A` positive definite, `E (exp X) = X` for `X` symmetric, and `E A` is symmetric. -/
theorem strain_exp {A : Matrix n n ℝ} (hA : A.PosDef) : NormedSpace.exp (strain A) = A :=
  CFC.exp_log A hA.isStrictlyPositive

theorem strain_of_exp {X : Matrix n n ℝ} (hX : X.IsHermitian) : strain (NormedSpace.exp X) = X :=
  CFC.log_exp X hX

theorem strain_symm (A : Matrix n n ℝ) : (strain A).IsHermitian := IsSelfAdjoint.log

end QEG.PaperIV.LogStrain

namespace QEG.PaperIV.LogStrain
open NormedSpace Matrix

/-- **The homogeneous line in the original presentation** (Thm. `thm:logstrain`): with `Ḡ = SS`
(`S = Ḡ^{1/2}`), `Ḡ exp(tḠ⁻¹X) = S exp(tS⁻¹XS⁻¹) S`. -/
theorem homline_conj {n : Type*} [Fintype n] [DecidableEq n] (S : (Matrix n n ℝ)ˣ)
    (X : Matrix n n ℝ) (t : ℝ) :
    ((S * S : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) * exp (t • (((S * S)⁻¹ : (Matrix n n ℝ)ˣ) * X)) =
      S * exp (t • (((S⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) * X * ((S⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ))) * S := by
  have h : t • (((S⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) * X * ((S⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ)) =
      (S : Matrix n n ℝ) * (t • (((S * S)⁻¹ : (Matrix n n ℝ)ˣ) * X)) *
        ((S⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := by
    rw [_root_.mul_inv_rev, Units.val_mul, mul_smul_comm, smul_mul_assoc]
    simp only [← mul_assoc, Units.mul_inv, one_mul]
  rw [h, Matrix.exp_units_conj, Units.val_mul]
  simp only [mul_assoc, Units.inv_mul, mul_one]

/-- The generated record `Q_src(E) = I₁² + tr S²`, `S = E − (I₁/3)1`, on `3 × 3` strains. -/
noncomputable def Qsrc (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  E.trace ^ 2 + ((E - (E.trace / 3) • 1) * (E - (E.trace / 3) • 1)).trace

/-- **Degree-two homogeneity of the record** (Prop. `lem:finitestrainrecord`). -/
theorem Qsrc_smul (t : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : Qsrc (t • E) = t ^ 2 * Qsrc E := by
  have h : t • E - ((t • E).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      t • (E - (E.trace / 3) • 1) := by
    rw [trace_smul, smul_sub, smul_smul, smul_eq_mul]; congr 2; ring
  rw [Qsrc, Qsrc, h, smul_mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]; ring

end QEG.PaperIV.LogStrain

namespace QEG.PaperIV.LogStrain
open scoped Matrix.Norms.L2Operator

/-- **The finite-strain record is exactly homogeneous of degree two** on every comparison line
(Prop. `lem:finitestrainrecord`): `q(G_t) = Q_src(E(G_t)) = t²Q_src(X)`. -/
theorem record_line (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.IsHermitian) (t : ℝ) :
    Qsrc (CFC.log (NormedSpace.exp (t • X))) = t ^ 2 * Qsrc X := by
  rw [CFC.log_exp (t • X) (IsSelfAdjoint.smul (IsSelfAdjoint.all t) hX), Qsrc_smul]

/-- **The stored quartic at finite strain** (Thm. `thm:strainpotential`): `W₄ = c₄q²` is homogeneous of
degree four on every comparison line. -/
theorem quartic_line (c₄ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.IsHermitian) (t : ℝ) :
    c₄ * Qsrc (CFC.log (NormedSpace.exp (t • X))) ^ 2 = t ^ 4 * (c₄ * Qsrc X ^ 2) := by
  rw [record_line X hX t]; ring

end QEG.PaperIV.LogStrain

namespace QEG.PaperIV.LogStrain
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix NormedSpace
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 3.2 (reversal)**: with the polar decomposition `G^{1/2}Ḡ^{-1/2} = O A^{1/2}`
(`O` orthogonal, `B = A^{1/2}` symmetric), `MMᵀ = OAOᵀ` and `E(Ḡ|G) = log((MMᵀ)⁻¹) = −O E(G|Ḡ) Oᵀ`. -/
theorem strain_reversal (A O B : Matrix n n ℝ) (hA : A.PosDef) (hO : Oᵀ * O = 1)
    (hB : B * B = A) (hBt : Bᵀ = B) :
    O * B * (O * B)ᵀ = O * A * Oᵀ ∧
      strain ((O * B * (O * B)ᵀ)⁻¹) = -(O * strain A * Oᵀ) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have h1 : O * B * (O * B)ᵀ = O * A * Oᵀ := by
    rw [transpose_mul, hBt, ← hB]; simp only [Matrix.mul_assoc]
  refine ⟨h1, ?_⟩
  rw [h1]
  set E := strain A with hEdef
  have hE : E.IsHermitian := strain_symm A
  have hAexp : exp E = A := strain_exp hA
  have hinvA : A⁻¹ = exp (-E) := by
    rw [← hAexp]
    refine inv_eq_left_inv ?_
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl E)), neg_add_cancel,
      NormedSpace.exp_zero]
  have hinv : (O * A * Oᵀ)⁻¹ = O * A⁻¹ * Oᵀ := by
    refine inv_eq_left_inv ?_
    have hAi : A⁻¹ * A = 1 := nonsing_inv_mul A (hA.isUnit.map Matrix.detMonoidHom |> fun _ => (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
    calc O * A⁻¹ * Oᵀ * (O * A * Oᵀ) = O * A⁻¹ * (Oᵀ * O) * A * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hO, Matrix.mul_one, Matrix.mul_assoc O, hAi, Matrix.mul_one, hO']
  have hOinv : O⁻¹ = Oᵀ := inv_eq_left_inv hO
  have hconj : O * exp (-E) * Oᵀ = exp (O * (-E) * Oᵀ) := by
    have : Invertible O := ⟨Oᵀ, hO, hO'⟩
    have := Matrix.exp_conj O (-E) (by rw [Matrix.isUnit_iff_isUnit_det]; exact (isUnit_of_invertible O).map Matrix.detMonoidHom)
    rw [hOinv] at this; exact this.symm
  have hherm : (O * (-E) * Oᵀ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose,
      transpose_neg, show Eᵀ = E from by
        have := hE; unfold Matrix.IsHermitian at this; rwa [conjTranspose_eq_transpose_of_trivial] at this]
    simp only [Matrix.mul_assoc]
  rw [hinv, hinvA, hconj, strain_of_exp hherm]
  simp


/-- **Theorem 3.2 (presentation change)**: a common change of presentation acts on the whitened
relative operator by orthogonal conjugation, and on the strain by the same conjugation. -/
theorem strain_conj (A O : Matrix n n ℝ) (hA : A.PosDef) (hO : Oᵀ * O = 1) :
    strain (O * A * Oᵀ) = O * strain A * Oᵀ := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  set E := strain A
  have hE : E.IsHermitian := strain_symm A
  have hOinv : O⁻¹ = Oᵀ := inv_eq_left_inv hO
  have hconj : O * exp E * Oᵀ = exp (O * E * Oᵀ) := by
    have : Invertible O := ⟨Oᵀ, hO, hO'⟩
    have := Matrix.exp_conj O E (by
      rw [Matrix.isUnit_iff_isUnit_det]; exact (isUnit_of_invertible O).map Matrix.detMonoidHom)
    rw [hOinv] at this; exact this.symm
  have hherm : (O * E * Oᵀ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose,
      show Eᵀ = E from by
        have := hE; unfold Matrix.IsHermitian at this; rwa [conjTranspose_eq_transpose_of_trivial] at this]
    simp only [Matrix.mul_assoc]
  rw [← strain_exp hA, hconj, strain_of_exp hherm]

/-- **Theorem 3.5 (invariance)**: `Q_src = I₁² + I₂` is unchanged by orthogonal conjugation of the
strain. -/
theorem Qsrc_conj_invariant (E O : Matrix (Fin 3) (Fin 3) ℝ) (hO : Oᵀ * O = 1) :
    Qsrc (O * E * Oᵀ) = Qsrc E := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hc : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (O * M * Oᵀ).trace = M.trace := by
    intro M; rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hO, Matrix.mul_one]
  have h1 : O * E * Oᵀ - ((O * E * Oᵀ).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      O * (E - (E.trace / 3) • 1) * Oᵀ := by
    rw [hc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hO']
  have h2 : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, (O * X * Oᵀ) * (O * X * Oᵀ) = O * (X * X) * Oᵀ := by
    intro X
    calc (O * X * Oᵀ) * (O * X * Oᵀ) = O * X * (Oᵀ * O) * X * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * (X * X) * Oᵀ := by rw [hO, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold Qsrc
  rw [h1, h2, hc, hc]

end QEG.PaperIV.LogStrain
