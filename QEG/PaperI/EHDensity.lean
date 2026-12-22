module

public import QEG.Compat
public import QEG.PaperII.PhaseVariation

/-!
# Paper I, consistency: the scalar curvature density at first order in derivatives

`√|G| R = 𝓛(G, ∂G) + ∂_μ V^μ` with `𝓛` an algebraic function of `G` and `∂G`, quadratic in `∂G` and smooth where
`det G ≠ 0`. The functional `∫ 𝓛` is the action used for the example of the complete chain.

* `Wd`, `dWd`: the density `√|H| H⁻¹` and its derivative;
* `Ld`: the density `𝓛`; `Ld_smul`: it is quadratic in the derivatives; `Ld_dil`: its behaviour under a dilation;
* `scalar_density`: the identity with the scalar curvature.
-/

@[expose] public section

namespace QEG.PaperI.EH

open Matrix QEG.Connection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `√|H| H⁻¹` -/
noncomputable def Wd (H : Matrix ι ι ℝ) (a b : ι) : ℝ := Real.sqrt |H.det| * H⁻¹ a b

/-- the derivative of `Wd` at `H` in the direction `Q` -/
noncomputable def dWd (H Q : Matrix ι ι ℝ) (a b : ι) : ℝ :=
  Real.sqrt |H.det| * (1 / 2 * trace (H⁻¹ * Q) * H⁻¹ a b - (H⁻¹ * Q * H⁻¹) a b)

/-- the connection as a function of the comparison and its first derivatives -/
noncomputable def Ga (H : Matrix ι ι ℝ) (P : ι → Matrix ι ι ℝ) (ρ μ ν : ι) : ℝ :=
  1 / 2 * ∑ σ, H⁻¹ ρ σ * (P μ σ ν + P ν σ μ - P σ μ ν)

/-- **The density `𝓛(G, ∂G)`.** -/
noncomputable def Ld (H : Matrix ι ι ℝ) (P : ι → Matrix ι ι ℝ) : ℝ :=
  ∑ σ, ∑ ν, ∑ ρ, (Wd H σ ν * ∑ l, (Ga H P ρ ρ l * Ga H P l ν σ - Ga H P ρ ν l * Ga H P l ρ σ) -
    dWd H (P ρ) σ ν * Ga H P ρ ν σ + dWd H (P ν) σ ν * Ga H P ρ ρ σ)

/-- the first derivatives of a field of comparisons -/
noncomputable def dG (G : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (μ : ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => pd (fun y => G y a b) μ x

theorem christoffel_eq (G : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (ρ μ ν : ι) :
    christoffel G x ρ μ ν = Ga (G x) (dG G x) ρ μ ν := rfl

theorem Ga_smul (H : Matrix ι ι ℝ) (P : ι → Matrix ι ι ℝ) (t : ℝ) (ρ μ ν : ι) :
    Ga H (fun μ => t • P μ) ρ μ ν = t * Ga H P ρ μ ν := by
  simp only [Ga, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dWd_smul (H Q : Matrix ι ι ℝ) (t : ℝ) (a b : ι) : dWd H (t • Q) a b = t * dWd H Q a b := by
  simp only [dWd, Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.smul_apply, smul_eq_mul]; ring

/-- `𝓛` is quadratic in the derivatives -/
theorem Ld_smul (H : Matrix ι ι ℝ) (P : ι → Matrix ι ι ℝ) (t : ℝ) : Ld H (fun μ => t • P μ) = t ^ 2 * Ld H P := by
  simp only [Ld, Ga_smul, dWd_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · ring
  · ring

/-! ### a common dilation of the values -/

theorem Wd_dil {s : ℝ} (hs : 0 < s) (H : Matrix ι ι ℝ) (hH : H.det ≠ 0) (a b : ι) :
    Wd (s • H) a b = Real.sqrt (s ^ Fintype.card ι) * s⁻¹ * Wd H a b := by
  rw [Wd, Wd, det_smul, inv_smul_ne s hs.ne' H hH, abs_mul, abs_of_pos (pow_pos hs _), Real.sqrt_mul (pow_pos hs _).le,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem dWd_dil {s : ℝ} (hs : 0 < s) (H Q : Matrix ι ι ℝ) (hH : H.det ≠ 0) (a b : ι) :
    dWd (s • H) (s • Q) a b = Real.sqrt (s ^ Fintype.card ι) * s⁻¹ * dWd H Q a b := by
  rw [dWd, dWd, det_smul, inv_smul_ne s hs.ne' H hH, abs_mul, abs_of_pos (pow_pos hs _), Real.sqrt_mul (pow_pos hs _).le]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Matrix.smul_apply, smul_eq_mul]
  have h := mul_inv_cancel₀ hs.ne'
  rw [h]; ring

theorem Ga_dil {s : ℝ} (hs : 0 < s) (H : Matrix ι ι ℝ) (hH : H.det ≠ 0) (P : ι → Matrix ι ι ℝ) (ρ μ ν : ι) :
    Ga (s • H) (fun μ => s • P μ) ρ μ ν = Ga H P ρ μ ν := by
  rw [Ga_smul]
  simp only [Ga, inv_smul_ne s hs.ne' H hH, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  field_simp

theorem Ld_dil {s : ℝ} (hs : 0 < s) (H : Matrix ι ι ℝ) (hH : H.det ≠ 0) (P : ι → Matrix ι ι ℝ) :
    Ld (s • H) (fun μ => s • P μ) = Real.sqrt (s ^ Fintype.card ι) * s⁻¹ * Ld H P := by
  simp only [Ld, Ga_dil hs H hH, dWd_dil hs H _ hH, Wd_dil hs H hH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · ring
  · ring

/-! ### smoothness -/
section smooth
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}

theorem cd_det {G : X → Matrix ι ι ℝ} {x : X} (hG : ∀ a b, ContDiffAt ℝ k (fun y => G y a b) x) :
    ContDiffAt ℝ k (fun y => (G y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hG _ _)

theorem cd_inv {G : X → Matrix ι ι ℝ} {x : X} (hG : ∀ a b, ContDiffAt ℝ k (fun y => G y a b) x) (hd : (G x).det ≠ 0)
    (a b : ι) : ContDiffAt ℝ k (fun y => (G y)⁻¹ a b) x := by
  have e : (fun y => (G y)⁻¹ a b) = fun y => ((G y).det)⁻¹ * ((G y).updateRow b (Pi.single a 1)).det := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rw [e]
  refine ((cd_det hG).inv hd).mul (cd_det fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hG i j

theorem cd_sqrt {G : X → Matrix ι ι ℝ} {x : X} (hG : ∀ a b, ContDiffAt ℝ k (fun y => G y a b) x) (hd : (G x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => Real.sqrt |(G y).det|) x := by
  have h := cd_det hG
  rcases lt_or_gt_of_ne hd with h0 | h0
  · refine (h.neg.sqrt (neg_ne_zero.2 hd)).congr_of_eventuallyEq ?_
    filter_upwards [h.continuousAt.eventually_lt continuousAt_const h0] with y hy
    rw [abs_of_neg hy]
  · refine (h.sqrt hd).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt h.continuousAt h0] with y hy
    rw [abs_of_pos hy]

theorem cd_mul {G H : X → Matrix ι ι ℝ} {x : X} (hG : ∀ a b, ContDiffAt ℝ k (fun y => G y a b) x)
    (hH : ∀ a b, ContDiffAt ℝ k (fun y => H y a b) x) (a b : ι) : ContDiffAt ℝ k (fun y => (G y * H y) a b) x := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun i _ => (hG _ _).mul (hH _ _)

theorem cd_Wd {G : X → Matrix ι ι ℝ} {x : X} (hG : ∀ a b, ContDiffAt ℝ k (fun y => G y a b) x) (hd : (G x).det ≠ 0)
    (a b : ι) : ContDiffAt ℝ k (fun y => Wd (G y) a b) x := (cd_sqrt hG hd).mul (cd_inv hG hd a b)

theorem cd_dWd {G Q : X → Matrix ι ι ℝ} {x : X} (hG : ∀ a b, ContDiffAt ℝ k (fun y => G y a b) x) (hd : (G x).det ≠ 0)
    (hQ : ∀ a b, ContDiffAt ℝ k (fun y => Q y a b) x) (a b : ι) : ContDiffAt ℝ k (fun y => dWd (G y) (Q y) a b) x := by
  have h1 := cd_mul (cd_inv hG hd) hQ
  refine (cd_sqrt hG hd).mul (((contDiffAt_const.mul ?_).mul (cd_inv hG hd a b)).sub (cd_mul h1 (cd_inv hG hd) a b))
  simp only [Matrix.trace, Matrix.diag]
  exact ContDiffAt.sum fun i _ => h1 i i

theorem cd_Ga {G : X → Matrix ι ι ℝ} {P : X → ι → Matrix ι ι ℝ} {x : X} (hG : ∀ a b, ContDiffAt ℝ k (fun y => G y a b) x)
    (hd : (G x).det ≠ 0) (hP : ∀ μ a b, ContDiffAt ℝ k (fun y => P y μ a b) x) (ρ μ ν : ι) :
    ContDiffAt ℝ k (fun y => Ga (G y) (P y) ρ μ ν) x :=
  contDiffAt_const.mul (ContDiffAt.sum fun σ _ => (cd_inv hG hd ρ σ).mul (((hP _ _ _).add (hP _ _ _)).sub (hP _ _ _)))

theorem cd_Ld {G : X → Matrix ι ι ℝ} {P : X → ι → Matrix ι ι ℝ} {x : X} (hG : ∀ a b, ContDiffAt ℝ k (fun y => G y a b) x)
    (hd : (G x).det ≠ 0) (hP : ∀ μ a b, ContDiffAt ℝ k (fun y => P y μ a b) x) :
    ContDiffAt ℝ k (fun y => Ld (G y) (P y)) x := by
  have g := cd_Ga hG hd hP
  refine ContDiffAt.sum fun σ _ => ContDiffAt.sum fun ν _ => ContDiffAt.sum fun ρ _ => ?_
  exact (((cd_Wd hG hd σ ν).mul (ContDiffAt.sum fun l _ => ((g _ _ _).mul (g _ _ _)).sub ((g _ _ _).mul (g _ _ _)))).sub
    ((cd_dWd hG hd (hP ρ) σ ν).mul (g _ _ _))).add ((cd_dWd hG hd (hP ν) σ ν).mul (g _ _ _))
end smooth

/-! ### the identity with the scalar curvature -/

theorem Wd_line (H Q : Matrix ι ι ℝ) (hH : H.det ≠ 0) (a b : ι) :
    HasDerivAt (fun s : ℝ => Wd (H + s • Q) a b) (dWd H Q a b) 0 := by
  have h := (PaperII.hasDerivAt_sqrt_det H Q hH.isUnit).mul (PaperII.hasDerivAt_inv_line H Q hH.isUnit a b)
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, dWd]; ring

theorem pd_Wd {G : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ} (hG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) x)
    (hd : (G x).det ≠ 0) (a b μ : ι) : pd (fun y => Wd (G y) a b) μ x = dWd (G x) (dG G x μ) a b := by
  let g : (ι → ℝ) → ι → ι → ℝ := fun y i j => G y i j
  let w : (ι → ι → ℝ) → ℝ := fun h => Wd (Matrix.of h) a b
  have hw : DifferentiableAt ℝ w (g x) :=
    (cd_Wd (k := 1) (G := fun h : ι → ι → ℝ => Matrix.of h)
      (fun i j => ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (n := 1) i j).contDiffAt)) hd a b).differentiableAt (by simp)
  have hg : HasFDerivAt g (fderiv ℝ g x) x :=
    (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => hG i j).hasFDerivAt
  have h1 : HasFDerivAt (fun y => Wd (G y) a b) ((fderiv ℝ w (g x)).comp (fderiv ℝ g x)) x := hw.hasFDerivAt.comp x hg
  have h2 : fderiv ℝ g x (Pi.single μ 1) = fun i j => dG G x μ i j := by
    funext i j
    have : HasFDerivAt (fun y => G y i j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i).comp (fderiv ℝ g x))) x :=
      (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hg i) j)
    simp only [dG, Matrix.of_apply, pd, this.fderiv]; rfl
  unfold pd
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, h2]
  have h3 : HasDerivAt (fun s : ℝ => g x + s • fun i j => dG G x μ i j) (fun i j => dG G x μ i j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun i j => dG G x μ i j)).const_add (g x)
  have h4 : HasDerivAt (fun s : ℝ => w (g x + s • fun i j => dG G x μ i j)) (fderiv ℝ w (g x) fun i j => dG G x μ i j) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hw.hasFDerivAt h3 (by simp)
  exact h4.unique (Wd_line (G x) (dG G x μ) hd a b)

/-- the vector density `V^ρ` -/
noncomputable def Vd (G : (ι → ℝ) → Matrix ι ι ℝ) (ρ : ι) (y : ι → ℝ) : ℝ :=
  ∑ σ, ∑ ν, (Wd (G y) σ ν * christoffel G y ρ ν σ - Wd (G y) σ ρ * christoffel G y ν ν σ)

theorem pd_sum' {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (μ : ι) :
    pd (fun y => ∑ a ∈ s, f a y) μ x = ∑ a ∈ s, pd (f a) μ x := by
  unfold pd; rw [fderiv_fun_sum hf]; simp

theorem pd_mul_sub {a b c d : (ι → ℝ) → ℝ} {x : ι → ℝ} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) (μ : ι) :
    pd (fun y => a y * b y - c y * d y) μ x = (pd a μ x * b x + a x * pd b μ x) - (pd c μ x * d x + c x * pd d μ x) := by
  unfold pd
  have h : HasFDerivAt (fun y => a y * b y - c y * d y) _ x :=
    (ha.hasFDerivAt.mul hb.hasFDerivAt).sub (hc.hasFDerivAt.mul hd.hasFDerivAt)
  rw [h.fderiv]
  simp; ring

/-- **`√|G| R = 𝓛(G, ∂G) + ∂_ρ V^ρ`.** -/
theorem scalar_density (G : (ι → ℝ) → Matrix ι ι ℝ) (hG : ∀ a b, ContDiff ℝ 2 fun y => G y a b)
    (hd : ∀ y, (G y).det ≠ 0) (x : ι → ℝ) :
    Real.sqrt |(G x).det| * QEG.Connection.scalar G x = Ld (G x) (dG G x) + ∑ ρ, pd (Vd G ρ) ρ x := by
  have hG1 : ∀ a b, Differentiable ℝ fun y => G y a b := fun a b => (hG a b).differentiable (by norm_num)
  have hW : ∀ a b, DifferentiableAt ℝ (fun y => Wd (G y) a b) x := fun a b =>
    (cd_Wd (k := 1) (fun i j => ((hG i j).of_le (by norm_num)).contDiffAt) (hd x) a b).differentiableAt (by simp)
  have hC : ∀ ρ μ ν, DifferentiableAt ℝ (fun y => christoffel G y ρ μ ν) x := fun ρ μ ν => differentiable_christoffel G hG hd ρ μ ν x
  have hV : ∀ ρ, pd (Vd G ρ) ρ x = ∑ σ, ∑ ν, ((dWd (G x) (dG G x ρ) σ ν * christoffel G x ρ ν σ +
      Wd (G x) σ ν * pd (fun y => christoffel G y ρ ν σ) ρ x) - (dWd (G x) (dG G x ρ) σ ρ * christoffel G x ν ν σ +
      Wd (G x) σ ρ * pd (fun y => christoffel G y ν ν σ) ρ x)) := fun ρ => by
    have hT : ∀ σ ν, DifferentiableAt ℝ (fun y => Wd (G y) σ ν * christoffel G y ρ ν σ - Wd (G y) σ ρ * christoffel G y ν ν σ) x :=
      fun σ ν => ((hW _ _).mul (hC _ _ _)).sub ((hW _ _).mul (hC _ _ _))
    unfold Vd
    rw [pd_sum' _ fun σ _ => DifferentiableAt.fun_sum fun ν _ => hT σ ν]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pd_sum' _ fun ν _ => hT σ ν]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pd_mul_sub (hW _ _) (hC _ _ _) (hW _ _) (hC _ _ _), pd_Wd (fun a b => hG1 a b x) (hd x), pd_Wd (fun a b => hG1 a b x) (hd x)]
  have h1 : ∑ ρ, pd (Vd G ρ) ρ x = ∑ σ, ∑ ν, ∑ ρ, ((dWd (G x) (dG G x ρ) σ ν * christoffel G x ρ ν σ +
      Wd (G x) σ ν * pd (fun y => christoffel G y ρ ν σ) ρ x) - (dWd (G x) (dG G x ν) σ ν * christoffel G x ρ ρ σ +
      Wd (G x) σ ν * pd (fun y => christoffel G y ρ ρ σ) ν x)) := by
    simp only [hV, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
  rw [h1, Ld, ← Finset.sum_add_distrib]
  simp only [QEG.Connection.scalar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_add_distrib, ← mul_assoc]
  change Wd (G x) σ ν * ricci G x σ ν = _
  rw [ricci, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [riemann, christoffel_eq, ← Finset.mul_sum]
  ring

end QEG.PaperI.EH
