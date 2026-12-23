module

public import QEG.PaperI.EHDensity
public import QEG.Moments

/-!
# The difference of the curvatures of two metrics

**Starting points**: the Levi-Civita connection and the Ricci tensor (`QEG.Connection`), metric compatibility (`compat`), and `pd_Wd` of Paper I.

* `dW_compat`: `∂_ρ(√|G| G^{σν})` in terms of the connection.
* `palatini`: for two metrics `G`, `G'` with connections `Γ`, `Γ' = Γ + C`, exactly,
  `√|G| G^{σν}(R'_{σν} − R_{σν}) = ∂_ρ V^ρ + √|G| G^{σν}(C^ρ_{ρl}C^l_{νσ} − C^ρ_{νl}C^l_{ρσ})`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.Connection QEG.PaperI.EH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- a change of the order of four sums -/
theorem perm4 {f g : ι → ι → ι → ι → ℝ} (φ ψ : ι × ι × ι × ι → ι × ι × ι × ι) (h1 : ∀ p, ψ (φ p) = p) (h2 : ∀ p, φ (ψ p) = p)
    (h : ∀ p : ι × ι × ι × ι, f p.1 p.2.1 p.2.2.1 p.2.2.2 = g (φ p).1 (φ p).2.1 (φ p).2.2.1 (φ p).2.2.2) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := by
  have e : ∀ f : ι → ι → ι → ι → ℝ, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : ι × ι × ι × ι, f p.1 p.2.1 p.2.2.1 p.2.2.2 := fun f => by
    simp only [Fintype.sum_prod_type]
  rw [e, e]
  exact Fintype.sum_equiv ⟨φ, ψ, h1, h2⟩ _ _ h

omit [DecidableEq ι] in
/-- **The bilinear terms cancel**: the identity behind the total divergence. -/
theorem cross_cancel (W : ι → ι → ℝ) (Γ C : ι → ι → ι → ℝ) (dW : ι → ι → ι → ℝ) (hΓ : ∀ a b c, Γ a b c = Γ a c b)
    (hdW : ∀ ρ σ ν, dW ρ σ ν = (∑ l, Γ l l ρ) * W σ ν - ∑ l, Γ σ ρ l * W l ν - ∑ l, Γ ν ρ l * W σ l) :
    ∑ σ, ∑ ν, ∑ ρ, ∑ l, W σ ν * (Γ ρ ρ l * C l ν σ + C ρ ρ l * Γ l ν σ - Γ ρ ν l * C l ρ σ - C ρ ν l * Γ l ρ σ) =
      ∑ ρ, ∑ σ, ∑ ν, (dW ρ σ ν * C ρ ν σ - dW ρ σ ρ * C ν ν σ) := by
  have e1 : ∀ ρ σ ν, dW ρ σ ν * C ρ ν σ - dW ρ σ ρ * C ν ν σ =
      ∑ l, (Γ l l ρ * W σ ν * C ρ ν σ - Γ σ ρ l * W l ν * C ρ ν σ - Γ ν ρ l * W σ l * C ρ ν σ -
        (Γ l l ρ * W σ ρ * C ν ν σ - Γ σ ρ l * W l ρ * C ν ν σ - Γ ρ ρ l * W σ l * C ν ν σ)) := fun ρ σ ν => by
    rw [hdW, hdW]
    simp only [Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
  simp only [e1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have a1 : ∑ ρ, ∑ σ, ∑ ν, ∑ l, Γ l l ρ * W σ ν * C ρ ν σ = ∑ σ, ∑ ν, ∑ ρ, ∑ l, W σ ν * (Γ ρ ρ l * C l ν σ) :=
    perm4 (fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)) (fun p => (p.2.2.2, p.1, p.2.1, p.2.2.1)) (fun _ => rfl) (fun _ => rfl) fun p => by dsimp only; ring
  have a2 : ∑ ρ, ∑ σ, ∑ ν, ∑ l, Γ σ ρ l * W l ν * C ρ ν σ = ∑ σ, ∑ ν, ∑ ρ, ∑ l, W σ ν * (C ρ ν l * Γ l ρ σ) :=
    perm4 (fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1)) (fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1)) (fun _ => rfl) (fun _ => rfl) fun p => by dsimp only; ring
  have a3 : ∑ ρ, ∑ σ, ∑ ν, ∑ l, Γ ν ρ l * W σ l * C ρ ν σ = ∑ σ, ∑ ν, ∑ ρ, ∑ l, W σ ν * (Γ ρ ν l * C l ρ σ) :=
    perm4 (fun p => (p.2.1, p.2.2.2, p.2.2.1, p.1)) (fun p => (p.2.2.2, p.1, p.2.2.1, p.2.1)) (fun _ => rfl) (fun _ => rfl) fun p => by
      dsimp only; rw [hΓ p.2.2.1 p.1 p.2.2.2]; ring
  have a4 : ∑ ρ, ∑ σ, ∑ ν, ∑ l, Γ l l ρ * W σ ρ * C ν ν σ = ∑ ρ, ∑ σ, ∑ ν, ∑ l, Γ ρ ρ l * W σ l * C ν ν σ :=
    perm4 (fun p => (p.2.2.2, p.2.1, p.2.2.1, p.1)) (fun p => (p.2.2.2, p.2.1, p.2.2.1, p.1)) (fun _ => rfl) (fun _ => rfl) fun p => rfl
  have a5 : ∑ ρ, ∑ σ, ∑ ν, ∑ l, Γ σ ρ l * W l ρ * C ν ν σ = ∑ σ, ∑ ν, ∑ ρ, ∑ l, W σ ν * (C ρ ρ l * Γ l ν σ) :=
    perm4 (fun p => (p.2.2.2, p.1, p.2.2.1, p.2.1)) (fun p => (p.2.1, p.2.2.2, p.2.2.1, p.1)) (fun _ => rfl) (fun _ => rfl) fun p => by dsimp only; ring
  rw [a1, a2, a3, a4, a5]
  ring

/-- **The derivative of `√|G| G^{σν}` in terms of the connection.** -/
theorem dW_compat (G : (ι → ℝ) → Matrix ι ι ℝ) (hs : ∀ y, (G y)ᵀ = G y) (x : ι → ℝ) (hd : (G x).det ≠ 0) (ρ σ ν : ι) :
    dWd (G x) (dG G x ρ) σ ν = (∑ l, christoffel G x l l ρ) * Wd (G x) σ ν - ∑ l, christoffel G x σ ρ l * Wd (G x) l ν -
      ∑ l, christoffel G x ν ρ l * Wd (G x) σ l := by
  let A : Matrix ι ι ℝ := Matrix.of fun l b => christoffel G x l ρ b
  have hu : IsUnit (G x).det := isUnit_iff_ne_zero.2 hd
  have hi : ((G x)⁻¹)ᵀ = (G x)⁻¹ := by rw [transpose_nonsing_inv, hs]
  have hQ : dG G x ρ = G x * A + (G x * A)ᵀ := by
    ext a b
    show pd (fun y => G y a b) ρ x = (G x * A) a b + (G x * A) b a
    simp only [Matrix.mul_apply, A, Matrix.of_apply]
    rw [lowerChr G x hd, lowerChr G x hd, compat G hs]
  have h1 : (G x)⁻¹ * dG G x ρ = A + (G x)⁻¹ * Aᵀ * G x := by
    rw [hQ, Matrix.mul_add, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul, transpose_mul, hs, ← Matrix.mul_assoc]
  have h2 : trace ((G x)⁻¹ * dG G x ρ) = 2 * trace A := by
    rw [h1, trace_add, trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul, trace_transpose]; ring
  have h3 : (G x)⁻¹ * dG G x ρ * (G x)⁻¹ = A * (G x)⁻¹ + (G x)⁻¹ * Aᵀ := by
    rw [h1, Matrix.add_mul, Matrix.mul_assoc ((G x)⁻¹ * Aᵀ), mul_nonsing_inv _ hu, Matrix.mul_one]
  have h4 : trace A = ∑ l, christoffel G x l l ρ := by
    refine Finset.sum_congr rfl fun l _ => ?_
    show christoffel G x l ρ l = _
    unfold christoffel
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [symm_fun G hs ρ l]; ring
  unfold dWd
  rw [h2, h3, h4, Matrix.add_apply]
  simp only [Matrix.mul_apply, transpose_apply, A, Matrix.of_apply, Wd, mul_sub, mul_add, Finset.mul_sum]
  have e1 : ∀ l, Real.sqrt |(G x).det| * (christoffel G x σ ρ l * (G x)⁻¹ l ν) = christoffel G x σ ρ l * (Real.sqrt |(G x).det| * (G x)⁻¹ l ν) := fun l => by ring
  have e2 : ∀ l, Real.sqrt |(G x).det| * ((G x)⁻¹ σ l * christoffel G x ν ρ l) = christoffel G x ν ρ l * (Real.sqrt |(G x).det| * (G x)⁻¹ σ l) := fun l => by ring
  simp only [e1, e2, ← Finset.mul_sum]
  ring

theorem Wd_symm {H : Matrix ι ι ℝ} (h : Hᵀ = H) (a b : ι) : Wd H a b = Wd H b a := by
  unfold Wd
  have : (H⁻¹)ᵀ = H⁻¹ := by rw [transpose_nonsing_inv, h]
  rw [show H⁻¹ a b = H⁻¹ b a from congrFun (congrFun this b) a]

theorem christoffel_symm (G : (ι → ℝ) → Matrix ι ι ℝ) (hs : ∀ y, (G y)ᵀ = G y) (y : ι → ℝ) (ρ μ ν : ι) : christoffel G y ρ μ ν = christoffel G y ρ ν μ := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [symm_fun G hs μ ν]; ring

/-- the difference of two connections -/
noncomputable def dC (G G' : (ι → ℝ) → Matrix ι ι ℝ) (y : ι → ℝ) (ρ μ ν : ι) : ℝ := christoffel G' y ρ μ ν - christoffel G y ρ μ ν

/-- the vector density of the divergence -/
noncomputable def Vp (G G' : (ι → ℝ) → Matrix ι ι ℝ) (ρ : ι) (y : ι → ℝ) : ℝ :=
  ∑ σ, ∑ ν, (Wd (G y) σ ν * dC G G' y ρ ν σ - Wd (G y) σ ρ * dC G G' y ν ν σ)

/-- **The difference of the curvatures** (Palatini), exactly. -/
theorem palatini (G G' : (ι → ℝ) → Matrix ι ι ℝ) (hG : ∀ a b, ContDiff ℝ 2 fun y => G y a b) (hG' : ∀ a b, ContDiff ℝ 2 fun y => G' y a b)
    (hs : ∀ y, (G y)ᵀ = G y) (hd : ∀ y, (G y).det ≠ 0) (hd' : ∀ y, (G' y).det ≠ 0) (x : ι → ℝ) :
    ∑ σ, ∑ ν, Wd (G x) σ ν * (ricci G' x σ ν - ricci G x σ ν) =
      ∑ ρ, pd (Vp G G' ρ) ρ x + ∑ σ, ∑ ν, ∑ ρ, ∑ l, Wd (G x) σ ν * (dC G G' x ρ ρ l * dC G G' x l ν σ - dC G G' x ρ ν l * dC G G' x l ρ σ) := by
  have hG1 : ∀ a b, Differentiable ℝ fun y => G y a b := fun a b => (hG a b).differentiable (by norm_num)
  have hW : ∀ a b, DifferentiableAt ℝ (fun y => Wd (G y) a b) x := fun a b =>
    (cd_Wd (k := 1) (fun i j => ((hG i j).of_le (by norm_num)).contDiffAt) (hd x) a b).differentiableAt (by simp)
  have hΓ : ∀ ρ μ ν, DifferentiableAt ℝ (fun y => christoffel G y ρ μ ν) x := fun ρ μ ν => differentiable_christoffel G hG hd ρ μ ν x
  have hΓ' : ∀ ρ μ ν, DifferentiableAt ℝ (fun y => christoffel G' y ρ μ ν) x := fun ρ μ ν => differentiable_christoffel G' hG' hd' ρ μ ν x
  have hC : ∀ ρ μ ν, DifferentiableAt ℝ (fun y => dC G G' y ρ μ ν) x := fun ρ μ ν => (hΓ' ρ μ ν).sub (hΓ ρ μ ν)
  have hpC : ∀ ρ μ ν κ, pd (fun y => dC G G' y ρ μ ν) κ x = pd (fun y => christoffel G' y ρ μ ν) κ x - pd (fun y => christoffel G y ρ μ ν) κ x := fun ρ μ ν κ => by
    unfold pd dC
    rw [fderiv_fun_sub (hΓ' ρ μ ν) (hΓ ρ μ ν)]; rfl
  have hV : ∀ ρ, pd (Vp G G' ρ) ρ x = ∑ σ, ∑ ν, ((dWd (G x) (dG G x ρ) σ ν * dC G G' x ρ ν σ + Wd (G x) σ ν * pd (fun y => dC G G' y ρ ν σ) ρ x) -
      (dWd (G x) (dG G x ρ) σ ρ * dC G G' x ν ν σ + Wd (G x) σ ρ * pd (fun y => dC G G' y ν ν σ) ρ x)) := fun ρ => by
    have hT : ∀ σ ν, DifferentiableAt ℝ (fun y => Wd (G y) σ ν * dC G G' y ρ ν σ - Wd (G y) σ ρ * dC G G' y ν ν σ) x :=
      fun σ ν => ((hW _ _).mul (hC _ _ _)).sub ((hW _ _).mul (hC _ _ _))
    unfold Vp
    rw [pd_sum' _ fun σ _ => DifferentiableAt.fun_sum fun ν _ => hT σ ν]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pd_sum' _ fun ν _ => hT σ ν]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pd_mul_sub (hW _ _) (hC _ _ _) (hW _ _) (hC _ _ _), pd_Wd (fun a b => hG1 a b x) (hd x), pd_Wd (fun a b => hG1 a b x) (hd x)]
  -- the terms with the derivative of the difference
  have hD : ∑ ρ, ∑ σ, ∑ ν, (Wd (G x) σ ν * pd (fun y => dC G G' y ρ ν σ) ρ x - Wd (G x) σ ρ * pd (fun y => dC G G' y ν ν σ) ρ x) =
      ∑ σ, ∑ ν, ∑ ρ, Wd (G x) σ ν * (pd (fun y => dC G G' y ρ ν σ) ρ x - pd (fun y => dC G G' y ρ ρ σ) ν x) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
  have hX := cross_cancel (fun a b => Wd (G x) a b) (fun a b c => christoffel G x a b c) (fun a b c => dC G G' x a b c) (fun ρ σ ν => dWd (G x) (dG G x ρ) σ ν)
    (fun a b c => christoffel_symm G hs x a b c) (fun ρ σ ν => dW_compat G hs x (hd x) ρ σ ν)
  have hsplit : ∑ ρ, pd (Vp G G' ρ) ρ x = ∑ ρ, ∑ σ, ∑ ν, (dWd (G x) (dG G x ρ) σ ν * dC G G' x ρ ν σ - dWd (G x) (dG G x ρ) σ ρ * dC G G' x ν ν σ) +
      ∑ ρ, ∑ σ, ∑ ν, (Wd (G x) σ ν * pd (fun y => dC G G' y ρ ν σ) ρ x - Wd (G x) σ ρ * pd (fun y => dC G G' y ν ν σ) ρ x) := by
    simp only [hV, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, ← hX, hD]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [ricci, ricci, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h6 : ∀ l, christoffel G' x ρ ρ l * christoffel G' x l ν σ - christoffel G' x ρ ν l * christoffel G' x l ρ σ =
      (christoffel G x ρ ρ l * christoffel G x l ν σ - christoffel G x ρ ν l * christoffel G x l ρ σ) +
      (christoffel G x ρ ρ l * dC G G' x l ν σ + dC G G' x ρ ρ l * christoffel G x l ν σ - christoffel G x ρ ν l * dC G G' x l ρ σ - dC G G' x ρ ν l * christoffel G x l ρ σ) +
      (dC G G' x ρ ρ l * dC G G' x l ν σ - dC G G' x ρ ν l * dC G G' x l ρ σ) := fun l => by unfold dC; ring
  unfold riemann
  simp only [h6, Finset.sum_add_distrib, hpC, ← Finset.mul_sum]
  ring

end QEG.Unification.Chain
