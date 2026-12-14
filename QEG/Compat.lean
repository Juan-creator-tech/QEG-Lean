module

public import QEG.Isotropy

@[expose] public section

/-!
# QEG, Paper I, Section 6.2: the lowered curvature is antisymmetric in its first pair

For a `C²` field of nondegenerate symmetric comparisons whose connection is
differentiable, `R_{ρσμν} = g_{ρα} R^α_{σμν}` satisfies `R_{σρμν} = -R_{ρσμν}`. This is
the hypothesis `PairAntisymm` of `Isotropy`, now derived from metric compatibility:

* `lowerChr`: `g_{ρα} Γ^α_{μν} = ½ L_{ρμν}`, `L_{ρμν} = ∂_μ g_{ρν} + ∂_ν g_{ρμ} - ∂_ρ g_{μν}`.
* `compat`: `∂_μ g_{ρσ} = ½ L_{ρμσ} + ½ L_{σμρ}`.
* `dd_symm`: second partial derivatives of a `C²` function commute.
* `lowered_riemann_antisymm`: the antisymmetry. The second-derivative part is
  antisymmetric by the symmetry of `g` and of second derivatives, the quadratic part by
  the symmetry of `g⁻¹`.
-/

namespace QEG.Connection

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second partial derivative `∂_μ ∂_ν F`. -/
noncomputable def dd (F : (ι → ℝ) → ℝ) (μ ν : ι) (x : ι → ℝ) : ℝ := pd (fun y => pd F ν y) μ x

theorem differentiable_pd {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (ν : ι) :
    Differentiable ℝ (fun y => pd F ν y) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact (h1.differentiable one_ne_zero).clm_apply (differentiable_const _)

/-- **Second partial derivatives commute.** -/
theorem dd_symm {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (x : ι → ℝ) (μ ν : ι) :
    dd F μ ν x = dd F ν μ x := by
  have hs : IsSymmSndFDerivAt ℝ F x := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x := (h1.differentiable one_ne_zero) x
  have key : ∀ a b, dd F a b x = fderiv ℝ (fderiv ℝ F) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    unfold dd pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key, hs]

/-- `pd` of a finite sum of products. -/
theorem pd_sum_mul {f h : ι → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (f a) x) (hh : ∀ a, DifferentiableAt ℝ (h a) x) (μ : ι) :
    pd (fun y => ∑ a, f a y * h a y) μ x =
      ∑ a, (pd (f a) μ x * h a x + f a x * pd (h a) μ x) := by
  unfold pd
  have hD : HasFDerivAt (fun y => ∑ a, f a y * h a y)
      (∑ a, (f a x • fderiv ℝ (h a) x + h a x • fderiv ℝ (f a) x)) x := by
    have := HasFDerivAt.sum (u := Finset.univ)
      (fun a _ => (hf a).hasFDerivAt.mul (hh a).hasFDerivAt)
    convert this using 1
    funext y; simp [Finset.sum_apply]
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro a _; ring

/-- `pd` of `F₁ + F₂ - F₃`. -/
theorem pd_add_sub {F₁ F₂ F₃ : (ι → ℝ) → ℝ} {x : ι → ℝ} (h₁ : DifferentiableAt ℝ F₁ x)
    (h₂ : DifferentiableAt ℝ F₂ x) (h₃ : DifferentiableAt ℝ F₃ x) (μ : ι) :
    pd (fun y => F₁ y + F₂ y - F₃ y) μ x = pd F₁ μ x + pd F₂ μ x - pd F₃ μ x := by
  unfold pd
  have hD : HasFDerivAt (fun y => F₁ y + F₂ y - F₃ y)
      (fderiv ℝ F₁ x + fderiv ℝ F₂ x - fderiv ℝ F₃ x) x :=
    (h₁.hasFDerivAt.add h₂.hasFDerivAt).sub h₃.hasFDerivAt
  rw [hD.fderiv]
  rfl

theorem differentiable_det {G : (ι → ℝ) → Matrix ι ι ℝ} (hG : ∀ a b, Differentiable ℝ (fun y => G y a b)) :
    Differentiable ℝ (fun y => (G y).det) := by
  simp only [Matrix.det_apply]
  apply Differentiable.fun_sum; intro σ _
  apply Differentiable.const_smul
  intro y
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => (hG _ _ y).hasFDerivAt)).differentiableAt

theorem differentiable_inv_entry {G : (ι → ℝ) → Matrix ι ι ℝ} (hG : ∀ a b, Differentiable ℝ (fun y => G y a b))
    (hdet : ∀ y, (G y).det ≠ 0) (ρ σ : ι) : Differentiable ℝ (fun y => (G y)⁻¹ ρ σ) := by
  have e : (fun y => (G y)⁻¹ ρ σ) = fun y => ((G y).det)⁻¹ * (G y).adjugate ρ σ := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have hadj : Differentiable ℝ (fun y => (G y).adjugate ρ σ) := by
    have ha : (fun y => (G y).adjugate ρ σ) = fun y => ((G y).updateRow σ (Pi.single ρ 1)).det :=
      funext fun y => Matrix.adjugate_apply _ _ _
    rw [ha]
    apply differentiable_det (G := fun y => (G y).updateRow σ (Pi.single ρ 1))
    intro a b
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiable_const _
    · exact hG a b
  rw [e]
  exact ((differentiable_det hG).inv hdet).mul hadj

/-- `L_{ρμν} = ∂_μ g_{ρν} + ∂_ν g_{ρμ} - ∂_ρ g_{μν}` (twice the lowered connection). -/
noncomputable def Lc (G : (ι → ℝ) → Matrix ι ι ℝ) (y : ι → ℝ) (ρ μ ν : ι) : ℝ :=
  pd (fun z => G z ρ ν) μ y + pd (fun z => G z ρ μ) ν y - pd (fun z => G z μ ν) ρ y

theorem christoffel_eq_Lc (G : (ι → ℝ) → Matrix ι ι ℝ) (y : ι → ℝ) (ρ μ ν : ι) :
    christoffel G y ρ μ ν = (1 / 2) * ∑ β, (G y)⁻¹ ρ β * Lc G y β μ ν := rfl

/-- **The lowered connection.** -/
theorem lowerChr (G : (ι → ℝ) → Matrix ι ι ℝ) (y : ι → ℝ) (hdet : (G y).det ≠ 0)
    (ρ μ ν : ι) : ∑ α, G y ρ α * christoffel G y α μ ν = (1 / 2) * Lc G y ρ μ ν := by
  have hinv : G y * (G y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  simp only [christoffel_eq_Lc, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ β, ∑ α, G y ρ α * ((1 / 2) * ((G y)⁻¹ α β * Lc G y β μ ν)) =
      (1 / 2) * ((G y * (G y)⁻¹) ρ β * Lc G y β μ ν) := by
    intro β
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α _; ring
  simp only [this, hinv, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem symm_fun (G : (ι → ℝ) → Matrix ι ι ℝ) (hsym : ∀ y, (G y)ᵀ = G y) (a b : ι) :
    (fun z => G z a b) = fun z => G z b a := by
  funext z
  have := congrFun (congrFun (hsym z) a) b
  simpa [Matrix.transpose_apply] using this.symm

/-- **Metric compatibility.** -/
theorem compat (G : (ι → ℝ) → Matrix ι ι ℝ) (hsym : ∀ y, (G y)ᵀ = G y) (y : ι → ℝ)
    (ρ σ μ : ι) :
    pd (fun z => G z ρ σ) μ y = (1 / 2) * Lc G y ρ μ σ + (1 / 2) * Lc G y σ μ ρ := by
  simp only [Lc]
  rw [symm_fun G hsym σ ρ, symm_fun G hsym μ σ, symm_fun G hsym μ ρ]
  ring

/-- **The lowered curvature is antisymmetric in its first pair.** -/
theorem lowered_riemann_antisymm (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ a b, ContDiff ℝ 2 (fun y => G y a b)) (hsym : ∀ y, (G y)ᵀ = G y)
    (hdet : ∀ y, (G y).det ≠ 0)
    (hΓ : ∀ ρ μ ν, Differentiable ℝ (fun y => christoffel G y ρ μ ν)) (x : ι → ℝ)
    (ρ σ μ ν : ι) :
    ∑ α, G x σ α * riemann G x α ρ μ ν = -∑ α, G x ρ α * riemann G x α σ μ ν := by
  have hG1 : ∀ a b, Differentiable ℝ (fun y => G y a b) := fun a b =>
    (hG a b).differentiable (by norm_num)
  set Γ := christoffel G x with hΓdef
  -- `g_{ρα} ∂_μ Γ^α_{νσ} = ½ ∂_μ L_{ρνσ} - (∂_μ g_{ρα}) Γ^α_{νσ}`
  have hpdLc : ∀ r n s m, pd (fun y => Lc G y r n s) m x =
      dd (fun z => G z r s) m n x + dd (fun z => G z r n) m s x - dd (fun z => G z n s) m r x := by
    intro r n s m
    exact pd_add_sub (differentiable_pd (hG r s) n x) (differentiable_pd (hG r n) s x)
      (differentiable_pd (hG n s) r x) m
  have hA : ∀ r n s m, ∑ α, G x r α * pd (fun y => christoffel G y α n s) m x =
      (1 / 2) * pd (fun y => Lc G y r n s) m x -
        ∑ α, pd (fun z => G z r α) m x * Γ α n s := by
    intro r n s m
    have hfun : (fun y => ∑ α, G y r α * christoffel G y α n s) =
        fun y => (1 / 2) * Lc G y r n s := funext fun y => lowerChr G y (hdet y) r n s
    have h := pd_sum_mul (f := fun α y => G y r α) (h := fun α y => christoffel G y α n s)
      (x := x) (fun α => hG1 r α x) (fun α => hΓ α n s x) m
    rw [hfun, pd_smul, Finset.sum_add_distrib] at h
    linarith
  -- the curvature, lowered
  have hR : ∀ r s, ∑ α, G x r α * riemann G x α s μ ν =
      (1 / 2) * (pd (fun y => Lc G y r ν s) μ x - pd (fun y => Lc G y r μ s) ν x) -
        (1 / 2) * ∑ α, Lc G x α μ r * Γ α ν s + (1 / 2) * ∑ α, Lc G x α ν r * Γ α μ s := by
    intro r s
    have hsplit : ∑ α, G x r α * riemann G x α s μ ν =
        ∑ α, G x r α * pd (fun y => christoffel G y α ν s) μ x -
          ∑ α, G x r α * pd (fun y => christoffel G y α μ s) ν x +
          (∑ l, (∑ α, G x r α * Γ α μ l) * Γ l ν s - ∑ l, (∑ α, G x r α * Γ α ν l) * Γ l μ s) := by
      simp only [riemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun l α => G x r α * Γ α μ l * Γ l ν s),
        Finset.sum_comm (f := fun l α => G x r α * Γ α ν l * Γ l μ s)]
      congr 1
      congr 1
      · apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro l _; ring
      · apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro l _; ring
    have hlow : ∀ r' m l, ∑ α, G x r' α * Γ α m l = (1 / 2) * Lc G x r' m l :=
      fun r' m l => lowerChr G x (hdet x) r' m l
    rw [hsplit, hA r ν s μ, hA r μ s ν]
    simp only [hlow, compat G hsym x]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  -- second-derivative part, antisymmetric
  have hS : ∀ r s, pd (fun y => Lc G y r ν s) μ x - pd (fun y => Lc G y r μ s) ν x =
      dd (fun z => G z r ν) μ s x - dd (fun z => G z ν s) μ r x -
        dd (fun z => G z r μ) ν s x + dd (fun z => G z μ s) ν r x := by
    intro r s
    rw [hpdLc, hpdLc, dd_symm (hG r s) x μ ν]
    ring
  -- quadratic part, antisymmetric
  have hQ : ∀ r s, ∑ α, Lc G x α μ r * Γ α ν s - ∑ α, Lc G x α ν r * Γ α μ s =
      (1 / 2) * ∑ α, ∑ β, (G x)⁻¹ α β * (Lc G x β μ r * Lc G x α ν s - Lc G x β ν r * Lc G x α μ s) := by
    intro r s
    have hinvT : ∀ α β, (G x)⁻¹ α β = (G x)⁻¹ β α := by
      intro α β
      have : ((G x)⁻¹)ᵀ = (G x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym x]
      have := congrFun (congrFun this β) α
      simpa [Matrix.transpose_apply] using this
    simp only [hΓdef, christoffel_eq_Lc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    rw [hinvT β α]; ring
  rw [hR, hR, hS, hS]
  have hQ' : ∀ r s, -(1 / 2) * ∑ α, Lc G x α μ r * Γ α ν s +
      (1 / 2) * ∑ α, Lc G x α ν r * Γ α μ s =
      -(1 / 2) * ((1 / 2) * ∑ α, ∑ β, (G x)⁻¹ α β *
        (Lc G x β μ r * Lc G x α ν s - Lc G x β ν r * Lc G x α μ s)) := by
    intro r s; rw [← hQ]; ring
  have hswap : ∑ α, ∑ β, (G x)⁻¹ α β *
        (Lc G x β μ σ * Lc G x α ν ρ - Lc G x β ν σ * Lc G x α μ ρ) =
      -∑ α, ∑ β, (G x)⁻¹ α β *
        (Lc G x β μ ρ * Lc G x α ν σ - Lc G x β ν ρ * Lc G x α μ σ) := by
    have hinvT : ∀ α β, (G x)⁻¹ α β = (G x)⁻¹ β α := by
      intro α β
      have : ((G x)⁻¹)ᵀ = (G x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym x]
      have := congrFun (congrFun this β) α
      simpa [Matrix.transpose_apply] using this
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro β _
    rw [hinvT β α]; ring
  have e1 := hQ' σ ρ
  have e2 := hQ' ρ σ
  rw [symm_fun G hsym σ ν, symm_fun G hsym σ μ] at *
  rw [symm_fun G hsym ρ ν, symm_fun G hsym ρ μ] at *
  linear_combination e1 - e2 * (-1) + (-(1 / 4)) * hswap

/-- The connection of a `C²` field of nondegenerate comparisons is differentiable. -/
theorem differentiable_christoffel (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ a b, ContDiff ℝ 2 (fun y => G y a b)) (hdet : ∀ y, (G y).det ≠ 0) (ρ μ ν : ι) :
    Differentiable ℝ (fun y => christoffel G y ρ μ ν) := by
  have hG1 : ∀ a b, Differentiable ℝ (fun y => G y a b) := fun a b =>
    (hG a b).differentiable (by norm_num)
  have hLc : ∀ β, Differentiable ℝ (fun y => Lc G y β μ ν) := by
    intro β
    unfold Lc
    exact ((differentiable_pd (hG β ν) μ).add (differentiable_pd (hG β μ) ν)).sub
      (differentiable_pd (hG μ ν) β)
  have e : (fun y => christoffel G y ρ μ ν) =
      fun y => (1 / 2) * ∑ β, (G y)⁻¹ ρ β * Lc G y β μ ν := rfl
  rw [e]
  apply Differentiable.const_mul
  intro y
  exact (HasFDerivAt.sum (u := Finset.univ) (fun β _ =>
    ((differentiable_inv_entry hG1 hdet ρ β y).hasFDerivAt.mul (hLc β y).hasFDerivAt))).differentiableAt
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp [Finset.sum_apply])

/-- **The lowered curvature is antisymmetric in each pair** (`PairAntisymm`), for every
`C²` field of nondegenerate symmetric comparisons. -/
theorem pairAntisymm_lowered (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ a b, ContDiff ℝ 2 (fun y => G y a b)) (hsym : ∀ y, (G y)ᵀ = G y)
    (hdet : ∀ y, (G y).det ≠ 0) (x : ι → ℝ) :
    PairAntisymm (fun a b c d => ∑ α, G x a α * riemann G x α b c d) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_⟩
  · exact lowered_riemann_antisymm G hG hsym hdet
      (differentiable_christoffel G hG hdet) x a b c d
  · simp only [riemann, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro α _
    have : ∀ l, christoffel G x α d l * christoffel G x l c b -
        christoffel G x α c l * christoffel G x l d b =
        -(christoffel G x α c l * christoffel G x l d b -
          christoffel G x α d l * christoffel G x l c b) := fun l => by ring
    simp only [this, Finset.sum_neg_distrib]
    ring

end QEG.Connection
