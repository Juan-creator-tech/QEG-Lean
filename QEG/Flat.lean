module

public import QEG.Christoffel

@[expose] public section

/-!
# QEG, Paper I, Section 6.2: the primitive stationary substrate is flat

A unit of length is a presentation, not a datum: there is one substrate and nothing
prior to it. Changing the unit multiplies every comparison by the same `c > 0`,
`G ↦ c G`. The primitive stationary state records no length (no change has produced
one), so its recorded data, the comparisons up to relabelling of points, are the same
for `G` and `c G` ("nothing supplied").

* `christoffel_smul`, `riemann_smul`: the connection and the curvature `R^ρ_{σμν}` do
  not change under a change of unit.
* `scalar_smul`: the scalar curvature has weight `-1`, `s(c G) = c⁻¹ s(G)`; a nonzero
  value would be the ruler `|s|^{-1/2}`.
* `scalar_constCurv`: for a curvature tensor of constant sectional type `K`,
  `s = n (n - 1) K`.
* `stationary_flat`: if the data of a homogeneous, isotropic (constant sectional type)
  stationary state do not change under a change of unit, its curvature vanishes.
  The invariance of the scalar curvature under relabellings of points is the standard
  fact that it is a scalar; it enters as the hypothesis `hiso`.
* `flat_witness`: a constant metric satisfies every hypothesis.
-/

namespace QEG.Connection

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pd_smul (c : ℝ) (F : (ι → ℝ) → ℝ) (μ : ι) (x : ι → ℝ) :
    pd (fun y => c * F y) μ x = c * pd F μ x := by
  unfold pd
  have : (fun y => c * F y) = c • F := by funext y; simp [smul_eq_mul]
  rw [this, fderiv_const_smul_field]
  rfl

theorem inv_smul_ne (c : ℝ) (hc : c ≠ 0) (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have h := Matrix.inv_smul' A (Units.mk0 c hc) (Ne.isUnit hA)
  simpa [Units.smul_def] using h

/-- **The connection does not see the unit.** -/
theorem christoffel_smul (c : ℝ) (hc : c ≠ 0) (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ x, (G x).det ≠ 0) (x : ι → ℝ) :
    christoffel (fun y => c • G y) x = christoffel G x := by
  funext ρ μ ν
  unfold christoffel
  have hent : ∀ a b, (fun y => (c • G y) a b) = fun y => c * G y a b := by
    intro a b; funext y; simp [Matrix.smul_apply, smul_eq_mul]
  simp only [hent, pd_smul, inv_smul_ne c hc _ (hG x), Matrix.smul_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl; intro σ _
  field_simp

/-- The curvature `R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ}Γ^λ_{νσ} - Γ^ρ_{νλ}Γ^λ_{μσ}`. -/
noncomputable def riemann (G : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (ρ σ μ ν : ι) : ℝ :=
  pd (fun y => christoffel G y ρ ν σ) μ x - pd (fun y => christoffel G y ρ μ σ) ν x +
    ∑ l, (christoffel G x ρ μ l * christoffel G x l ν σ -
      christoffel G x ρ ν l * christoffel G x l μ σ)

/-- The Ricci tensor. -/
noncomputable def ricci (G : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (σ ν : ι) : ℝ :=
  ∑ ρ, riemann G x ρ σ ρ ν

/-- The scalar curvature. -/
noncomputable def scalar (G : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ σ, ∑ ν, (G x)⁻¹ σ ν * ricci G x σ ν

/-- **The curvature does not see the unit.** -/
theorem riemann_smul (c : ℝ) (hc : c ≠ 0) (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ x, (G x).det ≠ 0) (x : ι → ℝ) :
    riemann (fun y => c • G y) x = riemann G x := by
  have h : ∀ y, christoffel (fun y => c • G y) y = christoffel G y :=
    fun y => christoffel_smul c hc G hG y
  funext ρ σ μ ν
  simp only [riemann, h]

/-- **The scalar curvature has weight `-1`.** -/
theorem scalar_smul (c : ℝ) (hc : c ≠ 0) (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ x, (G x).det ≠ 0) (x : ι → ℝ) :
    scalar (fun y => c • G y) x = c⁻¹ * scalar G x := by
  have hr : ricci (fun y => c • G y) x = ricci G x := by
    funext σ ν; simp only [ricci, riemann_smul c hc G hG x]
  simp only [scalar, hr, inv_smul_ne c hc _ (hG x), Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _
  apply Finset.sum_congr rfl; intro ν _
  ring

/-- A curvature tensor of constant sectional type `K` at a point:
`R^ρ_{σμν} = K (δ^ρ_μ g_{σν} - δ^ρ_ν g_{σμ})`. -/
def ConstCurv (g : Matrix ι ι ℝ) (K : ℝ) (R : ι → ι → ι → ι → ℝ) : Prop :=
  ∀ ρ σ μ ν, R ρ σ μ ν =
    K * ((if ρ = μ then 1 else 0) * g σ ν - (if ρ = ν then 1 else 0) * g σ μ)

/-- **The scalar curvature of constant sectional type `K`** is `n (n - 1) K`. -/
theorem scalar_constCurv (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) (hsym : gᵀ = g) (K : ℝ)
    (R : ι → ι → ι → ι → ℝ) (hR : ConstCurv g K R) :
    ∑ σ, ∑ ν, g⁻¹ σ ν * (∑ ρ, R ρ σ ρ ν) =
      K * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) := by
  have hric : ∀ σ ν, ∑ ρ, R ρ σ ρ ν = K * ((Fintype.card ι : ℝ) - 1) * g σ ν := by
    intro σ ν
    have e : ∀ ρ, R ρ σ ρ ν = K * g σ ν - K * ((if ρ = ν then 1 else 0) * g σ ρ) := by
      intro ρ; rw [hR]; simp only [if_true, one_mul]; ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have htr : ∑ σ, ∑ ν, g⁻¹ σ ν * g σ ν = (Fintype.card ι : ℝ) := by
    have hinv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit hg)
    have : ∀ σ, ∑ ν, g⁻¹ σ ν * g σ ν = (g⁻¹ * g) σ σ := by
      intro σ
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro ν _
      have := congrFun (congrFun hsym ν) σ
      simp only [Matrix.transpose_apply] at this
      rw [this]
    simp [this, hinv, Matrix.one_apply]
  simp only [hric]
  have : ∀ σ ν, g⁻¹ σ ν * (K * ((Fintype.card ι : ℝ) - 1) * g σ ν) =
      K * ((Fintype.card ι : ℝ) - 1) * (g⁻¹ σ ν * g σ ν) := fun σ ν => by ring
  simp only [this, ← Finset.mul_sum, htr]

/-- **The primitive stationary substrate is flat.** Let `G` be a stationary metric
field, homogeneous (constant scalar curvature) and isotropic (curvature of constant
sectional type at each point). Let `Rel` relate two fields that present the same
recorded data, and suppose the scalar curvature is a scalar under such relabellings
(`hiso`, standard). If the data record no length, i.e. `G` and `c G` present the same
data for every `c > 0`, then the curvature vanishes, provided `n ≥ 2`. -/
theorem stationary_flat (G : (ι → ℝ) → Matrix ι ι ℝ) (hG : ∀ x, (G x).det ≠ 0)
    (hsym : ∀ x, (G x)ᵀ = G x)
    (Rel : ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → Prop)
    (hiso : ∀ G₁ G₂, Rel G₁ G₂ → ∀ x, ∃ y, scalar G₂ y = scalar G₁ x)
    (hhom : ∀ x y, scalar G x = scalar G y)
    (hfree : ∀ c : ℝ, 0 < c → Rel G (fun y => c • G y))
    (hcc : ∀ x, ∃ K, ConstCurv (G x) K (riemann G x)) (hn : 2 ≤ Fintype.card ι)
    (x : ι → ℝ) : riemann G x = 0 := by
  -- the scalar curvature vanishes
  have hs : scalar G x = 0 := by
    obtain ⟨y, hy⟩ := hiso _ _ (hfree 2 (by norm_num)) x
    rw [scalar_smul 2 (by norm_num) G hG y, hhom y x] at hy
    linarith
  obtain ⟨K, hK⟩ := hcc x
  have hsK := scalar_constCurv (G x) (hG x) (hsym x) K (riemann G x) hK
  have hsK' : scalar G x = K * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) := by
    rw [← hsK]; rfl
  have hn' : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hK0 : K = 0 := by
    rw [hs] at hsK'
    have h1 : ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) ≠ 0 := by
      apply mul_ne_zero <;> linarith
    have : K * (((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ)) = 0 := by
      rw [← mul_assoc]; exact hsK'.symm
    exact (mul_eq_zero.mp this).resolve_right h1
  funext ρ σ μ ν
  rw [hK ρ σ μ ν, hK0, zero_mul]
  rfl

/-- The connection of a constant field vanishes. -/
theorem christoffel_const (η : Matrix ι ι ℝ) (x : ι → ℝ) :
    christoffel (fun _ => η) x = fun _ _ _ => 0 := by
  funext ρ μ ν
  simp [christoffel, pd]

theorem riemann_const (η : Matrix ι ι ℝ) (x : ι → ℝ) : riemann (fun _ => η) x = 0 := by
  funext ρ σ μ ν
  have h : ∀ y, christoffel (fun _ => η) y = fun _ _ _ => 0 := christoffel_const η
  simp [riemann, h, pd]

/-- Two constant fields related by a linear relabelling `x = A y`. -/
def LinRel (G₁ G₂ : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∃ η : Matrix ι ι ℝ, ∃ A : Matrix ι ι ℝ, A.det ≠ 0 ∧ (∀ x, G₁ x = η) ∧
    ∀ x, G₂ x = Aᵀ * η * A

/-- **Non-vacuity.** A constant metric is homogeneous, isotropic and records no length:
the change of unit `c η` is the relabelling `x = √c y`. -/
theorem flat_witness (η : Matrix ι ι ℝ) :
    (∀ c : ℝ, 0 < c → LinRel (fun _ => η) (fun _ => c • η)) ∧
    (∀ G₁ G₂ : (ι → ℝ) → Matrix ι ι ℝ, LinRel G₁ G₂ → ∀ x, ∃ y, scalar G₂ y = scalar G₁ x) ∧
    (∀ x, ∃ K, ConstCurv η K (riemann (fun _ => η) x)) := by
  refine ⟨fun c hc => ?_, fun G₁ G₂ h x => ?_, fun x => ⟨0, ?_⟩⟩
  · refine ⟨η, Real.sqrt c • (1 : Matrix ι ι ℝ), ?_, fun _ => rfl, fun _ => ?_⟩
    · rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (Real.sqrt_pos.mpr hc).ne'
    · rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hc.le]
  · obtain ⟨η₁, A, -, h1, h2⟩ := h
    have e1 : G₁ = fun _ => η₁ := funext h1
    have e2 : G₂ = fun _ => Aᵀ * η₁ * A := funext h2
    refine ⟨x, ?_⟩
    rw [e1, e2]
    simp [scalar, ricci, riemann_const]
  · intro ρ σ μ ν
    rw [riemann_const]
    simp

/-- **A change of unit dilates the characteristic variable.** Under `g ↦ c g`,
`q_g(k) = g^{μν} k_μ k_ν` becomes `c⁻¹ q_g(k)`, so the zeros of a symbol in `q` are
dilated by `c⁻¹`. The changes of unit act on the zeros exactly as the positive
dilations: this is the stage `dilationStage` of Section 6. -/
theorem charQ_smul (c : ℝ) (hc : c ≠ 0) (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) (k : ι → ℝ) :
    ∑ μ, ∑ ν, (c • g)⁻¹ μ ν * k μ * k ν = c⁻¹ * ∑ μ, ∑ ν, g⁻¹ μ ν * k μ * k ν := by
  rw [inv_smul_ne c hc g hg, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro μ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ν _
  simp [Matrix.smul_apply, smul_eq_mul]; ring

/-- Every positive dilation is the action of a change of unit on the zeros. -/
theorem positive_dilation_is_unit_change (u : ℝ) (hu : 0 < u) : ∃ c : ℝ, 0 < c ∧ u = c⁻¹ :=
  ⟨u⁻¹, inv_pos.mpr hu, (inv_inv u).symm⟩

end QEG.Connection
