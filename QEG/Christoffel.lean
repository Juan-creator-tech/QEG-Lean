module

public import QEG.Moments

@[expose] public section

/-!
# QEG, Paper I, Corollary 7.6: the force density from the connection

The connection natural in `G` is the Levi-Civita connection (Eq. 2.x of the paper):
`Γ^ρ_{μν} = ½ G^{ρσ}(∂_μ G_{σν} + ∂_ν G_{σμ} - ∂_σ G_{μν})`.

* `christoffel_linear`: for `G = Ḡ + ε h` with `Ḡ` constant and invertible, the
  first order in the field is `Γ₁ = ½ Ḡ^{ρσ}(∂_μ h_{σν} + ∂_ν h_{σμ} - ∂_σ h_{μν})`.
* `gamma_static`: for a static field, `Γ₁^ρ_{uu} = -½ ∂^ρ φ` with `φ = h(u,u)` and
  `∂^ρ = Ḡ^{ρσ} ∂_σ`, in either sign convention for `Ḡ`.
* `free_fall_metric`: the leading static force density `f^i = -Γ^i_{uu} J^{uu}`
  gives the free fall `Ẍ^i = ½ ∂^i φ` of Corollary 7.6, from the conservation law.
-/

namespace QEG.Connection

open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial derivative along the coordinate `μ`. -/
noncomputable def pd (F : (ι → ℝ) → ℝ) (μ : ι) (x : ι → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single μ 1)

/-- The Levi-Civita connection of a metric field `G`. -/
noncomputable def christoffel (G : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (ρ μ ν : ι) : ℝ :=
  (1 / 2) * ∑ σ, (G x)⁻¹ ρ σ *
    (pd (fun y => G y σ ν) μ x + pd (fun y => G y σ μ) ν x - pd (fun y => G y μ ν) σ x)

/-- The connection at first order in the field `h` around the constant `Ḡ`. -/
noncomputable def gamma1 (η : Matrix ι ι ℝ) (h : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ)
    (ρ μ ν : ι) : ℝ :=
  (1 / 2) * ∑ σ, η⁻¹ ρ σ *
    (pd (fun y => h y σ ν) μ x + pd (fun y => h y σ μ) ν x - pd (fun y => h y μ ν) σ x)

theorem pd_const_add_mul {F : (ι → ℝ) → ℝ} {x : ι → ℝ} (hF : DifferentiableAt ℝ F x)
    (c ε : ℝ) (μ : ι) :
    pd (fun y => c + ε * F y) μ x = ε * pd F μ x := by
  unfold pd
  rw [fderiv_const_add, fderiv_const_mul hF]
  rfl

/-- **The connection at first order in the field.** For `G = Ḡ + ε h` with `Ḡ`
constant and invertible and `h` differentiable,
`d/dε Γ^ρ_{μν}[Ḡ + ε h] |_{ε=0} = Γ₁^ρ_{μν}`. -/
theorem christoffel_linear (η : Matrix ι ι ℝ) (hη : η.det ≠ 0)
    (h : (ι → ℝ) → Matrix ι ι ℝ) (hh : ∀ a b, Differentiable ℝ (fun y => h y a b))
    (x : ι → ℝ) (ρ μ ν : ι) :
    HasDerivAt (fun ε : ℝ => christoffel (fun y => η + ε • h y) x ρ μ ν)
      (gamma1 η h x ρ μ ν) 0 := by
  set B : ι → ℝ := fun σ =>
    pd (fun y => h y σ ν) μ x + pd (fun y => h y σ μ) ν x - pd (fun y => h y μ ν) σ x
  set A : ℝ → ℝ := fun ε => (1 / 2) * ∑ σ, (η + ε • h x)⁻¹ ρ σ * B σ
  have hform : ∀ ε, christoffel (fun y => η + ε • h y) x ρ μ ν = ε * A ε := by
    intro ε
    have hent : ∀ a b, (fun y => (η + ε • h y) a b) = fun y => η a b + ε * h y a b := by
      intro a b; funext y; simp [Matrix.add_apply, Matrix.smul_apply]
    simp only [christoffel, hent, pd_const_add_mul ((hh _ _) x), A, B]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _; ring
  have hA0 : A 0 = gamma1 η h x ρ μ ν := by
    simp [A, B, gamma1]
  have hcont : ContinuousAt A 0 := by
    have hinv : ContinuousAt (fun ε : ℝ => (η + ε • h x)⁻¹) 0 := by
      have hc : Continuous fun ε : ℝ => η + ε • h x := by fun_prop
      have hi : ContinuousAt Inv.inv ((fun ε : ℝ => η + ε • h x) 0) := by
        apply continuousAt_matrix_inv
        rw [Ring.inverse_eq_inv']
        simpa using continuousAt_inv₀ hη
      exact ContinuousAt.comp (f := fun ε : ℝ => η + ε • h x) hi hc.continuousAt
    have hent : ∀ σ, ContinuousAt (fun ε : ℝ => (η + ε • h x)⁻¹ ρ σ) 0 := by
      intro σ
      have hM : Continuous fun M : Matrix ι ι ℝ => M ρ σ :=
        (continuous_apply σ).comp (continuous_apply ρ)
      exact ContinuousAt.comp (g := fun M : Matrix ι ι ℝ => M ρ σ)
        (f := fun ε : ℝ => (η + ε • h x)⁻¹) hM.continuousAt hinv
    have hsum : ContinuousAt (fun ε : ℝ => ∑ σ, (η + ε • h x)⁻¹ ρ σ * B σ) 0 :=
      tendsto_finsetSum Finset.univ fun σ _ => (hent σ).mul continuousAt_const
    exact continuousAt_const.mul hsum
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [← hA0]
  have hlim : Tendsto A (𝓝[≠] 0) (𝓝 (A 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, hform, zero_mul, sub_zero, smul_eq_mul]
  field_simp [show t ≠ 0 from ht]

/-- The raised gradient `∂^ρ φ = Ḡ^{ρσ} ∂_σ φ`. -/
noncomputable def raisedGrad (η : Matrix ι ι ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) (ρ : ι) : ℝ :=
  ∑ σ, η⁻¹ ρ σ * pd φ σ x

/-- **The leading static term.** If the field is static along `u`
(`∂_u h_{ab} = 0`), then `Γ₁^ρ_{uu} = -½ ∂^ρ φ` with `φ = h(u,u)`. -/
theorem gamma_static (η : Matrix ι ι ℝ) (h : (ι → ℝ) → Matrix ι ι ℝ) (u : ι) (x : ι → ℝ)
    (hstat : ∀ a b, pd (fun y => h y a b) u x = 0) (ρ : ι) :
    gamma1 η h x ρ u u = -(1 / 2) * raisedGrad η (fun y => h y u u) x ρ := by
  simp only [gamma1, raisedGrad, hstat, zero_add, zero_sub]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _; ring

end QEG.Connection

namespace QEG.Connection

open MeasureTheory QEG.Moments

variable {D : ℕ}

/-- The spacetime point with history coordinate `t` and spatial coordinates `x`;
the history direction is `none`, the spatial ones are `some i`. -/
def stPoint (t : ℝ) (x : Fin D → ℝ) : Option (Fin D) → ℝ
  | none => t
  | some j => x j

variable {K : Set (Fin D → ℝ)} {ρ : ℝ → (Fin D → ℝ) → ℝ} {P : ℝ → (Fin D → ℝ) → Fin D → ℝ}
  {S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ} {f : ℝ → (Fin D → ℝ) → Fin D → ℝ}

/-- **Corollary 7.6 from the connection and the conservation law.** In a static
external field `h` around `Ḡ`, the leading force density is
`f^i = -Γ₁^i_{uu} J^{uu}`. If the raised gradient `∂^i φ` of `φ = h(u,u)` takes the
value `a^i` over the source, the centre falls with `Ẍ^i = ½ a^i`, independently of
the monopole. -/
theorem free_fall_metric (src : LocalizedSource K ρ P S f) (i : Fin D)
    (η : Matrix (Option (Fin D)) (Option (Fin D)) ℝ)
    (h : (Option (Fin D) → ℝ) → Matrix (Option (Fin D)) (Option (Fin D)) ℝ)
    (hstat : ∀ y a b, pd (fun z => h z a b) none y = 0)
    (hforce : ∀ t x, f t x i = -(gamma1 η h (stPoint t x) (some i) none none) * ρ t x)
    (a : ℝ) (hunif : ∀ t x, x ∈ K → raisedGrad η (fun z => h z none none) (stPoint t x) (some i) = a)
    (t₀ : ℝ) (hQ : ∫ x, ρ t₀ x ≠ 0) :
    HasDerivAt (fun s => deriv (fun r => (∫ x, x i * ρ r x) / ∫ x, ρ t₀ x) s)
      ((1 / 2) * a) t₀ := by
  have hfa : ∀ t x, f t x i = (1 / 2) * ρ t x * (fun _ : Fin D => a) i := by
    intro t x
    rw [hforce, gamma_static η h none (stPoint t x) (fun a b => hstat _ a b)]
    by_cases hx : x ∈ K
    · rw [hunif t x hx]; ring
    · rw [src.ρ_supp t x hx]; ring
  exact free_fall src i (fun _ => a) hfa t₀ hQ

end QEG.Connection
