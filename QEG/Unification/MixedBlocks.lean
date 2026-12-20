module

public import QEG.Unification.MixedHessian
public import QEG.Unification.JointRadiative
public import QEG.PaperII.MaxwellEL

/-!
# The mixed blocks of the joint linearized operator vanish (Theorems 4.3 and 5.1)

The joint linearized operator about the source-free vacuum is the second variation of the total
action `S(G, a) = S₀(G) + S₂(G, a)`, with `S₂` homogeneous of degree two in the phase field. A
bilinear form `B` on `E₁ × E₂` represents this second variation at `(G, 0)` (`IsHessian`). Its two
mixed blocks are mixed second derivatives of the action, which vanish by `mixed_hessian_zero`
and `mixed_hessian_zero'` (`hessian_mixed_zero₁₂`, `hessian_mixed_zero₂₁`). The kernel of the joint
operator is therefore the product of the kernels of its diagonal blocks (`hessian_ker_split`), with
no hypothesis on the mixed blocks.

At the null momentum `k₀` the metric block is the Fierz–Pauli operator and the phase block the
Maxwell symbol. The joint radiative content is then `ℋ_TT ⊕ ℋ_ph ≃ sym0 × Hph`, of real
dimension `2 + 2` (`radiative_joint_hessian`).
-/

@[expose] public section

namespace QEG.Unification.Joint

open Module QEG.Unification QEG.PaperII QEG.TT

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- The second variation of `S` at `p`, along `q` (outer derivative) and `r` (inner derivative). -/
noncomputable def secondVar (S : E₁ × E₂ → ℝ) (p q r : E₁ × E₂) : ℝ :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => S (p + s • q + t • r)) 0) 0

/-- `B` represents the second variation of `S` at `p`: it is the joint linearized operator. -/
def IsHessian (S : E₁ × E₂ → ℝ) (p : E₁ × E₂) (B : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ →ₗ[ℝ] ℝ) : Prop :=
  ∀ q r, B q r = secondVar S p q r

/-- The total action as a function on `E₁ × E₂`. -/
def totalAction (S₀ : E₁ → ℝ) (S₂ : E₁ → E₂ → ℝ) (p : E₁ × E₂) : ℝ := S₀ p.1 + S₂ p.1 p.2

/-- **The metric–phase block vanishes**: metric direction outer, phase direction inner. -/
theorem hessian_mixed_zero₁₂ (S₀ : E₁ → ℝ) (S₂ : E₁ → E₂ → ℝ)
    (hS : ∀ G v (t : ℝ), S₂ G (t • v) = t ^ 2 * S₂ G v) (G : E₁)
    {B : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ →ₗ[ℝ] ℝ} (hB : IsHessian (totalAction S₀ S₂) (G, 0) B)
    (u : E₁) (v : E₂) : B (u, 0) (0, v) = 0 := by
  rw [hB]
  have e : ∀ s t : ℝ, totalAction S₀ S₂ ((G, 0) + s • (u, 0) + t • (0, v)) =
      S₀ (G + s • u) + S₂ (G + s • u) (t • v) := by
    intro s t; simp [totalAction]
  simp only [secondVar, e]
  exact mixed_hessian_zero S₀ S₂ hS G u v

/-- **The phase–metric block vanishes**: phase direction outer, metric direction inner. -/
theorem hessian_mixed_zero₂₁ (S₀ : E₁ → ℝ) (S₂ : E₁ → E₂ → ℝ)
    (hS : ∀ G v (t : ℝ), S₂ G (t • v) = t ^ 2 * S₂ G v) (G : E₁)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ →ₗ[ℝ] ℝ} (hB : IsHessian (totalAction S₀ S₂) (G, 0) B)
    (u : E₁) (v : E₂) : B (0, v) (u, 0) = 0 := by
  rw [hB]
  have e : ∀ s t : ℝ, totalAction S₀ S₂ ((G, 0) + s • (0, v) + t • (u, 0)) =
      S₀ (G + t • u) + S₂ (G + t • u) (s • v) := by
    intro s t; simp [totalAction]
  simp only [secondVar, e]
  exact mixed_hessian_zero' S₀ S₂ hS G u v (h₀ u) (h₂ u v)

/-- The metric diagonal block. -/
def blk₁ (B : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ →ₗ[ℝ] ℝ) : E₁ →ₗ[ℝ] E₁ →ₗ[ℝ] ℝ :=
  (B.comp (LinearMap.inl ℝ E₁ E₂)).compl₂ (LinearMap.inl ℝ E₁ E₂)

/-- The phase diagonal block. -/
def blk₂ (B : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ →ₗ[ℝ] ℝ) : E₂ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ :=
  (B.comp (LinearMap.inr ℝ E₁ E₂)).compl₂ (LinearMap.inr ℝ E₁ E₂)

/-- With vanishing mixed blocks the joint form is the sum of its diagonal blocks. -/
theorem split_apply (B : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ →ₗ[ℝ] ℝ)
    (h12 : ∀ u v, B (u, 0) (0, v) = 0) (h21 : ∀ u v, B (0, v) (u, 0) = 0)
    (u u' : E₁) (v v' : E₂) : B (u, v) (u', v') = blk₁ B u u' + blk₂ B v v' := by
  have e1 : ((u, v) : E₁ × E₂) = (u, 0) + (0, v) := by simp
  have e2 : ((u', v') : E₁ × E₂) = (u', 0) + (0, v') := by simp
  rw [e1, e2]
  simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add]
  simp [blk₁, blk₂]

/-- **The kernel of the joint operator splits** when its mixed blocks vanish. -/
theorem ker_split (B : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ →ₗ[ℝ] ℝ)
    (h12 : ∀ u v, B (u, 0) (0, v) = 0) (h21 : ∀ u v, B (0, v) (u, 0) = 0) :
    LinearMap.ker B = (LinearMap.ker (blk₁ B)).prod (LinearMap.ker (blk₂ B)) := by
  ext ⟨u, v⟩
  simp only [LinearMap.mem_ker, Submodule.mem_prod]
  constructor
  · intro h
    refine ⟨LinearMap.ext fun u' => ?_, LinearMap.ext fun v' => ?_⟩
    · have := split_apply B h12 h21 u u' v 0
      rw [h] at this
      simpa using this.symm
    · have := split_apply B h12 h21 u 0 v v'
      rw [h] at this
      simpa using this.symm
  · rintro ⟨h1, h2⟩
    apply LinearMap.ext
    rintro ⟨u', v'⟩
    rw [split_apply B h12 h21, h1, h2]
    simp

/-- **The joint linearized operator decouples** (Theorems 4.3 and 5.1). The kernel of the second
variation of `S₀(G) + S₂(G, a)` at the phase vacuum, with `S₂` homogeneous of degree two in the
phase field, is the product of the kernels of its metric and phase blocks. The vanishing of the
mixed blocks is derived from the homogeneity, not assumed. -/
theorem hessian_ker_split (S₀ : E₁ → ℝ) (S₂ : E₁ → E₂ → ℝ)
    (hS : ∀ G v (t : ℝ), S₂ G (t • v) = t ^ 2 * S₂ G v) (G : E₁)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ →ₗ[ℝ] ℝ} (hB : IsHessian (totalAction S₀ S₂) (G, 0) B) :
    LinearMap.ker B = (LinearMap.ker (blk₁ B)).prod (LinearMap.ker (blk₂ B)) :=
  ker_split B (hessian_mixed_zero₁₂ S₀ S₂ hS G hB) (hessian_mixed_zero₂₁ S₀ S₂ hS G h₀ h₂ hB)

/-- The kernel of the Maxwell symbol `(a, a') ↦ -Z ⟨M(k₀) a, a'⟩_η`, the second variation of the
Maxwell density on a plane wave (`maxL`), is the hyperplane `k₀·a = 0`. -/
theorem ker_maxwell_form {Z : ℝ} (hZ : Z ≠ 0) (B₂ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hM : ∀ v v', B₂ v v' = -Z * etaPair (Mop v) v') : LinearMap.ker B₂ = Ttr := by
  ext v
  rw [LinearMap.mem_ker, ← ker_Mop, LinearMap.mem_ker]
  constructor
  · intro h
    refine etaPair_nondeg _ fun δ => ?_
    have e := hM v δ
    rw [h, LinearMap.zero_apply] at e
    have := mul_eq_zero.mp e.symm
    rcases this with h' | h'
    · exact absurd (neg_eq_zero.mp h') hZ
    · exact h'
  · intro h
    apply LinearMap.ext
    intro v'
    rw [hM, h]
    simp [etaPair]

/-- **The radiative content of the joint carrier at a null momentum** (Theorem 4.3), from the
second variation of the total action. The metric block of the second variation is the
Fierz–Pauli operator at `k₀` (its kernel is `KerFP`; Fierz–Pauli as the second variation of the
Einstein–Hilbert density is `einstein_quadratic_eq_fp`) and the phase block is the Maxwell symbol.
The mixed blocks vanish by Theorem 5.1, so the kernel of the joint operator is `KerFP × {k·a = 0}`,
and modulo relabellings and changes of phase origin it is `sym0 × Hph`, of dimension `2 + 2`. -/
theorem radiative_joint_hessian
    (S₀ : (Idx 2 → Idx 2 → ℝ) → ℝ) (S₂ : (Idx 2 → Idx 2 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (hS : ∀ G v (t : ℝ), S₂ G (t • v) = t ^ 2 * S₂ G v) (G : Idx 2 → Idx 2 → ℝ)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : (Idx 2 → Idx 2 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] (Idx 2 → Idx 2 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] ℝ}
    (hB : IsHessian (totalAction S₀ S₂) (G, 0) B)
    (hFP : LinearMap.ker (blk₁ B) = KerFP 1) {Z : ℝ} (hZ : Z ≠ 0)
    (hM : ∀ v v', B (0, v) (0, v') = -Z * etaPair (Mop v) v') :
    LinearMap.ker B = (KerFP 1).prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  have hM' : LinearMap.ker (blk₂ B) = Ttr := ker_maxwell_form hZ _ fun v v' => by
    simpa [blk₂] using hM v v'
  refine ⟨by rw [hessian_ker_split S₀ S₂ hS G h₀ h₂ hB, hFP, hM'],
    ⟨(ttEquiv₂ one_ne_zero).prodCongr (LinearEquiv.refl ℝ Hph)⟩, ?_⟩
  rw [((ttEquiv₂ one_ne_zero).prodCongr (LinearEquiv.refl ℝ Hph)).finrank_eq]
  exact radiative_content_dim

theorem deriv_quad (A B C : ℝ) : deriv (fun t : ℝ => A + B * t + C * t ^ 2) 0 = B := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul B).const_add A
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul C
  have := h1.add h2
  simp only [id, mul_one] at this
  rw [show (fun t : ℝ => A + B * t + C * t ^ 2) = (fun x => A + B * x) + (fun x => C * x ^ 2) from
    rfl, this.deriv]
  simp

/-- **The second variation of the Maxwell density on a plane wave** (`maxL`), along `v` and `v'`:
`-Z ((k·k)(v·v') - (k·v)(k·v'))`. -/
theorem maxL_secondVar (Z : ℝ) (k v v' : Fin 4 → ℝ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => maxL Z k 0 (s • v + t • v')) 0) 0 =
      -Z * (etaPair k k * etaPair v v' - etaPair k v * etaPair k v') := by
  have e : ∀ s : ℝ, (fun t : ℝ => maxL Z k 0 (s • v + t • v')) = fun t =>
      -(Z / 2) * (etaPair k k * (s ^ 2 * etaPair v v) - (s * etaPair k v) ^ 2) +
      (-(Z / 2) * (etaPair k k * (2 * s * etaPair v v') - 2 * (s * etaPair k v) * etaPair k v')) * t +
      (-(Z / 2) * (etaPair k k * etaPair v' v' - etaPair k v' ^ 2)) * t ^ 2 := by
    intro s; funext t
    simp only [maxL, etaPair, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  simp_rw [e, deriv_quad]
  have e2 : (fun s : ℝ => -(Z / 2) * (etaPair k k * (2 * s * etaPair v v') -
      2 * (s * etaPair k v) * etaPair k v')) = fun s => 0 +
        (-Z * (etaPair k k * etaPair v v' - etaPair k v * etaPair k v')) * s + 0 * s ^ 2 := by
    funext s; ring
  rw [e2, deriv_quad]

/-- **The radiative content of the joint carrier, with the phase action of the paper** (Theorem 4.3).
As `radiative_joint_hessian`, with the phase block computed: the phase action at the background is
the Maxwell density on a plane wave of momentum `k₀`, `S₂(G, a) = maxL Z k₀ 0 a`, whose second
variation is the Maxwell symbol `-Z ⟨M(k₀) a, a'⟩_η`. -/
theorem radiative_joint_maxwell
    (S₀ : (Idx 2 → Idx 2 → ℝ) → ℝ) (S₂ : (Idx 2 → Idx 2 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (hS : ∀ G v (t : ℝ), S₂ G (t • v) = t ^ 2 * S₂ G v) (G : Idx 2 → Idx 2 → ℝ)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : (Idx 2 → Idx 2 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] (Idx 2 → Idx 2 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] ℝ}
    (hB : IsHessian (totalAction S₀ S₂) (G, 0) B)
    (hFP : LinearMap.ker (blk₁ B) = KerFP 1) {Z : ℝ} (hZ : Z ≠ 0)
    (hS₂ : S₂ G = maxL Z k₀ 0) :
    LinearMap.ker B = (KerFP 1).prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  refine radiative_joint_hessian S₀ S₂ hS G h₀ h₂ hB hFP hZ fun v v' => ?_
  rw [hB]
  have e : ∀ s t : ℝ, totalAction S₀ S₂ ((G, 0) + s • (0, v) + t • (0, v')) =
      S₀ G + maxL Z k₀ 0 (s • v + t • v') := by
    intro s t; simp [totalAction, hS₂]
  simp only [secondVar, e, deriv_const_add, maxL_secondVar]
  simp only [Mop, etaPair, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The quotient of a product by a product is the product of the quotients. -/
noncomputable def prodQuotEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂]
    [Module ℝ M₂] (p₁ : Submodule ℝ M₁) (p₂ : Submodule ℝ M₂) :
    ((M₁ × M₂) ⧸ p₁.prod p₂) ≃ₗ[ℝ] (M₁ ⧸ p₁) × (M₂ ⧸ p₂) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ])).trans
    (LinearMap.quotKerEquivOfSurjective (p₁.mkQ.prodMap p₂.mkQ)
      (fun ⟨a, b⟩ => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective p₁ a
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective p₂ b
        exact ⟨(x, y), rfl⟩))

/-- **The joint radiative content as one quotient** (Theorem 4.3): the joint kernel
`KerFP × {k·a = 0}` modulo the joint gauge directions (relabellings and changes of phase origin) is
`Hrad = sym0 × Hph`, of dimension `2 + 2`. -/
theorem joint_quotient :
    Nonempty (((KerFP (n := 2) 1 × Ttr) ⧸ (GaugeFP 1).prod Ngauge) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 × Ttr) ⧸ (GaugeFP 1).prod Ngauge) = 4 := by
  let e := (prodQuotEquiv (GaugeFP (n := 2) 1) Ngauge).trans
    ((ttEquiv₂ one_ne_zero).prodCongr (LinearEquiv.refl ℝ Hph))
  exact ⟨⟨e⟩, by rw [e.finrank_eq]; exact radiative_content_dim⟩

end QEG.Unification.Joint
