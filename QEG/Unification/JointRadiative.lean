module

public import Mathlib
public import QEG.TTKernel
public import QEG.Unification.RadiativeContent

/-!
# The joint radiative content at a null momentum (Theorem 4.3)

The kernel of the Fierz–Pauli operator modulo relabellings is linearly isomorphic to
`Sym²₀(ℝⁿ)` (`ttEquiv`, from `tt_quotient`), in four dimensions to the plane `sym0` (`ttEquiv₂`).
At the null momentum `k₀` the kernel of the Maxwell operator is the hyperplane `k·a = 0`
(`ker_Mop`). The joint linearized operator on `(h, a)` with vanishing mixed blocks has the product
of the two kernels as kernel (`joint_kernel`), and its radiative content is
`ℋ_TT ⊕ ℋ_ph ≃ sym0 × Hph`, of dimension `2 + 2` (`radiative_joint`).
-/

@[expose] public section

namespace QEG.Unification.Joint

open QEG.TT Module QEG.Unification QEG.PaperII

variable {n : ℕ}

theorem E_add (κ : ℝ) (h h' : Idx n → Idx n → ℝ) (μ ν : Idx n) :
    E κ (h + h') μ ν = E κ h μ ν + E κ h' μ ν := by
  simp only [E, tr, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

theorem E_smul (κ c : ℝ) (h : Idx n → Idx n → ℝ) (μ ν : Idx n) :
    E κ (c • h) μ ν = c * E κ h μ ν := by
  simp only [E, tr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [show ∀ a b : ℝ, a * (c * b) = c * (a * b) from fun a b => by ring]
  simp only [← Finset.mul_sum]; ring

/-- **The kernel of the Fierz–Pauli operator** at the null momentum `k = κ dx⁺`. -/
def KerFP (κ : ℝ) : Submodule ℝ (Idx n → Idx n → ℝ) where
  carrier := {h | Symm h ∧ ∀ μ ν, E κ h μ ν = 0}
  add_mem' := by
    rintro h h' ⟨hs, hE⟩ ⟨hs', hE'⟩
    exact ⟨fun μ ν => by simp [hs μ ν, hs' μ ν], fun μ ν => by rw [E_add, hE, hE', add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun μ ν => by
    have := E_smul κ 0 (0 : Idx n → Idx n → ℝ) μ ν; simpa using this⟩
  smul_mem' := by
    rintro c h ⟨hs, hE⟩
    exact ⟨fun μ ν => by simp [hs μ ν], fun μ ν => by rw [E_smul, hE, mul_zero]⟩

/-- The relabellings `k_μ ξ_ν + k_ν ξ_μ`, inside the kernel. -/
def gaugeMap (κ : ℝ) : (Idx n → ℝ) →ₗ[ℝ] KerFP (n := n) κ where
  toFun ξ := ⟨gauge κ ξ, gauge_symm κ ξ, gauge_in_kernel κ ξ⟩
  map_add' ξ ξ' := by ext μ ν; simp [TT.gauge]; ring
  map_smul' c ξ := by ext μ ν; simp [TT.gauge]; ring

/-- The gauge subspace of the kernel. -/
def GaugeFP (κ : ℝ) : Submodule ℝ (KerFP (n := n) κ) := LinearMap.range (gaugeMap κ)

/-- Symmetric traceless tensors of the transverse space `ℝⁿ`. -/
def Sym0n (n : ℕ) : Submodule ℝ (Fin n → Fin n → ℝ) where
  carrier := {s | (∀ A B, s A B = s B A) ∧ ∑ A, s A A = 0}
  add_mem' := by
    rintro s t ⟨hs, hts⟩ ⟨ht, htt⟩
    exact ⟨fun A B => by simp [hs A B, ht A B], by simp [Finset.sum_add_distrib, hts, htt]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro c s ⟨hs, hts⟩
    exact ⟨fun A B => by simp [hs A B], by simp [← Finset.mul_sum, hts]⟩

/-- The transverse part of a kernel element. -/
def tPart (κ : ℝ) : KerFP (n := n) κ →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun h A B := (h : Idx n → Idx n → ℝ) (.inr A) (.inr B)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tPart_mem (hn : 0 < n) {κ : ℝ} (hκ : κ ≠ 0) (h : KerFP (n := n) κ) :
    tPart κ h ∈ Sym0n n :=
  (tt_quotient hn κ hκ).1 h.1 h.2.1 h.2.2

theorem tPart_surj (hn : 0 < n) {κ : ℝ} (hκ : κ ≠ 0) (s : Fin n → Fin n → ℝ) (hs : s ∈ Sym0n n) :
    ∃ h : KerFP (n := n) κ, tPart κ h = s := by
  obtain ⟨hS, hE, ht⟩ := (tt_quotient hn κ hκ).2.1 s hs.1 hs.2
  exact ⟨⟨embed s, hS, hE⟩, funext fun A => funext fun B => ht A B⟩

theorem tPart_ker (hn : 0 < n) {κ : ℝ} (hκ : κ ≠ 0) :
    LinearMap.ker (tPart (n := n) κ) = GaugeFP κ := by
  ext h
  constructor
  · intro hh
    have h0 : ∀ A B, (h : Idx n → Idx n → ℝ) (.inr A) (.inr B) = (0 : Idx n → Idx n → ℝ) (.inr A) (.inr B) :=
      fun A B => congrFun (congrFun hh A) B
    obtain ⟨ξ, hξ⟩ := (tt_quotient hn κ hκ).2.2 h.1 0 h.2.1 (fun _ _ => rfl) h.2.2
      (fun μ ν => by have := E_smul κ 0 (0 : Idx n → Idx n → ℝ) μ ν; simpa using this) h0
    refine ⟨ξ, ?_⟩
    ext μ ν
    have := hξ μ ν
    simp at this
    exact this.symm
  · rintro ⟨ξ, rfl⟩
    funext A B
    simp [tPart, gaugeMap, TT.gauge, TT.kl]

/-- **The transverse traceless block, linearly** (Proposition 7.2 of the first paper): the kernel
of the Fierz–Pauli operator modulo relabellings is isomorphic to `Sym²₀(ℝⁿ)`. -/
noncomputable def ttEquiv (hn : 0 < n) {κ : ℝ} (hκ : κ ≠ 0) :
    (KerFP (n := n) κ ⧸ GaugeFP κ) ≃ₗ[ℝ] Sym0n n :=
  (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_codRestrict, tPart_ker hn hκ])).trans
    ((LinearMap.codRestrict (Sym0n n) (tPart κ) (tPart_mem hn hκ)).quotKerEquivOfSurjective
      (fun s => by
        obtain ⟨h, hh⟩ := tPart_surj hn hκ s.1 s.2
        exact ⟨h, Subtype.ext hh⟩))

/-! ### The joint radiative content -/

theorem Sym0n_two : Sym0n 2 = sym0 := by
  ext s
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨hs 0 1, by simpa [Fin.sum_univ_two] using ht⟩
  · rintro ⟨h01, ht⟩
    refine ⟨fun A B => ?_, by simpa [Fin.sum_univ_two] using ht⟩
    fin_cases A <;> fin_cases B <;> simp [h01]

/-- **The transverse traceless block in four dimensions** is the plane `Sym²₀(ℝ²)`. -/
noncomputable def ttEquiv₂ {κ : ℝ} (hκ : κ ≠ 0) :
    (KerFP (n := 2) κ ⧸ GaugeFP κ) ≃ₗ[ℝ] sym0 :=
  (ttEquiv (by norm_num) hκ).trans (LinearEquiv.ofEq _ _ Sym0n_two)

/-- The Fierz–Pauli operator on all second-rank tensors: its Euler symbol and the antisymmetric
part (the configurations are symmetric). -/
noncomputable def FPop (κ : ℝ) :
    (Idx n → Idx n → ℝ) →ₗ[ℝ] (Idx n → Idx n → ℝ) × (Idx n → Idx n → ℝ) where
  toFun h := (fun μ ν => E κ h μ ν, fun μ ν => h μ ν - h ν μ)
  map_add' h h' := by ext μ ν <;> simp [E_add] <;> ring
  map_smul' c h := by ext μ ν <;> simp [E_smul] <;> ring

theorem ker_FPop (κ : ℝ) : LinearMap.ker (FPop (n := n) κ) = KerFP κ := by
  ext h
  simp only [LinearMap.mem_ker, FPop, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hE, hA⟩
    exact ⟨fun μ ν => sub_eq_zero.mp (congrFun (congrFun hA μ) ν),
      fun μ ν => congrFun (congrFun hE μ) ν⟩
  · rintro ⟨hs, hE⟩
    exact ⟨funext fun μ => funext fun ν => hE μ ν,
      funext fun μ => funext fun ν => by simp [hs μ ν]⟩

/-- The Maxwell operator at the momentum `k₀`, `M(a) = (k·k) a - (k·a) k`. -/
noncomputable def Mop : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun a := etaPair k₀ k₀ • a - etaPair k₀ a • k₀
  map_add' a b := by simp [map_add, add_smul]; abel
  map_smul' c a := by simp [map_smul, smul_smul, smul_sub, mul_comm]

/-- At the null momentum the kernel of the Maxwell operator is the hyperplane `k·a = 0`. -/
theorem ker_Mop : LinearMap.ker Mop = Ttr := by
  ext a
  simp only [LinearMap.mem_ker, Mop, LinearMap.coe_mk, AddHom.coe_mk, k₀_null, zero_smul,
    zero_sub, neg_eq_zero]
  constructor
  · intro h
    have := congrFun h 0
    simp [k₀] at this
    exact this
  · intro h
    rw [h, zero_smul]

/-- The joint linearized operator on `(h, a)`, with mixed blocks `Y` and `Z`. -/
def joint {E₁ E₂ F₁ F₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (f : E₁ →ₗ[ℝ] F₁) (g : E₂ →ₗ[ℝ] F₂) (Y : E₂ →ₗ[ℝ] F₁) (Z : E₁ →ₗ[ℝ] F₂) :
    E₁ × E₂ →ₗ[ℝ] F₁ × F₂ :=
  (f.prodMap g) + (Y.comp (LinearMap.snd ℝ E₁ E₂)).prod (Z.comp (LinearMap.fst ℝ E₁ E₂))

/-- **The joint kernel is the product of the kernels** when the mixed blocks vanish. The vanishing of
the mixed blocks is a hypothesis here; its source is the vanishing of the mixed metric–phase
Hessian at the phase vacuum; in operator form it is derived in `MixedBlocks`
(`hessian_ker_split`, `radiative_joint_maxwell`). -/
theorem joint_kernel {E₁ E₂ F₁ F₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂]
    [Module ℝ E₂] [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (f : E₁ →ₗ[ℝ] F₁) (g : E₂ →ₗ[ℝ] F₂) (Y : E₂ →ₗ[ℝ] F₁) (Z : E₁ →ₗ[ℝ] F₂) (hY : Y = 0)
    (hZ : Z = 0) : LinearMap.ker (joint f g Y Z) = (LinearMap.ker f).prod (LinearMap.ker g) := by
  subst hY hZ
  rw [← LinearMap.ker_prodMap]
  congr 1
  ext p <;> simp [joint]

/-- **The radiative content of the joint carrier at a null momentum** (Theorem 4.3). The kernel of
the joint linearized operator with vanishing mixed blocks (hypothesis) is the product of the
Fierz–Pauli kernel and the Maxwell kernel; modulo relabellings and changes of phase origin it is
`ℋ_TT(k) ⊕ ℋ_ph(k) ≃ Sym²₀(ℝ²) × ℋ_ph(k₀)`, of real dimension `2 + 2`. -/
theorem radiative_joint (Y : (Fin 4 → ℝ) →ₗ[ℝ] (Idx 2 → Idx 2 → ℝ) × (Idx 2 → Idx 2 → ℝ))
    (Z : (Idx 2 → Idx 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hY : Y = 0) (hZ : Z = 0) :
    LinearMap.ker (joint (FPop (n := 2) 1) Mop Y Z) = (KerFP 1).prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  refine ⟨by rw [joint_kernel _ _ Y Z hY hZ, ker_FPop, ker_Mop],
    ⟨(ttEquiv₂ one_ne_zero).prodCongr (LinearEquiv.refl ℝ Hph)⟩, ?_⟩
  rw [((ttEquiv₂ one_ne_zero).prodCongr (LinearEquiv.refl ℝ Hph)).finrank_eq]
  exact radiative_content_dim

end QEG.Unification.Joint
