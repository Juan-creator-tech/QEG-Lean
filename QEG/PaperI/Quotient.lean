module

public import QEG.PaperI.JointSelection
public import QEG.Derived
public import QEG.FPGeneral

/-!
# Paper I, §4–§5: provenance of the tensor pole and the physical quotient

* Theorem «General-dimensional provenance of the tensor pole»: `tensor_pole_provenance`. The seed
  is the Fierz–Pauli form (`lgen_eq_LFP`, the unique invariant form of `symbol_fierz_pauli`);
  its on-shell solutions at a null covector are the kernel of its Euler symbol
  (`stationary_iff_euler`); modulo relabelling this kernel is `Sym²₀(W_⊥)` (`tt_quotient`), of
  dimension `C(n+1, 2) − 1`; an invertible dressing leaves the kernel unchanged.
* Theorem «Physical quotient of the homogeneous carrier»: `gauge_injective`,
  `kernel_parametrization` (every on-shell `h` is uniquely `embed s + gauge ξ`),
  `physical_quotient_count` (at `d = 3`: `10 = 4 + 4 + 2`, constraint rank four,
  `dim H_phys = 2`).
-/

@[expose] public section

namespace QEG.PaperI

open QEG.TT QEG.FPGeneral

/-- **Relabellings are injective at a nonzero null covector.** -/
theorem gauge_injective {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) {ξ : Idx n → ℝ}
    (h : ∀ μ ν, gauge κ ξ μ ν = 0) : ξ = 0 := by
  have hp : ξ (.inl 0) = 0 := by
    have := h (.inl 0) (.inl 0); simp [TT.gauge, kl] at this
    rcases this with h1 | h1
    · exact absurd h1 hκ
    · exact h1
  funext μ
  rcases μ with a | A
  · fin_cases a
    · exact hp
    · have := h (.inl 0) (.inl 1); simp [TT.gauge, kl] at this
      rcases this with h1 | h1
      · exact absurd h1 hκ
      · exact h1
  · have := h (.inl 0) (.inr A); simp [TT.gauge, kl] at this
    rcases this with h1 | h1
    · exact absurd h1 hκ
    · exact h1

/-- **Theorem «General-dimensional provenance of the tensor pole».** -/
theorem tensor_pole_provenance {n : ℕ} (hn : 0 < n) (κ : ℝ) (hκ : κ ≠ 0) :
    (∀ h : Idx n → Idx n → ℝ, Symm h →
        Lgen (M := Gm n) ![-1, 2, -2, 1] (kl κ) (Matrix.of h) = LFP κ h) ∧
    (∀ h : Idx n → Idx n → ℝ, Symm h →
        ((∀ δ, Symm δ → pol κ h δ = 0) ↔ ∀ μ ν, E κ h μ ν = 0)) ∧
    (∀ h : Idx n → Idx n → ℝ, Symm h → (∀ μ ν, E κ h μ ν = 0) →
        (∀ A B, h (.inr A) (.inr B) = h (.inr B) (.inr A)) ∧ ∑ A, h (.inr A) (.inr A) = 0) ∧
    (∀ s : Fin n → Fin n → ℝ, (∀ A B, s A B = s B A) → ∑ A, s A A = 0 →
        Symm (embed s) ∧ (∀ μ ν, E κ (embed s) μ ν = 0) ∧ ∀ A B, embed s (.inr A) (.inr B) = s A B) ∧
    (∀ h h' : Idx n → Idx n → ℝ, Symm h → Symm h' → (∀ μ ν, E κ h μ ν = 0) →
        (∀ μ ν, E κ h' μ ν = 0) → (∀ A B, h (.inr A) (.inr B) = h' (.inr A) (.inr B)) →
        ∃ ξ, ∀ μ ν, h μ ν - h' μ ν = gauge κ ξ μ ν) ∧
    Module.finrank ℝ (LinearMap.ker (traceQ n)) = (n + 1).choose 2 - 1 :=
  ⟨fun h hs => lgen_eq_LFP κ h hs, fun h hs => stationary_iff_euler hn κ hκ h hs,
    (tt_quotient hn κ hκ).1, (tt_quotient hn κ hκ).2.1, (tt_quotient hn κ hκ).2.2,
    finrank_traceless hn⟩

/-- **Dressing invariance**: an invertible dressing of the Euler symbol has the same kernel. -/
theorem dressing_kernel {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z] (Eop : X →ₗ[ℝ] Y) (F : Y →ₗ[ℝ] Z)
    (hF : Function.Injective F) : LinearMap.ker (F ∘ₗ Eop) = LinearMap.ker Eop :=
  kernel_comp_injective Eop F hF

/-- **The on-shell kernel is parametrized by a relabelling and a TT tensor, uniquely.** Every
symmetric `h` with `E h = 0` is `embed s + gauge ξ` with `s = h_{AB}` symmetric traceless, and the
pair `(ξ, s)` is unique. -/
theorem kernel_parametrization {n : ℕ} (hn : 0 < n) {κ : ℝ} (hκ : κ ≠ 0)
    (h : Idx n → Idx n → ℝ) (hs : Symm h) (hE : ∀ μ ν, E κ h μ ν = 0) :
    (∃ ξ : Idx n → ℝ, ∀ μ ν, h μ ν = embed (fun A B => h (.inr A) (.inr B)) μ ν + gauge κ ξ μ ν) ∧
    ∀ (ξ ξ' : Idx n → ℝ) (s s' : Fin n → Fin n → ℝ),
      (∀ μ ν, embed s μ ν + gauge κ ξ μ ν = embed s' μ ν + gauge κ ξ' μ ν) → s = s' ∧ ξ = ξ' := by
  obtain ⟨h1, h2, -⟩ := (euler_kernel_iff hn κ hκ h hs).mp hE
  refine ⟨?_, fun ξ ξ' s s' heq => ?_⟩
  · obtain ⟨ξ, hξ⟩ := kernel_mod_gauge κ hκ h hs h1 h2
    refine ⟨ξ, fun μ ν => ?_⟩
    have := hξ μ ν
    have ht : ttPart h μ ν = embed (fun A B => h (.inr A) (.inr B)) μ ν := by
      rcases μ with a | A <;> rcases ν with b | B <;> rfl
    linarith
  · have hss : s = s' := by
      funext A B
      have := heq (.inr A) (.inr B)
      simpa [embed, TT.gauge, kl] using this
    refine ⟨hss, ?_⟩
    subst hss
    have hz : ξ - ξ' = 0 := gauge_injective hκ fun μ ν => by
      have := heq μ ν
      simp only [TT.gauge, Pi.sub_apply] at this ⊢
      linarith
    exact sub_eq_zero.mp hz

/-- **The Noether identity at characteristic momentum**: `k^μ E_{μν}(h) = 0` for every `h`; the
longitudinal equation is dependent. -/
theorem noether_null {n : ℕ} (κ : ℝ) (h : Idx n → Idx n → ℝ) (ν : Idx n) :
    ∑ ρ, ku κ ρ * E κ h ρ ν = 0 := by
  rcases ν with b | B
  · fin_cases b
    · simp [E, ku, kl, G, Fintype.sum_sum_type, Fin.sum_univ_two]
      right; ring
    · simp [E, ku, kl, G, Fintype.sum_sum_type, Fin.sum_univ_two]
  · simp [E, ku, kl, G, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Symmetric tensors. -/
def symSub (n : ℕ) : Submodule ℝ (Idx n → Idx n → ℝ) where
  carrier := {h | Symm h}
  add_mem' := fun ha hb μ ν => by simp [ha μ ν, hb μ ν]
  zero_mem' := fun μ ν => rfl
  smul_mem' := fun c h hh μ ν => by simp [hh μ ν]

/-- The Euler symbol as a linear map on symmetric tensors. -/
noncomputable def eulerL {n : ℕ} (κ : ℝ) : symSub n →ₗ[ℝ] (Idx n → Idx n → ℝ) where
  toFun h := E κ h.1
  map_add' a b := by
    funext μ ν
    simp only [E, tr, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    funext μ ν
    simp only [E, tr, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    have e1 : ∀ x y : ℝ, x * (c * y) = c * (x * y) := fun x y => by ring
    simp only [e1, ← Finset.mul_sum]
    ring

/-- The constraint components: `h_{−−}`, `h_{−A}`, `Σ_A h_{AA}`. -/
noncomputable def constraintL {n : ℕ} : symSub n →ₗ[ℝ] (Option (Option (Fin n)) → ℝ) where
  toFun h := fun o => match o with
    | none => h.1 (.inl 1) (.inl 1)
    | some none => ∑ A, h.1 (.inr A) (.inr A)
    | some (some A) => h.1 (.inl 1) (.inr A)
  map_add' a b := by funext o; rcases o with _ | _ | A <;> simp [Finset.sum_add_distrib]
  map_smul' c a := by funext o; rcases o with _ | _ | A <;> simp [Finset.mul_sum]

theorem constraintL_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (constraintL (n := n)) := by
  intro v
  classical
  -- a symmetric tensor with prescribed constraint components
  let A₀ : Fin n := ⟨0, hn⟩
  let h : Idx n → Idx n → ℝ := fun μ ν => match μ, ν with
    | .inl 1, .inl 1 => v none
    | .inl 1, .inr A => v (some (some A))
    | .inr A, .inl 1 => v (some (some A))
    | .inr A, .inr B => if A = A₀ ∧ B = A₀ then v (some none) else 0
    | _, _ => 0
  have hs : Symm h := by
    intro μ ν
    rcases μ with a | A <;> rcases ν with b | B
    · fin_cases a <;> fin_cases b <;> rfl
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
    · simp only [h]; by_cases h1 : A = A₀ <;> by_cases h2 : B = A₀ <;> simp [h1, h2]
  refine ⟨⟨h, hs⟩, ?_⟩
  funext o
  rcases o with _ | _ | A
  · rfl
  · simp [constraintL, h, Finset.sum_ite_eq']
  · rfl

/-- **The rank of the Euler restriction at characteristic momentum is `n + 2`** (four at `d = 3`):
its kernel is cut out by the Hamiltonian constraint `h_{−−}`, the `n` transverse momentum constraints
`h_{−A}` and the transverse trace `Σ h_{AA}` (`euler_kernel_iff`), which are independent. -/
theorem euler_rank {n : ℕ} (hn : 0 < n) {κ : ℝ} (hκ : κ ≠ 0) :
    Module.finrank ℝ (LinearMap.range (eulerL (n := n) κ)) = n + 2 := by
  have hker : LinearMap.ker (eulerL (n := n) κ) = LinearMap.ker (constraintL (n := n)) := by
    ext h
    simp only [LinearMap.mem_ker]
    constructor
    · intro hE
      have hE' : ∀ μ ν, E κ h.1 μ ν = 0 := fun μ ν => congrFun (congrFun hE μ) ν
      obtain ⟨h1, h2, h3⟩ := (euler_kernel_iff hn κ hκ h.1 h.2).mp hE'
      funext o; rcases o with _ | _ | A
      · exact h1
      · exact h3
      · exact h2 A
    · intro hC
      have e1 : h.1 (.inl 1) (.inl 1) = 0 := congrFun hC none
      have e2 : ∀ A, h.1 (.inl 1) (.inr A) = 0 := fun A => congrFun hC (some (some A))
      have e3 : ∑ A, h.1 (.inr A) (.inr A) = 0 := congrFun hC (some none)
      funext μ ν
      exact (euler_kernel_iff hn κ hκ h.1 h.2).mpr ⟨e1, e2, e3⟩ μ ν
  have r1 := LinearMap.finrank_range_add_finrank_ker (eulerL (n := n) κ)
  have r2 := LinearMap.finrank_range_add_finrank_ker (constraintL (n := n))
  rw [hker] at r1
  have hrange : Module.finrank ℝ (LinearMap.range (constraintL (n := n))) = n + 2 := by
    rw [LinearMap.range_eq_top.mpr (constraintL_surjective hn), finrank_top]
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_option]
  omega

/-- The relabelling map `𝒟_k ξ = k ⊗ ξ + ξ ⊗ k` as a linear map into symmetric tensors. -/
noncomputable def gaugeL {n : ℕ} (κ : ℝ) : (Idx n → ℝ) →ₗ[ℝ] symSub n where
  toFun ξ := ⟨gauge κ ξ, gauge_symm κ ξ⟩
  map_add' a b := by ext μ ν; simp [TT.gauge]; ring
  map_smul' c a := by ext μ ν; simp [TT.gauge]; ring

/-- **Theorem «Relabelling quotient at a characteristic covector».** The relabelling map is
injective of rank `D = n + 2`, and a symmetric tensor is a relabelling exactly when its components
without a `+` index vanish: `h₋₋` (the invariant `Ξ`), `h₋A` (the invariants `A^cmp`) and `h_AB`
(the invariants `τ`, `t^TT`). These are therefore a complete set of invariants on the quotient. -/
theorem relabelling_quotient {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) :
    Function.Injective (gaugeL (n := n) κ) ∧
      Module.finrank ℝ (LinearMap.range (gaugeL (n := n) κ)) = n + 2 ∧
      ∀ h : symSub n, h ∈ LinearMap.range (gaugeL (n := n) κ) ↔
        h.1 (.inl 1) (.inl 1) = 0 ∧ (∀ A, h.1 (.inl 1) (.inr A) = 0) ∧
          ∀ A B, h.1 (.inr A) (.inr B) = 0 := by
  have hinj : Function.Injective (gaugeL (n := n) κ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    exact gauge_injective hκ fun μ ν => by
      have := congrArg (fun h : symSub n => h.1 μ ν) hξ
      simpa [gaugeL] using this
  refine ⟨hinj, ?_, fun h => ⟨?_, ?_⟩⟩
  · rw [LinearMap.finrank_range_of_inj hinj]
    simp [Module.finrank_fintype_fun_eq_card, Idx]; ring
  · rintro ⟨ξ, rfl⟩
    refine ⟨by simp [gaugeL, TT.gauge, kl], fun A => by simp [gaugeL, TT.gauge, kl],
      fun A B => by simp [gaugeL, TT.gauge, kl]⟩
  · rintro ⟨h1, h2, h3⟩
    -- `ξ_+ = h₊₋ / κ`, `ξ_− = h₊₊ / (2κ)`... read off the `+` components
    refine ⟨fun μ => match μ with
      | .inl 0 => h.1 (.inl 0) (.inl 0) / (2 * κ)
      | .inl 1 => h.1 (.inl 0) (.inl 1) / κ
      | .inr A => h.1 (.inl 0) (.inr A) / κ, ?_⟩
    have hs := h.2
    ext μ ν
    simp only [gaugeL, LinearMap.coe_mk, AddHom.coe_mk, TT.gauge]
    rcases μ with a | A <;> rcases ν with b | B
    · fin_cases a <;> fin_cases b <;> simp [kl]
      · field_simp; ring
      · field_simp
      · field_simp; exact (hs (.inl 1) (.inl 0)).symm
      · exact h1.symm
    · fin_cases a <;> simp [kl]
      · field_simp
      · exact (h2 B).symm
    · fin_cases b <;> simp [kl]
      · field_simp; exact (hs (.inr A) (.inl 0)).symm
      · rw [hs (.inr A) (.inl 1)]; exact (h2 A).symm
    · simp [kl]; exact (h3 A B).symm

/-- Symmetric tensors on the transverse space. -/
def symW (n : ℕ) : Submodule ℝ (Fin n → Fin n → ℝ) where
  carrier := {t | ∀ A B, t A B = t B A}
  add_mem' := fun ha hb A B => by simp [ha A B, hb A B]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c t ht A B => by simp [ht A B]

/-- The complete invariants of the relabelling quotient: `Ξ ∝ h₋₋`, `A^cmp ∝ h₋A` and the
transverse block `h_AB` (carrying `τ` and `t^TT`). -/
noncomputable def invL (n : ℕ) : symSub n →ₗ[ℝ] ℝ × (Fin n → ℝ) × symW n where
  toFun h := (h.1 (.inl 1) (.inl 1), fun A => h.1 (.inl 1) (.inr A),
    ⟨fun A B => h.1 (.inr A) (.inr B), fun A B => h.2 (.inr A) (.inr B)⟩)
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

theorem invL_surjective (n : ℕ) : Function.Surjective (invL n) := by
  rintro ⟨x, y, t⟩
  refine ⟨⟨fun μ ν => match μ, ν with
      | .inl 1, .inl 1 => x
      | .inl 1, .inr A => y A
      | .inr A, .inl 1 => y A
      | .inr A, .inr B => t.1 A B
      | _, _ => 0, ?_⟩, ?_⟩
  · intro μ ν
    rcases μ with a | A <;> rcases ν with b | B
    · fin_cases a <;> fin_cases b <;> rfl
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
    · exact t.2 A B
  · rfl

/-- **Theorem «Relabelling quotient», the isomorphism of the quotient**: the invariants
`(Ξ, A^cmp, h_⊥)` identify `Sym²/im 𝒟_k` with `ℝ ⊕ W_⊥* ⊕ Sym²(W_⊥*)`, i.e.
`span{Ξ} ⊕ W_⊥* ⊕ (span{τ} ⊕ Sym²₀(W_⊥*))`. -/
noncomputable def relabellingQuotientEquiv {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) :
    (symSub n ⧸ LinearMap.range (gaugeL (n := n) κ)) ≃ₗ[ℝ] ℝ × (Fin n → ℝ) × symW n :=
  (Submodule.quotEquivOfEq _ _ (by
    ext h
    rw [(relabelling_quotient (n := n) hκ).2.2 h, LinearMap.mem_ker]
    simp only [invL, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, funext h2, Subtype.ext (funext fun A => funext fun B => h3 A B)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun A => congrFun h2 A,
        fun A B => congrFun (congrFun (congrArg Subtype.val h3) A) B⟩)).trans
    ((invL n).quotKerEquivOfSurjective (invL_surjective n))

/-- **Theorem «Physical quotient of the homogeneous carrier», the count at `d = 3`.** With two
transverse directions: the on-shell space has `4` relabelling directions and the `2` TT
amplitudes, so the Euler restriction has rank `10 − 6 = 4` on the ten-dimensional
`Sym²(T*M)`, the complement of the TT block is `4 + 4`, and `dim H_phys = 2`. -/
theorem physical_quotient_count :
    Fintype.card (Idx 2) = 4 ∧ (4 * 5) / 2 = 10 ∧
    Module.finrank ℝ (LinearMap.ker (traceQ 2)) = 2 ∧ 10 - (4 + 2) = 4 ∧ 10 - 2 = 4 + 4 := by
  refine ⟨by simp, by norm_num, ?_, by norm_num, by norm_num⟩
  rw [finrank_traceless (by norm_num)]; decide

end QEG.PaperI

namespace QEG.PaperI

open QEG.FPGeneral Matrix

/-- The carrier metric in the adapted static frame `(u, n, e₂, e₃)`, signature `(+,−,−,−)`. -/
def etaStatic : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- A symmetric perturbation in the chart `b = ψ = 0`. -/
def hStatic (φ B₂ B₃ E₂ E₃ h₂₂ h₂₃ h₃₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![φ, 0, B₂, B₃; 0, 0, E₂, E₃; B₂, E₂, h₂₂, h₂₃; B₃, E₃, h₂₃, h₃₃]

/-- **The static Fierz–Pauli block** (Proposition «Universal infrared static Green tail», (ii)).
At the static covector `k = (0, κ, 0, 0)` and in the chart `b = ψ = 0`, the Fierz–Pauli seed is
`κ² (−2|B|² + 2φτ − τ²/2 + Σ (t^TT)²)` with `τ = h₂₂ + h₃₃` and
`Σ (t^TT)² = (h₂₂ − h₃₃)²/2 + 2h₂₃²`: relative to the TT stiffness `−½Σ(t^TT)²` the scalar block is
`¼τ² − τφ`, the action `staticAction` of the scalar sector. -/
theorem static_FP_block (κ φ B₂ B₃ E₂ E₃ h₂₂ h₂₃ h₃₃ : ℝ) :
    Lgen (M := etaStatic) ![-1, 2, -2, 1] ![0, κ, 0, 0] (hStatic φ B₂ B₃ E₂ E₃ h₂₂ h₂₃ h₃₃) =
      κ ^ 2 * (-2 * (B₂ ^ 2 + B₃ ^ 2) + 2 * φ * (h₂₂ + h₃₃) - (h₂₂ + h₃₃) ^ 2 / 2 +
        ((h₂₂ - h₃₃) ^ 2 / 2 + 2 * h₂₃ ^ 2)) := by
  simp [Lgen, I1, I2, I3, I4, k2, etaStatic, hStatic, Matrix.mulVec, dotProduct, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
  ring

/-- **The static scalar sector in the normalization of the TT stiffness.** With the TT stiffness
`z|k|²` the scalar block is `z|k|²(¼τ² − τφ)`: `staticAction` is `−z/2` times the seed's scalar
part plus the source pairing, and its stationary point is the response
`τ = J^{uu}/(z|k|²)`, `φ = (J^{uu} + J_⊥)/(2z|k|²)` (`QEG.Tail.static_response`). -/
theorem static_scalar_from_seed (z κ φ τ J JT : ℝ) :
    QEG.Tail.staticAction z (κ ^ 2) J JT τ φ =
      -(z / 2) * (κ ^ 2 * (2 * φ * τ - τ ^ 2 / 2)) + J * φ + (1 / 2) * JT * τ := by
  simp only [QEG.Tail.staticAction]; ring

/-- **The field equations of the static scalar sector.** The derivatives of `staticAction` in `φ`
and in `τ` are `J − z|k|²τ` and `z|k|²(τ/2 − φ) + J_⊥/2`; with `|k|² ↦ −Δ` paired against a test
function these are the weak equations `z∫τΔf + ∫J^{uu}f = 0` and
`−½z∫τΔf + z∫φΔf + ½∫J_⊥f = 0` of `universal_green_tail_EL`. -/
theorem static_field_equations (z κ J JT τ φ : ℝ) :
    HasDerivAt (fun φ' => QEG.Tail.staticAction z (κ ^ 2) J JT τ φ') (J - z * κ ^ 2 * τ) φ ∧
      HasDerivAt (fun τ' => QEG.Tail.staticAction z (κ ^ 2) J JT τ' φ)
        (z * κ ^ 2 * (τ / 2 - φ) + JT / 2) τ := by
  constructor
  · have := (((hasDerivAt_id φ).const_mul τ).const_sub (τ ^ 2 / 4)).const_mul (z * κ ^ 2)
      |>.add ((hasDerivAt_id φ).const_mul J) |>.add_const ((1 / 2) * JT * τ)
    convert this using 1
    · funext φ'; simp [QEG.Tail.staticAction]
    · simp; ring
  · have h1 := (((hasDerivAt_pow 2 τ).div_const 4).sub ((hasDerivAt_id τ).mul_const φ)).const_mul
      (z * κ ^ 2)
    have := (h1.add_const (J * φ)).add ((hasDerivAt_id τ).const_mul ((1 / 2) * JT))
    convert this using 1
    · funext τ'; simp [QEG.Tail.staticAction]
    · simp; ring

end QEG.PaperI
