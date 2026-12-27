module

public import QEG.PaperIII.StorageChain
public import QEG.PaperIII.MastersPullback
public import QEG.Unification.CommonModulus

@[expose] public section

/-!
# Paper III, Section 10: polarity, modal readings, storage agreement, stationary graph

* `carrier_polarity` (Thm 10.29, long II Thm 15.3): under `κ ↦ sκ` a pullback and a Schur complement
  of the carrier Hessian scale by `s` and an inverse residue by `s⁻¹` (Paper I `pullback_modulus`,
  `schur_modulus`, `inverse_modulus`); with `μ, Z, ζ ↦ s·`, `c = Z/μ` is fixed,
  `4πK_e = Z²/μ ↦ s·4πK_e` and `𝒢 = c³/(16πζ) ↦ s⁻¹𝒢`.
* `modal_readings` (Thm 10.29, Cor 10.32): `K_e = κ𝒞(S_ph)`, `𝒢 = (κ𝒞(S_E))⁻¹` give `𝒢K_e = 3/5`
  and `κ = 15K_e = 1/(𝒢/9)`.
* `primitive_storage_seed` (Cor 10.30, 10.32): the primitive values with `α` the seed `P.z`.
* `graph_envelope`, `graph_hessian` (Lemma 10.33): first derivative along the stationary graph has no
  `Dq` term; its second variation is the Schur complement.
-/

namespace QEG.PaperIII

open Matrix QEG.PaperI QEG.Unification.Chain

theorem carrier_polarity {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
    {m n : Type*} [Fintype n] [DecidableEq n] (s : ℝ) (hs : s ≠ 0)
    (K : LinearMap.BilinForm ℝ E) (ι : W →ₗ[ℝ] E)
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (μ Z ζ c : ℝ) (hμ : μ ≠ 0) (hζ : ζ ≠ 0) :
    (s • K).compl₁₂ ι ι = s • K.compl₁₂ ι ι ∧
      s • A - (s • B) * (s • D)⁻¹ * (s • C) = s • (A - B * D⁻¹ * C) ∧
      (s • D)⁻¹ = s⁻¹ • D⁻¹ ∧
      (s * Z) / (s * μ) = Z / μ ∧ (s * Z) ^ 2 / (s * μ) = s * (Z ^ 2 / μ) ∧
      c ^ 3 / (16 * Real.pi * (s * ζ)) = s⁻¹ * (c ^ 3 / (16 * Real.pi * ζ)) := by
  refine ⟨QEG.Unification.pullback_modulus s K ι, QEG.Unification.schur_modulus hs A B C D,
    QEG.Unification.inverse_modulus hs D, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp

theorem modal_readings (κ : ℝ) (hκ : κ ≠ 0) :
    let Ke := κ * (1 / 15)
    let G := (κ * (1 / 9))⁻¹
    G * Ke = 3 / 5 ∧ Ke / (1 / 15) = κ ∧ 1 / (1 / 9 * G) = κ := by
  intro Ke G
  refine ⟨?_, ?_, ?_⟩
  · simp only [Ke, G]; field_simp; norm_num
  · simp only [Ke]; field_simp
  · simp only [G]; field_simp

theorem primitive_storage_seed {𝒲 : World} (P : PhaseCarrier 𝒲)
    (h𝒲 : 𝒲.SingleSubstrate) :
    let KZ := Real.sqrt (12 * Real.pi / 5)
    let α := P.z
    let μ0 := Real.pi * α ^ 3
    let Z0 := KZ / α
    let c0 := Z0 / μ0
    let ε0 := μ0 / Z0 ^ 2
    let Ke0 := Z0 ^ 2 / (4 * Real.pi * μ0)
    KZ ^ 2 * ε0 = 1 / (16 * Real.pi * c0) ∧ 3 / 5 * Ke0⁻¹ = KZ ^ 2 * ε0 ∧
      Ke0 / (1 / 15) = 144 * Real.pi * c0 ∧ 1 / (1 / 9 * (KZ ^ 2 * ε0)) = 144 * Real.pi * c0 := by
  intro KZ α
  have hα : α = 1 / (16 * Real.pi * KZ) := alpha_prim_seed P h𝒲
  have hKZ : 0 < KZ := Real.sqrt_pos.2 (by positivity)
  have h := primitive_storage KZ hKZ KZ_sq
  simp only [] at h
  rw [hα]
  exact ⟨h.1.trans (h.2.1.trans h.2.2.1), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Lemma 10.33 (first order): along the stationary graph `q = q(G)` with `D_qΓ = 0`, the derivative of
`Γ_eff(G) = Γ(G, q(G))` is `D_GΓ`; the `Dq` term drops out. -/
theorem graph_envelope {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Γ : E × F → ℝ) (q : E → F) (G₀ : E)
    (L : E × F →L[ℝ] ℝ) (Q : E →L[ℝ] F) (hΓ : HasFDerivAt Γ L (G₀, q G₀))
    (hq : HasFDerivAt q Q G₀) (hstat : L.comp (ContinuousLinearMap.inr ℝ E F) = 0) :
    HasFDerivAt (fun G => Γ (G, q G)) (L.comp (ContinuousLinearMap.inl ℝ E F)) G₀ := by
  have hp : HasFDerivAt (fun G => (G, q G)) ((ContinuousLinearMap.id ℝ E).prod Q) G₀ :=
    (hasFDerivAt_id G₀).prodMk hq
  refine (hΓ.comp G₀ hp).congr_fderiv ?_
  ext v
  have h0 : L (0, Q v) = 0 := by
    have := congrArg (fun T => T (Q v)) hstat; simpa using this
  have hsplit : L (v, Q v) = L (v, 0) + L (0, Q v) := by rw [← map_add]; simp
  show L (v, Q v) = L (v, 0)
  rw [hsplit, h0, add_zero]

/-- Lemma 10.33 (second order): differentiating `D_qΓ = 0` along the graph gives
`K_qG v + K_qq w = 0` for `w = D_Gq v`; then the second variation `v·K_GG v + v·K_Gq w` is the Schur
form `v·(K_GG − K_Gq K_qq⁻¹ K_qG) v`. -/
theorem graph_hessian {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Kgg : Matrix m m ℝ) (Kgq : Matrix m n ℝ) (Kqg : Matrix n m ℝ) (Kqq : Matrix n n ℝ)
    (hK : IsUnit Kqq.det) (v : m → ℝ) (w : n → ℝ) (hw : Kqg *ᵥ v + Kqq *ᵥ w = 0) :
    w = -(Kqq⁻¹ *ᵥ (Kqg *ᵥ v)) ∧
      v ⬝ᵥ Kgg *ᵥ v + v ⬝ᵥ Kgq *ᵥ w = v ⬝ᵥ (Kgg - Kgq * Kqq⁻¹ * Kqg) *ᵥ v := by
  have hw' : w = -(Kqq⁻¹ *ᵥ (Kqg *ᵥ v)) := by
    have h1 : Kqq *ᵥ w = -(Kqg *ᵥ v) := eq_neg_of_add_eq_zero_right hw
    have h2 : Kqq⁻¹ *ᵥ (Kqq *ᵥ w) = w := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hK, one_mulVec]
    rw [← h2, h1, mulVec_neg]
  refine ⟨hw', ?_⟩
  rw [hw', sub_mulVec, dotProduct_sub, mulVec_neg, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec]
  ring

end QEG.PaperIII
