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

/-- Lemma 10.33 (second order, complete): the full second variation of `Γ_eff` along the graph is
`v·K_GG v + 2 v·K_Gq w + w·K_qq w` (the term `D_qΓ·D²q` vanishes on the graph); with `K_Gq = K_qGᵀ` and
`K_qG v + K_qq w = 0` it equals the Schur form. -/
theorem graph_hessian_full {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Kgg : Matrix m m ℝ) (Kqg : Matrix n m ℝ) (Kqq : Matrix n n ℝ)
    (hK : IsUnit Kqq.det) (v : m → ℝ) (w : n → ℝ) (hw : Kqg *ᵥ v + Kqq *ᵥ w = 0) :
    v ⬝ᵥ Kgg *ᵥ v + 2 * (v ⬝ᵥ Kqgᵀ *ᵥ w) + w ⬝ᵥ Kqq *ᵥ w =
      v ⬝ᵥ (Kgg - Kqgᵀ * Kqq⁻¹ * Kqg) *ᵥ v := by
  have hsym : v ⬝ᵥ Kqgᵀ *ᵥ w = w ⬝ᵥ Kqg *ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hz : w ⬝ᵥ Kqg *ᵥ v + w ⬝ᵥ Kqq *ᵥ w = 0 := by
    rw [← dotProduct_add, hw, dotProduct_zero]
  have h := (graph_hessian Kgg Kqgᵀ Kqg Kqq hK v w hw).2
  rw [← h]; linarith [hsym, hz]

/-- Lemma 10.34 (record embedding): adding the record `a t` of the returned datum to the configuration
record `r₀` changes the Gram by the cross term `2a⟨r₀,t⟩` and the new Gram `a²‖t‖²`. -/
theorem record_addition {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (r₀ t : V) (a : ℝ) :
    ‖r₀ + a • t‖ ^ 2 - ‖r₀‖ ^ 2 = 2 * a * inner ℝ r₀ t + a ^ 2 * ‖t‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

/-- Lemma 10.34 (b): a term of `U(1)` weight one, `cos θ · u + sin θ · v`, has zero invariant part
(zero average over the return group). -/
theorem weight_one_average (u v : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ * u + Real.sin θ * v) = 0 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_cos, integral_sin]
  · simp
  · exact (Real.continuous_cos.mul continuous_const).intervalIntegrable _ _
  · exact (Real.continuous_sin.mul continuous_const).intervalIntegrable _ _

/-- Lemma 10.34 (e): a return that rotates the configuration record, `U(a) = 1 + aA − ½a²AᵀA` with
`Aᵀ = −A`, changes the Gram neither at order `a` nor at order `a²`: the weight-zero term cancels the
Gram of the first variation. -/
theorem rotation_no_gram {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : Aᵀ = -A) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 ∧ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) + 2 * (x ⬝ᵥ ((-(1 / 2 : ℝ)) • (Aᵀ * A) *ᵥ x)) = 0 := by
  have hT : x ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) ⬝ᵥ x := dotProduct_comm _ _
  have h1 : (A *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (Aᵀ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have h0 : x ⬝ᵥ (A *ᵥ x) = 0 := by
    have h3 := h1
    rw [hA, Matrix.neg_mulVec, dotProduct_neg] at h3
    linarith [hT, h3]
  refine ⟨h0, ?_⟩
  have h2 : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [dotProduct_smul, h2, smul_eq_mul]; ring

/-- Lemma 10.34: on the TT block `L_P S = PS + SP = 2S`, so the record Gram is `α²‖L_P S‖² = 4α²‖S‖²`. -/
theorem tt_record_gram {n : Type*} [Fintype n] (P S : Matrix n n ℝ) (hPS : P * S = S) (hSP : S * P = S)
    (α : ℝ) :
    P * S + S * P = 2 • S ∧
      α ^ 2 * (∑ i, ∑ j, ((P * S + S * P) i j) ^ 2) = 4 * α ^ 2 * ∑ i, ∑ j, (S i j) ^ 2 := by
  have h : P * S + S * P = 2 • S := by rw [hPS, hSP, two_smul]
  refine ⟨h, ?_⟩
  rw [h]
  have e : ∀ i j, ((2 • S) i j) ^ 2 = 4 * (S i j) ^ 2 := by
    intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [e, ← Finset.mul_sum]; ring

/-- Lemma 10.39: with `𝒢⁽⁰⁾ = 1/(16πc⁽⁰⁾)` from the seed (Cor 10.30), the Einstein–Hilbert readout
`ζ = c³/(16π𝒢)` gives `ζ⁽⁰⁾ = (c⁽⁰⁾)⁴`. -/
theorem primitive_metric_seed {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate) :
    let KZ := Real.sqrt (12 * Real.pi / 5)
    let α := P.z
    let μ0 := Real.pi * α ^ 3
    let Z0 := KZ / α
    let c0 := Z0 / μ0
    let G0 := KZ ^ 2 * (μ0 / Z0 ^ 2)
    c0 ^ 3 / (16 * Real.pi * G0) = c0 ^ 4 := by
  intro KZ α μ0 Z0 c0 G0
  have hG : G0 = 1 / (16 * Real.pi * c0) := (primitive_storage_seed P h𝒲).1
  have hα : α = 1 / (16 * Real.pi * KZ) := alpha_prim_seed P h𝒲
  have hKZ : 0 < KZ := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < c0 := by
    simp only [c0, Z0, μ0]; rw [hα]; positivity
  rw [hG]; exact (primitive_metric_coefficient c0 hc).1

section RecordAverage
open MeasureTheory

/-- Prop S18.3: the direction average of the record block, `⟨|Sn|²⟩ = |S|²/3`. -/
theorem record_average {μ : Measure (Fin 3 → ℝ)} (hμ : IsotropicDirections μ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ∫ n, ∑ i, (∑ j, S i j * n j) ^ 2 ∂μ = (∑ i, ∑ j, S i j ^ 2) / 3 := by
  have hint : ∀ j k, Integrable (fun n : Fin 3 → ℝ => n j * n k) μ := by
    intro j k
    have := mono_integrable hμ (ind j + ind k)
    convert this using 1; funext n; simp only [mono_add, mono_ind]
  have hexp : (fun n : Fin 3 → ℝ => ∑ i, (∑ j, S i j * n j) ^ 2) =
      fun n => ∑ i, ∑ j, ∑ k, S i j * S i k * (n j * n k) := by
    funext n; apply Finset.sum_congr rfl; intro i _
    rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hexp, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun k _ => (hint j k).const_mul _)))]
  have hi : ∀ i, ∫ n, ∑ j, ∑ k, S i j * S i k * (n j * n k) ∂μ = (∑ j, S i j ^ 2) / 3 := by
    intro i
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => (hint j k).const_mul _))]
    have hj : ∀ j, ∫ n, ∑ k, S i j * S i k * (n j * n k) ∂μ = S i j ^ 2 / 3 := by
      intro j
      rw [integral_finsetSum _ (fun k _ => (hint j k).const_mul _)]
      simp only [integral_const_mul, second_moment_tensor hμ]
      simp [Fin.sum_univ_three]; fin_cases j <;> simp <;> ring
    rw [Finset.sum_congr rfl (fun j _ => hj j), ← Finset.sum_div]
  rw [Finset.sum_congr rfl (fun i _ => hi i), ← Finset.sum_div]

/-- Prop S18.3: the isotropic average of `4|PSn|² + 3σ²`, with `|PSn|² = |Sn|² − σ²`, is
`(4/3)|S|² − ⟨S,𝒜S⟩`. -/
theorem contact_certificate_average (R C N : ℝ) (hR : R = N / 3) :
    4 * (R - C) + 3 * C = 4 / 3 * N - C := by rw [hR]; ring

end RecordAverage

end QEG.PaperIII
