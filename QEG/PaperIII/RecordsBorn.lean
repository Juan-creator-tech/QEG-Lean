module

public import QEG.PaperIII.ClosureAssembly

/-!
# Paper III, §5, §7, §8 and §9: resolved records, the prepared record quotient, the dressed
damping, the master factorization and the record measure

* `conj_hom`, `conj_orthogonal`, `conj_selfAdjoint`, `conj_prepared` (Prop. 5.2): conjugation by a
  unitary `U` preserves sums, products, the unit, orthogonality and self-adjointness, and fixes
  the prepared projector `P_ψ` when `Uψ = e^{iθ}ψ`; `stabilizer_transitive`: the stabilizer of
  `ψ` acts transitively on rank-one records of equal prepared overlap.
* `record_frame_independent`, `spectral_plus_one` (Lemma 5.3): merging the complement of `P` in
  any finite resolution gives `A_P = 2P - I`, whose `+1` eigenvectors are the fixed vectors of `P`.
* `prepared_record_laws` (Lemma 5.4): a positive normalized scalarization of the prepared record
  quotient satisfies `0 ≤ p ≤ 1`, `Pψ = 0 ⇒ p(P) = 0` and `Pψ = ψ ⇒ p(P) = 1`.
* `born_extension`, `born_existence` (Thm. 5.5, all steps except Gleason's theorem in dimension
  three): the rank-one Born value extends to `p(P) = ⟨ψ, Pψ⟩` by one orthogonal split, and
  `⟨ψ, Pψ⟩` is a positive normalized scalarization invariant under the prepared stabilizer.
* `exported_record` (Cor. 5.7): an operator commuting with the record projector of a disjoint
  region has zero matrix element between record and no-record states; `K ⊗ 1` commutes with
  `1 ⊗ P_E`.
* `homogeneous_coefficient` (Thm. 7.16): a coefficient invariant under all translations is
  constant (the quartic extension itself is `PaperII/Quartic`).
* `dressed_damping` (Cor. 7.23): the local update `1 - α/n` composes to `e^{-α}`, whose decay
  rate per traversal is `α`.
* `schur_scaling`, `completed_core_ratios` (Thm. 8.11): `S(kM) = kS(M)`; `F̂_μ/F_μ = 1 - (15/16)α²`,
  `F̂_Z²/F_Z² = (1 - d_Zα²)²`, and the completed and core factors share their first derivatives.
* `invariant_counting_form`, `record_entropy` (Lemma 9.5): the invariant one-form on the
  multiplicative group with unit tangent at `1` is `dΩ/Ω`, its primitive vanishing at `1` is
  `log Ω`, the ratio `Ω_R` is independent of the normalization of the invariant measure and
  `≥ 1`, and `Ω ↦ Ω^a` with `a ≠ 1` changes the record measure.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap InnerProductSpace

namespace QEG.PaperIII

/-! ## Prop. 5.2: the prepared-ray stabilizer -/

section Stabilizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Conjugation `Ad_U(A) = U A U⁻¹` by a unitary. -/
noncomputable def conjU (U : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  (U : E →L[ℂ] E) ∘L A ∘L (U.symm : E →L[ℂ] E)

theorem conjU_apply (U : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E) (x : E) :
    conjU U A x = U (A (U.symm x)) := rfl

theorem conj_hom (U : E ≃ₗᵢ[ℂ] E) (A B : E →L[ℂ] E) :
    conjU U (A + B) = conjU U A + conjU U B ∧ conjU U (A * B) = conjU U A * conjU U B ∧
      conjU U 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp [conjU_apply, mul_def]

theorem conj_orthogonal (U : E ≃ₗᵢ[ℂ] E) (P Q : E →L[ℂ] E) (h : P * Q = 0) :
    conjU U P * conjU U Q = 0 := by
  rw [← (conj_hom U P Q).2.1, h]; ext x; simp [conjU_apply]

theorem conj_selfAdjoint (U : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E)
    (hA : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) :
    ∀ x y, inner ℂ (conjU U A x) y = inner ℂ x (conjU U A y) := by
  intro x y
  rw [conjU_apply, conjU_apply]
  conv_lhs => rw [← U.apply_symm_apply y]
  rw [U.inner_map_map, hA]
  conv_lhs => rw [← U.inner_map_map]
  rw [U.apply_symm_apply]

/-- `Ad_U` fixes the prepared projector when `Uψ = e^{iθ}ψ`. -/
theorem conj_prepared (U : E ≃ₗᵢ[ℂ] E) (ψ : E) (c : ℂ) (hc : ‖c‖ = 1) (hU : U ψ = c • ψ) :
    conjU U (rankOne ℂ ψ ψ) = rankOne ℂ ψ ψ := by
  ext x
  have h1 : inner ℂ ψ (U.symm x) = inner ℂ (U ψ) x := by
    rw [← U.inner_map_map, U.apply_symm_apply]
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [conjU_apply, rankOne_apply, rankOne_apply, map_smul, h1, hU, inner_smul_left, smul_smul]
  congr 1
  linear_combination (inner ℂ ψ x) * hcc

end Stabilizer

section Transitive

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem conj_phase (U : E ≃ₗᵢ[ℂ] E) (φ₁ φ₂ : E) (c : ℂ) (hc : ‖c‖ = 1) (hU : U φ₁ = c • φ₂) :
    conjU U (rankOne ℂ φ₁ φ₁) = rankOne ℂ φ₂ φ₂ := by
  ext x
  have h1 : inner ℂ φ₁ (U.symm x) = inner ℂ (U φ₁) x := by
    rw [← U.inner_map_map, U.apply_symm_apply]
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [conjU_apply, rankOne_apply, rankOne_apply, map_smul, h1, hU, inner_smul_left, smul_smul]
  congr 1
  linear_combination (inner ℂ φ₂ x) * hcc

/-- An orthonormal pair `(ψ, η₁)` can be sent to `(ψ, η₂)` by a unitary. -/
theorem pair_unitary (ψ η₁ η₂ : E) (hψ : ‖ψ‖ = 1) (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (o₁ : inner ℂ ψ η₁ = 0) (o₂ : inner ℂ ψ η₂ = 0) :
    ∃ U : E ≃ₗᵢ[ℂ] E, U ψ = ψ ∧ U η₁ = η₂ := by
  have o₁' : inner ℂ η₁ ψ = 0 := by rw [← inner_conj_symm, o₁, map_zero]
  have hli : LinearIndependent ℂ ![ψ, η₁] := by
    apply Orthonormal.linearIndependent
    rw [orthonormal_iff_ite]
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [o₁, o₁', inner_self_eq_norm_sq_to_K, hψ, h₁]
  have hd : 2 ≤ finrank ℂ E := by simpa using hli.fintype_card_le_finrank
  set d := finrank ℂ E
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let s : Set (Fin d) := {i0, i1}
  have build : ∀ η : E, ‖η‖ = 1 → inner ℂ ψ η = 0 →
      ∃ b : OrthonormalBasis (Fin d) ℂ E, b i0 = ψ ∧ b i1 = η := by
    intro η hη o
    have o' : inner ℂ η ψ = 0 := by rw [← inner_conj_symm, o, map_zero]
    let v : Fin d → E := fun j => if j = i0 then ψ else η
    have hv : Orthonormal ℂ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [v, Set.domRestrict, hne, hne.symm, o, o', inner_self_eq_norm_sq_to_K, hψ, hη]
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [d])
    refine ⟨b, ?_, ?_⟩
    · rw [hb i0 (by simp [s])]; simp [v]
    · rw [hb i1 (by simp [s])]; simp [v, hne.symm]
  obtain ⟨b₁, hb₁0, hb₁1⟩ := build η₁ h₁ o₁
  obtain ⟨b₂, hb₂0, hb₂1⟩ := build η₂ h₂ o₂
  refine ⟨b₁.repr.trans b₂.repr.symm, ?_, ?_⟩
  · calc (b₁.repr.trans b₂.repr.symm) ψ = (b₁.repr.trans b₂.repr.symm) (b₁ i0) := by
          rw [hb₁0]
      _ = b₂ i0 := by simp
      _ = ψ := hb₂0
  · calc (b₁.repr.trans b₂.repr.symm) η₁ = (b₁.repr.trans b₂.repr.symm) (b₁ i1) := by
          rw [hb₁1]
      _ = b₂ i1 := by simp
      _ = η₂ := hb₂1

omit [FiniteDimensional ℂ E] in
theorem phase_align (ψ φ : E) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ inner ℂ ψ (u • φ) = (‖inner ℂ ψ φ‖ : ℂ) := by
  by_cases h : inner ℂ ψ φ = 0
  · exact ⟨1, by simp, by simp [h]⟩
  · refine ⟨(‖inner ℂ ψ φ‖ : ℂ) / inner ℂ ψ φ, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr h)]
    · rw [inner_smul_right, div_mul_cancel₀ _ h]

/-- Prop. 5.2, transitivity: the stabilizer of the prepared ray acts transitively on rank-one
records of equal prepared overlap. -/
theorem stabilizer_transitive (ψ φ₁ φ₂ : E) (hψ : ‖ψ‖ = 1) (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1)
    (heq : ‖inner ℂ ψ φ₁‖ = ‖inner ℂ ψ φ₂‖) :
    ∃ U : E ≃ₗᵢ[ℂ] E, U ψ = ψ ∧ conjU U (rankOne ℂ φ₁ φ₁) = rankOne ℂ φ₂ φ₂ := by
  obtain ⟨u₁, hu₁, hp₁⟩ := phase_align ψ φ₁
  obtain ⟨u₂, hu₂, hp₂⟩ := phase_align ψ φ₂
  set r := ‖inner ℂ ψ φ₁‖ with hr
  rw [← heq] at hp₂
  set φ₁' := u₁ • φ₁
  set φ₂' := u₂ • φ₂
  have hn₁ : ‖φ₁'‖ = 1 := by simp [φ₁', norm_smul, hu₁, h₁]
  have hn₂ : ‖φ₂'‖ = 1 := by simp [φ₂', norm_smul, hu₂, h₂]
  have hu₁0 : u₁ ≠ 0 := by intro h; rw [h, norm_zero] at hu₁; exact zero_ne_one hu₁
  -- `U φ₁' = φ₂'` suffices
  have key : ∀ U : E ≃ₗᵢ[ℂ] E, U φ₁' = φ₂' → conjU U (rankOne ℂ φ₁ φ₁) = rankOne ℂ φ₂ φ₂ := by
    intro U hU
    apply conj_phase U φ₁ φ₂ (u₁⁻¹ * u₂)
    · rw [norm_mul, norm_inv, hu₁, hu₂]; norm_num
    · have : φ₁ = u₁⁻¹ • φ₁' := by simp [φ₁', smul_smul, inv_mul_cancel₀ hu₁0]
      rw [this, map_smul, hU, smul_smul]
  have hr1 : r ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) ψ φ₁; rw [hψ, h₁, one_mul] at this; exact this
  have hr0 : 0 ≤ r := norm_nonneg _
  have hψψ : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]; simp
  have dist : ∀ φ' : E, ‖φ'‖ = 1 → inner ℂ ψ φ' = (r : ℂ) →
      ‖φ' - (r : ℂ) • ψ‖ ^ 2 = 1 - r ^ 2 := by
    intro φ' hφ' hin
    have hin' : inner ℂ φ' ψ = (r : ℂ) := by rw [← inner_conj_symm, hin, Complex.conj_ofReal]
    rw [@norm_sub_sq ℂ, inner_smul_right, hin', norm_smul, hψ, hφ']
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, mul_one]
    rw [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]; ring
  rcases hr1.lt_or_eq with hlt | heq1
  · set s := Real.sqrt (1 - r ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    have mk : ∀ φ' : E, ‖φ'‖ = 1 → inner ℂ ψ φ' = (r : ℂ) →
        ‖((s : ℂ)⁻¹) • (φ' - (r : ℂ) • ψ)‖ = 1 ∧
          inner ℂ ψ (((s : ℂ)⁻¹) • (φ' - (r : ℂ) • ψ)) = 0 ∧
          φ' = (r : ℂ) • ψ + (s : ℂ) • (((s : ℂ)⁻¹) • (φ' - (r : ℂ) • ψ)) := by
      intro φ' hφ' hin
      have hd := dist φ' hφ' hin
      have hsq : ‖φ' - (r : ℂ) • ψ‖ = s := by
        rw [← Real.sqrt_sq (norm_nonneg _), hd]
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hsq,
          inv_mul_cancel₀ hs.ne']
      · rw [inner_smul_right, inner_sub_right, inner_smul_right, hin, hψψ]; ring
      · rw [smul_smul, mul_inv_cancel₀ hs', one_smul]; abel
    obtain ⟨n₁, o₁, d₁⟩ := mk φ₁' hn₁ hp₁
    obtain ⟨n₂, o₂, d₂⟩ := mk φ₂' hn₂ hp₂
    obtain ⟨U, hUψ, hUη⟩ := pair_unitary ψ _ _ hψ n₁ n₂ o₁ o₂
    refine ⟨U, hUψ, key U ?_⟩
    rw [d₁, map_add, map_smul, map_smul, hUψ, hUη, ← d₂]
  · have eqψ : ∀ φ' : E, ‖φ'‖ = 1 → inner ℂ ψ φ' = (r : ℂ) → φ' = ψ := by
      intro φ' hφ' hin
      have hd := dist φ' hφ' hin
      rw [heq1] at hd
      simp only [one_pow, sub_self, Complex.ofReal_one, one_smul] at hd
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hd))
    refine ⟨LinearIsometryEquiv.refl ℂ E, rfl, key _ ?_⟩
    change φ₁' = φ₂'
    rw [eqψ φ₁' hn₁ hp₁, eqψ φ₂' hn₂ hp₂]

end Transitive

/-! ## Lemma 5.3: a resolved record is determined by its projector -/

theorem record_frame_independent {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (P : R) (Q : ι → R) (hsum : P + ∑ i, Q i = 1) :
    P + ∑ i, (-1 : ℤ) • Q i = 2 * P - 1 := by
  have : ∑ i, Q i = 1 - P := by rw [← hsum]; abel
  simp only [neg_smul, one_smul, Finset.sum_neg_distrib, this]
  noncomm_ring

theorem spectral_plus_one {E : Type*} [AddCommGroup E] [Module ℂ E] (P : E →ₗ[ℂ] E) (x : E) :
    (2 : ℂ) • P x - x = x ↔ P x = x := by
  constructor
  · intro h
    have : (2 : ℂ) • P x = (2 : ℂ) • x := by
      rw [sub_eq_iff_eq_add] at h; rw [h, two_smul]
    exact smul_right_injective E two_ne_zero this
  · intro h; rw [h, two_smul]; abel

/-! ## Lemma 5.4 and Thm. 5.5: the prepared record quotient and the Born rule -/

section Born

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem rankOne_absorb {P : E →L[ℂ] E} (hP : IsStarProjection P) {φ : E} (hφ : ‖φ‖ = 1)
    (hPφ : P φ = φ) :
    P * rankOne ℂ φ φ = rankOne ℂ φ φ ∧ rankOne ℂ φ φ * P = rankOne ℂ φ φ := by
  have h1 : P * rankOne ℂ φ φ = rankOne ℂ φ φ := by
    rw [mul_def, comp_rankOne, hPφ]
  refine ⟨h1, ?_⟩
  have hs := congrArg star h1
  rwa [star_mul, (isStarProjection_rankOne_self hφ).isSelfAdjoint.star_eq,
    hP.isSelfAdjoint.star_eq] at hs

theorem prepared_record_laws (p : (E →L[ℂ] E) → ℝ) (ψ : E) (hψ : ‖ψ‖ = 1)
    (hnn : ∀ P, IsStarProjection P → 0 ≤ p P)
    (hadd : ∀ P Q, IsStarProjection P → IsStarProjection Q → P * Q = 0 → p (P + Q) = p P + p Q)
    (h1 : p 1 = 1) (hψ1 : p (rankOne ℂ ψ ψ) = 1) :
    (∀ P, IsStarProjection P → p P ≤ 1) ∧
      (∀ P, IsStarProjection P → P ψ = 0 → p P = 0) ∧
      (∀ P, IsStarProjection P → P ψ = ψ → p P = 1) := by
  have hPψ := isStarProjection_rankOne_self (𝕜 := ℂ) hψ
  have hle : ∀ P, IsStarProjection P → p P ≤ 1 := by
    intro P hP
    have := hadd P (1 - P) hP hP.one_sub hP.mul_one_sub_self
    rw [add_sub_cancel, h1] at this
    linarith [hnn _ hP.one_sub]
  have hzero : ∀ P, IsStarProjection P → P ψ = 0 → p P = 0 := by
    intro P hP h0
    have hPP : P * rankOne ℂ ψ ψ = 0 := by rw [mul_def, comp_rankOne, h0]; simp
    have hS := hP.add hPψ hPP
    have e1 := hadd P _ hP hPψ hPP
    have e2 := hadd _ _ hS hS.one_sub hS.mul_one_sub_self
    rw [add_sub_cancel, h1, e1, hψ1] at e2
    linarith [hnn _ hP, hnn _ hS.one_sub]
  refine ⟨hle, hzero, fun P hP hfix => ?_⟩
  obtain ⟨hl, hr⟩ := rankOne_absorb hP hψ hfix
  have hQ := hPψ.sub_of_mul_eq_left hP hr
  have hQψ : (P - rankOne ℂ ψ ψ) ψ = 0 := by
    simp [hfix, hψ]
  have hz := hzero _ hQ hQψ
  have horth : rankOne ℂ ψ ψ * (P - rankOne ℂ ψ ψ) = 0 := by
    rw [mul_sub, hr, (isStarProjection_rankOne_self (𝕜 := ℂ) hψ).isIdempotentElem.eq, sub_self]
  have := hadd _ _ hPψ hQ horth
  rw [add_sub_cancel, hψ1, hz, add_zero] at this
  exact this

/-- Thm. 5.5, extension step: once the rank-one value `p(P_φ) = |⟨φ, ψ⟩|²` is known (the output
of Gleason's theorem in a three-dimensional resolved sector), one orthogonal split gives
`p(P) = ⟨ψ, Pψ⟩` for every resolved projector. -/
theorem born_extension (p : (E →L[ℂ] E) → ℝ) (ψ : E) (hψ : ‖ψ‖ = 1)
    (hnn : ∀ P, IsStarProjection P → 0 ≤ p P)
    (hadd : ∀ P Q, IsStarProjection P → IsStarProjection Q → P * Q = 0 → p (P + Q) = p P + p Q)
    (h1 : p 1 = 1) (hψ1 : p (rankOne ℂ ψ ψ) = 1)
    (hrank : ∀ φ : E, ‖φ‖ = 1 → p (rankOne ℂ φ φ) = ‖inner ℂ φ ψ‖ ^ 2) :
    ∀ P, IsStarProjection P → p P = ‖P ψ‖ ^ 2 ∧ ‖P ψ‖ ^ 2 = (inner ℂ ψ (P ψ)).re := by
  intro P hP
  have hsa : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y) := fun x y =>
    (isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) x y
  have hidem : ∀ x, P (P x) = P x := fun x => by
    have := congrArg (fun T : E →L[ℂ] E => T x) hP.isIdempotentElem.eq
    simpa [mul_def] using this
  have e : inner ℂ ψ (P ψ) = inner ℂ (P ψ) (P ψ) := by
    conv_lhs => rw [← hidem ψ]
    exact (hsa ψ (P ψ)).symm
  have e' : inner ℂ (P ψ) ψ = inner ℂ (P ψ) (P ψ) := (hsa ψ ψ).trans e
  have hre : ‖P ψ‖ ^ 2 = (inner ℂ ψ (P ψ)).re := by
    rw [e, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  refine ⟨?_, hre⟩
  by_cases h0 : P ψ = 0
  · rw [(prepared_record_laws p ψ hψ hnn hadd h1 hψ1).2.1 P hP h0, h0, norm_zero]; ring
  · have hn : 0 < ‖P ψ‖ := norm_pos_iff.mpr h0
    set φ : E := ((‖P ψ‖ : ℂ)⁻¹) • P ψ with hφdef
    have hφ : ‖φ‖ = 1 := by
      rw [hφdef, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
        inv_mul_cancel₀ hn.ne']
    have hPφ : P φ = φ := by rw [hφdef, map_smul, hidem]
    have hφψ : inner ℂ φ ψ = (‖P ψ‖ : ℂ) := by
      rw [hφdef, inner_smul_left, e', inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [map_inv₀, Complex.conj_ofReal]
      have : (‖P ψ‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      norm_cast
    obtain ⟨hl, hr⟩ := rankOne_absorb hP hφ hPφ
    have hPφ1 := isStarProjection_rankOne_self (𝕜 := ℂ) hφ
    have hQ := hPφ1.sub_of_mul_eq_left hP hr
    have hQψ : (P - rankOne ℂ φ φ) ψ = 0 := by
      rw [sub_apply, rankOne_apply, hφψ, hφdef, smul_smul]
      rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul, sub_self]
    have hz := (prepared_record_laws p ψ hψ hnn hadd h1 hψ1).2.1 _ hQ hQψ
    have horth : rankOne ℂ φ φ * (P - rankOne ℂ φ φ) = 0 := by
      rw [mul_sub, hr, hPφ1.isIdempotentElem.eq, sub_self]
    have := hadd _ _ hPφ1 hQ horth
    rw [add_sub_cancel, hrank φ hφ, hz, add_zero, hφψ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn] at this
    exact this

/-- Thm. 5.5, existence: `p(P) = Re⟨ψ, Pψ⟩` is a positive normalized scalarization of the prepared
record quotient, and it is invariant under every unitary fixing `ψ`. -/
theorem born_existence (ψ : E) (hψ : ‖ψ‖ = 1) :
    let p : (E →L[ℂ] E) → ℝ := fun P => (inner ℂ ψ (P ψ)).re
    (∀ P, IsStarProjection P → 0 ≤ p P) ∧ (∀ P Q, p (P + Q) = p P + p Q) ∧ p 1 = 1 ∧
      p (rankOne ℂ ψ ψ) = 1 ∧
      ∀ (U : E ≃ₗᵢ[ℂ] E), U ψ = ψ → ∀ P, p (conjU U P) = p P := by
  intro p
  have hψ2 : inner ℂ ψ ψ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  refine ⟨fun P hP => ?_, fun P Q => ?_, ?_, ?_, fun U hU P => ?_⟩
  · have hsa : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y) := fun x y =>
      (isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) x y
    have hidem : P (P ψ) = P ψ := by
      have := congrArg (fun T : E →L[ℂ] E => T ψ) hP.isIdempotentElem.eq
      simpa [mul_def] using this
    have e : inner ℂ ψ (P ψ) = inner ℂ (P ψ) (P ψ) := by
      conv_lhs => rw [← hidem]
      exact (hsa ψ (P ψ)).symm
    simp only [p]
    rw [e]
    exact inner_self_nonneg (𝕜 := ℂ)
  · simp only [p, add_apply, inner_add_right, Complex.add_re]
  · change (inner ℂ ψ ψ).re = 1
    rw [hψ2, Complex.one_re]
  · simp only [p, rankOne_apply, inner_smul_right, hψ2, mul_one, Complex.one_re]
  · have hs : U.symm ψ = ψ := U.symm_apply_eq.mpr hU.symm
    change (inner ℂ ψ (conjU U P ψ)).re = (inner ℂ ψ (P ψ)).re
    rw [conjU_apply, hs]
    nth_rewrite 1 [← hU]
    rw [U.inner_map_map]

end Born

/-! ## Cor. 5.7: local irreversibility of an exported record -/

theorem exported_record {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K P : E →ₗ[ℂ] E) (hKP : K ∘ₗ P = P ∘ₗ K)
    (hsa : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) (ψu ψr : E)
    (hu : ψu - P ψu = ψu) (hr : P ψr = ψr) :
    inner ℂ ψu (K ψr) = 0 := by
  have hPu : P ψu = 0 := by
    have := congrArg (fun v => v - ψu) hu; simpa using this
  calc inner ℂ ψu (K ψr) = inner ℂ ψu (K (P ψr)) := by rw [hr]
    _ = inner ℂ ψu (P (K ψr)) := by
        rw [show K (P ψr) = (K ∘ₗ P) ψr from rfl, hKP]; rfl
    _ = inner ℂ (P ψu) (K ψr) := (hsa _ _).symm
    _ = 0 := by rw [hPu, inner_zero_left]

theorem local_commutes {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Matrix m m ℂ) (PE : Matrix n n ℂ) :
    Matrix.kroneckerMap (· * ·) K 1 * Matrix.kroneckerMap (· * ·) 1 PE =
      Matrix.kroneckerMap (· * ·) 1 PE * Matrix.kroneckerMap (· * ·) K 1 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

/-! ## Thm. 7.16 and Cor. 7.23 -/

theorem homogeneous_coefficient {V : Type*} [AddCommGroup V] (c : V → ℝ)
    (h : ∀ x a, c (x + a) = c x) : ∀ x, c x = c 0 := fun x => by
  simpa using h 0 x

/-- Cor. 7.23: a channel updated by `1 - α/n` per step composes over one traversal to `e^{-α}`
(Chernoff), whose amplitude decay rate is `α`. -/
theorem dressed_damping (α : ℝ) :
    Tendsto (fun n : ℕ => (1 + (-α) / n) ^ n) atTop (𝓝 (Real.exp (-α))) ∧
      -Real.log (Real.exp (-α)) = α := by
  refine ⟨Real.tendsto_one_add_div_pow_exp (-α), by rw [Real.log_exp, neg_neg]⟩

/-! ## Thm. 8.11: the master factorization -/

theorem schur_scaling {a q : Type*} [Fintype q] [DecidableEq q]
    (k : ℝ) (hk : k ≠ 0) (A : Matrix a a ℝ) (B : Matrix a q ℝ) (C : Matrix q a ℝ)
    (D : Matrix q q ℝ) (hD : IsUnit D.det) :
    k • A - (k • B) * (k • D)⁻¹ * (k • C) = k • (A - B * D⁻¹ * C) := by
  have hinv : (k • D)⁻¹ = k⁻¹ • D⁻¹ := by
    have := invertibleOfNonzero hk
    rw [Matrix.inv_smul (A := D) (k := k) (h := hD), invOf_eq_inv]
  rw [hinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  congr 2
  field_simp

theorem completed_core_ratios (a : ℝ) (ha : Fmu a ≠ 0) :
    Fmu a * (1 - 15 / 16 * a ^ 2) / Fmu a = 1 - 15 / 16 * a ^ 2 ∧
      HasDerivAt (fun a => Fmu a * (1 - 15 / 16 * a ^ 2)) 4 0 ∧
      HasDerivAt (fun a => FE a / FB a * (1 - dZ * a ^ 2) ^ 2) (2 / 5) 0 := by
  refine ⟨by field_simp, ?_, ?_⟩
  · have h2 : HasDerivAt (fun a : ℝ => 1 - 15 / 16 * a ^ 2) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (15 / 16)).const_sub 1
      simpa using this
    have := hasDerivAt_Fmu.mul h2
    convert this using 1
    simp [Fmu_zero]
  · have hq := hasDerivAt_FE.div hasDerivAt_FB (by rw [FB_zero]; norm_num)
    have h2 : HasDerivAt (fun a : ℝ => (1 - dZ * a ^ 2) ^ 2) 0 0 := by
      have := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul dZ).const_sub 1).pow 2
      convert this using 1
      simp
    have := hq.mul h2
    rw [FE_zero, FB_zero] at this
    convert this using 1
    norm_num

/-! ## Lemma 9.5: the record measure and the record entropy -/

theorem invariant_counting_form (f : ℝ → ℝ) (hinv : ∀ a Ω, 0 < a → 0 < Ω → f (a * Ω) * a = f Ω)
    (h1 : f 1 = 1) : ∀ Ω, 0 < Ω → f Ω = 1 / Ω := by
  intro Ω hΩ
  have := hinv Ω 1 hΩ one_pos
  rw [mul_one, h1] at this
  field_simp; linarith

theorem record_entropy (Ω Ω₁ Ω₂ k m₁ mR a : ℝ) (hΩ : 1 ≤ Ω) (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂)
    (hk : 0 < k) (hm : 0 < m₁) (hmR : m₁ ≤ mR) :
    ∫ x in (1 : ℝ)..Ω, 1 / x = Real.log Ω ∧
      Real.log (Ω₁ * Ω₂) = Real.log Ω₁ + Real.log Ω₂ ∧
      (k * mR) / (k * m₁) = mR / m₁ ∧ 1 ≤ mR / m₁ ∧
      (1 < Ω → a ≠ 1 → Ω ^ a ≠ Ω) := by
  have hΩp : 0 < Ω := by linarith
  refine ⟨?_, Real.log_mul hΩ₁.ne' hΩ₂.ne', by field_simp, ?_, fun h ha => ?_⟩
  · rw [integral_one_div_of_pos one_pos hΩp, div_one]
  · rw [le_div_iff₀ hm]; linarith
  · intro heq
    have := congrArg Real.log heq
    rw [Real.log_rpow hΩp] at this
    have hl : 0 < Real.log Ω := Real.log_pos h
    exact ha (by nlinarith [mul_right_cancel₀ hl.ne' (this.trans (one_mul _).symm)])

end QEG.PaperIII
