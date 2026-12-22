module

public import QEG.PaperI.FieldReturn

/-!
# Paper I: the adapted sign frame of a transverse covector exists

For a nondegenerate symmetric `G` and covectors `ds`, `ξ` with `ds ⊥ ξ` and both of nonzero norm, there is a frame `F` with
`Fᵀ G F = diag(±1)` in which `ds` and `ξ` are multiples of the first two basis covectors (`exists_frame`). It is linear algebra: `ds`, `ξ` and an
orthogonal basis of their orthogonal complement. Hence `FieldBlock.Frame` is not a datum of the chain.
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock

open Matrix Module QEG.TT QEG.PaperI QEG.PaperI.Block

variable {n : ℕ}

section step
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- the orthogonal complement of a vector of nonzero norm has codimension one -/
theorem finrank_perp (hr : B.IsRefl) {x : V} (hx : B x x ≠ 0) :
    finrank ℝ (B.orthogonal (Submodule.span ℝ {x})) + 1 = finrank ℝ V := by
  have h := Submodule.finrank_add_eq_of_isCompl (LinearMap.BilinForm.isCompl_span_singleton_orthogonal (B := B) hx)
  rw [finrank_span_singleton (fun h0 => hx (by rw [h0]; simp))] at h
  omega

/-- a nondegenerate symmetric form has an orthogonal basis of vectors of nonzero norm -/
theorem exists_basis_ne (hs : B.IsSymm) (hn : B.Nondegenerate) {m : ℕ} (hm : finrank ℝ V = m) :
    ∃ b : Basis (Fin m) ℝ V, (∀ i j, i ≠ j → B (b i) (b j) = 0) ∧ ∀ i, B (b i) (b i) ≠ 0 := by
  subst hm
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨fun x y => hs.eq x y⟩
  refine ⟨b, fun i j hij => hb hij, fun i h0 => ?_⟩
  refine b.ne_zero i (hn.1 _ fun y => ?_)
  rw [← b.sum_repr y, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul]
  by_cases h : i = j
  · subst h; rw [h0, smul_zero]
  · rw [show B (b i) (b j) = 0 from hb h, smul_zero]
end step

/-- **The adapted sign frame exists.** -/
theorem exists_frame {G : Matrix (Idx n) (Idx n) ℝ} (hG : Gᵀ = G) (hdet : G.det ≠ 0) {ds ξ : Idx n → ℝ}
    (hds : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hξ : Transverse G ds ξ) : Nonempty (Frame G ds ξ) := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hdet
  let B : LinearMap.BilinForm ℝ (Idx n → ℝ) := Matrix.toBilin' G⁻¹
  have hB : ∀ x y, B x y = x ⬝ᵥ (G⁻¹ *ᵥ y) := fun x y => Matrix.toBilin'_apply' _ _ _
  have hGi : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hG]
  have hsym : ∀ x y, B x y = B y x := fun x y => by
    rw [hB, hB, dotProduct_mulVec, ← mulVec_transpose, hGi, dotProduct_comm]
  have hS : B.IsSymm := ⟨fun x y => hsym x y⟩
  have hN : B.Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ ?_
    exact (isUnit_nonsing_inv_det G hu).ne_zero
  have h1 : B ds ds ≠ 0 := by rw [hB]; exact hds
  let W₁ := B.orthogonal (Submodule.span ℝ {ds})
  let B₁ := B.restrict W₁
  have hS₁ : B₁.IsSymm := ⟨fun x y => hsym x y⟩
  have hN₁ : B₁.Nondegenerate := B.restrict_nondegenerate_orthogonal_spanSingleton hN hS.isRefl h1
  have m1 : ∀ y, y ∈ W₁ ↔ B ds y = 0 := fun y => by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨fun h => h ds (Submodule.mem_span_singleton_self _), fun h x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      show B (c • ds) y = 0
      rw [map_smul, LinearMap.smul_apply, h, smul_zero]⟩
  let x : W₁ := ⟨ξ, (m1 ξ).2 ((hB _ _).trans hξ.1)⟩
  have h2 : B₁ x x ≠ 0 := by show B ξ ξ ≠ 0; rw [hB]; exact hξ.2
  let W₂ := B₁.orthogonal (Submodule.span ℝ {x})
  let B₂ := B₁.restrict W₂
  have hS₂ : B₂.IsSymm := ⟨fun x y => hsym x y⟩
  have hN₂ : B₂.Nondegenerate := B₁.restrict_nondegenerate_orthogonal_spanSingleton hN₁ hS₁.isRefl h2
  have m2 : ∀ y ∈ W₂, B ξ (y : W₁) = 0 := fun y hy =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 hy) x (Submodule.mem_span_singleton_self _)
  have hd : finrank ℝ W₂ = n := by
    have a1 := finrank_perp hS.isRefl h1
    have a2 := finrank_perp hS₁.isRefl h2
    have a3 : finrank ℝ (Idx n → ℝ) = n + 2 := by simp [Idx]; omega
    change finrank ℝ W₁ + 1 = _ at a1
    change finrank ℝ W₂ + 1 = finrank ℝ W₁ at a2
    omega
  obtain ⟨b, hb, hb0⟩ := exists_basis_ne hS₂ hN₂ hd
  -- the orthogonal family
  let e : Idx n → Idx n → ℝ := Sum.elim ![ds, ξ] fun i => ((b i : W₁) : Idx n → ℝ)
  have hξds : B ds ξ = 0 := (hB _ _).trans hξ.1
  have hbd : ∀ i, B ds ((b i : W₁) : Idx n → ℝ) = 0 := fun i => (m1 _).1 (b i : W₁).2
  have hbx : ∀ i, B ξ ((b i : W₁) : Idx n → ℝ) = 0 := fun i => m2 _ (b i).2
  have horth : ∀ i j, i ≠ j → B (e i) (e j) = 0 := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hξds
      · exact (hsym _ _).trans hξds
      · exact absurd rfl hij
    · fin_cases i
      · exact hbd j
      · exact hbx j
    · fin_cases j
      · exact (hsym _ _).trans (hbd i)
      · exact (hsym _ _).trans (hbx i)
    · exact hb i j fun h => hij (congrArg _ h)
  have hne : ∀ i, B (e i) (e i) ≠ 0 := by
    intro i
    rcases i with i | i
    · fin_cases i
      · exact h1
      · exact h2
    · exact hb0 i
  -- normalization
  let c : Idx n → ℝ := fun i => √|B (e i) (e i)|
  have hc : ∀ i, c i ≠ 0 := fun i => (Real.sqrt_pos.2 (abs_pos.2 (hne i))).ne'
  have hc2 : ∀ i, c i ^ 2 = |B (e i) (e i)| := fun i => Real.sq_sqrt (abs_nonneg _)
  let σ : Idx n → ℝ := fun i => B (e i) (e i) / c i ^ 2
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    simp only [σ, hc2]
    rcases abs_choice (B (e i) (e i)) with h | h <;> rw [h]
    · exact Or.inl (div_self (hne i))
    · exact Or.inr (by rw [div_neg, div_self (hne i)])
  let P : Matrix (Idx n) (Idx n) ℝ := Matrix.of fun i j => (c i)⁻¹ * e i j
  have hP : P * G⁻¹ * Pᵀ = diagonal σ := by
    ext i j
    have h3 : (P * G⁻¹ * Pᵀ) i j = (c i)⁻¹ * (c j)⁻¹ * B (e i) (e j) := by
      have r : ∀ i, P i = (c i)⁻¹ • e i := fun i => rfl
      rw [hB, Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul, vecMul_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have r2 : ∀ x, (G⁻¹ * Pᵀ) x j = (c j)⁻¹ * (G⁻¹ *ᵥ e j) x := fun x => by
        rw [Matrix.mul_apply]
        simp only [transpose_apply, r, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [r2, r, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h3]
    by_cases hij : i = j
    · subst hij
      rw [diagonal_apply_eq]
      simp only [σ]
      field_simp
    · rw [horth i j hij, diagonal_apply_ne _ hij, mul_zero]
  have hσσ : diagonal σ * diagonal σ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rcases hσ i with h | h <;> rw [h] <;> norm_num
  -- `F = G⁻¹ Pᵀ diag σ`
  let F : Matrix (Idx n) (Idx n) ℝ := G⁻¹ * Pᵀ * diagonal σ
  have hPF : P * F = 1 := by
    show P * (G⁻¹ * Pᵀ * diagonal σ) = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, hσσ]
  refine ⟨{ F := F, Finv := P, F_inv := hPF, σ := σ, σ_sign := hσ, frame := ?_, s0 := c (.inl 0), t0 := c (.inl 1), hds := ?_, hξ := ?_ }⟩
  · have hFt : Fᵀ = diagonal σ * (P * G⁻¹) := by
      simp only [F]; rw [transpose_mul, transpose_mul, transpose_transpose, hGi, diagonal_transpose]
    calc Fᵀ * G * F = diagonal σ * P * (G⁻¹ * G) * F := by rw [hFt]; simp only [Matrix.mul_assoc]
      _ = diagonal σ * (P * F) := by rw [nonsing_inv_mul G hu, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hPF, Matrix.mul_one]
  · funext i
    have h3 : (Pᵀ *ᵥ kv (c (.inl 0)) 0) i = (c (.inl 0))⁻¹ * ds i * c (.inl 0) := by
      simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv, P, e]
    rw [h3]; field_simp [hc (.inl 0)]
  · funext i
    have h3 : (Pᵀ *ᵥ kv 0 (c (.inl 1))) i = (c (.inl 1))⁻¹ * ξ i * c (.inl 1) := by
      simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv, P, e]
    rw [h3]; field_simp [hc (.inl 1)]

end QEG.PaperI.FieldBlock
