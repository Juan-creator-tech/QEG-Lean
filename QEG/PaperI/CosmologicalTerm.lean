module

public import QEG.PaperI.ScaledRealization
public import QEG.Isotropy

@[expose] public section

/-!
# QEG, Paper I, Corollary «The unmarked stationary carrier is flat»: no cosmological term

* `invariant_cov_scalar`: in a sign frame `diag(ε)`, a symmetric bilinear form invariant under
  every transformation preserving `diag(ε)` is `Λ diag(ε)` (axis reflections and plane rotations or
  boosts suffice).
* `invariant_contra_scalar`: for a nondegenerate comparison `G` with a sign frame, a symmetric
  contravariant tensor `T` with `A T Aᵀ = T` for every `A` preserving `G` is `Λ G⁻¹`.
* `first_variation_flat`: at a flat state the first variation, an `O(G)`-invariant symmetric
  tensor, is `Λ G⁻¹`, and stationarity gives `Λ = 0`.
* `ScaledRealization.no_cosmological_term_dilated`: by the refinement dilation the first variation
  vanishes on every dilated flat state `λ² Ḡ`.
* `FlatRealization.no_cosmological_term_flat`: it vanishes on every constant comparison
  of the signature of `Ḡ`.
-/

namespace QEG.PaperI

open Matrix QEG.Connection QEG.TT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **An invariant symmetric form in a sign frame is a multiple of the frame form.** -/
theorem invariant_cov_scalar (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (T : Matrix ι ι ℝ)
    (hT : ∀ B : Matrix ι ι ℝ, Bᵀ * diagonal ε * B = diagonal ε → Bᵀ * T * B = T) :
    ∀ j, T = (T j j * ε j) • diagonal ε := by
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  -- off-diagonal entries vanish (axis reflections)
  have hoff : ∀ a b, a ≠ b → T a b = 0 := by
    intro a b hab
    have h := congrFun (congrFun (hT (Connection.refl a) (refl_preserves ε hε a)) a) b
    simp only [Connection.refl, diagonal_transpose, diagonal_mul, mul_diagonal] at h
    simp only [if_true, Ne.symm hab, if_false] at h
    linarith
  -- diagonal entries are related by plane maps
  have hdiag : ∀ j k, j ≠ k → T k k = ε j * ε k * T j j := by
    intro j k hjk
    obtain ⟨c, s, hcs, hs⟩ : ∃ c s : ℝ, c ^ 2 + ε j * ε k * s ^ 2 = 1 ∧ s ≠ 0 := by
      rcases hε j with h1 | h1 <;> rcases hε k with h2 | h2 <;> rw [h1, h2]
      · exact ⟨0, 1, by norm_num, one_ne_zero⟩
      · exact ⟨5 / 4, 3 / 4, by norm_num, by norm_num⟩
      · exact ⟨5 / 4, 3 / 4, by norm_num, by norm_num⟩
      · exact ⟨0, 1, by norm_num, one_ne_zero⟩
    have h := congrFun (congrFun (hT _ (planeMap_preserves ε hε hjk c s hcs)) j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, planeMap_col_j hjk] at h
    simp only [add_mul, mul_add, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    rw [hoff j k hjk, hoff k j (Ne.symm hjk)] at h
    have h2 : s ^ 2 * (T k k - ε j * ε k * T j j) = 0 := by linear_combination h - T j j * hcs
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h3) hs
    · linarith
  intro j
  refine Matrix.ext fun a b => ?_
  rw [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    by_cases haj : a = j
    · subst haj; linear_combination (-(T a a)) * hsq a
    · rw [hdiag j a (Ne.symm haj)]; ring
  · simp [hab, hoff a b hab]

/-- **An `O(G)`-invariant symmetric contravariant tensor is a multiple of `G⁻¹`.** -/
theorem invariant_contra_scalar (G F Finv : Matrix ι ι ℝ) (hFi : Finv * F = 1) (ε : ι → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hfr : Fᵀ * G * F = diagonal ε) (T : Matrix ι ι ℝ)
    (hT : ∀ A : Matrix ι ι ℝ, Aᵀ * G * A = G → A * T * Aᵀ = T) :
    ∃ Λ : ℝ, T = Λ • G⁻¹ := by
  have hFi' : F * Finv = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hFi
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have hεε : diagonal ε * diagonal ε = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact hsq i
  have hT1 : Fᵀ * Finvᵀ = 1 := by rw [← transpose_mul, hFi, transpose_one]
  have hT2 : Finvᵀ * Fᵀ = 1 := by rw [← transpose_mul, hFi', transpose_one]
  have a1 : ∀ X : Matrix ι ι ℝ, Finv * (F * X) = X := fun X => by rw [← Matrix.mul_assoc, hFi, Matrix.one_mul]
  have a2 : ∀ X : Matrix ι ι ℝ, F * (Finv * X) = X := fun X => by rw [← Matrix.mul_assoc, hFi', Matrix.one_mul]
  have a3 : ∀ X : Matrix ι ι ℝ, Fᵀ * (Finvᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT1, Matrix.one_mul]
  have a4 : ∀ X : Matrix ι ι ℝ, Finvᵀ * (Fᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT2, Matrix.one_mul]
  have a5 : ∀ X : Matrix ι ι ℝ, diagonal ε * (diagonal ε * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hεε, Matrix.one_mul]
  have hG : G = Finvᵀ * diagonal ε * Finv := by
    rw [← hfr]; simp only [Matrix.mul_assoc, hFi', Matrix.mul_one, a4]
  have hGinv : G⁻¹ = F * diagonal ε * Fᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hG]; simp only [Matrix.mul_assoc, a1, a5, hT2]
  set T' := Finv * T * Finvᵀ with hT'
  have hTT : T = F * T' * Fᵀ := by
    rw [hT']; simp only [Matrix.mul_assoc, a2, hT2, Matrix.mul_one]
  have hT'inv : ∀ B : Matrix ι ι ℝ, Bᵀ * diagonal ε * B = diagonal ε → Bᵀ * T' * B = T' := by
    intro B hB
    have hBi : (diagonal ε * Bᵀ * diagonal ε) * B = 1 := by
      simp only [Matrix.mul_assoc] at hB ⊢; rw [hB, hεε]
    have hBi' : B * (diagonal ε * Bᵀ * diagonal ε) = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hBi
    have hBt : B * diagonal ε * Bᵀ = diagonal ε := by
      have := congrArg (· * diagonal ε) hBi'
      simp only [Matrix.mul_assoc, hεε, Matrix.mul_one, Matrix.one_mul] at this
      simpa only [Matrix.mul_assoc] using this
    have hA : (F * Bᵀ * Finv)ᵀ * G * (F * Bᵀ * Finv) = G := by
      rw [hG]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, a3, a1]
      have hBt' : B * (diagonal ε * (Bᵀ * Finv)) = diagonal ε * Finv := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBt]
      rw [hBt']
    have h := hT _ hA
    rw [hTT] at h
    have h2 := congrArg (fun X => Finv * X * Finvᵀ) h
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, a1, a3, hT1, Matrix.mul_one] at h2
    simpa only [Matrix.mul_assoc] using h2
  by_cases hι : IsEmpty ι
  · exact ⟨0, by ext a; exact (hι.false a).elim⟩
  · obtain ⟨j⟩ := not_isEmpty_iff.mp hι
    have hc : T' = (T' j j * ε j) • diagonal ε := invariant_cov_scalar ε hε T' hT'inv j
    refine ⟨T' j j * ε j, ?_⟩
    conv_lhs => rw [hTT, hc]
    rw [hGinv]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **Corollary «The unmarked stationary carrier is flat», no cosmological term.** At a flat state
the first variation of the action, an `O(G)`-invariant symmetric tensor, is `Λ G⁻¹`; stationarity
gives `Λ = 0`. -/
theorem first_variation_flat (G F Finv : Matrix ι ι ℝ) (hFi : Finv * F = 1) (ε : ι → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hfr : Fᵀ * G * F = diagonal ε) (hG : IsUnit G.det)
    (T : Matrix ι ι ℝ) (hT : ∀ A : Matrix ι ι ℝ, Aᵀ * G * A = G → A * T * Aᵀ = T)
    (hstat : T = 0) [Nonempty ι] :
    ∃ Λ : ℝ, T = Λ • G⁻¹ ∧ Λ = 0 := by
  obtain ⟨Λ, hΛ⟩ := invariant_contra_scalar G F Finv hFi ε hε hfr T hT
  have hGi : G⁻¹ ≠ 0 := by
    intro h0
    have := Matrix.mul_nonsing_inv G hG
    rw [h0, Matrix.mul_zero] at this
    exact zero_ne_one this
  exact ⟨Λ, hΛ, no_cosmological_term G⁻¹ hGi Λ (hΛ ▸ hstat)⟩

/-- **The first variation vanishes on every dilated flat state** (Corollary «The unmarked
stationary carrier is flat», last step, by Lemma «Refinement dilation»). -/
theorem ScaledRealization.no_cosmological_term_dilated {M : CarrierModel} {n : ℕ}
    (R : ScaledRealization M n) (lam : ℝ) (hl : 0 < lam) : M.resp (lam ^ 2 • R.Gbar) = 0 := by
  obtain ⟨c, -, hdil⟩ := R.dil lam hl
  ext h
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne'
  have := hdil R.Gbar R.Gbar_reg ((lam ^ 2)⁻¹ • h)
  rw [smul_smul, mul_inv_cancel₀ hl2, one_smul, R.stat] at this
  simpa using this

/-- **The same holds on every flat state** (Corollary, last sentence): a constant comparison of the
signature of `Ḡ` is `Bᵀ G B`, the pullback of `Ḡ` by a linear relabelling, and the response is natural. -/
theorem FlatRealization.no_cosmological_term_flat {M : CarrierModel} {n : ℕ} (R : FlatRealization M n)
    (B : Matrix (Idx n) (Idx n) ℝ) (hB : B.det ≠ 0) :
    M.resp (R.emb (constField (Bᵀ * R.G * B))) = 0 := by
  obtain ⟨g, hg, hpull⟩ := R.pullAff_aut B 0 hB
  have h1 : M.relab g R.Gbar = R.emb (constField (Bᵀ * R.G * B)) := by
    rw [R.Gbar_flat, hpull _ (constField_mem _)]
    simp only [add_zero]
    rw [show (fun x => constField R.G x) = constField R.G from rfl, pull_constField]
  rw [← h1]
  ext k
  have h2 := response_natural M.single (⟨g, hg⟩ : M.toCarrier.Aut 0) R.Gbar (M.relab g⁻¹ k)
  have h3 : ((⟨g, hg⟩ : M.toCarrier.Aut 0) • M.relab g⁻¹ k : M.Cfg) = k := by
    change g • M.relab g⁻¹ k = k
    rw [M.relab_smul, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have h4 : ((⟨g, hg⟩ : M.toCarrier.Aut 0) • R.Gbar : M.Cfg) = M.relab g R.Gbar := M.relab_smul g _
  rw [h3, h4, R.stat] at h2
  exact h2

end QEG.PaperI
