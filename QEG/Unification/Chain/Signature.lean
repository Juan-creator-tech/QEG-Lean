module

public import QEG.Unification.Chain.Selection

/-!
# The metrics of the carrier's signature

**Starting point**: `HistoryRealization.lorentzian` of Paper I (on the chain, the fourth conclusion of `paperI_one_postulate`): every covector orthogonal
to the history direction has the sign opposite to it. In the numbered chart the flat comparison of the carrier is therefore `Bᵀ (s η) B` with
`η = diag(1, −1, −1, −1)` and one sign `s = ±1` (`exists_sheet`): the frame metric of the paper is a conclusion.
`sheet_open`: the metrics of that signature are open among the symmetric ones (`inertia_open`, a theorem of Paper I).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperII

variable {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}

theorem opposite_sign {x s : ℝ} (hx : x = 1 ∨ x = -1) (hs : s = 1 ∨ s = -1) (h : x ≠ s) : x = -s := by
  rcases hx with rfl | rfl <;> rcases hs with rfl | rfl
  · exact absurd rfl h
  · norm_num
  · rfl
  · exact absurd rfl h

/-- **The comparison of the carrier has the signature of `s η`**, `s = ±1`. -/
theorem exists_sheet (R : HistoryRealization hODE M n) (hSF : PaperI.Cited.SchurFrobenius) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (e : Idx n ≃ Fin 4) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ OnSheet s (flatG R.toFlatRealization e) := by
  have hsig := (R.lorentzian hSF hFFT hU).1
  set a := R.toPrimitiveRealization.Gb R.ds R.ds with ha
  have ha0 : a ≠ 0 := R.ds_nc
  have hFF : R.F * R.Finv = 1 := mul_eq_one_comm.1 R.F_inv
  have hdot : ∀ x y : Idx n → ℝ, R.toPrimitiveRealization.Gb (R.Finvᵀ *ᵥ x) (R.Finvᵀ *ᵥ y) = ∑ i, R.σ i * x i * y i := fun x y => by
    rw [PrimitiveRealization.Gb_apply, PaperI.Hist.frame_dot R.G R.F R.Finv R.F_inv R.σ R.σ_sign R.frame]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨d, hd⟩ : ∃ d : Idx n → ℝ, R.ds = R.Finvᵀ *ᵥ d := ⟨R.Fᵀ *ᵥ R.ds, by
    rw [mulVec_mulVec, ← transpose_mul, hFF, transpose_one, one_mulVec]⟩
  have hinj : ∀ x : Idx n → ℝ, x ≠ 0 → R.Finvᵀ *ᵥ x ≠ 0 := fun x hx h0 => hx (by
    have := congrArg (fun v => R.Fᵀ *ᵥ v) h0
    simpa [mulVec_mulVec, ← transpose_mul, R.F_inv] using this)
  have key : ∀ x : Idx n → ℝ, x ≠ 0 → ∑ i, R.σ i * d i * x i = 0 → (∑ i, R.σ i * x i * x i) / a < 0 := fun x hx h0 => by
    have := hsig (R.Finvᵀ *ᵥ x) (by rw [hd, hdot]; exact h0) (hinj x hx)
    rwa [hdot] at this
  have hae : a = ∑ i, R.σ i * d i * d i := by rw [ha, hd, hdot]
  -- the sign of the history direction
  obtain ⟨s, hs, hsa⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * a := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hneg : ∀ q : ℝ, q / a < 0 → s * q < 0 := fun q hq => by
    have h1 : s * q = (q / a) * (s * a) := by field_simp
    rw [h1]; exact mul_neg_of_neg_of_pos hq hsa
  obtain ⟨i₀, hi₀⟩ : ∃ i, R.σ i = s := by
    by_contra hc
    push Not at hc
    have h1 : ∀ i, R.σ i = -s := fun i => opposite_sign (R.σ_sign i) hs (hc i)
    have : s * a = -∑ i, d i * d i := by
      rw [hae, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [h1]; linear_combination (-(d i * d i)) * hs2
    have h2 : 0 ≤ ∑ i, d i * d i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  have huniq : ∀ j, j ≠ i₀ → R.σ j = -s := by
    intro j hj
    by_contra hc
    have h1 : R.σ j = s := by_contra fun h => hc (opposite_sign (R.σ_sign j) hs h)
    have two : ∀ p q : ℝ, ∀ f : Idx n → ℝ, ∑ i, f i * (Pi.single i₀ p + Pi.single j q : Idx n → ℝ) i = f i₀ * p + f j * q := fun p q f => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      simp [Pi.single_apply]
    have hval : ∀ p q : ℝ, (Pi.single i₀ p + Pi.single j q : Idx n → ℝ) i₀ = p ∧ (Pi.single i₀ p + Pi.single j q : Idx n → ℝ) j = q := fun p q => by
      constructor <;> simp [hj, Ne.symm hj]
    have contra : ∀ p q : ℝ, (p ≠ 0 ∨ q ≠ 0) → d i₀ * p + d j * q = 0 → False := by
      intro p q hpq h0
      obtain ⟨v1, v2⟩ := hval p q
      have hx : (Pi.single i₀ p + Pi.single j q : Idx n → ℝ) ≠ 0 := fun h => by
        rw [h] at v1 v2
        rcases hpq with h' | h'
        · exact h' v1.symm
        · exact h' v2.symm
      have h2 := hneg _ (key _ hx (by rw [two, hi₀, h1]; linear_combination s * h0))
      rw [two, hi₀, h1, v1, v2] at h2
      have h3 : s * (s * p * p + s * q * q) = p * p + q * q := by linear_combination (p * p + q * q) * hs2
      rw [h3] at h2
      nlinarith [mul_self_nonneg p, mul_self_nonneg q]
    by_cases hz : d i₀ = 0 ∧ d j = 0
    · exact contra 1 0 (Or.inl one_ne_zero) (by rw [hz.1, hz.2]; ring)
    · refine contra (d j) (-d i₀) ?_ (by ring)
      by_contra h
      push Not at h
      exact hz ⟨neg_eq_zero.1 h.2, h.1⟩
  -- number the frame with the history direction first
  let τ : Idx n ≃ Fin 4 := e.trans (Equiv.swap (e i₀) 0)
  have hτ : τ i₀ = 0 := by simp [τ]
  have hdiag : (diagonal R.σ).submatrix τ.symm τ.symm = s • eta := by
    rw [submatrix_diagonal_equiv, eta, ← diagonal_smul]
    congr 1
    funext k
    show R.σ (τ.symm k) = s * (![1, -1, -1, -1] : Fin 4 → ℝ) k
    by_cases hk : k = 0
    · rw [hk, ← hτ, τ.symm_apply_apply, hi₀, hτ]; simp
    · rw [huniq _ fun h => hk (by rw [← hτ, ← h, τ.apply_symm_apply])]
      fin_cases k
      · exact absurd rfl hk
      all_goals simp
  have hG : R.G = R.Finvᵀ * diagonal R.σ * R.Finv := by
    rw [← R.frame]
    calc R.G = (R.F * R.Finv)ᵀ * R.G * (R.F * R.Finv) := by rw [hFF]; simp
      _ = _ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨s, hs, R.Finv.submatrix τ.symm e.symm, ?_, ?_⟩
  · intro h0
    have h1 : (R.F.submatrix e.symm τ.symm) * (R.Finv.submatrix τ.symm e.symm) = 1 := by
      rw [submatrix_mul_equiv, hFF, submatrix_one_equiv]
    have := congrArg Matrix.det h1
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  · rw [← hdiag, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, ← hG]; rfl

theorem OnSheet.det_ne {s : ℝ} (hs : s ^ 2 = 1) {g : M4} (h : OnSheet s g) : g.det ≠ 0 := by
  obtain ⟨B, hB, rfl⟩ := h
  rw [det_mul, det_mul, det_transpose, det_smul, eta_det, Fintype.card_fin]
  have : s ^ 4 = 1 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hs]; norm_num
  rw [this]
  exact mul_ne_zero (mul_ne_zero hB (by norm_num)) hB

theorem OnSheet.symm {s : ℝ} {g : M4} (h : OnSheet s g) : gᵀ = g := by
  obtain ⟨B, -, rfl⟩ := h
  have : (s • eta)ᵀ = s • eta := by rw [transpose_smul, eta, diagonal_transpose]
  rw [transpose_mul, transpose_mul, transpose_transpose, this, Matrix.mul_assoc]

/-- **The metrics of one signature are open** among the symmetric ones. -/
theorem sheet_open {s : ℝ} (hs : s ^ 2 = 1) {g : M4} (h : OnSheet s g) : ∀ᶠ g' in nhds g, g'ᵀ = g' → OnSheet s g' := by
  filter_upwards [inertia_open 4 g h.symm (h.det_ne hs)] with g' h1 h2
  obtain ⟨B, hB, hg⟩ := h
  obtain ⟨A, hA, hg'⟩ := h1 h2
  exact ⟨B * A, by rw [det_mul]; exact mul_ne_zero hB hA, by rw [hg', hg, transpose_mul]; simp only [Matrix.mul_assoc]⟩

end QEG.Unification.Chain
