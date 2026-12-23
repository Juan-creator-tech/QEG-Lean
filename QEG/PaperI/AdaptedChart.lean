module

public import QEG.PaperI.OnePostulate
public import QEG.PaperI.ReducedOnRealization
public import QEG.PaperI.ModeSymplectic

/-!
# Paper I, Proposition «Covariant symplectic structure» (l. 3796): the chain's chart is adapted

The global flat chart of the chain is taken in a sign frame of the comparison (`globalFlatChart_diag`), so the
comparison of the chain's realization is `diag σ`, `σ = ±1`. By Theorem «Lorentzian signature» (clause 3 of
`paperI_one_postulate`) all signs but one are equal (`signs_of_lorentzian`). So the hypotheses of `coeff_TT` on the
chart hold on the chain (`OneChain.coeff_TT`): «flat coordinates adapted to the history direction» are a theorem of the
chain, not a supposition.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Density

local notation "N" n => Fintype.card (Idx n × Idx n)

/-- **A diagonal form of Lorentzian type has all signs but one equal**: if the form is of the opposite sign to
`B(ds, ds)` on the nonzero vectors orthogonal to `ds`, at most one index has the sign of `B(ds, ds)`. -/
theorem signs_of_lorentzian {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (ds : ι → ℝ) (hnc : ds ⬝ᵥ (diagonal σ *ᵥ ds) ≠ 0)
    (hL : ∀ ξ, ds ⬝ᵥ (diagonal σ *ᵥ ξ) = 0 → ξ ≠ 0 → ξ ⬝ᵥ (diagonal σ *ᵥ ξ) / ds ⬝ᵥ (diagonal σ *ᵥ ds) < 0)
    (z₀ : ι) : ∃ z : ι, ∃ s : ℝ, s ^ 2 = 1 ∧ (∀ i, i ≠ z → σ i = s) ∧
      0 < σ z * ds ⬝ᵥ (diagonal σ *ᵥ ds) := by
  classical
  set t := ds ⬝ᵥ (diagonal σ *ᵥ ds) with ht
  set τ : ℝ := if 0 < t then 1 else -1 with hτ
  have key : ∀ i j, i ≠ j → σ i = τ → σ j = τ → False := by
    intro i j hij hi hj
    -- a nonzero vector of `span{e_i, e_j}` orthogonal to `ds`
    set a : ℝ := if ds i = 0 ∧ ds j = 0 then 1 else σ j * ds j
    set b : ℝ := if ds i = 0 ∧ ds j = 0 then 0 else -(σ i * ds i)
    set v : ι → ℝ := Pi.single i a + Pi.single j b
    have hvi : v i = a := by simp [v, Pi.single_apply, hij]
    have hvj : v j = b := by simp [v, Pi.single_apply, hij.symm]
    have hv : ∀ k, k ≠ i → k ≠ j → v k = 0 := fun k hki hkj => by simp [v, Pi.single_apply, hki, hkj]
    have hsum : ∀ f : ι → ℝ, ∑ k, f k * v k = f i * a + f j * b := fun f => by
      simp only [v, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      simp [Pi.single_apply]
    have horth : ds ⬝ᵥ (diagonal σ *ᵥ v) = 0 := by
      have : ds ⬝ᵥ (diagonal σ *ᵥ v) = ∑ k, (ds k * σ k) * v k := by
        simp [dotProduct, mulVec_diagonal, mul_assoc]
      rw [this, hsum]
      by_cases h0 : ds i = 0 ∧ ds j = 0
      · simp [a, b, h0]
      · simp only [a, b, if_neg h0]; ring
    have hne : v ≠ 0 := by
      intro h0
      have h1 : a = 0 := by rw [← hvi, h0]; rfl
      have h2 : b = 0 := by rw [← hvj, h0]; rfl
      by_cases hd : ds i = 0 ∧ ds j = 0
      · simp [a, hd] at h1
      · simp only [a, b, if_neg hd] at h1 h2
        have hsi : σ i ≠ 0 := by rcases hσ i with h | h <;> rw [h] <;> norm_num
        have hsj : σ j ≠ 0 := by rcases hσ j with h | h <;> rw [h] <;> norm_num
        exact hd ⟨by simpa [hsi] using h2, by simpa [hsj] using h1⟩
    have hq : v ⬝ᵥ (diagonal σ *ᵥ v) = τ * (a ^ 2 + b ^ 2) := by
      have : v ⬝ᵥ (diagonal σ *ᵥ v) = ∑ k, (v k * σ k) * v k := by
        simp [dotProduct, mulVec_diagonal, mul_assoc]
      rw [this, hsum, hvi, hvj, hi, hj]; ring
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases (lt_or_eq_of_le (add_nonneg (sq_nonneg a) (sq_nonneg b))) with h | h
      · exact h
      · exfalso; apply hne
        have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        funext k
        by_cases hk : k = i
        · subst hk; rw [hvi, ha]; rfl
        · by_cases hk' : k = j
          · subst hk'; rw [hvj, hb]; rfl
          · exact hv k hk hk'
    have := hL v horth hne
    rw [hq] at this
    have hτt : 0 < τ * t := by
      by_cases h : 0 < t
      · simp [τ, h]
      · have : t < 0 := lt_of_le_of_ne (not_lt.1 h) hnc
        simp [τ, h]; linarith
    have : τ * (a ^ 2 + b ^ 2) / t * (τ * t) < 0 := mul_neg_of_neg_of_pos this hτt
    have e : τ * (a ^ 2 + b ^ 2) / t * (τ * t) = τ ^ 2 * (a ^ 2 + b ^ 2) := by field_simp
    have hτ2 : τ ^ 2 = 1 := by by_cases h : 0 < t <;> simp [τ, h]
    rw [e, hτ2, one_mul] at this; linarith
  have hτ2 : τ ^ 2 = 1 := by by_cases h : 0 < t <;> simp [τ, h]
  have hστ : ∀ i, σ i = τ ∨ σ i = -τ := fun i => by
    rcases hσ i with h | h <;> by_cases h' : 0 < t <;> simp [τ, h, h']
  have hτt : 0 < τ * t := by
    by_cases h : 0 < t
    · simp [τ, h]
    · have : t < 0 := lt_of_le_of_ne (not_lt.1 h) hnc
      simp [τ, h]; linarith
  by_cases hz : ∃ z, σ z = τ
  · obtain ⟨z, hz⟩ := hz
    refine ⟨z, -τ, by rw [neg_sq, hτ2], fun i hi => ?_, by rw [hz]; exact hτt⟩
    rcases hστ i with h | h
    · exact (key i z hi h hz).elim
    · exact h
  · exfalso
    push_neg at hz
    have hall : ∀ i, σ i = -τ := fun i => (hστ i).resolve_left (hz i)
    have ht' : t = -τ * ∑ i, ds i ^ 2 := by
      rw [ht]; simp only [dotProduct, mulVec_diagonal, hall, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have : τ * t = -(τ ^ 2) * ∑ i, ds i ^ 2 := by rw [ht']; ring
    rw [this, hτ2] at hτt
    have : 0 ≤ ∑ i, ds i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith

/-- The inverse of a sign matrix is itself. -/
theorem inv_diagonal_sign {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    (diagonal σ)⁻¹ = diagonal σ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; rcases hσ i with h | h <;> rw [h] <;> norm_num

variable {n : ℕ}

/-- **The comparison of the chain is a sign matrix** (`globalFlatChart_diag`): the realization of the chain is
read in the adapted global flat chart. -/
theorem OneChain.prim_G_diag {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension}
    {hI : Cited.InertiaOpen} {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates}
    {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n} (C : OneChain W hW hODE hI hCN hGF hCF K) :
    ∃ σ : Idx n → ℝ, (∀ μ, σ μ = 1 ∨ σ μ = -1) ∧ C.prim.G = diagonal σ :=
  (C.S.toSection hW).toUnmarked.globalFlatChart_diag hI hCN hGF

/-- **A Lorentzian frame of the chain whose time axis lies in the cone of the history covector**: in the chain's
chart the comparison is `diag σ`; by Theorem «Lorentzian signature and timelike history direction» (l. 2648) all signs
but one, `σ z`, are equal, and `σ z` has the sign of the history covector, so the slices `x^z = t` are Cauchy
surfaces of the flat carrier. -/
theorem OneChain.adapted {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension}
    {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates}
    {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n} (C : OneChain W hW hODE inertia_open hCN hGF hCF K)
    (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2)))
    (hOT : Cited.FiniteDimOneParameter (ttS n)) (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (hQF : FieldFock.Cited.QuasiFreeCriterion) :
    ∃ σ : Idx n → ℝ, (∀ μ, σ μ = 1 ∨ σ μ = -1) ∧ C.prim.G = diagonal σ ∧
      ∃ z : Idx n, ∃ s : ℝ, s ^ 2 = 1 ∧ (∀ i, i ≠ z → σ i = s) ∧
        0 < σ z * C.prim.Gb C.ds C.ds := by
  obtain ⟨σ, hσ, hG⟩ := C.prim_G_diag
  obtain ⟨-, -, -, hL, -⟩ :=
    paperI_one_postulate W hW hODE hCN hGF hCF K C hH hO hOT hSF hSO hFFT hU hQF
  have hb : ∀ x y, C.prim.Gb x y = x ⬝ᵥ (diagonal σ *ᵥ y) := fun x y => by
    rw [C.prim.Gb_apply, hG, inv_diagonal_sign hσ]
  rw [hb]
  refine ⟨σ, hσ, hG, signs_of_lorentzian σ hσ C.ds ?_ ?_ (.inl 0)⟩
  · rw [← hb]; exact C.ds_nc
  · intro ξ h₁ h₂
    have := hL ξ (by rw [hb]; exact h₁) h₂
    rwa [hb, hb] at this

/-- **The transverse–traceless coefficients of the chain** (Proposition l. 3796, via `coeff_TT`): on the chain's
realization, with no supposition left on the chart. -/
theorem OneChain.coeff_TT {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension}
    {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates}
    {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n} (C : OneChain W hW hODE inertia_open hCN hGF hCF K)
    (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2)))
    (hOT : Cited.FiniteDimOneParameter (ttS n)) (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (hQF : FieldFock.Cited.QuasiFreeCriterion) :
    ∃ σ : Idx n → ℝ, C.prim.G = diagonal σ ∧ ∃ z : Idx n,
    ∃ Co : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ, densitySym Co = C.prim.K ∧ (∀ μ ν p q, Co μ ν p q = Co ν μ p q) ∧
      (∀ μ ν p q, Co μ ν p q = Co μ ν q p) ∧ ∃ κ : ℝ, κ ≠ 0 ∧
      (∀ x y, IsTTval σ z x → IsTTval σ z y → ∑ p, ∑ q, Co z z p q * (y q * x p) = κ * ∑ p, y p * x p) ∧
      ∀ i, i ≠ z → ∀ x y, IsTTval σ z x → IsTTval σ z y → ∑ p, ∑ q, Co z i p q * (y q * x p) = 0 := by
  obtain ⟨σ, hσ, hG, z, s, hs2, hs, -⟩ := C.adapted hH hO hOT hSF hSO hFFT hU hQF
  exact ⟨σ, hG, z, C.prim.coeff_TT hFFT hU hσ hG z hs hs2⟩

/-- An enumeration of the spacetime indices that puts a given index first. -/
theorem exists_enum_first (z : Idx 2) : ∃ e : Idx 2 ≃ Fin 4, e.symm 0 = z := by
  have hc : Fintype.card (Idx 2) = 4 := by simp
  let e₀ := Fintype.equivFinOfCardEq hc
  refine ⟨(Equiv.swap z (e₀.symm 0)).trans e₀, ?_⟩
  simp [Equiv.symm_trans_apply]

open Modes Symplectic in
/-- **Covariant symplectic structure of the chain** (Proposition l. 3796): on the chain of Paper I, in four
dimensions (`n + 2 = 4`, clause 6 of `paperI_one_postulate`), the conserved current of two transverse–traceless
solutions integrates to the reduced symplectic form of their modes. The flat coordinates adapted to the history
Cauchy surfaces are the slices `x^z = t` of `OneChain.adapted`, whose time axis `z` is timelike as the history
covector (the text's `Σ` is any Cauchy surface; independence of `Σ` is `omega_slice_independent`). Nothing is supposed
of the chart. -/
theorem OneChain.symplectic_modes {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension}
    {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates}
    {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W 2} (C : OneChain W hW hODE inertia_open hCN hGF hCF K)
    (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2)))
    (hOT : Cited.FiniteDimOneParameter (ttS 2)) (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2)))
    (hQF : FieldFock.Cited.QuasiFreeCriterion) (b : Bases) :
    ∃ σ : Idx 2 → ℝ, C.prim.G = diagonal σ ∧ ∃ e : Idx 2 ≃ Fin 4, 0 < σ (e.symm 0) * C.prim.Gb C.ds C.ds ∧
    ∃ Co : Idx 2 → Idx 2 → Fin (N 2) → Fin (N 2) → ℝ, densitySym Co = C.prim.K ∧ ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ h₁ h₂ : ST → Fin (N 2) → ℝ, IsTTfield σ e h₁ → IsTTfield σ e h₂ → ∀ t,
        ∫ x, curr (fun μ ν => Co (e.symm μ) (e.symm ν)) h₁ h₂ 0 (t, x) =
          ∫ k, ∑ r, (coord b (mom e κ h₁ t) r k * coord b (slice e h₂ t) r k -
            coord b (mom e κ h₂ t) r k * coord b (slice e h₁ t) r k) := by
  obtain ⟨σ, hσ, hG, z, s, hs2, hs, hz⟩ := C.adapted hH hO hOT hSF hSO hFFT hU hQF
  obtain ⟨e, he⟩ := exists_enum_first z
  subst he
  exact ⟨σ, hG, e, hz, realization_modes C.prim hFFT hU hσ hG e hs hs2 b⟩

end QEG.PaperI
