module

public import QEG.PaperI.FPUniqueGeneral
public import QEG.PaperI.ONaturality

/-!
# Paper I: the tensor pole for an arbitrary nondegenerate symmetric metric

The carrier comparison `G` of the flat state is any nondegenerate symmetric matrix (the signature is
derived later, Theorem «Lorentzian signature»). The pullback group is `O(G)`, acting on covectors
through `O(G⁻¹)`; `O_natural_gen` transports the isometry invariance of the Hessian to the
quadratic symbol, and `tensor_pole_gen` (FFT for `O(G⁻¹)` and `fp_unique_general`) gives the
Fierz–Pauli symbol with the inverse metric.
-/

@[expose] public section
open Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral
namespace QEG.PaperI.GenMetric
variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- **Theorem «Carrier-determined primitive tensor pole», for any nondegenerate symmetric metric.**
`M` is the inverse metric contracting covectors. -/
theorem tensor_pole_gen (hFFT : Cited.FFTOrthogonalSymbols) (M : Matrix (Idx n) (Idx n) ℝ)
    (hM : Mᵀ = M) (hMu : IsUnit M.det) (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (hO : ∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * M * B = M → ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      Hᵀ = H → symbolQ c (B *ᵥ k) (B * H * Bᵀ) = symbolQ c k H)
    (hgauge : ∀ (k ξ : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k (H + gaugeM k ξ) - symbolQ c k H - symbolQ c k (gaugeM k ξ) = 0) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k H = u * Lgen (M := M) ![-1, 2, -2, 1] k H := by
  obtain ⟨a, ha⟩ := hFFT n M hM hMu.ne_zero c hO
  have hgs : ∀ k ξ : Idx n → ℝ, (gaugeM k ξ)ᵀ = gaugeM k ξ := fun k ξ => by
    simp [gaugeM, Matrix.transpose_add, add_comm]
  have hN : 2 ≤ Fintype.card (Idx n) := by simp
  obtain ⟨h0, h1, h2⟩ := fp_unique_general M hM hMu hN a (fun k ξ H hH => by
    have := hgauge k ξ H hH
    rwa [ha k _ (by rw [Matrix.transpose_add, hH, hgs]), ha k H hH, ha k _ (hgs k ξ)] at this)
  have hline : a = ![-a 3, 2 * a 3, -2 * a 3, a 3] := by
    funext i; fin_cases i <;> simp [h0, h1, h2]
  exact ⟨a 3, fun k H hH => by rw [ha k H hH, lgen_fp_line _ a hline]⟩

/-- **`O(G)`-naturality of the quadratic symbol from the isometry invariance of the Hessian, any
metric.** The pullback group is `O(G)`; on covectors it acts through `O(G⁻¹)`. -/
theorem O_natural_gen (hU : Cited.SymbolUnique (W n)) (G : Matrix (Idx n) (Idx n) ℝ) (hG : Gᵀ = G)
    (hGu : IsUnit G.det) (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (D2 : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℂ)
    (hK : HasSymbol D2 (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K))
    (hinv : ∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * G * B = G →
      ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      D2 (pull (Pt B) B h) (pull (Pt B) B g) = D2 h g) :
    ∀ A : Matrix (Idx n) (Idx n) ℝ, Aᵀ * G⁻¹ * A = G⁻¹ → ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      Hᵀ = H → symbolQ c (A *ᵥ k) (A * H * Aᵀ) = symbolQ c k H := by
  intro A hA k H _
  have hMG : G⁻¹ * G = 1 := nonsing_inv_mul _ hGu
  have hMu : IsUnit (G⁻¹).det := Matrix.isUnit_nonsing_inv_det _ hGu
  have hAdet : A.det * A.det = 1 := by
    have e := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
    have : (A.det * A.det - 1) * (G⁻¹).det = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hMu.ne_zero
  have hAu : IsUnit A.det := IsUnit.of_mul_eq_one _ hAdet
  have hAi : A * A⁻¹ = 1 := mul_nonsing_inv _ hAu
  -- `A G Aᵀ = G`
  have hAG : A * G * Aᵀ = G := by
    have e1 : A * G * Aᵀ * G⁻¹ * A = A := by
      calc A * G * Aᵀ * G⁻¹ * A = A * G * (Aᵀ * G⁻¹ * A) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hA, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGu, Matrix.mul_one]
    have e2 : A * G * Aᵀ * G⁻¹ = 1 := by
      calc A * G * Aᵀ * G⁻¹ = A * G * Aᵀ * G⁻¹ * A * A⁻¹ := by
            rw [Matrix.mul_assoc _ A, hAi, Matrix.mul_one]
        _ = 1 := by rw [e1, hAi]
    calc A * G * Aᵀ = A * G * Aᵀ * (G⁻¹ * G) := by rw [hMG, Matrix.mul_one]
      _ = G := by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  set B := Aᵀ
  have hBG : Bᵀ * G * B = G := by simp only [B, Matrix.transpose_transpose]; exact hAG
  have hBi : (A⁻¹)ᵀ * B = 1 := by
    simp only [B]; rw [← Matrix.transpose_mul, hAi, Matrix.transpose_one]
  have hBd : |B.det| = 1 := by
    simp only [B, Matrix.det_transpose]
    have : |A.det| * |A.det| = 1 := by rw [← abs_mul, hAdet, abs_one]
    nlinarith [abs_nonneg A.det]
  have hKt := symbol_tensor hU K D2 hK hKc hKb B (A⁻¹)ᵀ hBi hBd (hinv B hBG)
  have := symbolQ_transform c K hQ B hKt k H
  simp only [B, Matrix.transpose_transpose] at this
  exact this.symm

/-- **The tensor pole from relabelling and isometry invariance, any metric.** -/
theorem tensor_pole_natural_gen (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n))
    (G : Matrix (Idx n) (Idx n) ℝ) (hG : Gᵀ = G) (hGu : IsUnit G.det)
    (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (hKs : ∀ k, (K k)ᵀ = K k)
    (D2 : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℂ)
    (hK : HasSymbol D2 (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K))
    (hann : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ ζ ∈ Test (W n) (Fintype.card (Idx n)), D2 h (relabOp ζ) = 0)
    (hinv : ∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * G * B = G →
      ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      D2 (pull (Pt B) B h) (pull (Pt B) B g) = D2 h g) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k H = u * Lgen (M := G⁻¹) ![-1, 2, -2, 1] k H := by
  have hMs : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG]
  have hMu : IsUnit (G⁻¹).det := Matrix.isUnit_nonsing_inv_det _ hGu
  exact tensor_pole_gen hFFT G⁻¹ hMs hMu c (O_natural_gen hU G hG hGu c K hQ D2 hK hKc hKb hinv)
    (gauge_from_hessian hU c K hQ hKs D2 hK hKc hKb hann)

end QEG.PaperI.GenMetric
