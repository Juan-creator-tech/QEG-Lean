module

public import QEG.PaperI.ProjectorSpectral

/-!
# Fierz–Pauli uniqueness for every nondegenerate symmetric metric

`fp_unique_general`: for any nondegenerate symmetric `G` (any signature, at least two components),
a two-derivative quadratic tensor symbol whose first variation vanishes on every relabelling has the
Fierz–Pauli ratios `(−1, 2, −2, 1)`. The test data are built from `G` itself: a non-isotropic `k`
and a non-isotropic `w` that is `G`-orthogonal to it (`exists_orth_nonisotropic`), so no null frame
and no signature are presupposed.
-/

@[expose] public section
open Matrix

namespace QEG.FPGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero symmetric matrix has a non-isotropic vector. -/
theorem exists_k2_ne (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (hne : M ≠ 0) : ∃ k : ι → ℝ, k2 M k ≠ 0 := by
  by_contra h
  push Not at h
  apply hne
  ext i j
  have hii := h (Pi.single i 1)
  have hjj := h (Pi.single j 1)
  have hij := h (Pi.single i 1 + Pi.single j 1)
  simp only [k2, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single,
    one_mul] at hii hjj hij
  have hsym : M j i = M i j := by
    have := congrFun (congrFun hM i) j; rw [Matrix.transpose_apply] at this; exact this
  simp only [MulOpposite.op_one, one_smul, col_apply] at hii hjj hij
  rw [Matrix.zero_apply]; linarith

theorem dot_M_symm (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (x y : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- **A non-isotropic vector `M`-orthogonal to a non-isotropic `k`** (dimension at least two). -/
theorem exists_orth_nonisotropic (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (hMu : IsUnit M.det)
    (hN : 2 ≤ Fintype.card ι) (k : ι → ℝ) (hk : k2 M k ≠ 0) :
    ∃ w : ι → ℝ, w ⬝ᵥ (M *ᵥ k) = 0 ∧ k2 M w ≠ 0 := by
  classical
  set proj : (ι → ℝ) → (ι → ℝ) := fun y => y - ((y ⬝ᵥ (M *ᵥ k)) / k2 M k) • k with hproj
  have hpC : ∀ y, proj y ⬝ᵥ (M *ᵥ k) = 0 := by
    intro y; simp only [hproj, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have hk' : k ⬝ᵥ (M *ᵥ k) ≠ 0 := hk
    unfold k2; field_simp; ring
  -- a nonzero vector of the complement
  obtain ⟨w0, hw0C, hw0⟩ : ∃ w0, w0 ⬝ᵥ (M *ᵥ k) = 0 ∧ w0 ≠ 0 := by
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    by_contra hcon
    push Not at hcon
    have hi := hcon (proj (Pi.single i 1)) (hpC _)
    have hj := hcon (proj (Pi.single j 1)) (hpC _)
    simp only [hproj, sub_eq_zero] at hi hj
    set ci := (Pi.single i (1:ℝ) ⬝ᵥ (M *ᵥ k)) / k2 M k
    set cj := (Pi.single j (1:ℝ) ⬝ᵥ (M *ᵥ k)) / k2 M k
    have e1 := congrFun hi i; have e2 := congrFun hi j
    have e3 := congrFun hj i; have e4 := congrFun hj j
    simp [Pi.single_apply, hij, Ne.symm hij] at e1 e2 e3 e4
    -- `1 = ci k_i`, `0 = ci k_j`, `0 = cj k_i`, `1 = cj k_j`
    have : ci ≠ 0 := by intro h0; rw [h0, zero_mul] at e1; exact one_ne_zero e1
    have hkj : k j = 0 := by
      rcases e2 with h | h
      · exact absurd h this
      · exact h
    rw [hkj, mul_zero] at e4; exact one_ne_zero e4
  -- a complement vector pairing nontrivially with `w0`
  have hMw0 : M *ᵥ w0 ≠ 0 := by
    intro h0; apply hw0
    have := congrArg (fun v => M⁻¹ *ᵥ v) h0
    simpa [mulVec_mulVec, nonsing_inv_mul _ hMu] using this
  set y := proj (M *ᵥ w0)
  have hyC := hpC (M *ᵥ w0)
  have hyw : y ⬝ᵥ (M *ᵥ w0) ≠ 0 := by
    simp only [y, hproj, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have hk0 : k ⬝ᵥ (M *ᵥ w0) = 0 := by rw [dot_M_symm M hM]; exact hw0C
    rw [hk0, mul_zero, sub_zero]
    intro h; exact hMw0 (dotProduct_self_eq_zero.1 h)
  -- polarization
  by_cases h1 : k2 M w0 = 0
  · by_cases h2 : k2 M y = 0
    · refine ⟨w0 + y, by rw [add_dotProduct, hw0C, hyC, add_zero], fun h3 => hyw ?_⟩
      unfold k2 at h1 h2 h3
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2,
        dot_M_symm M hM w0 y] at h3
      linarith
    · exact ⟨y, hyC, h2⟩
  · exact ⟨w0, hw0C, h1⟩

/-- **Uniqueness of the Fierz–Pauli coefficients for every nondegenerate symmetric `G`** (any
signature, `D ≥ 2` components): if the first variation vanishes for every symmetric `H`, every `k`
and every `ξ`, then `(a₁, a₂, a₃, a₄)` is a multiple of `(−1, 2, −2, 1)`. The restriction to this family of
coefficients is the first fundamental theorem for orthogonal symbols (`Cited.FFTOrthogonalSymbols`), as applied in
`FlatRealization.tensor_pole_model`. -/
theorem fp_unique_general (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (hMu : IsUnit M.det)
    (hN : 2 ≤ Fintype.card ι) (a : Fin 4 → ℝ)
    (h : ∀ (k ξ : ι → ℝ) (H : Matrix ι ι ℝ), Hᵀ = H →
      Lgen (M := M) a k (H + gaugeM k ξ) - Lgen (M := M) a k H - Lgen (M := M) a k (gaugeM k ξ) = 0) :
    a 0 = -a 3 ∧ a 1 = 2 * a 3 ∧ a 2 = -2 * a 3 := by
  have hne : M ≠ 0 := by
    intro h0
    haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    rw [h0, Matrix.det_zero] at hMu
    exact not_isUnit_zero hMu
  obtain ⟨k, hk⟩ := exists_k2_ne M hM hne
  obtain ⟨w, hwk, hw⟩ := exists_orth_nonisotropic M hM hMu hN k hk
  have hkw : k ⬝ᵥ (M *ᵥ w) = 0 := by rw [dot_M_symm M hM]; exact hwk
  have V := fun ξ H hH => (firstVar_general hM a k ξ H hH).symm.trans (h k ξ H hH)
  -- test A: `ξ = w`, `H = w ⊙ k`
  have hA := V w (gaugeM w k) (by simp [gaugeM, Matrix.transpose_add, add_comm])
  have eA : M *ᵥ (gaugeM w k *ᵥ (M *ᵥ k)) = k2 M k • (M *ᵥ w) := by
    simp only [gaugeM, add_mulVec, vmv_mulVec, hwk, zero_smul, add_zero, mulVec_smul]; rfl
  rw [eA, hwk] at hA
  simp only [dotProduct_smul, smul_eq_mul, mul_zero, zero_mul, add_zero] at hA
  have c1 : 4 * a 0 + 2 * a 1 = 0 := by
    have : k2 M k * (k2 M k * k2 M w) ≠ 0 := mul_ne_zero hk (mul_ne_zero hk hw)
    exact (mul_eq_zero.1 (show (4 * a 0 + 2 * a 1) * (k2 M k * (k2 M k * k2 M w)) = 0 by
      unfold k2 at hA ⊢; linarith)).resolve_right this
  -- test B1: `ξ = k`, `H = w ⊗ w`
  have hB := V k (vecMulVec w w) (by simp [Matrix.transpose_vecMulVec])
  simp only [vmv_mulVec, hwk, zero_smul, mulVec_zero, dotProduct_zero, smul_eq_mul, mul_zero,
    zero_mul, zero_add, trace_mul_vmv] at hB
  have c3 : 2 * a 2 + 4 * a 3 = 0 := by
    have : k2 M k * k2 M w * k2 M k ≠ 0 := mul_ne_zero (mul_ne_zero hk hw) hk
    exact (mul_eq_zero.1 (show (2 * a 2 + 4 * a 3) * (k2 M k * k2 M w * k2 M k) = 0 by
      unfold k2 at hB ⊢; linarith)).resolve_right this
  -- test B2: `ξ = k`, `H = k ⊗ k`
  have hC := V k (vecMulVec k k) (by simp [Matrix.transpose_vecMulVec])
  simp only [vmv_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    trace_mul_vmv] at hC
  have c2 : 2 * a 1 + 2 * a 2 = 0 := by
    have hk3 : k2 M k * k2 M k * k2 M k ≠ 0 := mul_ne_zero (mul_ne_zero hk hk) hk
    rw [c1, c3] at hC
    have e : (M *ᵥ k) ⬝ᵥ k = k ⬝ᵥ (M *ᵥ k) := dotProduct_comm _ _
    have : (2 * a 1 + 2 * a 2) * (k2 M k * k2 M k * k2 M k) = 0 := by
      unfold k2; rw [e] at hC; linarith [hC]
    exact (mul_eq_zero.1 this).resolve_right hk3
  refine ⟨by linarith, by linarith, by linarith⟩

end QEG.FPGeneral
