module

public import Mathlib

/-!
# Paper III, §§3–4: the degree ledger and the absence of sectoral factors

* `degree_ledger` (Thm. 4.1): for an additive grading of the dimension group in which length,
  time and mass have degree one (rank-one collapse) and the transported current has degree zero,
  the defining relations give action degree `2`, frequency `-1`, curvature `-2`, and degree `0`
  for `c`, `K_e`, `μ`, `ε`, `Z`, `Y`, `α` and the Newton coefficient.
* `chart_rescaling`, `degree_zero_invariant` (Thm. 4.4): in a chart `L_ref` a quantity of degree
  `p` is `κ L_ref^p`; a change of chart multiplies it by `λ^p`, so the degree-zero outputs are
  unchanged.
* `no_sectoral_factor` (Prop. 3.3, Prop. 4.5): an evaluation that is a function of the carrier data
  cannot carry an independent scalar factor: a factor `c` with `c · F(d) = F(d)` on data where the
  evaluation is nonzero is `1`.
-/

@[expose] public section

namespace QEG.PaperIII

/-- The degree ledger, from the rank-one collapse and the defining relations. -/
theorem degree_ledger {G : Type*} [CommGroup G] (d : G →* Multiplicative ℤ)
    (L T M E P A f κ c Q I Ke μ ε Z Y α Gn : G)
    (hL : d L = Multiplicative.ofAdd 1) (hT : d T = Multiplicative.ofAdd 1)
    (hM : d M = Multiplicative.ofAdd 1) (hI : d I = 1)
    (hE : E = M * (L * T⁻¹) ^ 2) (hP : P = M * L * T⁻¹) (hA : A = E * T)
    (hf : f = T⁻¹) (hκ : κ = (L ^ 2)⁻¹) (hc : c = L * T⁻¹)
    (hQ : Q = I * T) (hKe : E = Ke * Q ^ 2 * L⁻¹) (hKε : Ke * ε = 1)
    (hμε : c ^ 2 = (μ * ε)⁻¹) (hZ : Z ^ 2 = μ * ε⁻¹) (hY : Y = Z⁻¹)
    (hα : α = Ke * Q ^ 2 * (A * c)⁻¹) (hG : E = Gn * M ^ 2 * L⁻¹) :
    d E = Multiplicative.ofAdd 1 ∧ d P = Multiplicative.ofAdd 1 ∧
    d A = Multiplicative.ofAdd 2 ∧ d f = Multiplicative.ofAdd (-1) ∧
    d κ = Multiplicative.ofAdd (-2) ∧ d c = 1 ∧ d Q = Multiplicative.ofAdd 1 ∧ d Ke = 1 ∧
    d μ = 1 ∧ d ε = 1 ∧ d Z = 1 ∧ d Y = 1 ∧ d α = 1 ∧ d Gn = 1 := by
  -- work additively: `n x := toAdd (d x)`
  set n : G → ℤ := fun x => Multiplicative.toAdd (d x) with hn
  have nm : ∀ x y, n (x * y) = n x + n y := fun x y => by simp [n]
  have ni : ∀ x, n x⁻¹ = - n x := fun x => by simp [n]
  have np : ∀ x (k : ℕ), n (x ^ k) = k * n x := fun x k => by simp [n]
  have back : ∀ x (k : ℤ), n x = k → d x = Multiplicative.ofAdd k := fun x k h => by
    rw [← h]; rfl
  have nL : n L = 1 := by simp [n, hL]
  have nT : n T = 1 := by simp [n, hT]
  have nM : n M = 1 := by simp [n, hM]
  have nI : n I = 0 := by simp [n, hI]
  have nE : n E = 1 := by rw [hE, nm, np, nm, ni, nL, nT, nM]; norm_num
  have nc : n c = 0 := by rw [hc, nm, ni, nL, nT]; norm_num
  have nQ : n Q = 1 := by rw [hQ, nm, nI, nT]; norm_num
  have nKe : n Ke = 0 := by
    have h := congrArg n hKe; rw [nm, nm, np, ni, nE, nQ, nL] at h; push_cast at h; linarith
  have nε : n ε = 0 := by
    have h := congrArg n hKε; rw [nm, nKe] at h; simpa [n] using h
  have nμ : n μ = 0 := by
    have h := congrArg n hμε; rw [np, ni, nm, nc, nε] at h; push_cast at h; linarith
  have nZ : n Z = 0 := by
    have h := congrArg n hZ; rw [np, nm, ni, nμ, nε] at h; push_cast at h; linarith
  have nA : n A = 2 := by rw [hA, nm, nE, nT]; norm_num
  refine ⟨back _ _ nE, back _ _ (by rw [hP, nm, nm, ni, nM, nL, nT]; norm_num), back _ _ nA,
    back _ _ (by rw [hf, ni, nT]), back _ _ (by rw [hκ, ni, np, nL]; norm_num),
    ?_, back _ _ nQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [n] using nc
  · simpa [n] using nKe
  · simpa [n] using nμ
  · simpa [n] using nε
  · simpa [n] using nZ
  · have : n Y = 0 := by rw [hY, ni, nZ]; norm_num
    simpa [n] using this
  · have : n α = 0 := by rw [hα, nm, nm, np, ni, nm, nKe, nQ, nA, nc]; norm_num
    simpa [n] using this
  · have : n Gn = 0 := by
      have h := congrArg n hG; rw [nm, nm, np, ni, nE, nM, nL] at h; push_cast at h; linarith
    simpa [n] using this

/-- In a chart a quantity of degree `p` reads `κ L_ref^p`; a change of chart multiplies it by
`λ^p`. -/
theorem chart_rescaling (κ L lam : ℝ) (p : ℤ) :
    κ * (lam * L) ^ p = lam ^ p * (κ * L ^ p) := by
  rw [mul_zpow]; ring

/-- Degree-zero outputs do not depend on the chart. -/
theorem degree_zero_invariant (κ L lam : ℝ) : κ * (lam * L) ^ (0 : ℤ) = κ * L ^ (0 : ℤ) := by
  simp

/-- No sectoral factor: an evaluation that depends only on the carrier data carries no
independent scalar factor where it is nonzero. -/
theorem no_sectoral_factor {Data : Type*} (F : Data → ℝ) (c : ℝ) (d : Data)
    (hc : c * F d = F d) (hd : F d ≠ 0) : c = 1 := by
  have : (c - 1) * F d = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hd

open Matrix in
/-- **Theorem S12.1 (full rank)**: the exponent rows of `Δν_Cs, c, h, e, k_B` in the basis
`(L, T, M, Q, Θ)` have determinant `−1`, so the five defining rows determine the SI units. -/
theorem si_rows_det :
    !![(0 : ℤ), -1, 0, 0, 0; 1, -1, 0, 0, 0; 2, -1, 1, 0, 0; 0, 0, 0, 1, 0; 2, -2, 1, 0, -1].det = -1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide
/-- **Theorem S12.1 (electromagnetic values)**: from `α = e²/(2ε₀hc)` and the exact Maxwell identities
`μ₀ε₀c² = 1`, `Z₀ = μ₀c`, `Y₀ = Z₀⁻¹`, `K_e = 1/(4πε₀)`, the SI values depend on `α` alone. -/
theorem si_em (α h e c ε μ Z Y K : ℝ) (hh : h ≠ 0) (he : e ≠ 0) (hc : c ≠ 0) (hα : α ≠ 0)
    (hαdef : α = e ^ 2 / (2 * ε * h * c)) (hμ : μ * ε * c ^ 2 = 1) (hZ : Z = μ * c) (hY : Y = Z⁻¹)
    (hK : K = 1 / (4 * Real.pi * ε)) :
    ε = e ^ 2 / (2 * α * h * c) ∧ μ = 2 * α * h / (e ^ 2 * c) ∧ Z = 2 * α * h / e ^ 2 ∧
      Y = e ^ 2 / (2 * α * h) ∧ K = α * h * c / (2 * Real.pi * e ^ 2) ∧ h / e ^ 2 = Z / (2 * α) := by
  have hε : ε ≠ 0 := by rintro rfl; simp at hμ
  have hε' : ε = e ^ 2 / (2 * α * h * c) := by rw [hαdef]; field_simp
  have hμ' : μ = 2 * α * h / (e ^ 2 * c) := by
    rw [hε'] at hμ; field_simp at hμ ⊢; linarith
  refine ⟨hε', hμ', by rw [hZ, hμ']; field_simp, by rw [hY, hZ, hμ']; field_simp, ?_, ?_⟩
  · rw [hK, hε']; field_simp; ring
  · rw [hZ, hμ']; field_simp

end QEG.PaperIII
