module

public import Mathlib

/-!
# Paper IV, Section 11: covariant derivative on the stationary doublet

Theorem 11.13: on the constant doublet `Φ = (0, v/√2)` with `Y_Φ = 1/2`, the connection term of
`D_μ = ∂_μ − i g τᵃWᵃ/2 − i g' Y_Φ B` gives `−i (v/(2√2)) (g(W¹ − iW²), −gW³ + g'B)`; the lower
component has `T₃ = −1/2`, `Y = 1/2`, `Q = 0`. With `ew_mass_form`, `ew_neutral` (module
`Generations`) this gives the mass matrix.
-/

@[expose] public section

open Matrix Complex

namespace QEG.PaperIV.SectionEleven

/-- Pauli matrices. -/
def τ1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def τ2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def τ3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The connection term on the constant doublet. -/
theorem connection_on_doublet (g g' v W₁ W₂ W₃ B : ℝ) :
    ((g / 2 : ℂ) • ((W₁ : ℂ) • τ1 + (W₂ : ℂ) • τ2 + (W₃ : ℂ) • τ3) + (g' * (1 / 2) * B : ℂ) • 1) *ᵥ
        ![0, ((v / √2 : ℝ) : ℂ)] =
      ![((v / (2 * √2) : ℝ) : ℂ) * (g * (W₁ - I * W₂)),
        ((v / (2 * √2) : ℝ) : ℂ) * (-g * W₃ + g' * B)] := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;>
    simp [τ1, τ2, τ3, mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Charge of the lower component: `Q = T₃ + Y = −1/2 + 1/2 = 0`, with `T₃` the eigenvalue of
`τ³/2` on `(0,1)`. -/
theorem lower_charge :
    ((1 / 2 : ℂ) • τ3) *ᵥ ![0, 1] = (-1 / 2 : ℂ) • ![0, 1] ∧ (-1 / 2 : ℚ) + 1 / 2 = 0 := by
  refine ⟨?_, by norm_num⟩
  ext i; fin_cases i <;> simp [τ3, mulVec, dotProduct, Fin.sum_univ_two]; norm_num

/-! ## Theorem 11.16: hypercharges -/

/-- Gauge invariance of the Dirac pairings with `Y_Φ = 1/2`: `Y_d = Y_Q − 1/2`, `Y_u = Y_Q + 1/2`,
`Y_e = Y_L − 1/2`, `Y_ν = Y_L + 1/2` (`Φ̃ = iτ²Φ*` has hypercharge `−1/2`). -/
theorem pairing_invariance (YQ Yu Yd YL Ye Yν : ℝ) :
    (-YQ + 1 / 2 + Yd = 0 ↔ Yd = YQ - 1 / 2) ∧ (-YQ - 1 / 2 + Yu = 0 ↔ Yu = YQ + 1 / 2) ∧
    (-YL + 1 / 2 + Ye = 0 ↔ Ye = YL - 1 / 2) ∧ (-YL - 1 / 2 + Yν = 0 ↔ Yν = YL + 1 / 2) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- The `B − L` family: with the pairings and `3Y_Q + Y_L = 0`, `Y_ν = t` gives `Y_L = t − 1/2`,
`Y_Q = 1/6 − t/3`, and every local and mixed anomaly vanishes identically in `t`; the charges of the
partner, the charged lepton, the proton and the neutron are `t`, `t − 1`, `1 − t`, `−t`. -/
theorem bl_family (t : ℝ) :
    let YL := t - 1 / 2; let YQ := 1 / 6 - t / 3
    let Yu := YQ + 1 / 2; let Yd := YQ - 1 / 2; let Ye := YL - 1 / 2; let Yν := YL + 1 / 2
    Yν = t ∧ 3 * YQ + YL = 0 ∧ 2 * YQ - Yu - Yd = 0 ∧
    6 * YQ - 3 * Yu - 3 * Yd + 2 * YL - Ye - Yν = 0 ∧
    6 * YQ ^ 3 - 3 * Yu ^ 3 - 3 * Yd ^ 3 + 2 * YL ^ 3 - Ye ^ 3 - Yν ^ 3 = 0 ∧
    (1 / 2 + YL = t ∧ -1 / 2 + YL = t - 1 ∧
      2 * (1 / 2 + YQ) + (-1 / 2 + YQ) = 1 - t ∧ (1 / 2 + YQ) + 2 * (-1 / 2 + YQ) = -t) := by
  intro YL YQ Yu Yd Ye Yν
  simp only [YL, YQ, Yu, Yd, Ye, Yν]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- A trivial `U(1)` character has weight zero: `e^{iYθ} = 1` for all `θ` forces `Y = 0`. -/
theorem weight_zero_of_trivial (Y : ℝ) (h : ∀ θ : ℝ, Complex.exp (Complex.I * Y * θ) = 1) :
    Y = 0 := by
  by_contra hY
  have := h (Real.pi / Y)
  rw [show Complex.I * (Y : ℂ) * ((Real.pi / Y : ℝ) : ℂ) = Real.pi * Complex.I by
    push_cast; field_simp] at this
  rw [Complex.exp_pi_mul_I] at this
  norm_num at this

/-- A closure projector of `ℝ³` invariant under the rotations of the cube (here the half-turns
`diag(−1,−1,1)`, `diag(1,−1,−1)` and the cyclic rotation) is `0` or `1`. -/
theorem invariant_projector (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P * P = P)
    (h1 : diagonal ![-1, -1, 1] * P = P * diagonal ![-1, -1, 1])
    (h2 : diagonal ![1, -1, -1] * P = P * diagonal ![1, -1, -1])
    (h3 : !![0, 1, 0; 0, 0, 1; 1, 0, 0] * P = P * !![0, 1, 0; 0, 0, 1; 1, 0, 0]) :
    P = 0 ∨ P = 1 := by
  have q100 := congrFun₂ h1 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q100
  have q101 := congrFun₂ h1 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q101
  have q102 := congrFun₂ h1 0 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q102
  have q110 := congrFun₂ h1 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q110
  have q111 := congrFun₂ h1 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q111
  have q112 := congrFun₂ h1 1 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q112
  have q120 := congrFun₂ h1 2 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q120
  have q121 := congrFun₂ h1 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q121
  have q122 := congrFun₂ h1 2 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q122
  have q200 := congrFun₂ h2 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q200
  have q201 := congrFun₂ h2 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q201
  have q202 := congrFun₂ h2 0 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q202
  have q210 := congrFun₂ h2 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q210
  have q211 := congrFun₂ h2 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q211
  have q212 := congrFun₂ h2 1 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q212
  have q220 := congrFun₂ h2 2 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q220
  have q221 := congrFun₂ h2 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q221
  have q222 := congrFun₂ h2 2 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q222
  have q300 := congrFun₂ h3 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q300
  have q301 := congrFun₂ h3 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q301
  have q302 := congrFun₂ h3 0 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q302
  have q310 := congrFun₂ h3 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q310
  have q311 := congrFun₂ h3 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q311
  have q312 := congrFun₂ h3 1 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q312
  have q320 := congrFun₂ h3 2 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q320
  have q321 := congrFun₂ h3 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q321
  have q322 := congrFun₂ h3 2 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at q322
  have hd : P = P 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> linarith
  have hc : P 0 0 * P 0 0 = P 0 0 := by
    have := congrFun₂ hP 0 0
    rw [hd] at this; simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  rcases (by
      have : P 0 0 * (P 0 0 - 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith) : P 0 0 = 0 ∨ P 0 0 = 1) with h | h
  · left; rw [hd, h, zero_smul]
  · right; rw [hd, h, one_smul]

/-- Absent `ν_R`: the mixed gravitational anomaly `6Y_Q − 3Y_u − 3Y_d + 2Y_L − Y_e = Y_L + 1/2`
on the pairings, so it fixes `Y_L = −1/2`; with `3Y_Q + Y_L = 0` the values follow. -/
theorem absent_right_neutrino (YQ YL : ℝ) :
    6 * YQ - 3 * (YQ + 1 / 2) - 3 * (YQ - 1 / 2) + 2 * YL - (YL - 1 / 2) = YL + 1 / 2 := by ring

/-- Remaining checks: `SU(3)³` anomaly `2 − 1 − 1 = 0`; `3 + 1 = 4` left-handed doublets, even. -/
theorem colour_and_doublets : (2 : ℤ) - 1 - 1 = 0 ∧ (3 + 1 : ℕ) % 2 = 0 := by norm_num

/-! ## Proposition 11.12: composite doublet -/

/-- Uniqueness up to a phase: two unit spinors with the same Hopf data (`|u₀|²`, `|u₁|²` and
`ū₀u₁`, which `n = u†τu` determines on the unit sphere) differ by `y` with `|y| = 1`. -/
theorem hopf_fibre (u₀ u₁ w₀ w₁ : ℂ) (hu : Complex.normSq u₀ + Complex.normSq u₁ = 1)
    (h0 : Complex.normSq w₀ = Complex.normSq u₀) (h1 : Complex.normSq w₁ = Complex.normSq u₁)
    (h01 : (starRingEnd ℂ) w₀ * w₁ = (starRingEnd ℂ) u₀ * u₁) :
    ∃ y : ℂ, Complex.normSq y = 1 ∧ w₀ = y * u₀ ∧ w₁ = y * u₁ := by
  set y := w₀ * (starRingEnd ℂ) u₀ + w₁ * (starRingEnd ℂ) u₁
  have n0 : (starRingEnd ℂ) w₀ * w₀ = (starRingEnd ℂ) u₀ * u₀ := by
    rw [mul_comm, Complex.mul_conj, mul_comm, Complex.mul_conj, h0]
  have n1 : (starRingEnd ℂ) w₁ * w₁ = (starRingEnd ℂ) u₁ * u₁ := by
    rw [mul_comm, Complex.mul_conj, mul_comm, Complex.mul_conj, h1]
  have h10 : (starRingEnd ℂ) w₁ * w₀ = (starRingEnd ℂ) u₁ * u₀ := by
    have := congrArg (starRingEnd ℂ) h01; simp at this; linear_combination this
  have hw : (starRingEnd ℂ) w₀ * w₀ + (starRingEnd ℂ) w₁ * w₁ = 1 := by
    rw [mul_comm, Complex.mul_conj, mul_comm, Complex.mul_conj, h0, h1]; exact_mod_cast hu
  have e0 : w₀ = y * u₀ := by
    simp only [y]; linear_combination (w₀) * n0 + (w₁) * h10 - w₀ * hw
  have e1 : w₁ = y * u₁ := by
    simp only [y]; linear_combination (w₀) * h01 + (w₁) * n1 - w₁ * hw
  refine ⟨y, ?_, e0, e1⟩
  have : Complex.normSq w₀ + Complex.normSq w₁ = Complex.normSq y *
      (Complex.normSq u₀ + Complex.normSq u₁) := by
    rw [e0, e1, Complex.normSq_mul, Complex.normSq_mul]; ring
  rw [h0, h1, hu, mul_one] at this; linarith

/-- The cocycle of the phases: if `u_j = y_{jk} λ_{jk} u_k`, `u_k = y_{kl} λ_{kl} u_l`,
`u_j = y_{jl} λ_{jl} u_l` and `λ_{jk}λ_{kl} = ζ λ_{jl}` with `λ_{jl}u_l ≠ 0`, then
`y_{jl} = ζ y_{jk} y_{kl}`. -/
theorem phase_cocycle {V : Type*} [AddCommGroup V] [Module ℂ V] [NoZeroSMulDivisors ℂ V]
    (ujk ukl ujl : V →ₗ[ℂ] V) (uj uk ul : V) (yjk ykl yjl ζ : ℂ)
    (h1 : uj = yjk • ujk uk) (h2 : uk = ykl • ukl ul) (h3 : uj = yjl • ujl ul)
    (hL : ∀ x, ujk (ukl x) = ζ • ujl x) (hne : ujl ul ≠ 0) :
    yjl = ζ * yjk * ykl := by
  have : yjl • ujl ul = (ζ * yjk * ykl) • ujl ul := by
    rw [← h3, h1, h2, map_smul, hL, smul_smul, smul_smul]; ring_nf
  exact smul_left_injective ℂ hne this

/-! ## Theorem 11.11: algebra of the central cocycle -/

/-- `Ad(yλ) = Ad λ`: a central scalar drops out of conjugation. -/
theorem adjoint_scalar (l X : Matrix (Fin 2) (Fin 2) ℂ) (y : ℂ) (hy : y ≠ 0) (hl : IsUnit l.det) :
    (y • l) * X * (y • l)⁻¹ = l * X * l⁻¹ := by
  have hinv : (y • l)⁻¹ = y⁻¹ • l⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul, Matrix.nonsing_inv_mul _ hl, inv_mul_cancel₀ hy, one_smul]
  rw [hinv, smul_mul_assoc, Matrix.mul_smul, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hy, one_smul]

/-- The square-root phases: with `y_{jk} = ε_{jk} e^{πiφ_{jk}}`, `ε = ±1` and
`φ_{jk} + φ_{kl} + φ_{lj} = n ∈ ℤ`, the triple product is `ε_{jk}ε_{kl}ε_{lj}(−1)^n`; so the
conditions hold with `ζ_{jkl} = ε_{jk}ε_{kl}ε_{lj}(−1)^n`, i.e. `w₂ = c₁(L) mod 2` on cocycles. -/
theorem sign_lift (e1 e2 e3 : ℂ) (φ1 φ2 φ3 : ℝ) (n : ℤ) (hn : φ1 + φ2 + φ3 = n) :
    (e1 * Complex.exp (Real.pi * Complex.I * φ1)) * (e2 * Complex.exp (Real.pi * Complex.I * φ2)) *
        (e3 * Complex.exp (Real.pi * Complex.I * φ3)) = e1 * e2 * e3 * (-1) ^ n := by
  have : Complex.exp (Real.pi * Complex.I * φ1) * Complex.exp (Real.pi * Complex.I * φ2) *
      Complex.exp (Real.pi * Complex.I * φ3) = (-1) ^ n := by
    rw [← Complex.exp_add, ← Complex.exp_add, show (Real.pi * Complex.I * φ1 + Real.pi * Complex.I * φ2 +
      Real.pi * Complex.I * φ3) = (n : ℂ) * (Real.pi * Complex.I) by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ← hn]; push_cast; ring,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  linear_combination (e1 * e2 * e3) * this

/-- The squares `y²` are the transition functions of the determinant line: `(y e^{…})² = e^{2πiφ}`
for `ε = ±1`. -/
theorem square_phase (e : ℂ) (he : e = 1 ∨ e = -1) (φ : ℝ) :
    (e * Complex.exp (Real.pi * Complex.I * φ)) ^ 2 = Complex.exp (2 * Real.pi * Complex.I * φ) := by
  rw [mul_pow, ← Complex.exp_natCast_mul]
  rcases he with h | h <;> subst h <;> push_cast <;> ring_nf

/-! ## Proposition 11.15: primitive one-generation census (neutral) -/

/-- A pairing of full rank in both directions is square. -/
theorem pairing_square {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (hr : Function.Injective M.mulVec) (hl : Function.Injective M.vecMul) : a = b := by
  have h1 : b ≤ a := by
    have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin M) hr
    simpa using this
  have h2 : a ≤ b := by
    have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.vecMulLinear M) hl
    simpa using this
  omega

/-- Among modules with `n_Q, n_L ≥ 1` and an even number `3n_Q + n_L` of left-handed doublets, the
total charged rank `w_Q n_Q + w_L n_L` (positive weights) is minimal exactly at `n_Q = n_L = 1`. -/
theorem census_unique (wQ wL q l : ℕ) (hwQ : 1 ≤ wQ) (hwL : 1 ≤ wL) (hq : 1 ≤ q) (hl : 1 ≤ l)
    (heven : Even (3 * q + l)) (hmin : ∀ q' l', 1 ≤ q' → 1 ≤ l' → Even (3 * q' + l') →
      wQ * q + wL * l ≤ wQ * q' + wL * l') : q = 1 ∧ l = 1 := by
  have h := hmin 1 1 le_rfl le_rfl ⟨2, by norm_num⟩
  have hq1 : q = 1 := by nlinarith
  have hl1 : l = 1 := by nlinarith
  exact ⟨hq1, hl1⟩

/-- `(1,1)` is admissible, with four doublets. -/
theorem census_admissible : Even (3 * 1 + 1) := ⟨2, by norm_num⟩

/-! ## Lemma 11.1: coefficients of the cube Hamiltonian -/

/-- Discretized Maxwell Lagrangian `(KL/2c)ȧ² − (Kc/2L)x²`: momentum `p = (KL/c)ȧ = ħn` and the
Hamiltonian `p²/(2KL/c) + (Kc/2L)x² = (ħc/L)[(e²/2)n² + x²/(2e²)]` with `e² = ħ/K`. -/
theorem ks_coefficients {K L c ħ : ℝ} (hK : 0 < K) (hL : 0 < L) (hc : 0 < c) (hħ : 0 < ħ)
    (n x : ℝ) :
    (ħ * n) ^ 2 / (2 * (K * L / c)) + K * c / (2 * L) * x ^ 2 =
      ħ * c / L * ((ħ / K) / 2 * n ^ 2 + 1 / (ħ / K) * (x ^ 2 / 2)) := by
  field_simp

/-- `e² = ħ/K = 4πα_ph` with `α_ph = ħ/(4πK)`. -/
theorem coupling_value {K ħ : ℝ} (hK : 0 < K) : ħ / K = 4 * Real.pi * (ħ / (4 * Real.pi * K)) := by
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The Wilson energy `1 − cos x` has the quadratic germ `x²/2`: for `|x| ≤ 1`,
`|1 − cos x − x²/2| ≤ (5/96)|x|⁴`. -/
theorem wilson_germ {x : ℝ} (hx : |x| ≤ 1) : |1 - Real.cos x - x ^ 2 / 2| ≤ |x| ^ 4 * (5 / 96) := by
  have := Real.cos_bound hx
  rw [show 1 - Real.cos x - x ^ 2 / 2 = -(Real.cos x - (1 - x ^ 2 / 2)) by ring, abs_neg]
  exact this

/-! ## Theorem 11.14: chiral matter module (exclusions) -/

/-- The three chirality assignments of doublets and singlets. -/
inductive Assignment | left | mirror | vectorLike
  deriving DecidableEq

/-- Index of the doublet sector of an assignment, from the index `ι₊ = dim ker 𝒟⁺ − dim ker 𝒟⁻` of the
`n = 1` sector: the left assignment carries `ι₊`; the mirror one carries the chirality of the
conjugate sector, `−ι₊` (rows 5904, 7750); the vector-like one carries both chiralities, so the
sum `ι₊ + (−ι₊)`. -/
def Assignment.index (ιplus : ℤ) : Assignment → ℤ
  | .left => ιplus
  | .mirror => -ιplus
  | .vectorLike => ιplus + -ιplus

/-- With the unit index of the primitive vortex (`ι₊ = 1`, row 5904), only the left assignment has
index `1`. -/
theorem index_one_iff (ιplus : ℤ) (h : ιplus = 1) (a : Assignment) :
    a.index ιplus = 1 ↔ a = .left := by
  subst h; cases a <;> decide

/-- The index from the kernels: `dim ker 𝒟⁺ = 1`, `dim ker 𝒟⁻ = 0` (row 5904) give `ι₊ = 1`. -/
theorem index_from_kernels (kp km : ℕ) (hp : kp = 1) (hm : km = 0) : (kp : ℤ) - km = 1 := by
  subst hp hm; norm_num

/-- Centre parity: the centre `−1 ∈ SU(2)` acts on a product with `k` doublet factors by `(−1)^k`;
a doublet–singlet bilinear (`k = 1`) is odd, and with one factor `Φ` (`k = 2`) it is even. -/
theorem centre_parity : (-1 : ℤ) ^ 1 = -1 ∧ (-1 : ℤ) ^ (1 + 1) = 1 ∧ ((-1 : ℤ) ^ 1 ≠ 1) := by
  decide

/-- An odd term vanishes in an invariant action: `c = −c` forces `c = 0`. -/
theorem odd_term_zero {V : Type*} [AddCommGroup V] [Module ℚ V] (c : V) (h : c = -c) : c = 0 := by
  have : (2 : ℚ) • c = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

/-- Colour anomaly count (Thm 11.14, v93): with `n_Q` left-handed quark doublets (two left-handed
triplets each) and `n_R` right-handed colour triplets, the `SU(3)³` anomaly `∝ 2n_Q − n_R` vanishes
iff `n_R = 2n_Q`: two right-handed triplets (`u_R`, `d_R`) per `Q_L`. -/
theorem colour_anomaly_count (nQ nR : ℕ) : ((2 * nQ : ℕ) : ℤ) - nR = 0 ↔ nR = 2 * nQ := by
  constructor <;> intro h <;> omega

/-! ## Pure-gauge angle and vacuum angle (§11) -/

/-- Reflection and positivity fix the angle: if `e^{iθ} = e^{−iθ}` (orientation reversal `n ↦ −n`
at `n = 1`) and the weight `e^{iθ}` is a positive real, then `e^{iθ} = 1`. -/
theorem theta_from_reflection (θ : ℝ)
    (hrefl : Complex.exp (θ * Complex.I) = Complex.exp (-(θ * Complex.I)))
    (hpos : 0 < (Complex.exp (θ * Complex.I)).re ∧ (Complex.exp (θ * Complex.I)).im = 0) :
    Complex.exp (θ * Complex.I) = 1 := by
  have hsq : Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
    nth_rewrite 2 [hrefl]; rw [← Complex.exp_add]; simp
  set z := Complex.exp (θ * Complex.I)
  have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hpos.2]
  rw [hz] at hsq ⊢
  have : z.re * z.re = 1 := by exact_mod_cast hsq
  have : z.re = 1 := by nlinarith [hpos.1]
  rw [this]; simp

/-- Frame-change contribution to `δ arg det M`: `Tr(M⁻¹(−X_L M + M X_R)) = Tr X_R − Tr X_L`. -/
theorem frame_change_trace {n : Type*} [Fintype n] [DecidableEq n] (M XL XR : Matrix n n ℂ)
    (hM : IsUnit M.det) : (M⁻¹ * (-XL * M + M * XR)).trace = XR.trace - XL.trace := by
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  rw [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, trace_add, trace_neg, ← Matrix.mul_assoc M⁻¹ M,
    h1, Matrix.one_mul, ← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_nonsing_inv M hM,
    Matrix.one_mul]; ring

/-- Hypercharge rotation: `n_g β (2Y_Q − Y_u − Y_d) = 0` for the hypercharges of Thm 11.16. -/
theorem hypercharge_axial_zero (ng β : ℝ) : ng * β * (2 * (1 / 6) - 2 / 3 - (-1 / 3)) = 0 := by ring

/-- Rest-energy changes contribute a real number: `Im Σ δm_k/m_k = 0` for real `m_k ≠ 0`, `δm_k`. -/
theorem rest_energy_real {ι : Type*} (s : Finset ι) (m dm : ι → ℝ) :
    (∑ k ∈ s, ((dm k : ℂ) / (m k : ℂ))).im = 0 := by
  rw [Complex.im_sum]; apply Finset.sum_eq_zero; intro k _
  rw [← Complex.ofReal_div]; simp

/-- Mixing: for `det V = 1` and positive masses, `det(V diag(m_d)) = Π m_d > 0`, so `arg det M_q = 0`
is compatible with every CKM matrix. -/
theorem mixing_compatible {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (hV : V.det = 1)
    (md : n → ℝ) : (V * diagonal (fun i => (md i : ℂ))).det = ((∏ i, md i : ℝ) : ℂ) := by
  rw [det_mul, hV, one_mul, det_diagonal]; push_cast; rfl

/-! ## Lemma 11.19: spinorial block of the lepton charge -/

/-- Static response of the defining module `2` with unit weight per component: `κ tr 1₂ = 2κ`. -/
theorem lepton_block (κ : ℝ) : κ * (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * κ := by
  simp [Matrix.trace_one]; ring

/-- No mixed vertex: a bilinear `B` between a spinorial block, on which the `2π` rotation acts by
`−1`, and a strain block, on which it acts by `+1`, is odd; invariance (`B ∘ (−id) = B`) forces
`B = 0`. -/
theorem no_mixed_vertex {Sp T : Type*} [AddCommGroup Sp] [Module ℝ Sp] [AddCommGroup T]
    [Module ℝ T] (B : Sp →ₗ[ℝ] T →ₗ[ℝ] ℝ) (hinv : B.comp (-LinearMap.id) = B) : B = 0 := by
  have hneg : B.comp (-LinearMap.id) = -B := by ext s t; simp
  have h2 : (2 : ℝ) • B = 0 := by
    rw [two_smul]; nth_rewrite 1 [← hinv]; rw [hneg]; exact neg_add_cancel B
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ## Lemma: finite matching as a displacement of the matching scale -/

/-- One-loop five-flavour evolution `1/α(μ) = 1/α(μ') + (23/6π) ln(μ/μ')`: the coupling equal to `α*`
at `μ*e^s` has `α(μ*) = α*/(1 − (23/6π)sα*)`, whose expansion is `α*[1 + (23/6)s α*/π + O(α*²)]`:
the exact remainder is `α*·((23/6π)sα*)²/(1 − (23/6π)sα*)`. -/
theorem matching_shift (a s : ℝ) (h : 1 - 23 / (6 * Real.pi) * s * a ≠ 0) :
    a / (1 - 23 / (6 * Real.pi) * s * a) =
      a * (1 + 23 / 6 * s * (a / Real.pi)) + a * (23 / (6 * Real.pi) * s * a) ^ 2 /
        (1 - 23 / (6 * Real.pi) * s * a) := by
  have hx : 23 / 6 * s * (a / Real.pi) = 23 / (6 * Real.pi) * s * a := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hx]
  generalize 23 / (6 * Real.pi) * s * a = x at h ⊢
  field_simp; ring

/-- The inverse-coupling relation at the two scales. -/
theorem inverse_running (a s : ℝ) (ha : a ≠ 0) (_h : 1 - 23 / (6 * Real.pi) * s * a ≠ 0) :
    1 / (a / (1 - 23 / (6 * Real.pi) * s * a)) = 1 / a - 23 / (6 * Real.pi) * s := by
  field_simp

/-- Converse: a coefficient `c₁` is the displacement `s = 6c₁/23`. -/
theorem matching_converse (c1 : ℝ) : 23 / 6 * (6 * c1 / 23) = c1 := by ring

end QEG.PaperIV.SectionEleven
