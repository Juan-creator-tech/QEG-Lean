module

public import QEG.PaperIII.ConstitutiveClosure
public import QEG.PaperIII.CubeCochain
public import QEG.Green3

/-!
# Paper III, §10 and Thm. 8.28: the storage port, the boundary channel and the completed masters

* `quotient_lift` (Lemma 10.7): for `g = [[A, B], [Bᵀ, C]]` with `C` symmetric and invertible,
  the lift `Jx = (x, -C⁻¹Bᵀx)` satisfies `g(Jx, (x', y')) = ⟨x, (A - BC⁻¹Bᵀ)x'⟩`: it is an
  isometry from `(V_R, g_eff)` whose `g`-adjoint is the coordinate projection, and `P_R J = I`.
* `boundary_susceptibility` (Thm. 10.9): `χ̂_N(ω) = (1 - e^{iωL/c})/(-iωL) → 1/c` as `ω → 0`.
* `rank_one_port`, `storage_residue` (Thm. 10.11): with `ℓb = 1`, `P = bℓ` is a projector and
  `PXP = (ℓXb) P` for every `X`, so the Feshbach complement is `k_C P_C`; and
  `N_C = σ_C/N_Δ = (3/5)·4π = 12π/5`.
* `source_gram` (Lemma 10.12): `ℓK⁻¹ℓ* = ν · ℓK⁻¹b` with `ν = ℓℓ*`, i.e. `𝔊_C = N_C ε`.
* `normalized_green` (Lemma 10.28(i)): in `μ₃ = d³x/(4π)`, `∫ (1/r)(-Δf) dμ₃ = f(0)`.
* `coulomb_newton_blocks` (Lemma 10.28(iii)): `4πK_e = ε⁻¹` for `K_e = Z²/(4πμ)`, `ε = μ/Z²`.
* `completed_masters` (Thm. 8.28): `F_μ(1 - (15/16)α²) = 1 + 4α + (49/16)α² + O(α³)` and
  `F_Z²(1 - d_Z α²)² = Ẑ² + O(α³)`, with explicit remainders.
-/

@[expose] public section

open Matrix Filter Topology MeasureTheory

namespace QEG.PaperIII

/-! ## Quotient comparison -/

/-- The block comparison form on `V_R × V_E`. -/
def blockForm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n n ℝ) (x : m → ℝ) (y : n → ℝ) (x' : m → ℝ) (y' : n → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x') + x ⬝ᵥ (B *ᵥ y') + y ⬝ᵥ (Bᵀ *ᵥ x') + y ⬝ᵥ (C *ᵥ y')

theorem quotient_lift {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ) (hC : Cᵀ = C) (hu : IsUnit C.det)
    (x x' : m → ℝ) (y' : n → ℝ) :
    blockForm A B C x (-(C⁻¹ *ᵥ (Bᵀ *ᵥ x))) x' y' = x ⬝ᵥ ((A - B * C⁻¹ * Bᵀ) *ᵥ x') := by
  have hCinvT : (C⁻¹)ᵀ = C⁻¹ := by rw [transpose_nonsing_inv, hC]
  have hCC : C⁻¹ * C = 1 := nonsing_inv_mul C hu
  have h1 : (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ x') = x ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ x') := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hCinvT, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose, dotProduct_comm, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  have h2 : (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (C *ᵥ y') = x ⬝ᵥ (B *ᵥ y') := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hCinvT, mulVec_mulVec, hCC,
      one_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp only [blockForm, neg_dotProduct, h1, h2, sub_mulVec, dotProduct_sub]
  ring

/-! ## The boundary channel -/

theorem boundary_susceptibility (L c : ℝ) (hL : L ≠ 0) (hc : c ≠ 0) :
    Tendsto (fun ω : ℝ => (1 - Complex.exp (ω * Complex.I * L / c)) / (-(ω * Complex.I * L)))
      (𝓝[≠] 0) (𝓝 (1 / c : ℂ)) := by
  set a : ℂ := Complex.I * L / c
  have hf : HasDerivAt (fun ω : ℝ => Complex.exp ((ω : ℂ) * a)) a 0 := by
    have := ((Complex.hasDerivAt_exp (((0 : ℝ) : ℂ) * a)).comp ((0 : ℝ) : ℂ)
      ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const a)).comp_ofReal
    simpa using this
  have hslope := hf.tendsto_slope_zero
  have hIL : (Complex.I * L : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hL)
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (Complex.exp (((0 + t : ℝ) : ℂ) * a) -
      Complex.exp (((0 : ℝ) : ℂ) * a)) * (Complex.I * L)⁻¹) (𝓝[≠] 0)
      (𝓝 (a * (Complex.I * L)⁻¹)) := hslope.mul_const _
  have ha : a * (Complex.I * L)⁻¹ = 1 / c := by
    simp only [a]; field_simp
  rw [ha] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hω0 : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  simp only [zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.real_smul,
    Complex.ofReal_inv, a]
  field_simp
  ring_nf

/-! ## The storage port -/

theorem rank_one_port {n : Type*} [Fintype n] (ℓ b : n → ℝ) (hℓb : ℓ ⬝ᵥ b = 1)
    (X : Matrix n n ℝ) :
    vecMulVec b ℓ * vecMulVec b ℓ = vecMulVec b ℓ ∧
      vecMulVec b ℓ * X * vecMulVec b ℓ = (ℓ ⬝ᵥ (X *ᵥ b)) • vecMulVec b ℓ := by
  constructor
  · rw [vecMulVec_mul_vecMulVec, hℓb, one_smul]
  · rw [Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec]
    refine Matrix.ext fun i j => ?_
    simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem storage_residue : (3 / 5 : ℝ) / (1 / (4 * Real.pi)) = 12 * Real.pi / 5 := by
  have := Real.pi_pos
  field_simp
  norm_num

theorem source_gram {n : Type*} [Fintype n] (ℓ : n → ℝ) (Kinv : Matrix n n ℝ)
    (hν : ℓ ⬝ᵥ ℓ ≠ 0) :
    ℓ ⬝ᵥ (Kinv *ᵥ ℓ) = (ℓ ⬝ᵥ ℓ) * (ℓ ⬝ᵥ (Kinv *ᵥ ((ℓ ⬝ᵥ ℓ)⁻¹ • ℓ))) ∧
      ℓ ⬝ᵥ ((ℓ ⬝ᵥ ℓ)⁻¹ • ℓ) = 1 := by
  constructor
  · rw [mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hν, one_mul]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hν]

/-! ## Unit sources in the normalized measure -/

theorem normalized_green {f : Green.E3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ x, (1 / ‖x‖) * (-Green.lap f x) ∂((ENNReal.ofReal (4 * Real.pi))⁻¹ • volume) = f 0 := by
  have hpi : 0 < 4 * Real.pi := by positivity
  rw [integral_smul_measure, ← Green.fundamental_solution hf hcs, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpi.le, smul_eq_mul, ← integral_const_mul]
  congr 1; funext x
  simp only [Green.G0]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · field_simp

theorem coulomb_newton_blocks (μ Z : ℝ) (hμ : μ ≠ 0) (hZ : Z ≠ 0) :
    4 * Real.pi * (Z ^ 2 / (4 * Real.pi * μ)) = (μ / Z ^ 2)⁻¹ := by
  have := Real.pi_pos.ne'
  field_simp

/-! ## The completed masters -/

theorem completed_masters (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    Fmu a * (1 - 15 / 16 * a ^ 2) - muHat a = a ^ 3 * (1 / (4 * (1 - a))) ∧
    FE a / FB a * (1 - dZ * a ^ 2) ^ 2 - ZHat a ^ 2 =
      a ^ 3 * ((85200 * a ^ 3 * dZ + 60492 * a ^ 3 - 1000 * a ^ 2 * dZ ^ 2 + 37700 * a ^ 2 * dZ +
        18247 * a ^ 2 + 100 * a * dZ - 88899 * a + 1000 * dZ - 38420) /
        (-(2500 * (3 * a + 1) * (4 * a + 1)))) := by
  have h1 : (1 - a) ≠ 0 := by linarith
  have h2 : (1 + 2 * a) ≠ 0 := by positivity
  have h3 : (1 + 3 * a) ≠ 0 := by positivity
  have h4 : (1 + 4 * a) ≠ 0 := by positivity
  have h5 : (1 + 5 * a + 6 * a ^ 2) ≠ 0 := by positivity
  have h6 : (3 * a + 1) ≠ 0 := by positivity
  have h7 : (4 * a + 1) ≠ 0 := by positivity
  constructor
  · simp only [Fmu, muHat]; field_simp; ring
  · simp only [FE, FB, ZHat]; field_simp; ring

end QEG.PaperIII
