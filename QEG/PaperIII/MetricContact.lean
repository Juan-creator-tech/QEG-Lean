module

public import Mathlib

/-!
# Paper III, §10: the metric contact, the cell length and the absolute calibration

* `tt_projector` (Lemma 10.17): for `P = I - n̂n̂ᵀ`, the TT projector
  `Λ(S) = PSP - ½ tr(PS) P` is idempotent, transverse and traceless, and kills `I₃`; hence every
  operator compressed by it, in particular the direct contact `P_G L_P* L_P P_G`, has no
  scalar-trace matrix element.
* `record_source_splitting` (Lemma 10.19): the Hilbert pairing of `u n̂n̂ᵀ` with `S` is `uσ`,
  `σ = ⟨n̂, Sn̂⟩`; it vanishes on the record block `n̂rᵀ + rn̂ᵀ`, `r ⟂ n̂`, and on TT strains; and
  `|Sn̂|² = σ² + |r|²`, so `4|Sn̂|² - σ² = 4|r|² + 3σ²`.
* `mixed_vertex` (Lemma 10.36): `E(q̂, S) = ½ q̂² (1 - ⟨n̂n̂ᵀ, S⟩)` has mixed derivative
  `-n̂n̂ᵀ` at `q̂ = 1`.
* `segment_stiffness` (Lemma 10.41(i)): `½∫₀ᴸ c² u'² ≥ ½ (c²/L) u_L²` for every `C¹` twist with
  `u(0) = 0`, `u(L) = u_L`, with equality on the linear profile; the endpoint stiffness is `c²/L`.
* `cell_length`, `absolute_calibration` (Lemma 10.41(ii–iii), Thm. 10.42): `L_cell = c²ℓ_ap`,
  `L_cell²/ħ = c⁴ = 16π G⋆ c ζ`, and `ζ = μc⁵/(16π N_C D_G)` from `G⋆ = D_G N_C ε`,
  `ε = 1/(μc²)`, with the trace reading `G⋆ = D_G k_B c² α² (F_T F̂_Z²)⁻¹`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

/-! ## The TT projector -/

/-- The TT projector along a unit direction. -/
noncomputable def ttProj (n : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let P := 1 - vecMulVec n n
  P * S * P - ((1 / 2 : ℝ) * (P * S).trace) • P

theorem tt_projector (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ttProj n 1 = 0 ∧ (ttProj n S) *ᵥ n = 0 ∧ (ttProj n S).trace = 0 ∧
      ttProj n (ttProj n S) = ttProj n S := by
  set P : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec n n with hP
  have hPP : P * P = P := by
    simp only [P, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, vecMulVec_mul_vecMulVec,
      hn, one_smul]; abel
  have hPn : P *ᵥ n = 0 := by
    simp only [P, sub_mulVec, one_mulVec, vecMulVec_mulVec, hn, MulOpposite.op_one, one_smul,
      sub_self]
  have htrP : P.trace = 2 := by
    simp only [P, trace_sub, trace_one, trace_vecMulVec, hn, Fintype.card_fin]; norm_num
  have hdef : ∀ X, ttProj n X = P * X * P - ((1 / 2 : ℝ) * (P * X).trace) • P := fun X => rfl
  have hPT : ∀ X, P * ttProj n X = ttProj n X := by
    intro X; simp only [hdef, mul_sub, mul_smul_comm, ← Matrix.mul_assoc, hPP]
  have hTP : ∀ X, ttProj n X * P = ttProj n X := by
    intro X; simp only [hdef, sub_mul, smul_mul_assoc, Matrix.mul_assoc, hPP]
  have htr : ∀ X, (ttProj n X).trace = 0 := by
    intro X
    rw [hdef, trace_sub, trace_smul, htrP, smul_eq_mul, trace_mul_cycle, hPP]
    ring
  refine ⟨?_, ?_, htr S, ?_⟩
  · rw [hdef, Matrix.mul_one, hPP, htrP]; norm_num
  · rw [hdef, sub_mulVec, ← mulVec_mulVec, hPn, mulVec_zero, smul_mulVec, hPn, smul_zero,
      sub_zero]
  · rw [hdef (ttProj n S), hPT, hTP, htr]; simp

/-- No operator compressed by the TT projector has a scalar-trace matrix element. -/
theorem no_scalar_contact (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ) :
    ttProj n (C (ttProj n 1)) = 0 := by
  rw [(tt_projector n hn 1).1, map_zero]
  simp [ttProj]

/-! ## Record–source splitting -/

theorem record_source_splitting (n r : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (hr : n ⬝ᵥ r = 0)
    (S : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) :
    (u • vecMulVec n n * S).trace = u * (n ⬝ᵥ (S *ᵥ n)) ∧
    n ⬝ᵥ ((vecMulVec n r + vecMulVec r n) *ᵥ n) = 0 ∧
    (S *ᵥ n = 0 → n ⬝ᵥ (S *ᵥ n) = 0) := by
  refine ⟨?_, ?_, fun h => by rw [h, dotProduct_zero]⟩
  · rw [smul_mul_assoc, trace_smul, smul_eq_mul]
    congr 1
    rw [trace_fin_three]
    simp only [Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Fin.sum_univ_three]
    ring
  · rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul]
    simp [hn, hr, dotProduct_comm r n]

/-- The stationary Hessian splits into the record and source blocks:
`|Sn̂|² = σ² + |r|²` with `r = PSn̂`, so `4|Sn̂|² - σ² = 4|r|² + 3σ²`. -/
theorem stationary_blocks (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    let σ := n ⬝ᵥ (S *ᵥ n)
    let r := S *ᵥ n - σ • n
    n ⬝ᵥ r = 0 ∧ (S *ᵥ n) ⬝ᵥ (S *ᵥ n) = σ ^ 2 + r ⬝ᵥ r ∧
      4 * ((S *ᵥ n) ⬝ᵥ (S *ᵥ n)) - σ ^ 2 = 4 * (r ⬝ᵥ r) + 3 * σ ^ 2 := by
  intro σ r
  have hnr : n ⬝ᵥ r = 0 := by
    simp only [r, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, σ, sub_self]
  have hsplit : S *ᵥ n = σ • n + r := by simp only [r]; abel
  have hpy : (S *ᵥ n) ⬝ᵥ (S *ᵥ n) = σ ^ 2 + r ⬝ᵥ r := by
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, hn, hnr, dotProduct_comm r n, hnr]
    simp only [smul_eq_mul]; ring
  exact ⟨hnr, hpy, by rw [hpy]; ring⟩

/-! ## The mixed vertex -/

/-- `E(q̂, S) = ½ q̂² (1 - ⟨n̂n̂ᵀ, S⟩)`: the `q̂`-derivative of its strain gradient at `q̂ = 1` is
`-n̂n̂ᵀ`, i.e. `b = 1` per unit strain. -/
theorem mixed_vertex (n : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun q : ℝ => -(1 / 2) * q ^ 2 * (vecMulVec n n * T).trace)
      (-(vecMulVec n n * T).trace) 1 := by
  have := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (-(1 / 2))).mul_const (vecMulVec n n * T).trace
  convert this using 1
  norm_num

/-! ## The torsional cell length -/

/-- The endpoint stiffness of a homogeneous segment is `c²/L`: every `C¹` twist with `u(0) = 0`,
`u(L) = u_L` has `∫₀ᴸ c² u'² ≥ (c²/L) u_L²`, with equality on the linear profile. -/
theorem segment_stiffness (c L uL : ℝ) (hL : 0 < L) (u u' : ℝ → ℝ)
    (hu : ∀ s, HasDerivAt u (u' s) s) (hcont : Continuous u') (h0 : u 0 = 0) (hend : u L = uL) :
    c ^ 2 / L * uL ^ 2 ≤ ∫ s in (0 : ℝ)..L, c ^ 2 * u' s ^ 2 ∧
      ∫ _s in (0 : ℝ)..L, c ^ 2 * (uL / L) ^ 2 = c ^ 2 / L * uL ^ 2 := by
  have hint : ∫ s in (0 : ℝ)..L, u' s = uL := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu s)
      (hcont.intervalIntegrable 0 L), h0, hend, sub_zero]
  have hi1 : IntervalIntegrable (fun s => u' s ^ 2) MeasureTheory.volume 0 L :=
    (hcont.pow 2).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable u' MeasureTheory.volume 0 L := hcont.intervalIntegrable 0 L
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..L, (u' s - uL / L) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun s _ => sq_nonneg _)
  have hexp : ∫ s in (0 : ℝ)..L, (u' s - uL / L) ^ 2 =
      (∫ s in (0 : ℝ)..L, u' s ^ 2) - 2 * (uL / L) * (∫ s in (0 : ℝ)..L, u' s) +
        (uL / L) ^ 2 * L := by
    have : (fun s => (u' s - uL / L) ^ 2) =
        fun s => u' s ^ 2 - 2 * (uL / L) * u' s + (uL / L) ^ 2 := by funext s; ring
    rw [this, intervalIntegral.integral_add (hi1.sub (hi2.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub hi1 (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp, hint] at hnn
  have hu2 : uL ^ 2 / L ≤ ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
    have : (uL / L) ^ 2 * L = uL ^ 2 / L := by field_simp
    have : 2 * (uL / L) * uL = 2 * (uL ^ 2 / L) := by ring
    linarith
  constructor
  · rw [intervalIntegral.integral_const_mul]
    calc c ^ 2 / L * uL ^ 2 = c ^ 2 * (uL ^ 2 / L) := by ring
      _ ≤ c ^ 2 * ∫ s in (0 : ℝ)..L, u' s ^ 2 := mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)
  · rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring

/-- `L_cell = c²/κ_tor = c² ℓ_ap`, and in the bulk action chart `ħ = L_cell²/c⁴`,
`L_cell²/ħ = c⁴ = 16π G⋆ c ζ` when `ζ = c³/(16π G⋆)`. -/
theorem cell_length (c ℓ G : ℝ) (hc : c ≠ 0) (hℓ : ℓ ≠ 0) (hG : G ≠ 0) :
    c ^ 2 / ℓ⁻¹ = c ^ 2 * ℓ ∧
    (c ^ 2 * ℓ) ^ 2 / ((c ^ 2 * ℓ) ^ 2 / c ^ 4) = c ^ 4 ∧
    c ^ 4 = 16 * Real.pi * G * c * (c ^ 3 / (16 * Real.pi * G)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨by field_simp, by field_simp, by field_simp⟩

/-- The absolute calibration: `G⋆ = D_G N_C ε` with `ε = 1/(μc²)` gives
`ζ = c³/(16πG⋆) = μc⁵/(16π N_C D_G)`, and with `k_B = (μ/c²) F_T` the trace reading
`D_G k_B c² α² (F_T F̂_Z²)⁻¹` equals the storage reading `D_G μ α² F̂_Z⁻²`. -/
theorem absolute_calibration (μ c NC DG FT FZ α : ℝ) (hμ : μ ≠ 0) (hc : c ≠ 0) (hN : NC ≠ 0)
    (hD : DG ≠ 0) (hF : FT ≠ 0) (hZ : FZ ≠ 0) :
    c ^ 3 / (16 * Real.pi * (DG * NC * (1 / (μ * c ^ 2)))) = μ * c ^ 5 / (16 * Real.pi * NC * DG) ∧
    DG * (μ / c ^ 2 * FT) * c ^ 2 * α ^ 2 * (FT * FZ ^ 2)⁻¹ = DG * μ * α ^ 2 * FZ⁻¹ ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · field_simp
  · field_simp

end QEG.PaperIII
