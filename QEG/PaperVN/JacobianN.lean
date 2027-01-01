module

public import QEG.PaperVN.CouplingStepN

/-!
# The general first-order one-step map and the Gaussian Jacobian (Paper V, Supplement, Cor. S1.32)

For a general cell potential `ε + (μ_τ/2)τ² + (μ_S/2)|S|² + ¼(u_τττ⁴ + u_τSτ²|S|² + u_SS|S|⁴)` and fast cell fields
`y_c` (`Σ_c y_c = 0`) with the Gaussian moments of covariance `diag(v_τ, v_S, …)`, the Gaussian fast expectation of
the block potential at the retained field `ξ_c = u/√8 + y_c`, followed by the canonical rescaling
(`ξ = √2ξ'`, `H' = 2H`), is the same cell potential with the coordinates (`first_order_map`)

  `ε' = 16ε + 8μ_τv_τ + 40μ_Sv_S + 12u_ττv_τ² + 20u_τSv_τv_S + 140u_SSv_S²`,
  `μ'_τ = 4[μ_τ + 3u_ττv_τ + (5/2)u_τSv_S]`,  `μ'_S = 4[μ_S + ½u_τSv_τ + 7u_SSv_S]`,  `u' = u`;

in particular the running sources of Prop. S1.30 (eq. `qeguvrunningsources`) are derived. In the coupling chart
`(ε, μ_τ, μ_S, u_ττ, u_τS, u_SS, g²)` this map is linear with an upper-triangular matrix (`gaussJac`) whose
characteristic polynomial is `(X − 16)(X − 4)²(X − 1)⁴` (`gaussJac_charpoly`); every local monomial of degree `2r`
is multiplied by the engineering factor `2·2³·(2^{−3/2}·2^{1/2})^{2r} = 2^{4−2r}` (`engineering_monomial`), so the
symmetry-allowed irrelevant deviations (`r ≥ 3`, and the four-derivative kernel terms, `4·2⁻⁴`) contract by at
least `1/4`.
-/

@[expose] public section

open MeasureTheory Matrix QEG.PaperVN.Blocking

namespace QEG.PaperVN.Jacobian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the weight vectors of `τ²`, `|S|²` and `τ² + |S|²` -/
def w1 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
def w2 : Fin 6 → ℝ := ![0, 1, 1, 1, 1, 1]
def w3 : Fin 6 → ℝ := ![1, 1, 1, 1, 1, 1]

/-- the quadratic form of a weight -/
def qf (c : Fin 6 → ℝ) (ξ : Fin 6 → ℝ) : ℝ := ξ ⬝ᵥ (diagonal c *ᵥ ξ)

/-- the general cell potential -/
noncomputable def cellPot (ε μτ μS utt uts uss : ℝ) (ξ : Fin 6 → ℝ) : ℝ :=
  ε + μτ / 2 * qf w1 ξ + μS / 2 * qf w2 ξ +
    1 / 4 * (utt * qf w1 ξ ^ 2 + uts * (qf w1 ξ * qf w2 ξ) + uss * qf w2 ξ ^ 2)

/-- the Gaussian expectation of the block potential at the retained field `u` -/
noncomputable def blockPot (P : Measure Ω) (Y : Ω → Fin 8 → Fin 6 → ℝ) (ε μτ μS utt uts uss : ℝ)
    (u : Fin 6 → ℝ) : ℝ :=
  ∫ ω, ∑ c, cellPot ε μτ μS utt uts uss ((1 / Real.sqrt 8 : ℝ) • u + Y ω c) ∂P

theorem qf_mixed (ξ : Fin 6 → ℝ) : qf w1 ξ * qf w2 ξ = (qf w3 ξ ^ 2 - qf w1 ξ ^ 2 - qf w2 ξ ^ 2) / 2 := by
  simp only [qf, quad_diag, w1, w2, w3, Fin.sum_univ_six]
  simp
  ring

/-- the Gaussian expectation of the block quadratic -/
theorem quad_expectation [IsProbabilityMeasure P] (c k u : Fin 6 → ℝ) (a : ℝ) (Y : Ω → Fin 8 → Fin 6 → ℝ)
    (hsum : ∀ ω, ∑ j, Y ω j = 0) (hW : ∀ j, WickMoments P (fun ω => Y ω j) (diagonal k)) :
    ∫ ω, ∑ j, qf c (a • u + Y ω j) ∂P = 8 * a ^ 2 * qf c u + 8 * ∑ i, c i * k i := by
  have hpt : ∀ ω, ∑ j, qf c (a • u + Y ω j) = 8 * a ^ 2 * qf c u + ∑ j, qf c (Y ω j) := by
    intro ω
    have hC : ∀ j, qf c (a • u + Y ω j) = a ^ 2 * qf c u + 2 * a * (u ⬝ᵥ (diagonal c *ᵥ Y ω j)) + qf c (Y ω j) := by
      intro j
      simp only [qf, quad_diag, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
      ring
    simp only [hC, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hz : ∑ j, u ⬝ᵥ (diagonal c *ᵥ Y ω j) = 0 := by
      rw [← dotProduct_sum, ← Matrix.mulVec_sum, hsum ω, Matrix.mulVec_zero, dotProduct_zero]
    rw [hz]
    simp
    ring
  simp_rw [hpt]
  simp only [qf]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => integrable_D c k (hW j)),
    integral_const, integral_finsetSum _ fun j _ => integrable_D c k (hW j)]
  simp_rw [expect_D c k (hW _)]
  simp

theorem int_sq [IsProbabilityMeasure P] (c k : Fin 6 → ℝ) (a : ℝ) (u : Fin 6 → ℝ) (Y : Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ ω, ∑ j, Y ω j = 0)
    (hW : ∀ j, WickMoments P (fun ω => Y ω j) (diagonal k)) :
    Integrable (fun ω => ∑ j, qf c (a • u + Y ω j) ^ 2) P := by
  have hC : (diagonal c)ᵀ = diagonal c := diagonal_transpose c
  have hpt := fun ω => QEG.PaperV.Partials.quartic_decomposition Finset.univ (diagonal c) hC a u (Y ω) (hsum ω)
  simp only [qf]
  simp_rw [hpt]
  refine ((((integrable_const _).add (integrable_finsetSum _ fun j _ => integrable_D2 c k (hW j))).add
    ((integrable_finsetSum _ fun j _ => integrable_D c k (hW j)).const_mul _)).add
    ((integrable_finsetSum _ fun j _ => integrable_B2 c k u (hW j)).const_mul _)).add
    ((integrable_finsetSum _ fun j _ => integrable_BD c k u (hW j)).const_mul _)

theorem int_lin [IsProbabilityMeasure P] (c k : Fin 6 → ℝ) (a : ℝ) (u : Fin 6 → ℝ) (Y : Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ ω, ∑ j, Y ω j = 0)
    (hW : ∀ j, WickMoments P (fun ω => Y ω j) (diagonal k)) :
    Integrable (fun ω => ∑ j, qf c (a • u + Y ω j)) P := by
  have hpt : ∀ ω, ∑ j, qf c (a • u + Y ω j) = 8 * a ^ 2 * qf c u + ∑ j, qf c (Y ω j) := by
    intro ω
    have hC : ∀ j, qf c (a • u + Y ω j) = a ^ 2 * qf c u + 2 * a * (u ⬝ᵥ (diagonal c *ᵥ Y ω j)) + qf c (Y ω j) := by
      intro j
      simp only [qf, quad_diag, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
      ring
    simp only [hC, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hz : ∑ j, u ⬝ᵥ (diagonal c *ᵥ Y ω j) = 0 := by
      rw [← dotProduct_sum, ← Matrix.mulVec_sum, hsum ω, Matrix.mulVec_zero, dotProduct_zero]
    rw [hz]
    simp
    ring
  simp_rw [hpt]
  simp only [qf]
  exact (integrable_const _).add (integrable_finsetSum _ fun j _ => integrable_D c k (hW j))

/-- linearity of the expectation for the combination of the block potential -/
theorem integral_comb [IsProbabilityMeasure P] (c0 c1 c2 c3 d1 d2 d3 : ℝ) (f1 f2 g1 g2 g3 : Ω → ℝ)
    (h1 : Integrable f1 P) (h2 : Integrable f2 P) (k1 : Integrable g1 P) (k2 : Integrable g2 P)
    (k3 : Integrable g3 P) :
    ∫ ω, (c0 + c1 * f1 ω + c2 * f2 ω + c3 * (d1 * g1 ω + d2 * g2 ω + d3 * g3 ω)) ∂P =
      c0 + c1 * ∫ ω, f1 ω ∂P + c2 * ∫ ω, f2 ω ∂P +
        c3 * (d1 * ∫ ω, g1 ω ∂P + d2 * ∫ ω, g2 ω ∂P + d3 * ∫ ω, g3 ω ∂P) := by
  have A : Integrable (fun ω => c0 + c1 * f1 ω) P := (integrable_const _).add (h1.const_mul _)
  have B : Integrable (fun ω => c0 + c1 * f1 ω + c2 * f2 ω) P := A.add (h2.const_mul _)
  have C : Integrable (fun ω => d1 * g1 ω + d2 * g2 ω) P := (k1.const_mul _).add (k2.const_mul _)
  have D : Integrable (fun ω => d1 * g1 ω + d2 * g2 ω + d3 * g3 ω) P := C.add (k3.const_mul _)
  rw [integral_add B (D.const_mul _), integral_const_mul, integral_add C (k3.const_mul _),
    integral_add (k1.const_mul _) (k2.const_mul _), integral_add A (h2.const_mul _),
    integral_add (integrable_const _) (h1.const_mul _)]
  simp only [integral_const_mul, integral_const]
  simp

/-- **The general first-order one-step map**: the canonically rescaled Gaussian expectation of the block potential
is the cell potential at the primed coordinates. -/
theorem first_order_map [IsProbabilityMeasure P] (Y : Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ ω, ∑ j, Y ω j = 0)
    (vτ vS : ℝ) (hW : ∀ j, WickMoments P (fun ω => Y ω j) (diagonal (kvec vτ vS)))
    (ε μτ μS utt uts uss : ℝ) (u : Fin 6 → ℝ) :
    2 * blockPot P Y ε μτ μS utt uts uss (Real.sqrt 2 • u) =
      cellPot (16 * ε + 8 * μτ * vτ + 40 * μS * vS + 12 * utt * vτ ^ 2 + 20 * uts * vτ * vS + 140 * uss * vS ^ 2)
        (4 * (μτ + 3 * utt * vτ + 5 / 2 * uts * vS)) (4 * (μS + 1 / 2 * uts * vτ + 7 * uss * vS))
        utt uts uss u := by
  unfold blockPot
  set a : ℝ := 1 / Real.sqrt 8
  set v := Real.sqrt 2 • u
  -- the block potential as a combination of the three quadratic and three quartic expectations
  have hsplit : ∀ ω, ∑ c, cellPot ε μτ μS utt uts uss (a • v + Y ω c) =
      8 * ε + μτ / 2 * ∑ c, qf w1 (a • v + Y ω c) + μS / 2 * ∑ c, qf w2 (a • v + Y ω c) +
      1 / 4 * ((utt - uts / 2) * ∑ c, qf w1 (a • v + Y ω c) ^ 2 +
        (uss - uts / 2) * ∑ c, qf w2 (a • v + Y ω c) ^ 2 + uts / 2 * ∑ c, qf w3 (a • v + Y ω c) ^ 2) := by
    intro ω
    have hcell : ∀ ξ, cellPot ε μτ μS utt uts uss ξ = ε + μτ / 2 * qf w1 ξ + μS / 2 * qf w2 ξ +
        1 / 4 * ((utt - uts / 2) * qf w1 ξ ^ 2 + (uss - uts / 2) * qf w2 ξ ^ 2 + uts / 2 * qf w3 ξ ^ 2) := by
      intro ξ; unfold cellPot; rw [qf_mixed]; ring
    rw [Finset.sum_congr rfl (fun c _ => hcell _)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  simp_rw [hsplit]
  have I1 := int_lin w1 (kvec vτ vS) a v Y hsum hW
  have I2 := int_lin w2 (kvec vτ vS) a v Y hsum hW
  have J1 := int_sq w1 (kvec vτ vS) a v Y hsum hW
  have J2 := int_sq w2 (kvec vτ vS) a v Y hsum hW
  have J3 := int_sq w3 (kvec vτ vS) a v Y hsum hW
  rw [integral_comb _ _ _ _ _ _ _ _ _ _ _ _ I1 I2 J1 J2 J3]
  rw [quad_expectation w1 _ v a Y hsum hW, quad_expectation w2 _ v a Y hsum hW]
  have B := fun c => block_expectation (ι := Fin 8) c (kvec vτ vS) v a Y hsum hW
  simp only [qf] at *
  rw [B w1, B w2, B w3]
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha2 : a ^ 2 = 1 / 8 := by simp only [a]; rw [div_pow, h8]; norm_num
  have ha4 : a ^ 4 = 1 / 64 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ha2]; norm_num
  simp only [v, quad_diag, w1, w2, w3, kvec, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul, ha2, ha4, cellPot, qf]
  have h4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, h2]
  ring_nf
  simp only [h2, h4]
  ring

/-! ## The Gaussian Jacobian in the coupling chart -/

/-- the first-order map in the chart `(ε, μ_τ, μ_S, u_ττ, u_τS, u_SS, g²)`, at the Gaussian variances `v_τ, v_S` -/
def gaussJac (vτ vS : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![16, 8 * vτ, 40 * vS, 12 * vτ ^ 2, 20 * vτ * vS, 140 * vS ^ 2, 0;
     0, 4, 0, 12 * vτ, 10 * vS, 0, 0;
     0, 0, 4, 0, 2 * vτ, 28 * vS, 0;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1]

/-- the matrix is the first-order map: its rows are the primed coordinates of `first_order_map` (the source-free
Abelian coupling `g²` is not eliminated at the step) -/
theorem gaussJac_apply (vτ vS ε μτ μS utt uts uss g : ℝ) :
    gaussJac vτ vS *ᵥ ![ε, μτ, μS, utt, uts, uss, g] =
      ![16 * ε + 8 * μτ * vτ + 40 * μS * vS + 12 * utt * vτ ^ 2 + 20 * uts * vτ * vS + 140 * uss * vS ^ 2,
        4 * (μτ + 3 * utt * vτ + 5 / 2 * uts * vS), 4 * (μS + 1 / 2 * uts * vτ + 7 * uss * vS), utt, uts, uss, g] := by
  funext i
  fin_cases i <;> simp [gaussJac, Matrix.mulVec, dotProduct, Fin.sum_univ_seven] <;> ring

theorem gaussJac_upper (vτ vS : ℝ) : (gaussJac vτ vS).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [gaussJac]

/-- **Cor. S1.32**: `spec DR₂|_G = {16, 4, 4, 1, 1, 1, 1}` on the coupling chart. -/
theorem gaussJac_charpoly (vτ vS : ℝ) :
    (gaussJac vτ vS).charpoly = (Polynomial.X - Polynomial.C 16) * (Polynomial.X - Polynomial.C 4) ^ 2 *
      (Polynomial.X - Polynomial.C 1) ^ 4 := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (gaussJac_upper vτ vS)]
  simp only [Fin.prod_univ_seven]
  simp [gaussJac]
  ring

/-- **The engineering factor of a local monomial of degree `2r`**: block average over `2³` cells (`2³·(2^{−3/2})^{2r}`),
symplectic dilation `ξ = √2ξ'` (`2^r`) and energy rescaling (`2`): `2^{4−2r}`; at most `1/4` for `r ≥ 3`. -/
theorem engineering_monomial (r : ℕ) :
    2 * (8 * ((1 / Real.sqrt 8) * Real.sqrt 2) ^ (2 * r)) = 16 / 4 ^ r ∧ (3 ≤ r → 16 / 4 ^ r ≤ (1 / 4 : ℝ)) := by
  have h : ((1 / Real.sqrt 8) * Real.sqrt 2) ^ 2 = 1 / 4 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨?_, fun hr => ?_⟩
  · rw [pow_mul, h, _root_.one_div_pow]; field_simp; ring
  · have : (64 : ℝ) ≤ 4 ^ r := by
      calc (64 : ℝ) = 4 ^ 3 := by norm_num
        _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hr
    rw [div_le_iff₀ (by positivity)]; linarith

/-- **The four-derivative kernel terms contract by `1/4`**: the canonical map halves the momentum and multiplies the
kernel by `4` (Prop. S1.28), so a coefficient of `|p|⁴` is multiplied by `4·2⁻⁴`. -/
theorem four_derivative_factor (c p : ℝ) : 4 * (c * (p / 2) ^ 4) = c / 4 * p ^ 4 := by ring

end QEG.PaperVN.Jacobian
