module

public import QEG.PaperIV.ChargedPlane
public import QEG.PaperIV.LogStrain
public import QEG.PaperIV.LiteralPotential
public import QEG.PaperIV.EnergyReduction
public import QEG.PaperIV.FiniteEnergy

/-!
# Paper IV, Sect. `subsec:chargedplane`: the charged plane on the generated record

* `Qsrc_plane`, `exp_chart`: in the exponential chart `E = S(Y)`, `q = Q_src(S(Y)) = |Y|²/2` and
  `W = c₄|Y|⁴/4` (Lemma `lem:chargedstorage`);
* `Qsrc_diag`, `affine_strain`, `affine_record`, `affine_expansion`: in the affine chart
  `E = log(1 + S(Y))`, with eigenvalues `log(1 ± s)`, `s = |Y|/2`, the record is
  `λ₊² + λ₋² + ⅔(λ₊ + λ₋)² = 2s² + (5/2)s⁴ + O(s⁶)` and `W = 4c₄s⁴ + 10c₄s⁶ + O(s⁸)`;
* `plane_trace_coordinate`: `I₁(G(Y)) − I₁(G_*) = log det(1 + S(Y)) = log(1 − |Y|²/4)`, and a scalar
  port restricts with slope `−f'(I₁*)` in `|Y|²/4` (Prop. `prop:qegIVmarkedplanequadratic`);
* `neutral_completion`: `V_lit(S(Y) + N) − V_lit(S(Y)) = U_vac(I₁(N)) + c₄(|Y|²b + b²) ≥ 0`, zero
  only at `N = 0` (Lemma, primitive neutral-completion minimum, v86).
-/

@[expose] public section

namespace QEG.PaperIV.ChargedPlaneChain

open Matrix QEG.PaperIV QEG.PaperIV.LiteralVacuum

theorem wS_symm (x y : ℝ) : (wS x y)ᵀ = wS x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wS]

/-- **Exponential chart** (Lemma `lem:chargedstorage`): `E(G | Ḡ) = S(Y)` for
`G = Ḡ^{1/2}e^{S(Y)}Ḡ^{1/2}`, and `q = Q_src(S(Y)) = |Y|²/2`, `W = c₄q² = c₄|Y|⁴/4`. -/
theorem exp_chart (c₄ x y : ℝ) :
    LogStrain.strain (NormedSpace.exp (wS x y)) = wS x y ∧
    LogStrain.Qsrc (wS x y) = (x ^ 2 + y ^ 2) / 2 ∧
    c₄ * LogStrain.Qsrc (wS x y) ^ 2 = c₄ / 4 * (x ^ 2 + y ^ 2) ^ 2 := by
  have hq : LogStrain.Qsrc (wS x y) = (x ^ 2 + y ^ 2) / 2 := by
    have := (plane_storage c₄ x y).1
    simpa [LiteralPotential.Qsrc_eq_inv, inv1, inv2, tracefree, (weight_two_plane x y 0).1] using this
  refine ⟨LogStrain.strain_of_exp (by simpa [IsHermitian] using wS_symm x y), hq, ?_⟩
  rw [hq]; ring

/-- `Q_src(diag(a, b, 0)) = a² + b² + ⅔(a + b)²`. -/
theorem Qsrc_diag (a b : ℝ) :
    LogStrain.Qsrc (diagonal ![a, b, 0]) = a ^ 2 + b ^ 2 + 2 / 3 * (a + b) ^ 2 := by
  rw [LiteralPotential.Qsrc_eq_inv]
  have := LiteralPotential.comparison_split (diagonal ![a, b, 0])
  have h1 : inv1 (diagonal ![a, b, 0] : Matrix (Fin 3) (Fin 3) ℝ) = a + b := by
    simp [inv1, trace_diagonal, Fin.sum_univ_three]
  have h2 : ((diagonal ![a, b, 0] : Matrix (Fin 3) (Fin 3) ℝ) * diagonal ![a, b, 0]).trace =
      a ^ 2 + b ^ 2 := by
    simp [diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_three]; ring
  rw [h2, h1] at this
  rw [h1]; linarith

/-- **The affine chart along the principal axes**: `1 + S(2s) = diag(1 + s, 1 − s, 1)` and its
strain is `diag(log(1 + s), log(1 − s), 0)` for `|s| < 1`. -/
theorem affine_strain (s : ℝ) (hs : |s| < 1) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) + wS (2 * s) 0 = diagonal ![1 + s, 1 - s, 1] ∧
    LogStrain.strain ((1 : Matrix (Fin 3) (Fin 3) ℝ) + wS (2 * s) 0) =
      diagonal ![Real.log (1 + s), Real.log (1 - s), 0] := by
  have hd : (1 : Matrix (Fin 3) (Fin 3) ℝ) + wS (2 * s) 0 = diagonal ![1 + s, 1 - s, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [wS, Matrix.one_apply] <;> ring
  refine ⟨hd, ?_⟩
  have hp : 0 < 1 + s := by linarith [neg_abs_le s]
  have hm : 0 < 1 - s := by linarith [le_abs_self s]
  have he : NormedSpace.exp (diagonal ![Real.log (1 + s), Real.log (1 - s), 0]) =
      diagonal ![1 + s, 1 - s, 1] := by
    rw [Matrix.exp_diagonal]; congr 1
    funext i; fin_cases i <;> simp [← Real.exp_eq_exp_ℝ, Real.exp_log hp, Real.exp_log hm]
  rw [hd, ← he, LogStrain.strain_of_exp]
  simp [IsHermitian, diagonal_conjTranspose]

/-- **The record in the affine chart** along the principal axes:
`q = λ₊² + λ₋² + ⅔(λ₊ + λ₋)²`, `λ± = log(1 ± s)`; any rotation of the plane leaves it unchanged
(`Qsrc_conj_invariant`, `strain_conj`, `weight_two_plane`). -/
theorem affine_record (s : ℝ) (hs : |s| < 1) :
    LogStrain.Qsrc (LogStrain.strain ((1 : Matrix (Fin 3) (Fin 3) ℝ) + wS (2 * s) 0)) =
      Real.log (1 + s) ^ 2 + Real.log (1 - s) ^ 2 +
        2 / 3 * (Real.log (1 + s) + Real.log (1 - s)) ^ 2 := by
  rw [(affine_strain s hs).2, Qsrc_diag]

/-- `rotZ φ` is orthogonal. -/
theorem rotZ_orth (φ : ℝ) : (rotZ φ)ᵀ * rotZ φ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    nlinarith [Real.sin_sq_add_cos_sq φ]

/-- **The affine record for every `Y`** (Lemma `lem:chargedstorage`): for `Y = re^{2Iφ}`, `|r| < 2`,
the record of `log(1 + S(Y))` equals that along the principal axes,
`λ₊² + λ₋² + ⅔(λ₊ + λ₋)²` with `λ± = log(1 ± r/2)`. -/
theorem affine_record_general (r φ : ℝ) (hr : |r| < 2) :
    LogStrain.Qsrc (LogStrain.strain
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) + wS (Real.cos (2 * φ) * r) (Real.sin (2 * φ) * r))) =
      Real.log (1 + r / 2) ^ 2 + Real.log (1 - r / 2) ^ 2 +
        2 / 3 * (Real.log (1 + r / 2) + Real.log (1 - r / 2)) ^ 2 := by
  have hs : |r / 2| < 1 := by rw [abs_div]; norm_num; linarith
  have hconj : (1 : Matrix (Fin 3) (Fin 3) ℝ) + wS (Real.cos (2 * φ) * r) (Real.sin (2 * φ) * r) =
      rotZ φ * (1 + wS (2 * (r / 2)) 0) * (rotZ φ)ᵀ := by
    have h := (weight_two_plane r 0 φ).2.2
    have ho : rotZ φ * (rotZ φ)ᵀ = 1 := mul_eq_one_comm.mp (rotZ_orth φ)
    rw [show 2 * (r / 2) = r by ring, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ho, h]
    congr 1 <;> ring_nf
  have hpos : ((1 : Matrix (Fin 3) (Fin 3) ℝ) + wS (2 * (r / 2)) 0).PosDef := by
    rw [(affine_strain (r / 2) hs).1]
    have hp : 0 < 1 + r / 2 := by linarith [neg_abs_le (r / 2)]
    have hm : 0 < 1 - r / 2 := by linarith [le_abs_self (r / 2)]
    refine Matrix.PosDef.diagonal ?_
    intro i; fin_cases i <;> simp [hp, hm]
  rw [hconj, LogStrain.strain_conj _ _ hpos (rotZ_orth φ), LogStrain.Qsrc_conj_invariant _ _ (rotZ_orth φ),
    affine_record (r / 2) hs]

/-- **The affine expansion** (Lemma `lem:chargedstorage`): with `log(1 ± s) = ±s − s²/2 ± s³/3 − s⁴/4
+ s⁵r±` (Mercator series, CITED), the record is `2s² + (5/2)s⁴ + s⁶P` and the storage
`c₄q² = 4c₄s⁴ + 10c₄s⁶ + s⁸P'` with `P`, `P'` polynomial: with `|Y| = 2s`, `q = |Y|²/2 + (5/32)|Y|⁴ +
O(|Y|⁶)`, `W = (c₄/4)|Y|⁴ + (5c₄/32)|Y|⁶ + O(|Y|⁸)`. -/
theorem affine_expansion (c₄ s rp rm : ℝ) :
    let lp := s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4 + s ^ 5 * rp
    let lm := -s - s ^ 2 / 2 - s ^ 3 / 3 - s ^ 4 / 4 + s ^ 5 * rm
    let P := 5*rm^2*s^4/3 + 4*rm*rp*s^4/3 - 7*rm*s^3/6 - 2*rm*s^2/3 - 7*rm*s/3 - 2*rm +
      5*rp^2*s^4/3 - 7*rp*s^3/6 + 2*rp*s^2/3 - 7*rp*s/3 + 2*rp + 7*s^2/24 + 25/18
    lp ^ 2 + lm ^ 2 + 2 / 3 * (lp + lm) ^ 2 = 2 * s ^ 2 + 5 / 2 * s ^ 4 + s ^ 6 * P ∧
    c₄ * (2 * s ^ 2 + 5 / 2 * s ^ 4 + s ^ 6 * P) ^ 2 =
      4 * c₄ * s ^ 4 + 10 * c₄ * s ^ 6 + s ^ 8 * (c₄ * (25 / 4 + 4 * P + 5 * s ^ 2 * P + s ^ 4 * P ^ 2)) := by
  intro lp lm P
  constructor
  · simp only [lp, lm, P]; ring
  · ring

/-- **Trace coordinate in the affine marked chart** (Prop. `prop:qegIVmarkedplanequadratic`):
`det(G_*(1 + S(Y))) = det G_*·(1 − |Y|²/4)`, positive for `|Y| < 2`, so
`I₁(G(Y)) − I₁(G_*) = log(1 − |Y|²/4)`; the map `u ↦ f(I₁* + log(1 − u))` has slope `−f'(I₁*)` at
`u = 0`, i.e. `f(I₁*) − ¼f'(I₁*)|Y|² + O(|Y|⁴)`. -/
theorem plane_trace_coordinate (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : 0 < G.det) (x y : ℝ)
    (hY : x ^ 2 + y ^ 2 < 4) (f : ℝ → ℝ) (I f1 : ℝ) (hf : HasDerivAt f f1 I) :
    Real.log (G * (1 + wS x y)).det = Real.log G.det + Real.log (1 - (x ^ 2 + y ^ 2) / 4) ∧
    HasDerivAt (fun u => f (I + Real.log (1 - u))) (-f1) 0 := by
  refine ⟨?_, ?_⟩
  · rw [EnergyReduction.det_cocycle G (wS x y) hG (plane_affine_posdef hY), plane_logdet]
  · have hl : HasDerivAt (fun u : ℝ => I + Real.log (1 - u)) (-1) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_sub 1).log (by norm_num)
      simpa using this.const_add I
    have := (show HasDerivAt f f1 (I + Real.log (1 - 0)) by simpa using hf).comp (0:ℝ) hl
    convert this using 1
    · rfl
    · ring

/-- **Primitive neutral-completion minimum** (v86): for `S` traceless and `N` Hilbert–Schmidt
orthogonal to it, `V_lit(S + N) − V_lit(S) = U_vac(I₁(N)) + c₄(2Q_S b + b²)` with
`Q_S = tr S² = |Y|²/2` and `b = I₁(N)² + I₂(N)`; it is `≥ 0` and vanishes only at `N = 0`. -/
theorem neutral_completion (V₀ ρ c₄ : ℝ) (hρ : 0 ≤ ρ) (hc : 0 < c₄)
    (S N : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.trace = 0) (hSs : Sᵀ = S) (hSN : (S * N).trace = 0)
    (hNs : Nᵀ = N) :
    VlitVac V₀ ρ c₄ (S + N) - VlitVac V₀ ρ c₄ S =
      Uvac ρ (inv1 N) + c₄ * (2 * (S * S).trace * LogStrain.Qsrc N + LogStrain.Qsrc N ^ 2) ∧
    0 ≤ VlitVac V₀ ρ c₄ (S + N) - VlitVac V₀ ρ c₄ S ∧
    (VlitVac V₀ ρ c₄ (S + N) - VlitVac V₀ ρ c₄ S = 0 → N = 0) := by
  have hI : inv1 (S + N) = inv1 N := by simp [inv1, trace_add, hS]
  have hIS : inv1 S = 0 := hS
  have htfS : tracefree S = S := by simp [tracefree, hS]
  have htf : tracefree (S + N) = S + tracefree N := by
    simp only [tracefree, trace_add, hS, zero_add]; abel
  have hcross : (S * tracefree N).trace = 0 := by
    simp [tracefree, Matrix.mul_sub, trace_sub, hSN, trace_smul, hS]
  have hcross' : (tracefree N * S).trace = 0 := by rw [trace_mul_comm]; exact hcross
  have h2 : inv2 (S + N) = (S * S).trace + inv2 N := by
    simp only [inv2, htf, add_mul, mul_add, trace_add, hcross, hcross']; ring
  have hQ : LogStrain.Qsrc (S + N) = (S * S).trace + LogStrain.Qsrc N := by
    rw [LiteralPotential.Qsrc_eq_inv, LiteralPotential.Qsrc_eq_inv, hI, h2]; ring
  have hQS : LogStrain.Qsrc S = (S * S).trace := by
    rw [LiteralPotential.Qsrc_eq_inv, hIS]; simp [inv2, htfS]
  have hU0 : Uvac ρ 0 = 0 := by simp [Uvac]
  have heq : VlitVac V₀ ρ c₄ (S + N) - VlitVac V₀ ρ c₄ S =
      Uvac ρ (inv1 N) + c₄ * (2 * (S * S).trace * LogStrain.Qsrc N + LogStrain.Qsrc N ^ 2) := by
    simp only [VlitVac, hI, hQ, hQS, hIS, hU0]; ring
  have hUn : 0 ≤ Uvac ρ (inv1 N) := by
    have : inv1 N / 2 + 1 ≤ Real.exp (inv1 N / 2) := Real.add_one_le_exp _
    unfold Uvac; nlinarith
  have hSS : 0 ≤ (S * S).trace := by
    rcases eq_or_ne S 0 with h0 | h0
    · simp [h0]
    · exact (trace_sq_pos S hSs h0).le
  have hQN : 0 ≤ LogStrain.Qsrc N := by
    rcases eq_or_ne N 0 with h0 | h0
    · simp [h0, LiteralPotential.Qsrc_eq_inv, inv1, inv2, tracefree]
    · exact (FiniteEnergy.Qsrc_pos N hNs h0).le
  have hnn : 0 ≤ c₄ * (2 * (S * S).trace * LogStrain.Qsrc N + LogStrain.Qsrc N ^ 2) := by positivity
  refine ⟨heq, by rw [heq]; linarith, fun h0 => ?_⟩
  by_contra hN
  have hq := FiniteEnergy.Qsrc_pos N hNs hN
  have : 0 < c₄ * (2 * (S * S).trace * LogStrain.Qsrc N + LogStrain.Qsrc N ^ 2) := by positivity
  rw [heq] at h0; linarith

end QEG.PaperIV.ChargedPlaneChain
