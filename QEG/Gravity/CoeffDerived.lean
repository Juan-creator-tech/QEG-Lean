module

public import QEG.Gravity.EtaDerived
public import QEG.PaperV.FastSector
public import Mathlib.Combinatorics.Enumerative.Bell

/-!
# The data of Lemma S-coeff derived from the factors of the vertex

The hypotheses of `CoeffLemma.generated_coeff_carrier` on the weights, the ends and the number of
terms, and the tadpole of Lemma S-coeff, are derived here from the definitions of the
Supplementary Material.

* `Dc`, `Fu`, `Fuu`, `Fuv`: the fast factors (eq. Sfactors) of the vertex of a block of `n_s = 8`
  cells, with `C = diag(3, 1, 1, 1, 1, 1)`.
* `Fu_pointwise`, `Fuu_pointwise`, `Fuv_pointwise`: `|F_{u_i}| ≤ (9/√8)|y|³`,
  `0 ≤ F_{u_i²} ≤ (27/16)|y|²`, `|F_{u_iu_j}| ≤ (9/8)|y|²`.
* `tadpole_nonneg`: the trace tadpole `t_n = κ ⟨ψ₀, F_{u_τ²} ψ₀⟩` is nonnegative.
* `end_L2`: `κ ‖F_{u_i} ψ₀‖ ≤ β_n = 9 κ_n⁺ Y₃/√8` when the sixth moment of `ψ₀` is at most `Y₃²`.
* `leibniz_weights`: the Leibniz weights of `∂_t^{2j}` on a product of two factors, in six ordered
  ways, add up to `6·4^j`.
* `term_count`: the terms of orders three to six are indexed by the assignments of the factors to
  the vertices, the distributions of the derivatives, the orderings of the times, the partitions of
  six factors with their weights and insertions, and the time integrals; their number is below
  `2·10¹⁸`.
* `generated_coeff_structured`: Lemma S-coeff with the weights indexed by the Leibniz rule and the
  terms by the structured index set.
-/

@[expose] public section

namespace QEG.Gravity.CoeffDerived

open Real MeasureTheory Matrix

/-- The diagonal weights of `C = diag(3, κ_V I₅)`, `κ_V = 1`. -/
def cw (i : Fin 6) : ℝ := if i = 0 then 3 else 1

theorem cw_pos (i : Fin 6) : 0 < cw i := by unfold cw; split_ifs <;> norm_num

theorem cw_le (i : Fin 6) : cw i ≤ 3 := by unfold cw; split_ifs <;> norm_num

theorem one_le_cw (i : Fin 6) : 1 ≤ cw i := by unfold cw; split_ifs <;> norm_num

/-- `|y_c|²`. -/
def nc (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : ℝ := ∑ i, y c i ^ 2

/-- `D_c = y_cᵀ C y_c`. -/
def Dc (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : ℝ := ∑ i, cw i * y c i ^ 2

/-- `|y|²`. -/
def N (y : Fin 8 → Fin 6 → ℝ) : ℝ := ∑ c, nc y c

theorem nc_nonneg (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : 0 ≤ nc y c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem N_nonneg (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ N y :=
  Finset.sum_nonneg fun c _ => nc_nonneg y c

theorem Dc_bounds (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : nc y c ≤ Dc y c ∧ Dc y c ≤ 3 * nc y c := by
  unfold nc Dc
  constructor
  · exact Finset.sum_le_sum fun i _ => by nlinarith [one_le_cw i, sq_nonneg (y c i)]
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [cw_le i, sq_nonneg (y c i)]

/-- `F_{u_i} = (C_ii/√n_s) Σ_c y_{c,i} D_c`. -/
noncomputable def Fu (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  cw i / Real.sqrt 8 * ∑ c, y c i * Dc y c

/-- `F_{u_i²} = (C_ii/(2n_s)) Σ_c D_c + (C_ii²/n_s) Σ_c y_{c,i}²`. -/
noncomputable def Fuu (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  cw i / 16 * ∑ c, Dc y c + cw i ^ 2 / 8 * ∑ c, y c i ^ 2

/-- `F_{u_iu_j} = (2 C_ii C_jj/n_s) Σ_c y_{c,i} y_{c,j}`. -/
noncomputable def Fuv (i j : Fin 6) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  2 * cw i * cw j / 8 * ∑ c, y c i * y c j

theorem abs_coord_le (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) (i : Fin 6) :
    |y c i| ≤ Real.sqrt (nc y c) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => y c k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i))

/-- **The cubic factor pointwise**: `|F_{u_i}| ≤ (9/√8) |y|² |y|`. -/
theorem Fu_pointwise (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) :
    |Fu i y| ≤ 9 / Real.sqrt 8 * (N y * Real.sqrt (N y)) := by
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hN := N_nonneg y
  have hterm : ∀ c, |y c i * Dc y c| ≤ 3 * (nc y c * Real.sqrt (N y)) := fun c => by
    obtain ⟨h1, h2⟩ := Dc_bounds y c
    have hD0 : 0 ≤ Dc y c := le_trans (nc_nonneg y c) h1
    have hc := abs_coord_le y c i
    have hsc : Real.sqrt (nc y c) ≤ Real.sqrt (N y) :=
      Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun d => nc y d) (fun d _ => nc_nonneg y d)
        (Finset.mem_univ c))
    rw [abs_mul, abs_of_nonneg hD0]
    calc |y c i| * Dc y c ≤ Real.sqrt (N y) * (3 * nc y c) :=
          mul_le_mul (hc.trans hsc) h2 hD0 (Real.sqrt_nonneg _)
      _ = 3 * (nc y c * Real.sqrt (N y)) := by ring
  have hsum : |∑ c, y c i * Dc y c| ≤ 3 * (N y * Real.sqrt (N y)) := by
    calc |∑ c, y c i * Dc y c| ≤ ∑ c, |y c i * Dc y c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, 3 * (nc y c * Real.sqrt (N y)) := Finset.sum_le_sum fun c _ => hterm c
      _ = 3 * (N y * Real.sqrt (N y)) := by rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  unfold Fu
  rw [abs_mul, abs_of_pos (div_pos (cw_pos i) hs8)]
  have hcw := cw_le i
  have hpos : 0 ≤ N y * Real.sqrt (N y) := mul_nonneg hN (Real.sqrt_nonneg _)
  calc cw i / Real.sqrt 8 * |∑ c, y c i * Dc y c| ≤ 3 / Real.sqrt 8 * (3 * (N y * Real.sqrt (N y))) :=
        mul_le_mul (div_le_div_of_nonneg_right hcw hs8.le) hsum (abs_nonneg _) (by positivity)
    _ = 9 / Real.sqrt 8 * (N y * Real.sqrt (N y)) := by ring

theorem coord_sum_le (y : Fin 8 → Fin 6 → ℝ) (i : Fin 6) : ∑ c, y c i ^ 2 ≤ N y :=
  Finset.sum_le_sum fun c _ => Finset.single_le_sum (f := fun k => y c k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)

/-- **The quadratic factor of a square**: `0 ≤ F_{u_i²} ≤ (27/16)|y|²`. -/
theorem Fuu_pointwise (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) :
    0 ≤ Fuu i y ∧ Fuu i y ≤ 27 / 16 * N y := by
  have hD : ∑ c, Dc y c ≤ 3 * N y := by
    unfold N; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => (Dc_bounds y c).2
  have hD0 : 0 ≤ ∑ c, Dc y c :=
    Finset.sum_nonneg fun c _ => le_trans (nc_nonneg y c) (Dc_bounds y c).1
  have hy := coord_sum_le y i
  have hy0 : 0 ≤ ∑ c, y c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := cw_pos i
  have h3 := cw_le i
  unfold Fuu
  constructor
  · positivity
  · have e1 : cw i / 16 * ∑ c, Dc y c ≤ 3 / 16 * (3 * N y) :=
      mul_le_mul (by linarith) hD hD0 (by norm_num)
    have e2 : cw i ^ 2 / 8 * ∑ c, y c i ^ 2 ≤ 9 / 8 * N y :=
      mul_le_mul (by nlinarith) hy hy0 (by norm_num)
    linarith

theorem pair_sum_le (y : Fin 8 → Fin 6 → ℝ) (i j : Fin 6) (hij : i ≠ j) :
    ∑ c, (y c i ^ 2 + y c j ^ 2) ≤ N y := by
  refine Finset.sum_le_sum fun c _ => ?_
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => y c k ^ 2)
    (Finset.subset_univ ({i, j} : Finset (Fin 6))) (fun k _ _ => sq_nonneg _)
  rw [Finset.sum_pair hij] at h
  exact h

/-- **The quadratic mixed factor**: `|F_{u_iu_j}| ≤ (9/8)|y|²` for `i ≠ j`. -/
theorem Fuv_pointwise (i j : Fin 6) (hij : i ≠ j) (y : Fin 8 → Fin 6 → ℝ) :
    |Fuv i j y| ≤ 9 / 8 * N y := by
  have hs : |∑ c, y c i * y c j| ≤ (1 / 2) * N y := by
    calc |∑ c, y c i * y c j| ≤ ∑ c, |y c i * y c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, (1 / 2) * (y c i ^ 2 + y c j ^ 2) := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]; nlinarith [sq_nonneg (|y c i| - |y c j|), sq_abs (y c i), sq_abs (y c j)]
      _ = (1 / 2) * ∑ c, (y c i ^ 2 + y c j ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (1 / 2) * N y := by gcongr; exact pair_sum_le y i j hij
  have hN := N_nonneg y
  unfold Fuv
  rw [abs_mul]
  have hc : |2 * cw i * cw j / 8| ≤ 9 / 4 := by
    rw [abs_of_pos (by have := cw_pos i; have := cw_pos j; positivity)]
    have := cw_le i; have := cw_le j; have := cw_pos i; have := cw_pos j
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  calc |2 * cw i * cw j / 8| * |∑ c, y c i * y c j| ≤ 9 / 4 * ((1 / 2) * N y) :=
        mul_le_mul hc hs (abs_nonneg _) (by norm_num)
    _ = 9 / 8 * N y := by ring

/-- **The trace tadpole is nonnegative** (Lemma S-coeff, first order): its factor is nonnegative
pointwise, so its expectation in the dressed vacuum, weighted by the scale `κ ≥ 0`, is
nonnegative. -/
theorem tadpole_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (κ : ℝ) (hκ : 0 ≤ κ) (i : Fin 6) : 0 ≤ κ * ∫ ω, Fuu i (yω ω) ∂μ :=
  mul_nonneg hκ (integral_nonneg fun ω => (Fuu_pointwise i (yω ω)).1)

/-- **The ends of a chain** (Lemma S-dressed (d)): if the sixth moment of the dressed vacuum is at
most `Y₃²`, the `L²` norm of `κ F_{u_i} ψ₀` is at most `κ (9/√8) Y₃`. -/
theorem end_L2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (κ Y₃ : ℝ) (hκ : 0 ≤ κ) (hY : 0 ≤ Y₃) (i : Fin 6)
    (hi : Integrable (fun ω => (κ * Fu i (yω ω)) ^ 2) μ)
    (hi6 : Integrable (fun ω => N (yω ω) ^ 3) μ) (hmom : ∫ ω, N (yω ω) ^ 3 ∂μ ≤ Y₃ ^ 2) :
    Real.sqrt (∫ ω, (κ * Fu i (yω ω)) ^ 2 ∂μ) ≤ κ * (9 / Real.sqrt 8) * Y₃ := by
  have hpt : ∀ ω, (κ * Fu i (yω ω)) ^ 2 ≤ (κ * (9 / Real.sqrt 8)) ^ 2 * N (yω ω) ^ 3 := fun ω => by
    have h := Fu_pointwise i (yω ω)
    have hN := N_nonneg (yω ω)
    have hsq : (N (yω ω) * Real.sqrt (N (yω ω))) ^ 2 = N (yω ω) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hN]; ring
    have h2 : Fu i (yω ω) ^ 2 ≤ (9 / Real.sqrt 8 * (N (yω ω) * Real.sqrt (N (yω ω)))) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le (Fu i (yω ω))]) (le_trans (le_abs_self _) h)
    calc (κ * Fu i (yω ω)) ^ 2 = κ ^ 2 * Fu i (yω ω) ^ 2 := by ring
      _ ≤ κ ^ 2 * (9 / Real.sqrt 8 * (N (yω ω) * Real.sqrt (N (yω ω)))) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg κ)
      _ = (κ * (9 / Real.sqrt 8)) ^ 2 * N (yω ω) ^ 3 := by rw [mul_pow, hsq]; ring
  have hint : ∫ ω, (κ * Fu i (yω ω)) ^ 2 ∂μ ≤ (κ * (9 / Real.sqrt 8)) ^ 2 * Y₃ ^ 2 := by
    calc ∫ ω, (κ * Fu i (yω ω)) ^ 2 ∂μ
        ≤ ∫ ω, (κ * (9 / Real.sqrt 8)) ^ 2 * N (yω ω) ^ 3 ∂μ :=
          integral_mono hi (hi6.const_mul _) hpt
      _ = (κ * (9 / Real.sqrt 8)) ^ 2 * ∫ ω, N (yω ω) ^ 3 ∂μ := integral_const_mul _ _
      _ ≤ (κ * (9 / Real.sqrt 8)) ^ 2 * Y₃ ^ 2 := mul_le_mul_of_nonneg_left hmom (sq_nonneg _)
  rw [show (κ * (9 / Real.sqrt 8)) ^ 2 * Y₃ ^ 2 = (κ * (9 / Real.sqrt 8) * Y₃) ^ 2 by ring] at hint
  calc Real.sqrt (∫ ω, (κ * Fu i (yω ω)) ^ 2 ∂μ) ≤ Real.sqrt ((κ * (9 / Real.sqrt 8) * Y₃) ^ 2) :=
        Real.sqrt_le_sqrt hint
    _ = κ * (9 / Real.sqrt 8) * Y₃ := Real.sqrt_sq (by positivity)

/-- **The Leibniz weights** (Lemma S-coeff, second order): `∂_t^{2j}` of a product of two factors
has the binomial weights `C(2j, k)`; in at most six ordered ways their sum is `6·4^j`. -/
theorem leibniz_weights (j : ℕ) (w : Fin 6 × Fin (2 * j + 1) → ℝ)
    (hw : ∀ o k, |w (o, k)| ≤ (2 * j).choose k) : ∑ p, |w p| ≤ 6 * 4 ^ j := by
  have hs : ∑ k : Fin (2 * j + 1), ((2 * j).choose k : ℝ) = 4 ^ j := by
    have := Nat.sum_range_choose (2 * j)
    rw [Finset.sum_range] at this
    have h4 : (2 : ℝ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    rw [← h4]; exact_mod_cast this
  calc ∑ p, |w p| = ∑ o : Fin 6, ∑ k : Fin (2 * j + 1), |w (o, k)| := Fintype.sum_prod_type _
    _ ≤ ∑ _o : Fin 6, ∑ k : Fin (2 * j + 1), ((2 * j).choose k : ℝ) :=
        Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun k _ => hw o k
    _ = 6 * 4 ^ j := by rw [hs]; simp

/-- `Bell(6) = 203`, the number of partitions of six factors. -/
theorem bell_six : Nat.bell 6 = 203 := by
  have b3 : Nat.bell 3 = 5 := by
    rw [Nat.bell_succ']; simp [Finset.Nat.antidiagonal_succ]
  have b4 : Nat.bell 4 = 15 := by
    rw [Nat.bell_succ']; simp [Finset.Nat.antidiagonal_succ, b3]
  have b5 : Nat.bell 5 = 52 := by
    rw [Nat.bell_succ']; simp [Finset.Nat.antidiagonal_succ, b3, b4]; decide
  rw [Nat.bell_succ']; simp [Finset.Nat.antidiagonal_succ, b3, b4, b5]; decide

/-- The index set of the terms of orders three to six of a coefficient: assignments of the six
factors to the vertices, distributions of the derivatives, orderings of the times, a partition of
the six factors with its Möbius weight and the insertions of `P₀ + Q`, and the time integrals. -/
abbrev TermIndex := (Fin 6 → Fin 6) × (Fin 6 → Fin 2) × Equiv.Perm (Fin 6) ×
  (Fin (Nat.bell 6) × Equiv.Perm (Fin 5) × (Fin 5 → Fin 2)) × Equiv.Perm (Fin 6)

/-- **The number of terms of orders three to six.** -/
theorem term_count (T : Finset TermIndex) :
    (T.card : ℝ) ≤ 6 ^ 6 * 2 ^ 6 * Nat.factorial 6 * (203 * Nat.factorial 5 * 2 ^ 5) *
      Nat.factorial 6 := by
  have h := Finset.card_le_univ T
  simp only [TermIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm,
    bell_six] at h
  exact_mod_cast h.trans (le_of_eq (by ring))

/-! ## The ends and the interior factors as vectors and operators -/

section Vectors

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `‖f‖² = ∫ f²` for an `L²` class. -/
theorem norm_toLp_sq (F : Ω → ℝ) (hF : MemLp F 2 μ) : ‖hF.toLp F‖ ^ 2 = ∫ ω, F ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with ω hω
  simp [hω, sq]

/-- **An end of a chain as a vector**: `‖Q (κ F ψ₀)‖ ≤ B` when `∫ (κF)² ≤ B²`, `Q` an orthogonal
projector. -/
theorem end_vector (F : Ω → ℝ) (hF : MemLp F 2 μ) (K : Submodule ℝ (Lp ℝ 2 μ))
    [K.HasOrthogonalProjection] (B : ℝ) (hB : 0 ≤ B) (h : Real.sqrt (∫ ω, F ω ^ 2 ∂μ) ≤ B) :
    ‖K.starProjection (hF.toLp F)‖ ≤ B := by
  refine (K.norm_starProjection_apply_le _).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg (hF.toLp F)), norm_toLp_sq F hF]
  exact h

/-- **A chain**: `|⟨u, M₁ ⋯ M_r v⟩| ≤ ‖u‖ ε^r ‖v‖` when every interior operator has norm at most
`ε`. -/
theorem chain_bound_ops {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (M : List (E →L[ℝ] E)) (ε : ℝ) (hε : 0 ≤ ε) (hM : ∀ m ∈ M, ‖m‖ ≤ ε) :
    |inner ℝ u ((M.prod) v)| ≤ ‖u‖ * ε ^ M.length * ‖v‖ := by
  have hprod : ‖M.prod‖ ≤ ε ^ M.length := by
    induction M with
    | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | cons m M ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ]
      calc ‖m * M.prod‖ ≤ ‖m‖ * ‖M.prod‖ := norm_mul_le _ _
        _ ≤ ε * ε ^ M.length :=
            mul_le_mul (hM m (by simp)) (ih fun m' hm' => hM m' (by simp [hm'])) (norm_nonneg _) hε
        _ = ε ^ M.length * ε := by ring
  calc |inner ℝ u ((M.prod) v)| ≤ ‖u‖ * ‖(M.prod) v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖M.prod‖ * ‖v‖) := mul_le_mul_of_nonneg_left (M.prod.le_opNorm v) (norm_nonneg _)
    _ ≤ ‖u‖ * (ε ^ M.length * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)) (norm_nonneg _)
    _ = ‖u‖ * ε ^ M.length * ‖v‖ := by ring

/-- **A product of chains**: `c` chains with ends of norm at most `β` and `k` factors in all, the
`k - 2c` interior ones of norm at most `ε`, contribute at most `β^{2c} ε^{k - 2c}`. -/
theorem chains_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℕ)
    (u v : Fin c → E) (M : Fin c → List (E →L[ℝ] E)) (β ε : ℝ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hu : ∀ i, ‖u i‖ ≤ β) (hv : ∀ i, ‖v i‖ ≤ β) (hM : ∀ i, ∀ m ∈ M i, ‖m‖ ≤ ε) :
    |∏ i, inner ℝ (u i) (((M i).prod) (v i))| ≤
      β ^ (2 * c) * ε ^ (∑ i, (M i).length) := by
  rw [Finset.abs_prod]
  calc ∏ i, |inner ℝ (u i) (((M i).prod) (v i))| ≤ ∏ i, (β * ε ^ (M i).length * β) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ =>
          (chain_bound_ops (u i) (v i) (M i) ε hε (hM i)).trans
            (mul_le_mul (mul_le_mul_of_nonneg_right (hu i) (by positivity)) (hv i) (norm_nonneg _)
              (by positivity)))
    _ = β ^ (2 * c) * ε ^ (∑ i, (M i).length) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
        rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (M i).length) ε]
        simp only [Finset.card_univ, Fintype.card_fin]
        ring

end Vectors

/-! ## Lemma S-dressed (e): the form bound of the vertex -/

/-- `F₀ = (1/4) Σ_c D_c²`. -/
noncomputable def F0 (y : Fin 8 → Fin 6 → ℝ) : ℝ := (1 / 4) * ∑ c, Dc y c ^ 2

/-- **Pointwise splitting of the cubic factor**: `|F_{u_i}| ≤ θ F₀ + (C_*²/(8θ)) |y|²` for every
`θ > 0`, from `|y_{c,i}| D_c ≤ (s/2) D_c² + |y_{c,i}|²/(2s)` with `s = √2 θ / C_*`. -/
theorem Fu_split (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) (θ : ℝ) (hθ : 0 < θ) :
    |Fu i y| ≤ θ * F0 y + 9 / (8 * θ) * N y := by
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set s := Real.sqrt 2 * θ / 3 with hs
  have hs0 : 0 < s := by positivity
  have hterm : ∀ c, |y c i * Dc y c| ≤ s / 2 * Dc y c ^ 2 + 1 / (2 * s) * y c i ^ 2 := fun c => by
    rw [abs_mul]
    have hD0 : 0 ≤ Dc y c := le_trans (nc_nonneg y c) (Dc_bounds y c).1
    rw [abs_of_nonneg hD0]
    have key : 0 ≤ (s * Dc y c - |y c i|) ^ 2 := sq_nonneg _
    have hsq : |y c i| ^ 2 = y c i ^ 2 := sq_abs _
    have e : s / 2 * Dc y c ^ 2 + 1 / (2 * s) * y c i ^ 2 - |y c i| * Dc y c =
        (s * Dc y c - |y c i|) ^ 2 / (2 * s) := by
      rw [← hsq]; field_simp; ring
    have : 0 ≤ (s * Dc y c - |y c i|) ^ 2 / (2 * s) := by positivity
    linarith
  have hsum : |∑ c, y c i * Dc y c| ≤ s / 2 * ∑ c, Dc y c ^ 2 + 1 / (2 * s) * N y := by
    calc |∑ c, y c i * Dc y c| ≤ ∑ c, |y c i * Dc y c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, (s / 2 * Dc y c ^ 2 + 1 / (2 * s) * y c i ^ 2) := Finset.sum_le_sum fun c _ => hterm c
      _ = s / 2 * ∑ c, Dc y c ^ 2 + 1 / (2 * s) * ∑ c, y c i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ s / 2 * ∑ c, Dc y c ^ 2 + 1 / (2 * s) * N y := by
          gcongr; exact coord_sum_le y i
  have hcw := cw_le i
  have hcw0 := cw_pos i
  have hDD : 0 ≤ ∑ c, Dc y c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN := N_nonneg y
  unfold Fu F0
  rw [abs_mul, abs_of_pos (div_pos hcw0 (by positivity))]
  calc cw i / Real.sqrt 8 * |∑ c, y c i * Dc y c|
      ≤ 3 / Real.sqrt 8 * (s / 2 * ∑ c, Dc y c ^ 2 + 1 / (2 * s) * N y) :=
        mul_le_mul (div_le_div_of_nonneg_right hcw (by positivity)) hsum (abs_nonneg _)
          (by positivity)
    _ = θ * (1 / 4 * ∑ c, Dc y c ^ 2) + 9 / (8 * θ) * N y := by
        rw [hs8, hs]; field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring

/-- **Lemma S-dressed (e) in the sense of forms.** In a state of density `ρ` (`μ = ψ² dy`) with
kinetic energy `K ≥ 0`, with the quadratic fast potential `V_f ≥ (Δ²/2)|y|²` and the purely fast
storage `H₄⁽⁰⁾ ≥ κ⁻ F₀`, the choice `θ = (3/2)(κ⁻)^{1/2}/Δ` gives
`κ⁺ |⟨F_{u_i}⟩| ≤ α_n (K + ⟨V_f⟩ + ⟨H₄⁽⁰⁾⟩) = α_n ⟨H_f'⟩`, `α_n = 3κ⁺/(2 (κ⁻)^{1/2} Δ)`. -/
theorem form_bound_e {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (Vf H4 : (Fin 8 → Fin 6 → ℝ) → ℝ) (κp κm Δ K : ℝ) (hκp : 0 ≤ κp) (hκm : 0 < κm) (hΔ : 0 < Δ)
    (hK : 0 ≤ K) (hVf : ∀ y, Δ ^ 2 / 2 * N y ≤ Vf y) (hH4 : ∀ y, κm * F0 y ≤ H4 y) (i : Fin 6)
    (hiF : Integrable (fun ω => Fu i (yω ω)) μ) (hi0 : Integrable (fun ω => F0 (yω ω)) μ)
    (hiN : Integrable (fun ω => N (yω ω)) μ) (hiV : Integrable (fun ω => Vf (yω ω)) μ)
    (hiH : Integrable (fun ω => H4 (yω ω)) μ) :
    κp * |∫ ω, Fu i (yω ω) ∂μ| ≤
      3 * κp / (2 * Real.sqrt κm * Δ) * (K + ∫ ω, Vf (yω ω) ∂μ + ∫ ω, H4 (yω ω) ∂μ) := by
  have hsk : 0 < Real.sqrt κm := Real.sqrt_pos.2 hκm
  set θ := 3 / 2 * Real.sqrt κm / Δ with hθ
  have hθ0 : 0 < θ := by positivity
  have hpt : ∀ ω, |Fu i (yω ω)| ≤ θ * F0 (yω ω) + 9 / (8 * θ) * N (yω ω) :=
    fun ω => Fu_split i (yω ω) θ hθ0
  have hint : |∫ ω, Fu i (yω ω) ∂μ| ≤ θ * ∫ ω, F0 (yω ω) ∂μ + 9 / (8 * θ) * ∫ ω, N (yω ω) ∂μ := by
    calc |∫ ω, Fu i (yω ω) ∂μ| ≤ ∫ ω, |Fu i (yω ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (θ * F0 (yω ω) + 9 / (8 * θ) * N (yω ω)) ∂μ :=
          integral_mono hiF.abs ((hi0.const_mul _).add (hiN.const_mul _)) hpt
      _ = θ * ∫ ω, F0 (yω ω) ∂μ + 9 / (8 * θ) * ∫ ω, N (yω ω) ∂μ := by
          rw [integral_add (hi0.const_mul _) (hiN.const_mul _), integral_const_mul,
            integral_const_mul]
  have h0 : κm * ∫ ω, F0 (yω ω) ∂μ ≤ ∫ ω, H4 (yω ω) ∂μ := by
    rw [← integral_const_mul]; exact integral_mono (hi0.const_mul _) hiH fun ω => hH4 _
  have hN : Δ ^ 2 / 2 * ∫ ω, N (yω ω) ∂μ ≤ ∫ ω, Vf (yω ω) ∂μ := by
    rw [← integral_const_mul]; exact integral_mono (hiN.const_mul _) hiV fun ω => hVf _
  have hNp : 0 ≤ ∫ ω, N (yω ω) ∂μ := integral_nonneg fun ω => N_nonneg _
  have hF0p : 0 ≤ ∫ ω, F0 (yω ω) ∂μ := integral_nonneg fun ω => by
    unfold F0; positivity
  -- the two coefficients equal `α`
  have e1 : κp * θ * ∫ ω, F0 (yω ω) ∂μ ≤
      3 * κp / (2 * Real.sqrt κm * Δ) * ∫ ω, H4 (yω ω) ∂μ := by
    have : κp * θ * ∫ ω, F0 (yω ω) ∂μ =
        3 * κp / (2 * Real.sqrt κm * Δ) * (κm * ∫ ω, F0 (yω ω) ∂μ) := by
      rw [hθ]; field_simp; rw [Real.sq_sqrt hκm.le]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h0 (by positivity)
  have e2 : κp * (9 / (8 * θ)) * ∫ ω, N (yω ω) ∂μ ≤
      3 * κp / (2 * Real.sqrt κm * Δ) * (K + ∫ ω, Vf (yω ω) ∂μ) := by
    have : κp * (9 / (8 * θ)) * ∫ ω, N (yω ω) ∂μ =
        3 * κp / (2 * Real.sqrt κm * Δ) * (Δ ^ 2 / 2 * ∫ ω, N (yω ω) ∂μ) := by
      rw [hθ]; field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc κp * |∫ ω, Fu i (yω ω) ∂μ|
      ≤ κp * (θ * ∫ ω, F0 (yω ω) ∂μ + 9 / (8 * θ) * ∫ ω, N (yω ω) ∂μ) :=
        mul_le_mul_of_nonneg_left hint hκp
    _ = κp * θ * ∫ ω, F0 (yω ω) ∂μ + κp * (9 / (8 * θ)) * ∫ ω, N (yω ω) ∂μ := by ring
    _ ≤ _ := by nlinarith [e1, e2]

/-! ## A generated coefficient, assembled -/

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A coefficient generated by one block step** (Lemma S-coeff), as the expansion produces it: a
second-order part `Σ_p w_p ⟨u_p, R^{2j+1} v_p⟩` whose weights are the Leibniz weights of `∂_t^{2j}`
in six ordered ways, and a part of orders three to six, a sum over the structured index set of
products of `c ≥ 1` chains `⟨e_i, M_{i,1} ⋯ M_{i,r} e'_i⟩` with `k ≥ 3` factors in all. The ends have
norm at most `β` (`end_vector`, `end_L2`) and the interior operators norm at most `ε`. -/
structure GenCoeff (R : E →L[ℝ] E) (β ε : ℝ) where
  j : ℕ
  hj : j ≤ 3
  w : Fin 6 × Fin (2 * j + 1) → ℝ
  hw : ∀ o k, |w (o, k)| ≤ (2 * j).choose k
  u : Fin 6 × Fin (2 * j + 1) → E
  v : Fin 6 × Fin (2 * j + 1) → E
  hu : ∀ p, ‖u p‖ ≤ β
  hv : ∀ p, ‖v p‖ ≤ β
  T : Finset TermIndex
  c : TermIndex → ℕ
  eu : (t : TermIndex) → Fin (c t) → E
  ev : (t : TermIndex) → Fin (c t) → E
  M : (t : TermIndex) → Fin (c t) → List (E →L[ℝ] E)
  hc : ∀ t ∈ T, 1 ≤ c t
  hk : ∀ t ∈ T, 3 ≤ 2 * c t + ∑ i, (M t i).length
  heu : ∀ t i, ‖eu t i‖ ≤ β
  hev : ∀ t i, ‖ev t i‖ ≤ β
  hM : ∀ t i, ∀ m ∈ M t i, ‖m‖ ≤ ε

/-- The value of a generated coefficient. -/
noncomputable def GenCoeff.value {R : E →L[ℝ] E} {β ε : ℝ} (g : GenCoeff R β ε) : ℝ :=
  ∑ p, g.w p * inner ℝ (g.u p) ((R ^ (2 * g.j + 1)) (g.v p)) +
    ∑ t ∈ g.T, ∏ i, inner ℝ (g.eu t i) (((g.M t i).prod) (g.ev t i))

/-- **Lemma S-coeff, assembled**: at the carrier point, with the gap `Δ ≥ 1 - 10⁻²⁰` of
`L = H_f' - E₀` on the range of `Q`, `R` its inverse there, `β ≤ 2·10⁻⁹³` and the interior factor
`ε = α_n (1 + E₀) + β` of the window, every generated coefficient is at most `385 β²`. -/
theorem GenCoeff.bound (L R : E →L[ℝ] E) {Δ β γ κp κm E₀ : ℝ} (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ)
    (hgap : ∀ x, Δ * ‖x‖ ^ 2 ≤ inner ℝ (L x) x) (hLR : ∀ y, L (R y) = y)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 2e-93) (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96)
    (hκp0 : 0 ≤ κp) (hκp : κp ≤ 11 / 10 * γ) (hκm : γ / 2 ≤ κm) (hE0 : 0 ≤ E₀) (hE : E₀ < 36.4)
    (g : GenCoeff R β (3 * κp / (2 * Real.sqrt κm * 1) * (1 + E₀ / 1) + β / 1)) :
    |g.value| ≤ 385 * β ^ 2 := by
  have hε0 : 0 ≤ 3 * κp / (2 * Real.sqrt κm * 1) * (1 + E₀ / 1) + β / 1 := by positivity
  -- reindex the second-order part by `Fin m`
  let e := Fintype.equivFin (Fin 6 × Fin (2 * g.j + 1))
  have hsw : ∑ i, |g.w (e.symm i)| ≤ 6 * 4 ^ g.j := by
    rw [Equiv.sum_comp e.symm (fun p => |g.w p|)]; exact leibniz_weights g.j g.w g.hw
  have hsec : ∑ p, g.w p * inner ℝ (g.u p) ((R ^ (2 * g.j + 1)) (g.v p)) =
      ∑ i, g.w (e.symm i) * inner ℝ (g.u (e.symm i)) ((R ^ (2 * g.j + 1)) (g.v (e.symm i))) :=
    (Equiv.sum_comp e.symm (fun p => g.w p * inner ℝ (g.u p) ((R ^ (2 * g.j + 1)) (g.v p)))).symm
  unfold GenCoeff.value
  rw [hsec]
  refine CoeffLemma.generated_coeff_carrier L R hΔ hgap hLR hβ0 hβ hγ1 hγ2 hκp0 hκp hκm hE0
    (by linarith) g.j g.hj (fun i => g.w (e.symm i)) (fun i => g.u (e.symm i))
    (fun i => g.v (e.symm i)) hsw (fun i => g.hu _) (fun i => g.hv _) g.T (term_count g.T)
    (fun t => ∏ i, inner ℝ (g.eu t i) (((g.M t i).prod) (g.ev t i))) g.c
    (fun t => 2 * g.c t + ∑ i, (g.M t i).length) g.hc g.hk (fun t _ => by omega) fun t _ => ?_
  have h := chains_product (g.c t) (g.eu t) (g.ev t) (g.M t) β
    (3 * κp / (2 * Real.sqrt κm * 1) * (1 + E₀ / 1) + β / 1) hβ0 hε0 (g.heu t) (g.hev t)
    (g.hM t)
  simpa [Nat.add_sub_cancel_left] using h

end Assembly

/-- **The ends of the quadratic factors**: if the fourth moment of the dressed vacuum is at most
`Y₂²`, the `L²` norm of `κ F` is at most `κ (27/16) Y₂` for a factor with `|F| ≤ (27/16)|y|²`, in
particular for `F_{u_i²}` and `F_{u_iu_j}` (`Fuu_pointwise`, `Fuv_pointwise`). -/
theorem end_L2_quad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (F : (Fin 8 → Fin 6 → ℝ) → ℝ) (hF : ∀ y, |F y| ≤ 27 / 16 * N y)
    (κ Y₂ : ℝ) (hκ : 0 ≤ κ) (hY : 0 ≤ Y₂)
    (hi : Integrable (fun ω => (κ * F (yω ω)) ^ 2) μ)
    (hi4 : Integrable (fun ω => N (yω ω) ^ 2) μ) (hmom : ∫ ω, N (yω ω) ^ 2 ∂μ ≤ Y₂ ^ 2) :
    Real.sqrt (∫ ω, (κ * F (yω ω)) ^ 2 ∂μ) ≤ κ * (27 / 16) * Y₂ := by
  have hpt : ∀ ω, (κ * F (yω ω)) ^ 2 ≤ (κ * (27 / 16)) ^ 2 * N (yω ω) ^ 2 := fun ω => by
    have h := hF (yω ω)
    have h2 : F (yω ω) ^ 2 ≤ (27 / 16 * N (yω ω)) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le (F (yω ω))]) (le_trans (le_abs_self _) h)
    calc (κ * F (yω ω)) ^ 2 = κ ^ 2 * F (yω ω) ^ 2 := by ring
      _ ≤ κ ^ 2 * (27 / 16 * N (yω ω)) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg κ)
      _ = (κ * (27 / 16)) ^ 2 * N (yω ω) ^ 2 := by ring
  have hint : ∫ ω, (κ * F (yω ω)) ^ 2 ∂μ ≤ (κ * (27 / 16) * Y₂) ^ 2 := by
    calc ∫ ω, (κ * F (yω ω)) ^ 2 ∂μ ≤ ∫ ω, (κ * (27 / 16)) ^ 2 * N (yω ω) ^ 2 ∂μ :=
          integral_mono hi (hi4.const_mul _) hpt
      _ = (κ * (27 / 16)) ^ 2 * ∫ ω, N (yω ω) ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ (κ * (27 / 16)) ^ 2 * Y₂ ^ 2 := mul_le_mul_of_nonneg_left hmom (sq_nonneg _)
      _ = (κ * (27 / 16) * Y₂) ^ 2 := by ring
  calc Real.sqrt (∫ ω, (κ * F (yω ω)) ^ 2 ∂μ) ≤ Real.sqrt ((κ * (27 / 16) * Y₂) ^ 2) :=
        Real.sqrt_le_sqrt hint
    _ = κ * (27 / 16) * Y₂ := Real.sqrt_sq (by positivity)

/-- The quadratic ends are below the cubic one: `(27/16) Y₂ ≤ (9/√8) Y₃` for `Y₂ ≤ 43/2` and
`Y₃ = √(42·44·46/8)`. -/
theorem quad_end_le_cubic (Y₂ : ℝ) (hY : Y₂ ≤ 43 / 2) :
    27 / 16 * Y₂ ≤ 9 / Real.sqrt 8 * Real.sqrt (42 * 44 * 46 / 8) := by
  have h8 : Real.sqrt 8 ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h8p : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hY3 : 103 ≤ Real.sqrt (42 * 44 * 46 / 8) := by
    rw [show (103 : ℝ) = Real.sqrt (103 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : 3 ≤ 9 / Real.sqrt 8 := by rw [le_div_iff₀ h8p]; linarith
  nlinarith

/-! ## The interior factor of a chain from the form bound -/

section Interior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The norm of a symmetric operator is bounded by its quadratic form** (polarization over `ℝ`). -/
theorem norm_le_of_form (T : E →L[ℝ] E) (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, |inner ℝ (T x) x| ≤ M * ‖x‖ ^ 2) : ‖T‖ ≤ M := by
  have key : ∀ x y, 4 * inner ℝ (T x) y ≤ 2 * M * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have e : 4 * inner ℝ (T x) y = inner ℝ (T (x + y)) (x + y) - inner ℝ (T (x - y)) (x - y) := by
      have hyx : inner ℝ (T y) x = inner ℝ (T x) y := by
        rw [hT y x, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]
      rw [real_inner_comm y (T x)]
      ring_nf
      linarith [hyx, hT y x, real_inner_comm y (T x)]
    have h1 := hM (x + y)
    have h2 := hM (x - y)
    have hp : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ x y
      nlinarith [this]
    rw [e]
    have := abs_le.1 h1
    have := abs_le.1 h2
    nlinarith
  refine T.opNorm_le_bound hM0 fun x => ?_
  rcases eq_or_ne (T x) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  -- rescale `y = (‖x‖/‖Tx‖) T x`
  set y : E := (‖x‖ / ‖T x‖) • T x with hy
  have hny : ‖y‖ = ‖x‖ := by
    rw [hy, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
  have hin : inner ℝ (T x) y = ‖x‖ * ‖T x‖ := by
    rw [hy, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have := key x y
  rw [hin, hny] at this
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
  nlinarith

/-- **The interior factor of a chain** (Lemma S-coeff): with `S` a symmetric square root of `R`
(`S² = R`, `S L S = Q`, `‖R‖ ≤ 1/Δ`), `H' = L + E₀` on the range of `Q`, and the factor `A = κF`
obeying the form bound `|⟨Ax, x⟩| ≤ α ⟨H'x, x⟩` of Lemma S-dressed (e), the subtracted factor
`A - a` with `|a| ≤ β` has `‖S (A - a) S‖ ≤ α (1 + E₀/Δ) + β/Δ`. -/
theorem interior_norm (S A Lop Q : E →L[ℝ] E) (a α β E₀ Δ : ℝ) (hα : 0 ≤ α) (hE0 : 0 ≤ E₀)
    (hΔ : 0 < Δ) (ha : |a| ≤ β)
    (hS : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y))
    (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    (hform : ∀ x, |inner ℝ (A x) x| ≤ α * (inner ℝ (Lop x) x + E₀ * ‖x‖ ^ 2))
    (hSLS : ∀ x, inner ℝ (Lop (S x)) (S x) ≤ ‖x‖ ^ 2)
    (hSS : ∀ x, ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2 / Δ) :
    ‖S.comp ((A - a • ContinuousLinearMap.id ℝ E).comp S)‖ ≤ α * (1 + E₀ / Δ) + β / Δ := by
  have hβ0 : 0 ≤ β := le_trans (abs_nonneg _) ha
  refine norm_le_of_form _ (fun x y => ?_) _ (by positivity) fun x => ?_
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    rw [hS (A (S x) - a • S x) y, ← hS x (A (S y) - a • S y), inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, hA (S x) (S y)]
    simp [real_inner_comm]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    rw [hS, inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    rw [real_inner_self_eq_norm_sq]
    have h1 := hform (S x)
    have h2 := hSLS x
    have h3 := hSS x
    have hSx : 0 ≤ ‖S x‖ ^ 2 := sq_nonneg _
    have hx : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have e1 : |inner ℝ (A (S x)) (S x)| ≤ α * (1 + E₀ / Δ) * ‖x‖ ^ 2 := by
      calc |inner ℝ (A (S x)) (S x)| ≤ α * (inner ℝ (Lop (S x)) (S x) + E₀ * ‖S x‖ ^ 2) := h1
        _ ≤ α * (‖x‖ ^ 2 + E₀ * (‖x‖ ^ 2 / Δ)) := by gcongr
        _ = α * (1 + E₀ / Δ) * ‖x‖ ^ 2 := by field_simp
    have e2 : |a * ‖S x‖ ^ 2| ≤ β / Δ * ‖x‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hSx]
      calc |a| * ‖S x‖ ^ 2 ≤ β * (‖x‖ ^ 2 / Δ) := mul_le_mul ha h3 hSx hβ0
        _ = β / Δ * ‖x‖ ^ 2 := by ring
    calc |inner ℝ (A (S x)) (S x) - a * ‖S x‖ ^ 2|
        ≤ |inner ℝ (A (S x)) (S x)| + |a * ‖S x‖ ^ 2| := abs_sub _ _
      _ ≤ α * (1 + E₀ / Δ) * ‖x‖ ^ 2 + β / Δ * ‖x‖ ^ 2 := add_le_add e1 e2
      _ = (α * (1 + E₀ / Δ) + β / Δ) * ‖x‖ ^ 2 := by ring

end Interior

end QEG.Gravity.CoeffDerived
