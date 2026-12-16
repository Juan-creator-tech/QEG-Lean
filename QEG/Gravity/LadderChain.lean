module

public import QEG.Gravity.QuarticBeta
public import QEG.Gravity.Remainder

/-!
# Quantum gravity, tanda 26: the one-insertion factor on the pair block (Paper V)

The second Feshbach term of the quartic block beta is `δΛ = -(S + S' + S'')`, with
`S_{ab,cd} = Σ_{ef} Λ_{ab,ef} 𝒥_{ef} Λ_{ef,cd}` (`QuarticBeta.chan`). On the two-quantum (pair)
block of the fast sector, the insertion is the pair matrix `V_{(ab),(ef)} = Λ_{abef}` and the
pair propagator is the diagonal shell factor `G_{(ef)} = 𝒥_{ef}`; the Feshbach chain of order
`k + 2` in each channel is `T_k = V (-G V)^k (G V)`. This file bounds it:

* `sym_rowsum`: `Σ_{cd} S3(a,b,c,d) ≤ 8` and `S3 ≤ 3`;
* `lam_rowsum`, `lam_entry`: for quartics in `[0, U]`, every pair row of `V` has absolute sum
  `≤ 16U` and every entry `|Λ| ≤ 6U`;
* `row_pow_bound`: a matrix with row sums `≤ ρ` has powers with row sums `≤ ρ^k`;
* `triple_bound`: `|(A B C)_{pq}| ≤ α β c` from the row sum of `A`, the row sums of `B` and the
  entries of `C`;
* `ladder_terms`: with shell factors in `[0, 𝔍]`, `|(T_{k+1})_{pq}| ≤ 6U (16U𝔍)^{k+2}`: the
  one-insertion factor on the pair block is `ε = ‖G V‖_∞ ≤ 16 U 𝔍`;
* `ladder_remainder`: the chain terms of degree three and higher are summable with sum
  `≤ 6U (16U𝔍)²/(1 - 16U𝔍)`;
* `ladder_factor`: `16 U 𝔍 ≤ 54 R₀² U 𝔍` for `R₀ ≥ 1`, so the pair-block factor is within the
  factor `ε₁` used in Paper V.
-/

@[expose] public section

namespace QEG.Gravity.Ladder

open Finset QuarticBeta

/-- Row sum and size of the symmetric delta sum. -/
theorem sym_rowsum (a b : Fin 6) :
    ∑ c, ∑ d, S3 a b c d ≤ 8 ∧ ∀ c d, 0 ≤ S3 a b c d ∧ S3 a b c d ≤ 3 := by
  refine ⟨?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [S3, dl, Fin.sum_univ_six] <;> norm_num
  · intro c d
    unfold S3 dl
    constructor
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num

/-- Coefficient of the quartic chart is bounded by `2U`. -/
theorem lam_coeff (utt uts uss U : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts) (h3 : 0 ≤ uss)
    (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (a b c d : Fin 6) :
    |Lam utt uts uss a b c d| ≤ 2 * U * S3 a b c d := by
  have hS := (sym_rowsum a b).2 c d
  unfold Lam
  rw [abs_mul, abs_of_nonneg hS.1]
  apply mul_le_mul_of_nonneg_right _ hS.1
  split_ifs <;> rw [abs_of_nonneg (by positivity)] <;> push_cast <;> linarith

/-- **Pair rows of the quartic insertion.** -/
theorem lam_rowsum (utt uts uss U : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts) (h3 : 0 ≤ uss)
    (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (a b : Fin 6) :
    ∑ c, ∑ d, |Lam utt uts uss a b c d| ≤ 16 * U := by
  have hU : 0 ≤ U := le_trans h1 b1
  calc ∑ c, ∑ d, |Lam utt uts uss a b c d| ≤ ∑ c, ∑ d, 2 * U * S3 a b c d :=
        sum_le_sum fun c _ => sum_le_sum fun d _ => lam_coeff utt uts uss U h1 h2 h3 b1 b2 b3 a b c d
    _ = 2 * U * ∑ c, ∑ d, S3 a b c d := by simp_rw [mul_sum]
    _ ≤ 2 * U * 8 := by gcongr; exact (sym_rowsum a b).1
    _ = 16 * U := by ring

/-- **Entries of the quartic insertion.** -/
theorem lam_entry (utt uts uss U : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts) (h3 : 0 ≤ uss)
    (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (a b c d : Fin 6) :
    |Lam utt uts uss a b c d| ≤ 6 * U := by
  have hU : 0 ≤ U := le_trans h1 b1
  have := lam_coeff utt uts uss U h1 h2 h3 b1 b2 b3 a b c d
  have hS := ((sym_rowsum a b).2 c d).2
  nlinarith

/-- **Powers and row sums.** -/
theorem row_pow_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hM : ∀ p, ∑ q, |M p q| ≤ ρ) : ∀ k : ℕ, ∀ p, ∑ q, |(M ^ k) p q| ≤ ρ ^ k := by
  intro k
  induction k with
  | zero =>
    intro p
    simp only [pow_zero, Matrix.one_apply]
    have : ∀ x, |(if p = x then (1 : ℝ) else 0)| = if p = x then 1 else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [this]
    simp
  | succ k ih =>
    intro p
    rw [pow_succ']
    calc ∑ q, |(M * M ^ k) p q| = ∑ q, |∑ r, M p r * (M ^ k) r q| := by
          simp [Matrix.mul_apply]
      _ ≤ ∑ q, ∑ r, |M p r| * |(M ^ k) r q| := by
          gcongr with q
          exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
      _ = ∑ r, |M p r| * ∑ q, |(M ^ k) r q| := by rw [sum_comm]; simp_rw [mul_sum]
      _ ≤ ∑ r, |M p r| * ρ ^ k := by gcongr with r; exact ih r
      _ = (∑ r, |M p r|) * ρ ^ k := by rw [sum_mul]
      _ ≤ ρ * ρ ^ k := by gcongr; exact hM p
      _ = ρ ^ (k + 1) := by ring

/-- **Triple products.** -/
theorem triple_bound {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℝ) (α β c : ℝ) (p q : ι)
    (hβ : 0 ≤ β) (hc : 0 ≤ c) (hA : ∑ r, |A p r| ≤ α) (hB : ∀ r, ∑ s, |B r s| ≤ β)
    (hC : ∀ s, |C s q| ≤ c) : |(A * B * C) p q| ≤ α * β * c := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  calc |∑ r, A p r * (B * C) r q| ≤ ∑ r, |A p r| * |(B * C) r q| := by
        exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ ≤ ∑ r, |A p r| * (β * c) := by
        gcongr with r
        rw [Matrix.mul_apply]
        calc |∑ s, B r s * C s q| ≤ ∑ s, |B r s| * |C s q| :=
              (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
          _ ≤ ∑ s, |B r s| * c := by gcongr with s; exact hC s
          _ = (∑ s, |B r s|) * c := by rw [sum_mul]
          _ ≤ β * c := by gcongr; exact hB r
    _ = (∑ r, |A p r|) * (β * c) := by rw [sum_mul]
    _ ≤ α * (β * c) := by gcongr
    _ = α * β * c := by ring

/-- The pair insertion `V_{(ab),(ef)} = Λ_{abef}`. -/
def pairV (utt uts uss : ℝ) : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ :=
  fun p q => Lam utt uts uss p.1 p.2 q.1 q.2

/-- The pair propagator times the insertion, `(G V)_{(ab),(cd)} = 𝒥_{ab} Λ_{abcd}`. -/
def pairGV (utt uts uss jtt jts jss : ℝ) : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ :=
  fun p q => Jp jtt jts jss p.1 p.2 * Lam utt uts uss p.1 p.2 q.1 q.2

/-- The second-order chain is the channel sum of `QuarticBeta`: `(V (G V))_{(ab),(cd)} = S_{ab,cd}`. -/
theorem chain_second_order (utt uts uss jtt jts jss : ℝ) (a b c d : Fin 6) :
    (pairV utt uts uss * pairGV utt uts uss jtt jts jss) (a, b) (c, d)
      = chan (Lam utt uts uss) (Jp jtt jts jss) a b c d := by
  simp only [Matrix.mul_apply, pairV, pairGV, chan, Fintype.sum_prod_type]
  congr 1; ext e; congr 1; ext f; ring

/-- **The chain terms on the pair block.** With quartics in `[0, U]` and shell factors in
`[0, 𝔍]`, `|(V (-G V)^{k+1} (G V))_{pq}| ≤ 6U (16U𝔍)^{k+2}`. -/
theorem ladder_terms (utt uts uss jtt jts jss U J : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts)
    (h3 : 0 ≤ uss) (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (j1 : 0 ≤ jtt) (j2 : 0 ≤ jts)
    (j3 : 0 ≤ jss) (k1 : jtt ≤ J) (k2 : jts ≤ J) (k3 : jss ≤ J) (k : ℕ)
    (p q : Fin 6 × Fin 6) :
    |(pairV utt uts uss * (-pairGV utt uts uss jtt jts jss) ^ (k + 1) *
        pairGV utt uts uss jtt jts jss) p q| ≤ 6 * U * (16 * U * J) ^ (k + 2) := by
  have hU : 0 ≤ U := le_trans h1 b1
  have hJ : 0 ≤ J := le_trans j1 k1
  have hG : ∀ e f : Fin 6, 0 ≤ Jp jtt jts jss e f ∧ Jp jtt jts jss e f ≤ J := by
    intro e f; unfold Jp; split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hrowV : ∑ r, |pairV utt uts uss p r| ≤ 16 * U := by
    simp only [pairV, Fintype.sum_prod_type]
    exact lam_rowsum utt uts uss U h1 h2 h3 b1 b2 b3 p.1 p.2
  have hrowM : ∀ r, ∑ s, |(-pairGV utt uts uss jtt jts jss) r s| ≤ 16 * U * J := by
    intro r
    simp only [Matrix.neg_apply, abs_neg, pairGV, abs_mul, Fintype.sum_prod_type]
    rw [abs_of_nonneg (hG r.1 r.2).1]
    simp_rw [← mul_sum]
    calc Jp jtt jts jss r.1 r.2 * ∑ c, ∑ d, |Lam utt uts uss r.1 r.2 c d|
        ≤ J * (16 * U) := mul_le_mul (hG r.1 r.2).2
            (lam_rowsum utt uts uss U h1 h2 h3 b1 b2 b3 r.1 r.2)
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hJ
      _ = 16 * U * J := by ring
  have hpow := row_pow_bound _ (16 * U * J) (by positivity) hrowM (k + 1)
  have hC : ∀ s, |pairGV utt uts uss jtt jts jss s q| ≤ 6 * U * J := by
    intro s
    simp only [pairGV, abs_mul]
    rw [abs_of_nonneg (hG s.1 s.2).1]
    calc Jp jtt jts jss s.1 s.2 * |Lam utt uts uss s.1 s.2 q.1 q.2| ≤ J * (6 * U) :=
          mul_le_mul (hG s.1 s.2).2 (lam_entry utt uts uss U h1 h2 h3 b1 b2 b3 _ _ _ _)
            (abs_nonneg _) hJ
      _ = 6 * U * J := by ring
  have := triple_bound _ _ _ (16 * U) ((16 * U * J) ^ (k + 1)) (6 * U * J) p q (by positivity)
    (by positivity) hrowV hpow hC
  calc _ ≤ 16 * U * (16 * U * J) ^ (k + 1) * (6 * U * J) := this
    _ = 6 * U * (16 * U * J) ^ (k + 2) := by ring

/-- **Ladder remainder.** For `16U𝔍 < 1` the chain terms of degree three and higher are
summable and their sum is at most `6U (16U𝔍)²/(1 - 16U𝔍)`. -/
theorem ladder_remainder (utt uts uss jtt jts jss U J : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts)
    (h3 : 0 ≤ uss) (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (j1 : 0 ≤ jtt) (j2 : 0 ≤ jts)
    (j3 : 0 ≤ jss) (k1 : jtt ≤ J) (k2 : jts ≤ J) (k3 : jss ≤ J) (hε : 16 * U * J < 1)
    (p q : Fin 6 × Fin 6) :
    Summable (fun k : ℕ => (pairV utt uts uss * (-pairGV utt uts uss jtt jts jss) ^ (k + 1) *
        pairGV utt uts uss jtt jts jss) p q) ∧
    |∑' k : ℕ, (pairV utt uts uss * (-pairGV utt uts uss jtt jts jss) ^ (k + 1) *
        pairGV utt uts uss jtt jts jss) p q| ≤ 6 * U * (16 * U * J) ^ 2 / (1 - 16 * U * J) := by
  have hU : 0 ≤ U := le_trans h1 b1
  have hJ : 0 ≤ J := le_trans j1 k1
  exact Remainder.feshbach_remainder _ (6 * U) (16 * U * J) (by positivity) (by positivity) hε
    (fun k => ladder_terms utt uts uss jtt jts jss U J h1 h2 h3 b1 b2 b3 j1 j2 j3 k1 k2 k3 k p q)

/-- **Pair-block factor and `ε₁`.** `16 U 𝔍 ≤ 54 R₀² U 𝔍` for `R₀ ≥ 1`. -/
theorem ladder_factor (R U J : ℝ) (hR : 1 ≤ R) (hU : 0 ≤ U) (hJ : 0 ≤ J) :
    16 * U * J ≤ 54 * R ^ 2 * U * J := by
  have : 1 ≤ R ^ 2 := by nlinarith
  have hUJ : 0 ≤ U * J := mul_nonneg hU hJ
  nlinarith

end QEG.Gravity.Ladder
