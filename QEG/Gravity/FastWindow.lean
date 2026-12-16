module

public import QEG.Gravity.LadderChain

/-!
# Quantum gravity, tanda 27: the full quartic insertion on the fast window (Paper V)

`LadderChain` bounds the quartic insertion on the two-quantum (pair) block of the fast sector.
This file bounds the whole insertion, with its zero-, two-, four- and six-quantum components, on
the finite fast window of the block step, so that the single-insertion factor of the Feshbach
expansion is a theorem on the full window.

The fast window carries `D` oscillators truncated at `L` levels. In the number basis the
position operator of one oscillator is the matrix with entries `√(i+1)` on the two diagonals
next to the main one, scaled by `1/√(2ω)`; the fast propagator is diagonal with entries in
`[0, 1/Δ]`; the quartic insertion is `v = Σ_{abcd} Λ_{abcd} y_a y_b y_c y_d` with `|Λ| ≤ 6U`.
All bounds are row sums (the `ℓ^∞` operator norm), which control every matrix element.

* `osc_rowsum`: the truncated position matrix has row sums `≤ 2√L`;
* `kron_rowsum_left`, `kron_rowsum_right`: embedding a one-mode operator in a product window
  (`A ⊗ 1`, `1 ⊗ A`) keeps its row sums;
* `rowsum_mul`, `rowsum_sum`, `rowsum_smul`: row sums are submultiplicative and subadditive;
* `quartic_rowsum`: `v` has row sums `≤ D⁴ (6U) x⁴` when each mode operator has row sums `≤ x`;
* `window_terms`: with the diagonal propagator, `|(v (-G v)^{k+1} (G v))_{pq}| ≤ V ε^{k+2}`,
  `V = 6 D⁴ U x⁴`, `ε = V/Δ`;
* `window_remainder`: the terms of degree three and higher sum to at most `V ε²/(1 - ε)`;
* `window_carrier`: at the carrier point (`D = 42`, `x² ≤ 100`, `U ≤ 5·10⁻⁹⁵`, `Δ ≥ 2`)
  `ε ≤ 4.7·10⁻⁸⁴` and the relative remainder `𝔎 (V/U) ε²/(1 - ε) ≤ 10⁻¹²⁰` for every
  `𝔎 ≤ 10³⁰`: the hypothesis of `carrier_window`.
-/

@[expose] public section

namespace QEG.Gravity.FastWindow

open Finset

/-- Row sums of a product. -/
theorem rowsum_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (α β : ℝ) (hβ : 0 ≤ β)
    (hA : ∀ p, ∑ q, |A p q| ≤ α) (hB : ∀ p, ∑ q, |B p q| ≤ β) :
    ∀ p, ∑ q, |(A * B) p q| ≤ α * β := by
  intro p
  calc ∑ q, |(A * B) p q| = ∑ q, |∑ r, A p r * B r q| := by simp [Matrix.mul_apply]
    _ ≤ ∑ q, ∑ r, |A p r| * |B r q| := by
        gcongr with q
        exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ = ∑ r, |A p r| * ∑ q, |B r q| := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ r, |A p r| * β := by gcongr with r; exact hB r
    _ = (∑ r, |A p r|) * β := by rw [sum_mul]
    _ ≤ α * β := by gcongr; exact hA p

/-- Row sums of a finite sum. -/
theorem rowsum_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : κ → Matrix ι ι ℝ) (α : κ → ℝ)
    (hA : ∀ i ∈ s, ∀ p, ∑ q, |A i p q| ≤ α i) : ∀ p, ∑ q, |(∑ i ∈ s, A i) p q| ≤ ∑ i ∈ s, α i := by
  intro p
  calc ∑ q, |(∑ i ∈ s, A i) p q| = ∑ q, |∑ i ∈ s, A i p q| := by simp [Matrix.sum_apply]
    _ ≤ ∑ q, ∑ i ∈ s, |A i p q| := by gcongr with q; exact abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, ∑ q, |A i p q| := sum_comm
    _ ≤ ∑ i ∈ s, α i := sum_le_sum fun i hi => hA i hi p

/-- Row sums of a scalar multiple. -/
theorem rowsum_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) (α : ℝ)
    (hA : ∀ p, ∑ q, |A p q| ≤ α) : ∀ p, ∑ q, |(c • A) p q| ≤ |c| * α := by
  intro p
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hA p) (abs_nonneg c)

/-- Truncated position matrix of one oscillator on `L` levels (without the factor `1/√(2ω)`). -/
noncomputable def osc (L : ℕ) : Matrix (Fin L) (Fin L) ℝ := fun i j =>
  (if (j : ℕ) = i + 1 then √((i : ℝ) + 1) else 0) + (if (i : ℕ) = j + 1 then √((j : ℝ) + 1) else 0)

theorem card_le_one_succ {L : ℕ} (i : Fin L) :
    (univ.filter (fun j : Fin L => (j : ℕ) = i + 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact Fin.ext (by omega)

theorem card_le_one_pred {L : ℕ} (i : Fin L) :
    (univ.filter (fun j : Fin L => (i : ℕ) = j + 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact Fin.ext (by omega)

/-- **One oscillator.** The truncated position matrix has row sums `≤ 2√L`. -/
theorem osc_rowsum (L : ℕ) (i : Fin L) : ∑ j, |osc L i j| ≤ 2 * √(L : ℝ) := by
  have hi : (i : ℝ) + 1 ≤ L := by
    have := i.isLt; exact_mod_cast this
  have hs1 : √((i : ℝ) + 1) ≤ √(L : ℝ) := Real.sqrt_le_sqrt hi
  have h1 : ∑ j : Fin L, (if (j : ℕ) = i + 1 then √((i : ℝ) + 1) else 0) ≤ √(L : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := card_le_one_succ i
    have : ((univ.filter (fun j : Fin L => (j : ℕ) = i + 1)).card : ℝ) ≤ 1 := by exact_mod_cast hc
    calc ((univ.filter (fun j : Fin L => (j : ℕ) = i + 1)).card : ℝ) * √((i : ℝ) + 1)
        ≤ 1 * √(L : ℝ) := mul_le_mul this hs1 (Real.sqrt_nonneg _) zero_le_one
      _ = √(L : ℝ) := one_mul _
  have h2 : ∑ j : Fin L, (if (i : ℕ) = j + 1 then √((j : ℝ) + 1) else 0) ≤ √(L : ℝ) := by
    have hcongr : ∀ j : Fin L, (if (i : ℕ) = j + 1 then √((j : ℝ) + 1) else 0)
        = (if (i : ℕ) = j + 1 then √((i : ℝ)) else 0) := by
      intro j
      split_ifs with h
      · congr 1; have : ((j : ℕ) : ℝ) + 1 = ((i : ℕ) : ℝ) := by exact_mod_cast h.symm
        linarith
      · rfl
    simp_rw [hcongr]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := card_le_one_pred i
    have : ((univ.filter (fun j : Fin L => (i : ℕ) = j + 1)).card : ℝ) ≤ 1 := by exact_mod_cast hc
    have hs0 : √((i : ℝ)) ≤ √(L : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc ((univ.filter (fun j : Fin L => (i : ℕ) = j + 1)).card : ℝ) * √((i : ℝ))
        ≤ 1 * √(L : ℝ) := mul_le_mul this hs0 (Real.sqrt_nonneg _) zero_le_one
      _ = √(L : ℝ) := one_mul _
  have habs : ∀ j, |osc L i j| = (if (j : ℕ) = i + 1 then √((i : ℝ) + 1) else 0) +
      (if (i : ℕ) = j + 1 then √((j : ℝ) + 1) else 0) := by
    intro j
    unfold osc
    apply abs_of_nonneg
    apply add_nonneg <;> split_ifs <;> first | exact Real.sqrt_nonneg _ | exact le_refl 0
  simp_rw [habs, Finset.sum_add_distrib]
  linarith

/-- **Product windows (left factor).** `A ⊗ 1` has the row sums of `A`. -/
theorem kron_rowsum_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (p : m × n) :
    ∑ q, |Matrix.kroneckerMap (· * ·) A (1 : Matrix n n ℝ) p q| = ∑ q, |A p.1 q| := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun q₁ _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, abs_mul]
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (mem_univ _) h

/-- **Product windows (right factor).** `1 ⊗ A` has the row sums of `A`. -/
theorem kron_rowsum_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix n n ℝ) (p : m × n) :
    ∑ q, |Matrix.kroneckerMap (· * ·) (1 : Matrix m m ℝ) A p q| = ∑ q, |A p.2 q| := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Ne.symm hb]
  · intro h; exact absurd (mem_univ _) h

/-- **The full quartic insertion.** With mode operators of row sums `≤ x` and couplings
`|Λ_{abcd}| ≤ 6U`, `v = Σ Λ_{abcd} y_a y_b y_c y_d` has row sums `≤ D⁴ (6U) x⁴`. -/
theorem quartic_rowsum {ι : Type*} [Fintype ι] (D : ℕ) (y : Fin D → Matrix ι ι ℝ)
    (Λ : Fin D → Fin D → Fin D → Fin D → ℝ) (U x : ℝ) (hx : 0 ≤ x)
    (hy : ∀ a p, ∑ q, |y a p q| ≤ x) (hΛ : ∀ a b c d, |Λ a b c d| ≤ 6 * U) :
    ∀ p, ∑ q, |(∑ a, ∑ b, ∑ c, ∑ d, Λ a b c d • (y a * y b * y c * y d)) p q|
      ≤ (D : ℝ) ^ 4 * (6 * U * x ^ 4) := by
  have hmono : ∀ a b c d p, ∑ q, |(y a * y b * y c * y d) p q| ≤ x ^ 4 := by
    intro a b c d
    have h2 := rowsum_mul (y a) (y b) x x hx (hy a) (hy b)
    have h3 := rowsum_mul _ (y c) (x * x) x hx h2 (hy c)
    have h4 := rowsum_mul _ (y d) (x * x * x) x hx h3 (hy d)
    intro p; have := h4 p; nlinarith [this]
  have hterm : ∀ a b c d p, ∑ q, |(Λ a b c d • (y a * y b * y c * y d)) p q| ≤ 6 * U * x ^ 4 := by
    intro a b c d p
    have := rowsum_smul (Λ a b c d) _ (x ^ 4) (hmono a b c d) p
    have hx4 : 0 ≤ x ^ 4 := by positivity
    calc _ ≤ |Λ a b c d| * x ^ 4 := this
      _ ≤ 6 * U * x ^ 4 := mul_le_mul_of_nonneg_right (hΛ a b c d) hx4
  intro p
  have h := rowsum_sum univ (fun a => ∑ b, ∑ c, ∑ d, Λ a b c d • (y a * y b * y c * y d))
    (fun _ => (D : ℝ) ^ 3 * (6 * U * x ^ 4)) (fun a _ => by
      intro p
      have := rowsum_sum univ (fun b => ∑ c, ∑ d, Λ a b c d • (y a * y b * y c * y d))
        (fun _ => (D : ℝ) ^ 2 * (6 * U * x ^ 4)) (fun b _ => by
          intro p
          have := rowsum_sum univ (fun c => ∑ d, Λ a b c d • (y a * y b * y c * y d))
            (fun _ => (D : ℝ) * (6 * U * x ^ 4)) (fun c _ => by
              intro p
              have := rowsum_sum univ (fun d => Λ a b c d • (y a * y b * y c * y d))
                (fun _ => 6 * U * x ^ 4) (fun d _ => hterm a b c d) p
              simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this) p
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_two, mul_assoc]
            using this) p
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_assoc]
        using this) p
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_assoc] using h

/-- **Chain terms on the full window.** With `v` of row sums `≤ V`, the propagator `G` diagonal
with entries in `[0, 1/Δ]` and `ε = V/Δ`,
`|(v (-G v)^{k+1} (G v))_{pq}| ≤ V ε^{k+2}`. -/
theorem window_terms {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι ℝ) (g : ι → ℝ)
    (V Δ : ℝ) (hV : 0 ≤ V) (hΔ : 0 < Δ) (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i, g i ≤ 1 / Δ)
    (hv : ∀ p, ∑ q, |v p q| ≤ V) (k : ℕ) (p q : ι) :
    |(v * (-(Matrix.diagonal g * v)) ^ (k + 1) * (Matrix.diagonal g * v)) p q|
      ≤ V * (V / Δ) ^ (k + 2) := by
  have hGv : ∀ r, ∑ s, |(Matrix.diagonal g * v) r s| ≤ V / Δ := by
    intro r
    simp only [Matrix.diagonal_mul, abs_mul]
    rw [abs_of_nonneg (hg0 r), ← mul_sum]
    calc g r * ∑ s, |v r s| ≤ 1 / Δ * V := mul_le_mul (hg r) (hv r)
          (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = V / Δ := by ring
  have hnGv : ∀ r, ∑ s, |(-(Matrix.diagonal g * v)) r s| ≤ V / Δ := by
    intro r; simpa [Matrix.neg_apply, abs_neg] using hGv r
  have hpow := Ladder.row_pow_bound _ (V / Δ) (by positivity) hnGv (k + 1)
  have hC : ∀ s, |(Matrix.diagonal g * v) s q| ≤ V / Δ := by
    intro s
    exact (single_le_sum (f := fun t => |(Matrix.diagonal g * v) s t|)
      (fun _ _ => abs_nonneg _) (mem_univ q)).trans (hGv s)
  have := Ladder.triple_bound _ _ _ V ((V / Δ) ^ (k + 1)) (V / Δ) p q (by positivity)
    (by positivity) (hv p) hpow hC
  calc _ ≤ V * (V / Δ) ^ (k + 1) * (V / Δ) := this
    _ = V * (V / Δ) ^ (k + 2) := by ring

/-- **Remainder on the full window.** For `ε = V/Δ < 1` the terms of degree three and higher are
summable with sum `≤ V ε²/(1 - ε)`. -/
theorem window_remainder {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι ℝ) (g : ι → ℝ)
    (V Δ : ℝ) (hV : 0 ≤ V) (hΔ : 0 < Δ) (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i, g i ≤ 1 / Δ)
    (hv : ∀ p, ∑ q, |v p q| ≤ V) (hε : V / Δ < 1) (p q : ι) :
    Summable (fun k : ℕ =>
      (v * (-(Matrix.diagonal g * v)) ^ (k + 1) * (Matrix.diagonal g * v)) p q) ∧
    |∑' k : ℕ, (v * (-(Matrix.diagonal g * v)) ^ (k + 1) * (Matrix.diagonal g * v)) p q|
      ≤ V * (V / Δ) ^ 2 / (1 - V / Δ) :=
  Remainder.feshbach_remainder _ V (V / Δ) hV (by positivity) hε
    (fun k => window_terms v g V Δ hV hΔ hg0 hg hv k p q)

/-- **The full window at the carrier point.** With `D = 42` fast oscillators, mode row sums
`x² ≤ 100`, `U ≤ 5·10⁻⁹⁵` and fast gap `Δ ≥ 2`, the single-insertion factor is
`ε = 6·42⁴ U x⁴/Δ ≤ 4.7·10⁻⁸⁴`, and the relative remainder satisfies
`𝔎 (6·42⁴ x⁴) ε²/(1 - ε) ≤ 10⁻¹²⁰` for every `𝔎 ≤ 10³⁰`. -/
theorem window_carrier (U x Δ K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (_hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ 100) (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ ≤ 4.7e-84 ∧
    K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ) ^ 2 /
      (1 - (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ) ≤ 1e-120 := by
  have hx4 : x ^ 4 ≤ 10000 := by nlinarith [sq_nonneg x]
  have hx40 : 0 ≤ x ^ 4 := by positivity
  have hΔ0 : 0 < Δ := by linarith
  have hε : (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ ≤ 4.7e-84 := by
    rw [div_le_iff₀ hΔ0]
    have : U * x ^ 4 ≤ 5e-95 * 10000 := mul_le_mul hU hx4 hx40 (by norm_num)
    nlinarith
  have hε0 : 0 ≤ (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ := by positivity
  refine ⟨hε, ?_⟩
  set ε := (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ
  have hd : (0.99 : ℝ) ≤ 1 - ε := by linarith
  have hM : (42 : ℝ) ^ 4 * (6 * x ^ 4) ≤ 42 ^ 4 * (6 * 10000) := by nlinarith
  have hsq : ε ^ 2 ≤ 4.7e-84 ^ 2 := pow_le_pow_left₀ hε0 hε 2
  rw [div_le_iff₀ (by linarith)]
  have h1 : K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) ≤ 1e30 * (42 ^ 4 * (6 * 10000)) :=
    mul_le_mul hK hM (by positivity) (by norm_num)
  have h2 : K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ε ^ 2 ≤
      1e30 * (42 ^ 4 * (6 * 10000)) * 4.7e-84 ^ 2 :=
    mul_le_mul h1 hsq (sq_nonneg _) (by norm_num)
  nlinarith

end QEG.Gravity.FastWindow
