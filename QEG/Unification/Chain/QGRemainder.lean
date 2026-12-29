module

public import Mathlib
public import QEG.PaperV.KernelSeries

/-!
# The non-Einstein remainder of the blocked action (CJP eq. `remainder`; Paper V, Thm. «Flow into the
quantum–Einstein universality class» (iv))

Transcription of the proof of (iv): the remainder is the sum of four contributions,
* the irrelevant initial data, contracted by the block map: `flow_part` (induction on the step),
  bound `ρ_bⁿ`;
* the virtual exchange of the gapped channels, of mass at least `M_gap`, beyond their matched local term: `decoupling`,
  bound `(k/M_gap)²` relative to the channel;
* the departure of the cell kernel from the continuum symbol, of consistency order `r_c = 2`: `lattice_order`, from the
  kernel expansion `PaperV.kernel3_expansion`, bound `|p|²` relative to the continuum symbol, `p = kℓ_ap`;
* the marginal nonderivative coupling, which enters linearly: bound `ū_n`.

`remainder_bound` assembles them: `‖E_n‖ ≤ C[ρ_bⁿ + (k_n/M_gap)² + (k_nℓ_ap)² + ū_n]`.
-/

@[expose] public section

namespace QEG.Unification.Chain

/-- **The irrelevant data contract** (Paper V, proof of (iv): «iteration gives `ρ_bⁿ`»): two presentations driven by the
same block maps, each `ρ_b`-Lipschitz, differ after `n` steps by at most `ρ_bⁿ` times their initial difference. -/
theorem flow_part {X : Type*} [NormedAddCommGroup X] (T : ℕ → X → X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ n x y, ‖T n x - T n y‖ ≤ ρ * ‖x - y‖) (r r' : ℕ → X)
    (hr : ∀ n, r (n + 1) = T n (r n)) (hr' : ∀ n, r' (n + 1) = T n (r' n)) (n : ℕ) :
    ‖r n - r' n‖ ≤ ρ ^ n * ‖r 0 - r' 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hr n, hr' n, pow_succ]
    calc ‖T n (r n) - T n (r' n)‖ ≤ ρ * ‖r n - r' n‖ := hT n _ _
      _ ≤ ρ * (ρ ^ n * ‖r 0 - r' 0‖) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ n * ρ * ‖r 0 - r' 0‖ := by ring

/-- **Decoupling of a gapped channel** (Paper V, proof of (iv): «decoupling of physical modes of mass at least
`M_gap`»): the exchange `1/(m² + k²)` of a channel of mass `m ≥ M > 0` differs from its matched local term `1/m²` by at
most `(k/M)²` times that term. -/
theorem decoupling {m M k : ℝ} (hM : 0 < M) (hm : M ≤ m) :
    |1 / (m ^ 2 + k ^ 2) - 1 / m ^ 2| ≤ (k / M) ^ 2 * (1 / m ^ 2) := by
  have hm0 : 0 < m := lt_of_lt_of_le hM hm
  have hm2 : 0 < m ^ 2 := by positivity
  have hmk : 0 < m ^ 2 + k ^ 2 := by positivity
  have e : 1 / (m ^ 2 + k ^ 2) - 1 / m ^ 2 = -(k ^ 2 / (m ^ 2 * (m ^ 2 + k ^ 2))) := by
    field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  have h1 : k ^ 2 / (m ^ 2 * (m ^ 2 + k ^ 2)) ≤ k ^ 2 / (m ^ 2 * m ^ 2) := by
    apply div_le_div_of_nonneg_left (sq_nonneg k) (by positivity)
    nlinarith [sq_nonneg k]
  have h2 : k ^ 2 / (m ^ 2 * m ^ 2) ≤ (k / M) ^ 2 * (1 / m ^ 2) := by
    rw [div_pow, div_mul_div_comm, mul_one]
    apply div_le_div_of_nonneg_left (sq_nonneg k) (by positivity)
    have : M ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hM.le hm 2
    nlinarith
  linarith

/-- **A positive superposition of gapped channels decouples** at the same order: for masses `m_j ≥ M` and weights
`w_j ≥ 0`, the total exchange differs from the total matched term by at most `(k/M)²` times it. -/
theorem decoupling_sum {ι : Type*} (s : Finset ι) (w m : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {M k : ℝ} (hM : 0 < M)
    (hm : ∀ j, M ≤ m j) :
    |∑ j ∈ s, w j * (1 / (m j ^ 2 + k ^ 2)) - ∑ j ∈ s, w j * (1 / m j ^ 2)| ≤
      (k / M) ^ 2 * ∑ j ∈ s, w j * (1 / m j ^ 2) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw j)]
  calc w j * |1 / (m j ^ 2 + k ^ 2) - 1 / m j ^ 2| ≤ w j * ((k / M) ^ 2 * (1 / m j ^ 2)) :=
        mul_le_mul_of_nonneg_left (decoupling hM (hm j)) (hw j)
    _ = (k / M) ^ 2 * (w j * (1 / m j ^ 2)) := by ring

/-- **The cell kernel has consistency order two** (Paper V, Supplement eq. `qeguvkernelseries`, `r_c = 2`): on the
window `|p|² ≤ 1/25`, `|X| ≤ 1/50`, the cell kernel departs from the continuum symbol `−X + |p|²/2` by at most
`|p|²(|X| + |p|²)`, i.e. by a factor `O(|p|²)` relative to the symbol's scale. -/
theorem lattice_order (p₁ p₂ p₃ X : ℝ) (hp : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 ≤ 1 / 25) (hX : |X| ≤ 1 / 50) :
    |QEG.PaperV.Partials.kernelReg (1 - Real.cos (p₁ / 2)) (1 - Real.cos (p₂ / 2)) (1 - Real.cos (p₃ / 2)) (X / 4) -
        (-X + (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) / 2)| ≤
      (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) * (|X| + (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2)) := by
  have h := QEG.PaperV.Partials.kernel3_expansion p₁ p₂ p₃ X hp hX
  set P := p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 with hP
  set K := QEG.PaperV.Partials.kernelReg (1 - Real.cos (p₁ / 2)) (1 - Real.cos (p₂ / 2)) (1 - Real.cos (p₃ / 2)) (X / 4)
  have hP0 : 0 ≤ P := by positivity
  have h4 : 0 ≤ p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 := by positivity
  have h4le : p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 ≤ P ^ 2 := by
    rw [hP]; nlinarith [sq_nonneg (p₁ ^ 2), sq_nonneg (p₂ ^ 2), sq_nonneg (p₃ ^ 2),
      mul_nonneg (sq_nonneg p₁) (sq_nonneg p₂), mul_nonneg (sq_nonneg p₂) (sq_nonneg p₃),
      mul_nonneg (sq_nonneg p₁) (sq_nonneg p₃)]
  have hX0 := abs_nonneg X
  -- the explicit fourth-order terms
  have hq : |-X * P / 16 + P ^ 2 / 32 - (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4) / 96| ≤ |X| * P / 16 + P ^ 2 / 16 := by
    rw [abs_le]; constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self X)) hP0, sq_nonneg P]
    · nlinarith [mul_nonneg (show 0 ≤ |X| + X by linarith [neg_abs_le X]) hP0, sq_nonneg P]
  -- the remainder of the expansion on the window
  have hr : 2 * (X ^ 2 * P + |X| * P ^ 2 + P ^ 3) ≤ P * (|X| + P) / 2 := by
    have hXX : X ^ 2 ≤ |X| / 50 := by
      rw [← sq_abs]; nlinarith [abs_nonneg X]
    have hPP : P ^ 2 ≤ P / 25 := by nlinarith
    nlinarith [mul_nonneg hX0 hP0, mul_nonneg (mul_nonneg hX0 hP0) hP0, sq_nonneg P]
  have e : K - (-X + P / 2) = (K - (-X + P / 2 - X * P / 16 + P ^ 2 / 32 - (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4) / 96)) +
      (-X * P / 16 + P ^ 2 / 32 - (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4) / 96) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith [mul_nonneg hX0 hP0]

/-- **The marginal part enters linearly**: a contribution `ū • O` of the marginal coupling `ū ≥ 0` through a fixed
operator `O` is bounded by `‖O‖ ū`. -/
theorem marginal_part {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (O : E) {u : ℝ} (hu : 0 ≤ u) :
    ‖u • O‖ ≤ ‖O‖ * u := by
  rw [norm_smul, Real.norm_of_nonneg hu, mul_comm]

/-- **The remainder bound** (CJP eq. `remainder`; Paper V Thm. «Flow into the quantum–Einstein universality class»
(iv)): a remainder made of the four contributions, each bounded by its source with constants `C₁, …, C₄`, obeys
`‖E‖ ≤ C[ρ_bⁿ + (k/M_gap)² + (kℓ_ap)² + ū]` with `C = C₁ + C₂ + C₃ + C₄`. -/
theorem remainder_bound {E : Type*} [SeminormedAddCommGroup E] (E₁ E₂ E₃ E₄ : E)
    {C₁ C₂ C₃ C₄ a b c d : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : ‖E₁‖ ≤ C₁ * a) (h₂ : ‖E₂‖ ≤ C₂ * b) (h₃ : ‖E₃‖ ≤ C₃ * c) (h₄ : ‖E₄‖ ≤ C₄ * d) :
    ‖E₁ + E₂ + E₃ + E₄‖ ≤ (C₁ + C₂ + C₃ + C₄) * (a + b + c + d) := by
  have t : ‖E₁ + E₂ + E₃ + E₄‖ ≤ ‖E₁‖ + ‖E₂‖ + ‖E₃‖ + ‖E₄‖ := by
    calc ‖E₁ + E₂ + E₃ + E₄‖ ≤ ‖E₁ + E₂ + E₃‖ + ‖E₄‖ := norm_add_le _ _
      _ ≤ ‖E₁ + E₂‖ + ‖E₃‖ + ‖E₄‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖E₁‖ + ‖E₂‖ + ‖E₃‖ + ‖E₄‖ := by gcongr; exact norm_add_le _ _
  refine t.trans ?_
  nlinarith [mul_nonneg hC₁ hb, mul_nonneg hC₁ hc, mul_nonneg hC₁ hd, mul_nonneg hC₂ ha, mul_nonneg hC₂ hc,
    mul_nonneg hC₂ hd, mul_nonneg hC₃ ha, mul_nonneg hC₃ hb, mul_nonneg hC₃ hd, mul_nonneg hC₄ ha,
    mul_nonneg hC₄ hb, mul_nonneg hC₄ hc]

/-- **The composition of the remainder** (Paper V, Thm. «Flow into the quantum–Einstein universality class» (iv), in
the explicit form of the proof proposed for v65): the remainder is the sum of its four contributions, each defined by
its source, `𝓔_n = 𝓔^irr + 𝓔^gap + 𝓔^cell + 𝓔^mar` with
* `𝓔^irr = L(r_n − r*_n)`: the irrelevant couplings of the presentation minus those of the canonical trajectory, both
  driven by the same `ρ_b`-Lipschitz block maps, through the bounded map `L` to the normalized operators;
* `𝓔^gap = (Σ w_j/(m_j²+k²) − Σ w_j/m_j²) O_gap`: the exchange of the gapped channels (`w_j ≥ 0`, `m_j ≥ M`) beyond its
  matched local term;
* `𝓔^cell = δ O_cell`, `δ` the departure of the cell kernel from the continuum symbol at `(p, X)` on the window
  (`|p|²` in cell units is `(k_nℓ_ap)²`);
* `𝓔^mar = ū O_mar`, the marginal quartic.
Then `‖𝓔_n‖ ≤ C[ρ_bⁿ + (k/M)² + |p|² + ū]` with `C = ‖L‖‖r₀ − r*₀‖ + (Σ w_j/m_j²)‖O_gap‖ + (3/50)‖O_cell‖ + ‖O_mar‖`. -/
theorem remainder_composition {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (L : Y →L[ℝ] X) (T : ℕ → Y → Y) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ n x y, ‖T n x - T n y‖ ≤ ρ * ‖x - y‖) (r rs : ℕ → Y)
    (hr : ∀ n, r (n + 1) = T n (r n)) (hrs : ∀ n, rs (n + 1) = T n (rs n)) (n : ℕ)
    (s : Finset ι) (w m : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {M k : ℝ} (hM : 0 < M) (hm : ∀ j, M ≤ m j) (Ogap : X)
    (p₁ p₂ p₃ Xc : ℝ) (hp : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 ≤ 1 / 25) (hX : |Xc| ≤ 1 / 50) (Ocell : X)
    {u : ℝ} (hu : 0 ≤ u) (Omar : X) :
    ‖L (r n - rs n) +
      (∑ j ∈ s, w j * (1 / (m j ^ 2 + k ^ 2)) - ∑ j ∈ s, w j * (1 / m j ^ 2)) • Ogap +
      (QEG.PaperV.Partials.kernelReg (1 - Real.cos (p₁ / 2)) (1 - Real.cos (p₂ / 2)) (1 - Real.cos (p₃ / 2))
        (Xc / 4) - (-Xc + (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) / 2)) • Ocell +
      u • Omar‖ ≤
      (‖L‖ * ‖r 0 - rs 0‖ + (∑ j ∈ s, w j * (1 / m j ^ 2)) * ‖Ogap‖ + 3 / 50 * ‖Ocell‖ + ‖Omar‖) *
        (ρ ^ n + (k / M) ^ 2 + (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) + u) := by
  set P := p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  have hW0 : 0 ≤ ∑ j ∈ s, w j * (1 / m j ^ 2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  -- the four sources
  have h1 : ‖L (r n - rs n)‖ ≤ (‖L‖ * ‖r 0 - rs 0‖) * ρ ^ n := by
    calc ‖L (r n - rs n)‖ ≤ ‖L‖ * ‖r n - rs n‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (ρ ^ n * ‖r 0 - rs 0‖) :=
          mul_le_mul_of_nonneg_left (flow_part T hρ hT r rs hr hrs n) (norm_nonneg _)
      _ = (‖L‖ * ‖r 0 - rs 0‖) * ρ ^ n := by ring
  have h2 : ‖(∑ j ∈ s, w j * (1 / (m j ^ 2 + k ^ 2)) - ∑ j ∈ s, w j * (1 / m j ^ 2)) • Ogap‖ ≤
      ((∑ j ∈ s, w j * (1 / m j ^ 2)) * ‖Ogap‖) * (k / M) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (k / M) ^ 2 * (∑ j ∈ s, w j * (1 / m j ^ 2)) * ‖Ogap‖ :=
          mul_le_mul_of_nonneg_right (decoupling_sum s w m hw hM hm) (norm_nonneg _)
      _ = _ := by ring
  have h3 : ‖(QEG.PaperV.Partials.kernelReg (1 - Real.cos (p₁ / 2)) (1 - Real.cos (p₂ / 2))
        (1 - Real.cos (p₃ / 2)) (Xc / 4) - (-Xc + P / 2)) • Ocell‖ ≤ (3 / 50 * ‖Ocell‖) * P := by
    rw [norm_smul, Real.norm_eq_abs]
    have hl := lattice_order p₁ p₂ p₃ Xc hp hX
    have hb : P * (|Xc| + P) ≤ 3 / 50 * P := by nlinarith
    calc _ ≤ P * (|Xc| + P) * ‖Ocell‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _ ≤ 3 / 50 * P * ‖Ocell‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = _ := by ring
  have h4 : ‖u • Omar‖ ≤ ‖Omar‖ * u := marginal_part Omar hu
  have hb := remainder_bound _ _ _ _ (by positivity) (by positivity) (by positivity) (norm_nonneg Omar)
    (pow_nonneg hρ n) (sq_nonneg _) hP0 hu h1 h2 h3 h4
  exact hb

/-- **The remainder bound with the marginal term of the text** (CJP eq. `remainder`): the marginal contribution is
the largest marginal nonderivative coupling of the retained carrier, `ū_n = max_i λ_{i,n}` (Paper V, Thm. (iv)), so the
fourth term of the bound is `max_i λ_{i,n}`. -/
theorem remainder_composition_couplings {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Y →L[ℝ] X) (T : ℕ → Y → Y) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ n x y, ‖T n x - T n y‖ ≤ ρ * ‖x - y‖) (r rs : ℕ → Y)
    (hr : ∀ n, r (n + 1) = T n (r n)) (hrs : ∀ n, rs (n + 1) = T n (rs n)) (n : ℕ)
    (s : Finset ι) (w m : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {M k : ℝ} (hM : 0 < M) (hm : ∀ j, M ≤ m j) (Ogap : X)
    (p₁ p₂ p₃ Xc : ℝ) (hp : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 ≤ 1 / 25) (hX : |Xc| ≤ 1 / 50) (Ocell : X)
    (lam : Fin 3 → ℝ) (hlam : ∀ i, 0 ≤ lam i) (Omar : X) :
    ‖L (r n - rs n) +
      (∑ j ∈ s, w j * (1 / (m j ^ 2 + k ^ 2)) - ∑ j ∈ s, w j * (1 / m j ^ 2)) • Ogap +
      (QEG.PaperV.Partials.kernelReg (1 - Real.cos (p₁ / 2)) (1 - Real.cos (p₂ / 2)) (1 - Real.cos (p₃ / 2))
        (Xc / 4) - (-Xc + (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) / 2)) • Ocell +
      (max (max (lam 0) (lam 1)) (lam 2)) • Omar‖ ≤
      (‖L‖ * ‖r 0 - rs 0‖ + (∑ j ∈ s, w j * (1 / m j ^ 2)) * ‖Ogap‖ + 3 / 50 * ‖Ocell‖ + ‖Omar‖) *
        (ρ ^ n + (k / M) ^ 2 + (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) + max (max (lam 0) (lam 1)) (lam 2)) :=
  remainder_composition L T hρ hT r rs hr hrs n s w m hw hM hm Ogap p₁ p₂ p₃ Xc hp hX Ocell
    ((hlam 0).trans ((le_max_left _ _).trans (le_max_left _ _))) Omar

end QEG.Unification.Chain
