module

public import QEG.PaperIII.ResidueChain
public import QEG.Unification.Chain.Calibration

@[expose] public section

/-!
# Paper III, §6: two steps on the postulate of the chain

* `cross_term_chain` (Theorem 6.3): the cross term of the two boundary legs of a closed cell is read
  on every phase presentation `θ` of the pair (a reading of the world: nothing recorded fixes the
  relative phase of the legs); the postulate makes it one number, so `c e^{iθ} = c` for all `θ` and
  `c = 0` (`cross_term_vanishes`).
* `ultralocal_chain` (Lemma 6.12): an order-zero storage couples no distinct cells (definition of
  order zero: no derivative, `M i j = 0` for `i ≠ j`); its self-storage coefficients are read on
  cells that no record distinguishes, so the postulate makes them one number and the storage is
  `c Σ f_i²`.
-/

namespace QEG.PaperIII

open QEG.Unification.Chain QEG.PaperI Complex

/-- **The boundary-pair cross term vanishes** (Theorem 6.3), from the postulate. -/
theorem cross_term_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (c : ℂ)
    (hre : (factorWorld 𝒲.B fun θ : ℝ => (c * exp (θ * I)).re).Part 𝒲)
    (him : (factorWorld 𝒲.B fun θ : ℝ => (c * exp (θ * I)).im).Part 𝒲) : c = 0 := by
  apply cross_term_vanishes c
  intro θ
  have h1 := one_factor (hre.single h𝒲) θ 0
  have h2 := one_factor (him.single h𝒲) θ 0
  simp at h1 h2
  apply Complex.ext
  · simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h1
  · simpa [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h2

/-- **The unmarked order-zero storage is ultralocal with one coefficient** (Lemma 6.12). `hdiag` is the
definition of order zero: no coupling between distinct sites. -/
theorem ultralocal_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i j, i ≠ j → M i j = 0)
    (hhom : (factorWorld 𝒲.B fun i : Fin n => M i i).Part 𝒲) (i₀ : Fin n) (f : Fin n → ℝ) :
    ∑ i, ∑ j, f i * M i j * f j = M i₀ i₀ * ∑ i, f i ^ 2 := by
  have hc : ∀ i, M i i = M i₀ i₀ := fun i => one_factor (hhom.single h𝒲) i i₀
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hdiag i j (Ne.symm hj)]; ring) (by simp), hc i]
  ring

/-- **Refinement invariance of the ultralocal storage** (Lemma 6.12): splitting each cell into `k`
equal cells of weight `w/k` leaves the storage unchanged. -/
theorem storage_refinement_neutral (n k : ℕ) (hk : 0 < k) (w : ℝ) (ρ : Fin n → ℝ) :
    ∑ i, ∑ _j : Fin k, (w / k) * ρ i ^ 2 = ∑ i, w * ρ i ^ 2 := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

open Real in
/-- **Surface-shell bound** (Corollary 6.14). -/
theorem shell_norm_bound_neutral (Q R ε S : ℝ) (hε : 0 < ε) (hεR : ε ≤ R)
    (hS : Q ^ 2 / (4 * π / 3 * (R ^ 3 - (R - ε) ^ 3)) ≤ S) :
    Q ^ 2 / (4 * π * R ^ 2 * ε) ≤ S := by
  have hπ : 0 < π := pi_pos
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  have hvol : 0 < 4 * π / 3 * (R ^ 3 - (R - ε) ^ 3) := by
    have hf : R ^ 3 - (R - ε) ^ 3 = ε * (R ^ 2 + R * (R - ε) + (R - ε) ^ 2) := by ring
    have hb : 0 < R ^ 2 + R * (R - ε) + (R - ε) ^ 2 := by
      have : 0 ≤ R * (R - ε) := mul_nonneg hR.le (by linarith)
      nlinarith [sq_nonneg (R - ε)]
    have : 0 < R ^ 3 - (R - ε) ^ 3 := by rw [hf]; exact mul_pos hε hb
    positivity
  have hle : 4 * π / 3 * (R ^ 3 - (R - ε) ^ 3) ≤ 4 * π * R ^ 2 * ε := by
    have : R ^ 3 - (R - ε) ^ 3 ≤ 3 * R ^ 2 * ε := by nlinarith [sq_nonneg ε, mul_pos hR hε]
    nlinarith
  calc Q ^ 2 / (4 * π * R ^ 2 * ε) ≤ Q ^ 2 / (4 * π / 3 * (R ^ 3 - (R - ε) ^ 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg Q) hvol hle
    _ ≤ S := hS

end QEG.PaperIII
