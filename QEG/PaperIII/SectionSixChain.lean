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

/-- **The unmarked order-zero storage is ultralocal with one coefficient** (Lemma 6.12). -/
theorem ultralocal_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i j, i ≠ j → M i j = 0)
    (hhom : (factorWorld 𝒲.B fun i : Fin n => M i i).Part 𝒲) (i₀ : Fin n) (f : Fin n → ℝ) :
    ∑ i, ∑ j, f i * M i j * f j = M i₀ i₀ * ∑ i, f i ^ 2 := by
  have hc : ∀ i, M i i = M i₀ i₀ := fun i => one_factor (hhom.single h𝒲) i i₀
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hdiag i j (Ne.symm hj)]; ring) (by simp), hc i]
  ring

end QEG.PaperIII
