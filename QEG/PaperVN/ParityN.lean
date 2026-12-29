module

public import QEG.PaperVN.FastFockN

/-!
# Exact parity protection of the first fast gap (Paper V, Theorem 14.6 and Corollary 14.7)

The three cell-pair exchanges `Π_j : c ↦ c + e_j (mod 2)` act on the eight cells of the cube, labelled
`c = c₀ + 2c₁ + 4c₂`, by `c ↦ c xor 2^j` (`cellX`). Then:

* `walsh_exchange`: `w_σ(c + e_j) = (−1)^{σ_j} w_σ(c)` for every Walsh character (checked on the table
  `QEG.PaperIII.Cube.walshVec`);
* `odd_char`: every nonzero character is odd under at least one exchange;
* `selection_rule`: for a unitary `Π`, an observable `O` commuting with `Π`, an even state `r` and an odd state `f`,
  `⟨f, O r⟩ = 0` (the proof of the text);
* `parityF`, `parityF_vac`, `parityF_one`: on the Fock space of the fast block, `Π_j` multiplies the occupation
  vector `k` by `(−1)^{Σ_m σ_j(m) k_m}`; the vacuum is even and the one-quantum state of a mode whose character has
  `σ_j = 1` is odd, so `one_quantum_protected` gives the theorem on the concrete block;
* `block_sum_invariant`: a zero-character label sum `Σ_c F(c)` is invariant under every cell permutation, in particular
  under the exchanges (Corollary 14.7).
-/

@[expose] public section

namespace QEG.PaperVN.Parity

open QEG.PaperVN.FastFock QEG.Unification.Chain

/-- the cell-pair exchange `c ↦ c + e_j (mod 2)` on the labels `c = c₀ + 2c₁ + 4c₂` -/
def cellX (j : Fin 3) (c : Fin 8) : Fin 8 := ⟨(c.val ^^^ 2 ^ j.val) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- the `j`-th bit of a character label -/
def bit (σ : Fin 8) (j : Fin 3) : ℕ := (σ.val / 2 ^ j.val) % 2

/-- **`w_σ(c + e_j) = (−1)^{σ_j} w_σ(c)`.** -/
theorem walsh_exchange (σ c : Fin 8) (j : Fin 3) :
    QEG.PaperIII.Cube.walshVec σ (cellX j c) = (-1) ^ bit σ j * QEG.PaperIII.Cube.walshVec σ c := by
  revert σ c j; decide

/-- **Every nonzero character is odd under some exchange.** -/
theorem odd_char {σ : Fin 8} (hσ : σ ≠ 0) : ∃ j : Fin 3, bit σ j = 1 := by
  revert σ; decide

/-- **The selection rule.** A unitary `Π`, an observable commuting with it, an even state and an odd state:
`⟨f, O r⟩ = 0`. -/
theorem selection_rule {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P O : H →L[ℂ] H)
    (hP : ∀ x y, inner ℂ (P x) (P y) = inner ℂ x y) (hc : P.comp O = O.comp P) {f r : H}
    (hr : P r = r) (hf : P f = -f) : inner ℂ f (O r) = 0 := by
  have h : inner ℂ f (O r) = inner ℂ (P f) (P (O r)) := (hP f (O r)).symm
  have hO : P (O r) = O r := by
    have := congrArg (fun T : H →L[ℂ] H => T r) hc
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this, hr]
  rw [hO, hf, inner_neg_left] at h
  have : (2 : ℂ) * inner ℂ f (O r) = 0 := by linear_combination h
  simpa using this

/-! ## The exchanges on the Fock space of the fast block -/

/-- the parity of an occupation vector under `Π_j`: the number of quanta in modes whose character has `σ_j = 1` -/
def oddCount (j : Fin 3) (k : Fin 42 → ℕ) : ℕ := ∑ m, bit (fastIndex m).1.succ j * k m

/-- the sign of `Π_j` on `e_k` -/
noncomputable def sgn (j : Fin 3) (k : Fin 42 → ℕ) : ℝ := (-1) ^ oddCount j k

theorem sgn_abs (j : Fin 3) (k : Fin 42 → ℕ) : |sgn j k| ≤ 1 := by
  unfold sgn; rw [abs_pow, abs_neg, abs_one, one_pow]

/-- **`Π_j` on the Fock space of the fast block.** -/
noncomputable def parityF (j : Fin 3) : Fock →L[ℂ] Fock := diagOp (sgn j) 1 zero_le_one (sgn_abs j)

theorem parityF_unitary (j : Fin 3) (x y : Fock) : inner ℂ (parityF j x) (parityF j y) = inner ℂ x y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; funext k
  show inner ℂ ((sgn j k : ℂ) * x k) ((sgn j k : ℂ) * y k) = inner ℂ (x k) (y k)
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have : (sgn j k : ℂ) * (sgn j k : ℂ) = 1 := by
    unfold sgn; push_cast; rw [← mul_pow]; simp
  linear_combination (y k * (starRingEnd ℂ) (x k)) * this

/-- the vacuum is even -/
theorem parityF_vac (j : Fin 3) : parityF j (lp.single 2 0 1) = lp.single 2 0 1 := by
  ext k
  simp only [parityF, diagOp_apply]
  classical
  by_cases hk : k = 0
  · subst hk; simp [sgn, oddCount]
  · simp [lp.single_apply, Pi.single_apply, hk]

/-- the one-quantum state of mode `m` is odd under `Π_j` when the character of `m` has `σ_j = 1` -/
theorem parityF_one (j : Fin 3) (m : Fin 42) (hm : bit (fastIndex m).1.succ j = 1) :
    parityF j (lp.single 2 (Pi.single m 1) 1) = -lp.single 2 (Pi.single m 1) 1 := by
  ext k
  simp only [parityF, diagOp_apply, lp.coeFn_neg, Pi.neg_apply]
  classical
  by_cases hk : k = Pi.single m 1
  · subst hk
    have : oddCount j (Pi.single m 1) = 1 := by
      unfold oddCount
      rw [Finset.sum_eq_single m (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp [hm]
    simp [sgn, this]
  · simp [lp.single_apply, Pi.single_apply, hk]

/-- **Theorem 14.6 on the fast block.** Every one-quantum state of a nonzero character is odd under some exchange;
for every observable commuting with the three exchanges, its matrix element with an even state vanishes. -/
theorem one_quantum_protected (m : Fin 42) (O : Fock →L[ℂ] Fock)
    (hc : ∀ j, (parityF j).comp O = O.comp (parityF j)) {r : Fock} (hr : ∀ j, parityF j r = r) :
    inner ℂ (lp.single 2 (Pi.single m 1 : Fin 42 → ℕ) (1 : ℂ)) (O r) = 0 := by
  obtain ⟨j, hj⟩ := odd_char (Fin.succ_ne_zero (fastIndex m).1)
  exact selection_rule (parityF j) O (parityF_unitary j) (hc j) (hr j) (parityF_one j m hj)

/-- **Corollary 14.7 (block sums).** A zero-character label sum is invariant under every permutation of the cells,
in particular under the exchanges. -/
theorem block_sum_invariant {M : Type*} [AddCommMonoid M] (F : Fin 8 → M) (j : Fin 3) :
    ∑ c, F (cellX j c) = ∑ c, F c := by
  have hinj : Function.Injective (cellX j) := by
    revert j; decide
  exact Equiv.sum_comp (Equiv.ofBijective _ hinj.bijective_of_finite) F

end QEG.PaperVN.Parity
