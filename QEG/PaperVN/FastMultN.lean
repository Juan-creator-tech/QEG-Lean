module

public import QEG.PaperVN.FastLadderN

/-!
# Multiplication by a mode coordinate in `L²` of the free vacuum is `σ_j(a_j + a_j†)`
(Paper V, Supplement, Lemma S1.44, step «Explicit remainder»)

With the product Hermite basis `b` of `L²(vac)` (`HermiteONB`, cited), a vector `f = b(c)` with at most `M` quanta
is a finite combination of basis vectors (`repr_symm_fin`), and multiplication by the mode coordinate `z_j` sends it to
the vector of the Fock-space operator `xop = σ_j(a_j + a_j†)` of `FastLadderN` (`mul_mode`): by the three-term
recurrence on each basis vector (`mul_basis`) and comparison of coefficients. In particular `z_j f` is square
integrable, has at most `M + 1` quanta, and obeys the ladder bounds.
-/

@[expose] public section

namespace QEG.PaperVN.FastMult

open MeasureTheory QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite QEG.PaperVN.FastCell

/-- the occupation vectors with at most `M` quanta, as a finite set -/
noncomputable def degSet (M : ℕ) : Finset (Fin 42 → ℕ) :=
  (Finset.univ : Finset (Fin 42 → Fin (M + 1))).image fun f i => (f i : ℕ)

theorem mem_degSet {M : ℕ} {k : Fin 42 → ℕ} (hk : quanta k ≤ M) : k ∈ degSet M := by
  unfold degSet
  rw [Finset.mem_image]
  refine ⟨fun i => ⟨k i, Nat.lt_succ_of_le ((le_quanta k i).trans hk)⟩, Finset.mem_univ _, ?_⟩
  funext i; rfl

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

/-- **A vector with at most `M` quanta is a finite combination of basis vectors.** -/
theorem repr_symm_fin {M : ℕ} {c : Fock} (hc : HasDeg M c) :
    b.repr.symm c = ∑ k ∈ degSet M, c k • b k := by
  apply b.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_sum]
  ext m
  classical
  simp only [map_smul, b.repr_self, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.single_apply, smul_eq_mul]
  by_cases hm : quanta m ≤ M
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Pi.single_apply, Ne.symm hkm]
    · intro h; exact absurd (mem_degSet hm) h
  · rw [hc m (lt_of_not_ge hm), Finset.sum_eq_zero]
    intro k _
    by_cases hkm : m = k
    · subst hkm; simp [hc m (lt_of_not_ge hm)]
    · simp [Pi.single_apply, hkm]

/-- the three-term recurrence of the basis (the second clause of `HermiteONB`) -/
def Rec : Prop :=
  ∀ (j : Fin 42) (k : Fin 42 → ℕ), ∀ᵐ z ∂vac μτ μS,
    (z j : ℂ) * (b k : (Fin 42 → ℝ) → ℂ) z =
      (Real.sqrt (modeVar μτ μS j) : ℂ) *
        ((Real.sqrt (k j) : ℂ) * (b (k - Pi.single j 1) : (Fin 42 → ℝ) → ℂ) z +
          (Real.sqrt (k j + 1) : ℂ) * (b (k + Pi.single j 1) : (Fin 42 → ℝ) → ℂ) z)

/-- the image of a basis vector under multiplication by `z_j` -/
noncomputable def Hvec (j : Fin 42) (k : Fin 42 → ℕ) : L2vac μτ μS :=
  (Real.sqrt (modeVar μτ μS j) : ℂ) •
    ((Real.sqrt (k j) : ℂ) • b (k - e1 j) + (Real.sqrt (k j + 1) : ℂ) • b (k + e1 j))

/-- **Multiplication of a basis vector by a mode coordinate.** -/
theorem mul_basis (hr : Rec b) (j : Fin 42) (k : Fin 42 → ℕ) :
    ∀ᵐ z ∂vac μτ μS, (z j : ℂ) * (b k : (Fin 42 → ℝ) → ℂ) z = (Hvec b j k : (Fin 42 → ℝ) → ℂ) z := by
  have h1 := Lp.coeFn_smul (Real.sqrt (modeVar μτ μS j) : ℂ)
    ((Real.sqrt (k j) : ℂ) • b (k - e1 j) + (Real.sqrt (k j + 1) : ℂ) • b (k + e1 j))
  have h2 := Lp.coeFn_add ((Real.sqrt (k j) : ℂ) • b (k - e1 j)) ((Real.sqrt (k j + 1) : ℂ) • b (k + e1 j))
  have h3 := Lp.coeFn_smul (Real.sqrt (k j) : ℂ) (b (k - e1 j))
  have h4 := Lp.coeFn_smul (Real.sqrt (k j + 1) : ℂ) (b (k + e1 j))
  filter_upwards [hr j k, h1, h2, h3, h4] with z hz e1' e2 e3 e4
  rw [hz]
  unfold Hvec
  rw [e1', Pi.smul_apply, e2, Pi.add_apply, e3, e4]
  simp [e1, smul_eq_mul]

/-- the coefficients of `Hvec` -/
theorem repr_Hvec (j : Fin 42) (k m : Fin 42 → ℕ) :
    b.repr (Hvec b j k) m = (Real.sqrt (modeVar μτ μS j) : ℂ) *
      ((Real.sqrt (k j) : ℂ) * (if m = k - e1 j then 1 else 0) +
        (Real.sqrt (k j + 1) : ℂ) * (if m = k + e1 j then 1 else 0)) := by
  classical
  simp only [Hvec, map_smul, map_add, b.repr_self, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
    lp.single_apply, smul_eq_mul, Pi.single_apply]

theorem sub_e1_apply (k : Fin 42 → ℕ) (j : Fin 42) : (k - e1 j) j = k j - 1 := by simp [e1]

theorem coeffA {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) (m : Fin 42 → ℕ) :
    ∑ k ∈ degSet M, c k * ((Real.sqrt (k j) : ℂ) * (if m = k - e1 j then 1 else 0)) =
      (Real.sqrt ((m j : ℝ) + 1) : ℂ) * c (m + e1 j) := by
  have hm : m + e1 j - e1 j = m := by funext i; simp
  by_cases hD : m + e1 j ∈ degSet M
  · rw [Finset.sum_eq_single (m + e1 j)]
    · rw [if_pos hm.symm, add_e1_apply]; push_cast; ring
    · intro k _ hk
      by_cases h0 : k j = 0
      · simp [h0]
      · have : m ≠ k - e1 j := by
          intro h; apply hk; rw [h]; exact (eq_add_e1 h0).symm
        simp [this]
    · intro h; exact absurd hD h
  · have hq : M < quanta (m + e1 j) := by
      by_contra h; exact hD (mem_degSet (not_lt.mp h))
    rw [hc _ hq, mul_zero, Finset.sum_eq_zero]
    intro k hk
    by_cases h0 : k j = 0
    · simp [h0]
    · have : m ≠ k - e1 j := by
        intro h; apply hD; rw [h, eq_add_e1 h0]; exact hk
      simp [this]

theorem coeffB {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) (m : Fin 42 → ℕ) :
    ∑ k ∈ degSet M, c k * ((Real.sqrt ((k j : ℝ) + 1) : ℂ) * (if m = k + e1 j then 1 else 0)) =
      raiF c j m := by
  unfold raiF
  by_cases h0 : m j = 0
  · rw [if_pos h0, Finset.sum_eq_zero]
    intro k _
    have : m ≠ k + e1 j := by
      intro h; rw [h, add_e1_apply] at h0; omega
    simp [this]
  · rw [if_neg h0]
    have hk : m = m - e1 j + e1 j := (eq_add_e1 h0).symm
    have hmj : ((m - e1 j) j : ℝ) + 1 = m j := by
      rw [sub_e1_apply]; push_cast [Nat.one_le_iff_ne_zero.mpr h0]; ring
    by_cases hD : m - e1 j ∈ degSet M
    · rw [Finset.sum_eq_single (m - e1 j)]
      · rw [if_pos hk, hmj]; ring
      · intro k _ hne
        have : m ≠ k + e1 j := by
          intro h; apply hne; rw [h]; funext i; simp
        simp [this]
      · intro h; exact absurd hD h
    · have hq : M < quanta (m - e1 j) := by
        by_contra h; exact hD (mem_degSet (not_lt.mp h))
      rw [hc _ hq, mul_zero, Finset.sum_eq_zero]
      intro k hk'
      have : m ≠ k + e1 j := by
        intro h; apply hD; rw [h, show k + e1 j - e1 j = k by funext i; simp]; exact hk'
      simp [this]

/-- **The coefficients agree**: `Σ_k c_k z_j e_k = b(σ_j(a_j + a_j†)c)`. -/
theorem sum_Hvec {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) :
    ∑ k ∈ degSet M, c k • Hvec b j k = b.repr.symm (xop hc (Real.sqrt (modeVar μτ μS j)) j) := by
  apply b.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_sum]
  ext m
  simp only [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, repr_Hvec]
  unfold xop
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, low_apply, rai_apply, smul_eq_mul,
    ← coeffA hc j m, ← coeffB hc j m, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Multiplication by a mode coordinate is `σ_j(a_j + a_j†)`.** For a vector `f = b(c)` with at most `M`
quanta, `z_j f = b(xop c)` almost everywhere. -/
theorem mul_mode (hr : Rec b) {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) :
    ∀ᵐ z ∂vac μτ μS, (z j : ℂ) * (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z =
      (b.repr.symm (xop hc (Real.sqrt (modeVar μτ μS j)) j) : (Fin 42 → ℝ) → ℂ) z := by
  rw [repr_symm_fin b hc, ← sum_Hvec b hc j]
  have hL := Lp.coeFn_finsetSum (degSet M) fun k => c k • b k
  have hR := Lp.coeFn_finsetSum (degSet M) fun k => c k • Hvec b j k
  have hS : ∀ᵐ z ∂vac μτ μS, ∀ k ∈ degSet M,
      ((c k • b k : L2vac μτ μS) : (Fin 42 → ℝ) → ℂ) z = c k * (b k : (Fin 42 → ℝ) → ℂ) z ∧
      ((c k • Hvec b j k : L2vac μτ μS) : (Fin 42 → ℝ) → ℂ) z = c k * (Hvec b j k : (Fin 42 → ℝ) → ℂ) z ∧
      (z j : ℂ) * (b k : (Fin 42 → ℝ) → ℂ) z = (Hvec b j k : (Fin 42 → ℝ) → ℂ) z := by
    rw [Filter.eventually_all_finset]
    intro k _
    filter_upwards [Lp.coeFn_smul (c k) (b k), Lp.coeFn_smul (c k) (Hvec b j k), mul_basis b hr j k]
      with z h1 h2 h3
    exact ⟨by rw [h1]; rfl, by rw [h2]; rfl, h3⟩
  filter_upwards [hL, hR, hS] with z hl hr' hs
  rw [hl, hr', Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨a1, a2, a3⟩ := hs k hk
  rw [a1, a2, ← a3]; ring

/-- the Hermite basis of `HermiteONB` obeys `Rec` -/
theorem hermite_rec (hH : HermiteONB μτ μS) :
    ∃ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS ∧ Rec b := hH

end QEG.PaperVN.FastMult
