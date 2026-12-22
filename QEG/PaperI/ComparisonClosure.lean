module

public import QEG.PaperI.Rigidity
public import QEG.PaperI.RigidLevel

/-!
# Paper I, Theorem «Minimal physical closure», (i), on the primitive comparison

The candidates for the primitive comparison are the forms `P_v` of each degree `r` on the chart of
increments, `v` their coefficient vector, two forms being congruent when one is the other in another
chart (`FormCong`). The comparison is reversible (clause (e): `P(−x) = P(x)`), vanishes on no change
(`P(0) = 0`) and is recorded (`P ≠ 0`); nothing is supplied besides the stage data, so the forms of its degree
with the same discrete label are congruent (`single`, the postulate for the candidates of the degree,
`candidateWorld`). Then the degree is two (`degree_two`): it is even and positive, and at every even degree
`r ≥ 4` there are uncountably many congruence classes (`grade_uncountable_orbits`; Rosenlicht, cited).
-/

@[expose] public section

open Topology

namespace QEG.PaperI

/-- **The primitive comparison as a primitive operation.** -/
structure ComparisonOperation (Bearer : Type) (n : ℕ) where
  r : ℕ
  v : Sym (Fin n) r → ℝ
  reversible : ∀ x : Fin n → ℝ, symPoly v (-x) = symPoly v x
  null : symPoly v 0 = 0
  recorded : ∃ x : Fin n → ℝ, symPoly v x ≠ 0
  /-- The discrete label left to the forms of degree `r`. -/
  label : (Sym (Fin n) r → ℝ) → ℕ
  /-- The postulate for the forms of degree `r`: nothing is supplied besides the stage data. -/
  single : (candidateWorld Bearer (fun v w : Sym (Fin n) r → ℝ => FormCong w v) Set.univ label).SingleSubstrate

namespace ComparisonOperation

variable {Bearer : Type} {n : ℕ} (C : ComparisonOperation Bearer n)

theorem symPoly_neg {r : ℕ} (v : Sym (Fin n) r → ℝ) (x : Fin n → ℝ) :
    symPoly v (-x) = (-1) ^ r * symPoly v x := by
  unfold symPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : ((m : Multiset (Fin n)).map (-x)).prod = (-1) ^ r * ((m : Multiset (Fin n)).map x).prod := by
    have hm : Multiset.card (m : Multiset (Fin n)) = r := m.2
    rw [show (m : Multiset (Fin n)).map (-x) = (m : Multiset (Fin n)).map (fun i => (-1) * x i) by
      simp]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hm]
  rw [this]; ring

theorem symPoly_zero_deg (v : Sym (Fin n) 0 → ℝ) (x y : Fin n → ℝ) : symPoly v x = symPoly v y := by
  unfold symPoly
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : (m : Multiset (Fin n)) = 0 := Multiset.card_eq_zero.mp m.2
  simp [hm]

/-- **The degree of the comparison is even and positive.** -/
theorem even_pos : Even C.r ∧ C.r ≠ 0 := by
  obtain ⟨x, hx⟩ := C.recorded
  refine ⟨?_, fun h0 => ?_⟩
  · have e := C.reversible x
    rw [symPoly_neg] at e
    rcases Nat.even_or_odd C.r with h | h
    · exact h
    · rw [h.neg_one_pow] at e
      exfalso; apply hx; linarith
  · have key : ∀ (r : ℕ) (v : Sym (Fin n) r → ℝ), symPoly v 0 = 0 → symPoly v x ≠ 0 → r ≠ 0 := by
      intro r v hn hx' h; subst h; exact hx' (by rw [symPoly_zero_deg v x 0]; exact hn)
    exact key C.r C.v C.null hx h0

/-- **Theorem «Minimal physical closure», (i), on the primitive comparison: the degree is two.** -/
theorem degree_two (hR : Cited.RosenlichtCoupling) (hn : 2 ≤ n) : C.r = 2 := by
  obtain ⟨hev, h0⟩ := C.even_pos
  by_contra h2
  have h4 : 4 ≤ C.r := by
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨S, hS, hSd⟩ := grade_uncountable_orbits hR n C.r hn h4
  refine hS (Set.countable_coe_iff.1 (Function.Injective.countable (f := fun x : S => C.label x) fun x y hxy => ?_))
  have hrefl : ∀ v : Sym (Fin n) C.r → ℝ, FormCong v v := fun v => ⟨1, by simp, fun x => by simp⟩
  have h1 := candidate_same (same := fun v w : Sym (Fin n) C.r → ℝ => FormCong w v) hrefl C.single (a := (x : Sym (Fin n) C.r → ℝ)) (b := y) (Set.mem_univ _) (Set.mem_univ _) hxy
  exact Subtype.ext (hSd x x.2 y y.2 h1).symm

end ComparisonOperation

end QEG.PaperI
