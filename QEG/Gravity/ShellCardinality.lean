module

public import QEG.Gravity.PackingDepth

/-!
# Quantum gravity, tanda 20: least cardinality of the primitive incidence shell (Paper V)

Paper V selects the localized shell as the least equal-weighted antipodal set of directions that
reproduces the rank-two carrier Hessian exactly. Written over its `m` lines (each line carries
two antipodal incidences, so `N = 2m`), Hessian exactness reads

  `(1/m) Σ_a s_{u_a}(S) s_{u_a}(T) = (tr S tr T + 2 tr(ST))/15`  for all symmetric `S, T`.

This file proves the lower bound `m ≥ 6`, i.e. `N ≥ 12`, from that identity alone. The proof is
elementary and replaces the citation of the tight spherical-5-design bound. With the Gram matrix
`G_{ab} = ⟨Q_a, Q_b⟩` of the traceless projectors, Hessian exactness gives `Σ_a G_{ab} = 0`,
`G² = (2m/15) G` and `G_{aa} = 2/3`; then

  `0 ≤ Σ_{a,b} (δ_{ab} - 1/m - (15/2m) G_{ab})² = m - 6`.

Together with `shell_equiangular` (equality case `m = 6`) and `contour_separations`, this closes
the derivation of `S_pack = log(1 + √5)` from Hessian exactness.
-/

@[expose] public section

namespace QEG.Gravity.Packing

open Real Finset

theorem Qm_symm (v : Fin 3 → ℝ) (i j : Fin 3) : Qm v i j = Qm v j i := by
  simp only [Qm]; rw [mul_comm]; by_cases h : i = j <;> simp [h, eq_comm]

theorem frob_comm (A B : Fin 3 → Fin 3 → ℝ) : frob A B = frob B A := by
  simp only [frob]; congr 1; ext i; congr 1; ext j; ring

/-- **Least cardinality of the primitive shell.** If `m` unit lines reproduce the rank-two
carrier Hessian with equal weights, then `m ≥ 6` (so the shell has at least twelve incidences). -/
theorem shell_card (m : ℕ) (u : Fin m → Fin 3 → ℝ) (hu : ∀ a, dot (u a) (u a) = 1)
    (hH : ∀ S T : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) → (∀ i j, T i j = T j i) →
      (1 / (m : ℝ)) * ∑ a, rd (u a) S * rd (u a) T = (tr S * tr T + 2 * frob S T) / 15) :
    6 ≤ m := by
  set Id : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0 with hId
  have symI : ∀ i j, Id i j = Id j i := by
    intro i j; by_cases h : i = j <;> simp [hId, h, eq_comm]
  have trI : tr Id = 3 := by simp [hId, tr]; try norm_num
  have frI : frob Id Id = 3 := by simp [hId, frob]; try norm_num
  -- `m > 0`
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have := hH Id Id symI symI
      rw [trI, frI] at this
      simp at this
      norm_num at this
    · exact h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hI : ∀ a, rd (u a) Id = 1 := fun a => by
    have := hu a; simp [hId, rd, Fin.sum_univ_three, dot] at *; linarith
  -- second moment `Σ_a u_a,i u_a,j = (m/3) δ_ij`
  have hmom : ∀ i j, ∑ a, u a i * u a j = (m : ℝ) / 3 * (if i = j then 1 else 0) := by
    intro i j
    have h := hH (Eij i j) Id
      (by intro k l; simp only [Eij]; by_cases h1 : k = i <;> by_cases h2 : l = j <;>
            by_cases h3 : k = j <;> by_cases h4 : l = i <;> simp_all)
      symI
    simp only [hI, mul_one, rd_Eij, tr_Eij, trI] at h
    have hfI : frob (Eij i j) Id = if i = j then 2 else 0 := by
      fin_cases i <;> fin_cases j <;> simp [hId, frob, Eij, Fin.sum_univ_three] <;> norm_num
    rw [hfI, ← Finset.mul_sum] at h
    field_simp at h
    split_ifs at h ⊢ <;> linarith
  have hQsum : ∀ i j, ∑ a, Qm (u a) i j = 0 := by
    intro i j
    simp only [Qm, Finset.sum_sub_distrib, hmom, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> ring
  -- Gram matrix of the traceless projectors
  set G : Fin m → Fin m → ℝ := fun a b => frob (Qm (u a)) (Qm (u b)) with hG
  have Gsym : ∀ a b, G a b = G b a := fun a b => by simp only [hG]; exact frob_comm _ _
  have Gdiag : ∀ a, G a a = 2 / 3 := fun a => by
    simp only [hG]; rw [frob_Qm _ _ (hu a) (hu a), hu a]; norm_num
  have Gcol : ∀ b, ∑ a, G a b = 0 := by
    intro b
    simp only [hG, frob]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, hQsum i j, zero_mul]
  have Grow : ∀ a, ∑ b, G a b = 0 := fun a => by simp_rw [Gsym a]; exact Gcol a
  have trQ : ∀ b, tr (Qm (u b)) = 0 := fun b => by rw [tr_Qm, hu b]; ring
  have Gsq : ∀ b c, ∑ a, G a b * G a c = 2 * (m : ℝ) / 15 * G b c := by
    intro b c
    have h := hH (Qm (u b)) (Qm (u c)) (Qm_symm _) (Qm_symm _)
    have hrd : ∀ a d, rd (u a) (Qm (u d)) = G a d := fun a d => by
      rw [rd_eq, trQ]; simp [hG]
    simp only [hrd, trQ] at h
    field_simp at h
    simp only [hG] at h ⊢
    linarith
  have Growsq : ∀ a, ∑ b, G a b ^ 2 = 2 * (m : ℝ) / 15 * (2 / 3) := by
    intro a
    have := Gsq a a
    rw [Gdiag a] at this
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Gsym a b, sq]
  -- the positive residual `R = I - J/m - (15/2m) G`
  set k : ℝ := 15 / (2 * m) with hk
  have hrow : ∀ a, ∑ b, ((if a = b then (1 : ℝ) else 0) - 1 / (m : ℝ) - k * G a b) ^ 2
      = 1 - 6 / (m : ℝ) := by
    intro a
    have hexp : ∀ b, ((if a = b then (1 : ℝ) else 0) - 1 / (m : ℝ) - k * G a b) ^ 2
        = (if a = b then 1 - 2 / (m : ℝ) - 2 * k * G a a else 0)
          + (1 / (m : ℝ) ^ 2 + (k ^ 2 * G a b ^ 2 + 2 * (k / (m : ℝ)) * G a b)) := by
      intro b
      by_cases h : a = b
      · subst h; simp; ring
      · simp [h]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, Growsq, Grow, Gdiag a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hk]
    field_simp
    ring
  have htot : 0 ≤ ∑ a, ∑ b, ((if a = b then (1 : ℝ) else 0) - 1 / (m : ℝ) - k * G a b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have : (6 : ℝ) ≤ m := by
    have h2 : (m : ℝ) * (1 - 6 / (m : ℝ)) = m - 6 := by field_simp
    nlinarith
  exact_mod_cast this

end QEG.Gravity.Packing
