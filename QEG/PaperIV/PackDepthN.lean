module

public import Mathlib
public import QEG.PaperIV.WienN
public import QEG.PaperV.Metrology
public import QEG.Unification.Chain.PhaseFast

/-!
# Depth of the primitive transverse shell (Paper IV v95, Suppl. Subsection S11.7 and Prop. S11.33)

Neutral copy (no dependence on the old layer) of the contour lemmas of `Unification.Chain.QGShell`:
the transverse contour of a tight antipodal shell of six equiangular lines has least separation
`r₀² = 6/5 − 2/√5` and largest `r_c² = 16/5`, so `r_c/r₀ = 1 + √5` (`caliper_ratio_shell`) and its
scale-Haar depth is `log(1+√5)` at every scale (`shell_depth`).  The returned depth
`S_ret = (1 − 7α²) log(1+√5)` on the derived return window is `sret_window` / `sret_substrate`.

**Starting points**: `PaperV.PairHessianExact`, `PaperV.tight_bound`, `PaperV.tight_equiangular`,
`PaperV.second_moment` (Mathlib-only); the derived window `PhaseCarrier.return_window`.  The least
cardinality `m = 6` is the declared minimality exclusion of the paper (Thm S11.30).
-/

@[expose] public section

open Real Finset

namespace QEG.PaperIV.PackDepthN

open QEG.PaperV

/-- the scalar product on `ℝ³` -/
def dot3 (x y : Fin 3 → ℝ) : ℝ := ∑ i, x i * y i

theorem dot3_comm (x y : Fin 3 → ℝ) : dot3 x y = dot3 y x := by
  unfold dot3; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dot3_neg_left (x y : Fin 3 → ℝ) : dot3 (-x) y = -dot3 x y := by
  simp [dot3, Finset.sum_neg_distrib]

theorem dot3_neg_right (x y : Fin 3 → ℝ) : dot3 x (-y) = -dot3 x y := by
  simp [dot3, Finset.sum_neg_distrib]

theorem dot3_sub_left (x y z : Fin 3 → ℝ) : dot3 (x - y) z = dot3 x z - dot3 y z := by
  simp [dot3, sub_mul, Finset.sum_sub_distrib]

theorem dot3_sub_right (x y z : Fin 3 → ℝ) : dot3 x (y - z) = dot3 x y - dot3 x z := by
  simp [dot3, mul_sub, Finset.sum_sub_distrib]

theorem dot3_smul_left (c : ℝ) (x y : Fin 3 → ℝ) : dot3 (c • x) y = c * dot3 x y := by
  simp [dot3, Finset.mul_sum, mul_assoc]

theorem dot3_smul_right (c : ℝ) (x y : Fin 3 → ℝ) : dot3 x (c • y) = c * dot3 x y := by
  simp [dot3, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

theorem shellQuad_neg (v : Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℝ) : shellQuad (-v) S = shellQuad v S := by
  simp [shellQuad]

theorem sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem sqrt5_pos : 0 < √5 := by positivity

theorem inv_sqrt5_sq : (1 / √5) ^ 2 = 1 / 5 := by rw [div_pow, sqrt5_sq]; norm_num

theorem inv_sqrt5_lt : 1 / √5 < 3 / 5 := by
  rw [div_lt_div_iff₀ sqrt5_pos (by norm_num)]; nlinarith [sqrt5_sq, sqrt5_pos]

/-- a product whose square is `1/5` is `±1/√5` -/
theorem equi_cases {x : ℝ} (h : x ^ 2 = 1 / 5) : x = 1 / √5 ∨ x = -(1 / √5) := by
  have : (x - 1 / √5) * (x + 1 / √5) = 0 := by nlinarith [inv_sqrt5_sq]
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

/-- **Sign normalization**: flipping the lines with negative product keeps unit norm and exactness, and gives
`u₀·u_b = 1/√5` for every `b ≠ 0`. -/
theorem sign_normalize (u : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, u a i ^ 2 = 1) (hu : PairHessianExact u) :
    ∃ v : Fin 6 → Fin 3 → ℝ, (∀ a, ∑ i, v a i ^ 2 = 1) ∧ PairHessianExact v ∧
      ∀ b, b ≠ 0 → dot3 (v 0) (v b) = 1 / √5 := by
  set v : Fin 6 → Fin 3 → ℝ := fun a => if 0 ≤ dot3 (u 0) (u a) then u a else -u a with hv
  have hv0 : v 0 = u 0 := by
    have : 0 ≤ dot3 (u 0) (u 0) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp [hv, this]
  refine ⟨v, fun a => ?_, fun S T hS hT => ?_, fun b hb => ?_⟩
  · simp only [hv]; split_ifs
    · exact hunit a
    · simpa using hunit a
  · have e : ∀ a, shellQuad (v a) S * shellQuad (v a) T = shellQuad (u a) S * shellQuad (u a) T := fun a => by
      simp only [hv]; split_ifs <;> simp [shellQuad_neg]
    simp_rw [e]; exact hu S T hS hT
  · have hd : dot3 (u 0) (u b) ^ 2 = 1 / 5 := tight_equiangular u hunit hu 0 b (Ne.symm hb)
    rw [hv0]; simp only [hv]
    have hp : 0 < 1 / √5 := by positivity
    split_ifs with h
    · rcases equi_cases hd with e | e
      · exact e
      · linarith
    · rw [dot3_neg_right]
      rcases equi_cases hd with e | e
      · linarith
      · linarith

/-- **The second moment as a scalar identity**: `Σ_a (x·u_a)(u_a·y) = 2 x·y`. -/
theorem moment_dot (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, v a i ^ 2 = 1) (hv : PairHessianExact v)
    (x y : Fin 3 → ℝ) : ∑ a, dot3 x (v a) * dot3 (v a) y = 2 * dot3 x y := by
  have hm : ∀ i j, ∑ a, v a i * v a j = 2 * kd i j := fun i j => by
    have := second_moment (ι := Fin 6) v hv hunit i j
    simp only [Fintype.card_fin] at this
    push_cast at this; linarith
  unfold dot3
  calc ∑ a, (∑ i, x i * v a i) * (∑ j, v a j * y j)
      = ∑ i, ∑ j, x i * y j * ∑ a, v a i * v a j := by
        simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
    _ = 2 * ∑ i, x i * y i := by
        simp_rw [hm]; simp [kd, Fin.sum_univ_three]; ring

/-- **A negative neighbour**: with the normalized signs, some line `b ∉ {0, 1}` has `u₁·u_b = −1/√5`. -/
theorem neg_neighbour (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, v a i ^ 2 = 1) (hv : PairHessianExact v)
    (hn : ∀ b, b ≠ 0 → dot3 (v 0) (v b) = 1 / √5) :
    ∃ b : Fin 6, b ≠ 0 ∧ b ≠ 1 ∧ dot3 (v 1) (v b) = -(1 / √5) := by
  have hm := moment_dot v hunit hv (v 0) (v 1)
  have h00 : dot3 (v 0) (v 0) = 1 := by simpa [dot3, sq] using hunit 0
  have h11 : dot3 (v 1) (v 1) = 1 := by simpa [dot3, sq] using hunit 1
  have heq : ∀ a b, a ≠ b → dot3 (v a) (v b) ^ 2 = 1 / 5 := fun a b hab => tight_equiangular v hunit hv a b hab
  have hval : ∀ b, b ≠ 1 → dot3 (v b) (v 1) = 1 / √5 ∨ dot3 (v b) (v 1) = -(1 / √5) :=
    fun b hb => equi_cases (heq b 1 hb)
  by_contra hno
  push_neg at hno
  have hpos : ∀ b, b ≠ 0 → b ≠ 1 → dot3 (v b) (v 1) = 1 / √5 := fun b h0 h1 => by
    rcases hval b h1 with h | h
    · exact h
    · exact absurd (by rw [dot3_comm]; exact h) (hno b h0 h1)
  rw [Fin.sum_univ_six] at hm
  rw [hn 1 (by decide), hn 2 (by decide), hn 3 (by decide), hn 4 (by decide), hn 5 (by decide), h00,
    hpos 2 (by decide) (by decide), hpos 3 (by decide) (by decide), hpos 4 (by decide) (by decide),
    hpos 5 (by decide) (by decide), h11] at hm
  nlinarith [inv_sqrt5_sq]

/-- the projection of a line along `u₀` -/
noncomputable def proj0 (v : Fin 6 → Fin 3 → ℝ) (b : Fin 6) : Fin 3 → ℝ := v b - dot3 (v 0) (v b) • v 0

/-- the ten points `±p_b` of the transverse contour, `b = 1, …, 5` -/
noncomputable def contour (v : Fin 6 → Fin 3 → ℝ) (q : Fin 5 × Bool) : Fin 3 → ℝ :=
  (if q.2 then (1 : ℝ) else -1) • proj0 v q.1.succ

theorem proj_dot (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, v a i ^ 2 = 1)
    (hn : ∀ b, b ≠ 0 → dot3 (v 0) (v b) = 1 / √5) (a b : Fin 6) (ha : a ≠ 0) (hb : b ≠ 0) :
    dot3 (proj0 v a) (proj0 v b) = dot3 (v a) (v b) - 1 / 5 := by
  have h00 : dot3 (v 0) (v 0) = 1 := by simpa [dot3, sq] using hunit 0
  unfold proj0
  rw [dot3_sub_left, dot3_sub_right, dot3_sub_right, dot3_smul_left, dot3_smul_right, dot3_smul_right,
    dot3_smul_left, dot3_comm (v a) (v 0), hn a ha, hn b hb, h00]
  have : (1 / √5) * (1 / √5) = 1 / 5 := by rw [← sq, div_pow, sqrt5_sq]; norm_num
  nlinarith

/-- the squared separation of two points -/
noncomputable def sep2 (x y : Fin 3 → ℝ) : ℝ := dot3 (x - y) (x - y)

theorem sep2_eq (x y : Fin 3 → ℝ) : sep2 x y = dot3 x x + dot3 y y - 2 * dot3 x y := by
  unfold sep2; rw [dot3_sub_left, dot3_sub_right, dot3_sub_right, dot3_comm y x]; ring

theorem contour_dot (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, v a i ^ 2 = 1)
    (hn : ∀ b, b ≠ 0 → dot3 (v 0) (v b) = 1 / √5) (q q' : Fin 5 × Bool) :
    dot3 (contour v q) (contour v q') =
      (if q.2 then (1 : ℝ) else -1) * (if q'.2 then (1 : ℝ) else -1) * (dot3 (v q.1.succ) (v q'.1.succ) - 1 / 5) := by
  unfold contour
  rw [dot3_smul_left, dot3_smul_right, proj_dot v hunit hn _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)]; ring

/-- **The separations of the contour**: distinct points are separated by at least `6/5 − 2/√5` and at most `16/5`
(squared). -/
theorem contour_bounds (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, v a i ^ 2 = 1) (hv : PairHessianExact v)
    (hn : ∀ b, b ≠ 0 → dot3 (v 0) (v b) = 1 / √5) (q q' : Fin 5 × Bool) (hq : q ≠ q') :
    6 / 5 - 2 / √5 ≤ sep2 (contour v q) (contour v q') ∧ sep2 (contour v q) (contour v q') ≤ 16 / 5 := by
  have hself : ∀ r : Fin 5 × Bool, dot3 (contour v r) (contour v r) = 4 / 5 := fun r => by
    rw [contour_dot v hunit hn]
    have h1 : dot3 (v r.1.succ) (v r.1.succ) = 1 := by simpa [dot3, sq] using hunit _
    rw [h1]; split_ifs <;> norm_num
  rw [sep2_eq, hself, hself, contour_dot v hunit hn]
  have hp : 0 < 1 / √5 := by positivity
  have hlt := inv_sqrt5_lt
  have hp' : 0 < (√5)⁻¹ := by rw [← one_div]; exact hp
  have hlt' : (√5)⁻¹ < 3 / 5 := by rw [← one_div]; exact hlt
  have e2 : 2 / √5 = 2 * (1 / √5) := by ring
  rw [e2]
  obtain ⟨i, bi⟩ := q
  obtain ⟨j, bj⟩ := q'
  simp only at *
  by_cases h1 : i = j
  · subst h1
    have hb : bi ≠ bj := fun h => hq (by rw [h])
    have h11 : dot3 (v i.succ) (v i.succ) = 1 := by simpa [dot3, sq] using hunit _
    rw [h11]
    cases bi <;> cases bj <;> simp at hb ⊢ <;> norm_num <;> (try constructor) <;> linarith
  · have hne : i.succ ≠ j.succ := fun h => h1 (Fin.succ_injective _ h)
    have hd : dot3 (v i.succ) (v j.succ) ^ 2 = 1 / 5 := tight_equiangular v hunit hv _ _ hne
    rcases equi_cases hd with e | e <;> rw [e] <;>
      cases bi <;> cases bj <;> simp <;> norm_num <;> (try constructor) <;> linarith

/-- **The least separation is attained**: `r₀² = 6/5 − 2/√5`. -/
theorem contour_least (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, v a i ^ 2 = 1) (hv : PairHessianExact v)
    (hn : ∀ b, b ≠ 0 → dot3 (v 0) (v b) = 1 / √5) :
    ∃ q q' : Fin 5 × Bool, q ≠ q' ∧ sep2 (contour v q) (contour v q') = 6 / 5 - 2 / √5 := by
  obtain ⟨b, hb0, hb1, hd⟩ := neg_neighbour v hunit hv hn
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hb0
  refine ⟨(0, true), (c, false), fun h => by simp [Prod.ext_iff] at h, ?_⟩
  have hself : ∀ r : Fin 5 × Bool, dot3 (contour v r) (contour v r) = 4 / 5 := fun r => by
    rw [contour_dot v hunit hn]
    have h1 : dot3 (v r.1.succ) (v r.1.succ) = 1 := by simpa [dot3, sq] using hunit _
    rw [h1]; split_ifs <;> norm_num
  rw [sep2_eq, hself, hself, contour_dot v hunit hn]
  simp only [if_true, Bool.false_eq_true, if_false]
  have : (0 : Fin 5).succ = 1 := rfl
  rw [this, hd]; ring

/-- **The largest separation is attained**, by an antipodal pair: `r_c² = 16/5`. -/
theorem contour_largest (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, v a i ^ 2 = 1)
    (hn : ∀ b, b ≠ 0 → dot3 (v 0) (v b) = 1 / √5) :
    sep2 (contour v (0, true)) (contour v (0, false)) = 16 / 5 := by
  have hself : ∀ r : Fin 5 × Bool, dot3 (contour v r) (contour v r) = 4 / 5 := fun r => by
    rw [contour_dot v hunit hn]
    have h1 : dot3 (v r.1.succ) (v r.1.succ) = 1 := by simpa [dot3, sq] using hunit _
    rw [h1]; split_ifs <;> norm_num
  rw [sep2_eq, hself, hself, contour_dot v hunit hn]
  have h1 : dot3 (v (0 : Fin 5).succ) (v (0 : Fin 5).succ) = 1 := by simpa [dot3, sq] using hunit _
  simp only [if_true, Bool.false_eq_true, if_false, h1]; norm_num

/-- **The caliper ratio**: `r_c/r₀ = 1 + √5`, with `r₀ = √(6/5 − 2/√5)` and `r_c = √(16/5)`. -/
theorem caliper_ratio_shell : Real.sqrt (16 / 5) / Real.sqrt (6 / 5 - 2 / √5) = 1 + √5 := by
  have hs : 0 < √5 := sqrt5_pos
  have hs2 := sqrt5_sq
  have hpos : 0 < 6 / 5 - 2 / √5 := by
    have : 2 / √5 < 6 / 5 := by rw [div_lt_div_iff₀ hs (by norm_num)]; nlinarith
    linarith
  rw [div_eq_iff (Real.sqrt_pos.2 hpos).ne']
  have key : 16 / 5 = ((1 + √5) * Real.sqrt (6 / 5 - 2 / √5)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
    field_simp
    nlinarith
  rw [key, Real.sqrt_sq (by positivity)]

/-- **The depth of the shell at every scale**: the scale-Haar length of `[s r₀, s r_c]` is `log(1+√5)`. -/
theorem shell_depth {s : ℝ} (hs : 0 < s) :
    ∫ r in s * Real.sqrt (6 / 5 - 2 / √5)..s * Real.sqrt (16 / 5), r⁻¹ = Real.log (1 + √5) := by
  have h5 : 0 < √5 := sqrt5_pos
  have hpos : 0 < 6 / 5 - 2 / √5 := by
    have : 2 / √5 < 6 / 5 := by rw [div_lt_div_iff₀ h5 (by norm_num)]; nlinarith [sqrt5_sq]
    linarith
  have hr0 : 0 < s * Real.sqrt (6 / 5 - 2 / √5) := mul_pos hs (Real.sqrt_pos.2 hpos)
  have hrc : 0 < s * Real.sqrt (16 / 5) := by positivity
  rw [integral_inv_of_pos hr0 hrc, mul_div_mul_left _ _ hs.ne', caliper_ratio_shell]

/-- `S_pack = log(1 + √5)` to ten decimals (copy of `PaperV.log_one_add_sqrt5`). -/
theorem log_one_add_sqrt5 :
    1.1743590056 < Real.log (1 + √5) ∧ Real.log (1 + √5) < 1.1743590057 := by
  have hs1 : (2.23606797749 : ℝ) < √5 := by
    rw [show (2.23606797749 : ℝ) = √(2.23606797749 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : √5 < (2.2360679775 : ℝ) := by
    rw [show (2.2360679775 : ℝ) = √(2.2360679775 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 1 + √5 := by positivity
  constructor
  · rw [Real.lt_log_iff_exp_lt hpos]
    have e : exp 1.1743590056 = exp 0.5871795028 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hy : |(0.5871795028 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (QEG.PaperIV.WienN.exp_enclosure hy 14 (by norm_num)).2
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.5871795028)] at h
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [e]
    have h2 := pow_le_pow_left₀ (exp_pos _).le h 2
    norm_num at h2 ⊢
    linarith
  · rw [Real.log_lt_iff_lt_exp hpos]
    have e : exp 1.1743590057 = exp 0.58717950285 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hy : |(0.58717950285 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (QEG.PaperIV.WienN.exp_enclosure hy 14 (by norm_num)).1
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.58717950285)] at h
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [e]
    have h2 := pow_le_pow_left₀ (by norm_num) h 2
    norm_num at h2 ⊢
    linarith

/-- **Returned depth on the window** `137.035998 ≤ A ≤ 137.036`:
`1.1739212 < (1 − 7/A²)·log(1+√5) < 1.1739213`. -/
theorem sret_window {A : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036) :
    1.1739212 < (1 - 7 * (1 / A) ^ 2) * Real.log (1 + √5) ∧
      (1 - 7 * (1 / A) ^ 2) * Real.log (1 + √5) < 1.1739213 := by
  obtain ⟨l1, l2⟩ := log_one_add_sqrt5
  have hA : 0 < A := by linarith
  have e1 : (1 / A) ^ 2 ≤ (1 / 137.035998) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact one_div_le_one_div_of_le (by norm_num) h1
  have e2 : (1 / 137.036) ^ 2 ≤ (1 / A) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact one_div_le_one_div_of_le hA h2
  have f1 : 0 < 1 - 7 * (1 / A) ^ 2 := by norm_num at e1 ⊢; nlinarith
  constructor
  · have : (1.1739212 : ℝ) < (1 - 7 * (1 / 137.035998) ^ 2) * 1.1743590056 := by norm_num
    nlinarith
  · have : (1 - 7 * (1 / 137.036) ^ 2) * (1.1743590057 : ℝ) < 1.1739213 := by norm_num
    nlinarith

open QEG.Unification.Chain QEG.PaperI in
/-- **Returned depth on the derived `α`** (Prop. S11.33, Cor. S11.36): `S_ret = (1 − 7α²) log(1+√5)`
lies in `(1.1739212, 1.1739213)`. -/
theorem sret_substrate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    1.1739212 < (1 - 7 * P.returned ^ 2) * Real.log (1 + √5) ∧
      (1 - 7 * P.returned ^ 2) * Real.log (1 + √5) < 1.1739213 := by
  obtain ⟨w1, w2, hp⟩ := P.return_window h𝒲
  have e : P.returned = 1 / (1 / P.returned) := by field_simp
  rw [e]
  exact sret_window w1 w2

end QEG.PaperIV.PackDepthN
