module

public import QEG.Unification.Chain.QGCell
public import QEG.PaperV.Metrology

/-!
# The primitive transverse shell and its caliper (Paper V, Thms. «Tight-design classification of the localized
shell», «Primitive-axis decagonal transverse shell», Prop. «Depth interval of the shell»: `r_c/r₀ = 1 + √5`)

**Starting points**: Hessian exactness of an antipodal equal-weight shell (`PaperV.PairHessianExact`), its second
moment (`PaperV.second_moment`), the tight bound `m ≥ 6` (`PaperV.tight_bound`) and the equiangularity of the tight case
(`PaperV.tight_equiangular`); the postulate (`one_factor`).

The caliper is derived from equiangularity alone. Normalize the signs so that `u₀·u_b = 1/√5`; the second moment
`Σ_a u_a u_aᵀ = 2I` gives, for every `c ≠ 0`, `Σ_{a ∉ {0,c}} u_a·u_c = 0`, so some `u_a·u_c` is `−1/√5`. The ten points
`±p_b` of the projection along `u₀` have radius² `4/5` and pairwise products `±(u_a·u_b − 1/5)` or `−4/5`: the least
separation is `r₀² = 6/5 − 2/√5` and the largest `r_c² = 16/5`, so `(r_c/r₀)² = (1 + √5)²`.

* `sign_normalize`, `moment_dot`, `neg_neighbour`: the steps above.
* `contour_bounds`, `contour_least`, `contour_largest`: the separations of the transverse contour.
* `caliper_ratio_shell`: `r_c/r₀ = 1 + √5`; `shell_depth`: `∫_{r₀}^{r_c} dr/r = log(1+√5)` at every scale.
* `LocalShell`: the primitive shell of the world, with the least-cardinality reading (`leastCard`, a declared
  exclusion: Paper V, «local icosahedral order is selected as the least-cardinality exact finite angular cubature»).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Real QEG.PaperI QEG.PaperV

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

/-- **The port's caliper is the shell's**: at the scale `s` of the primitive shell, the least contour separation is
`r₀ = s√(6/5 − 2/√5)`, and the decagonal caliper `2 r₀/(2 sin(π/10))` used by the scalar port (`ScalarPort`) is the
largest separation `s√(16/5)`. -/
theorem port_caliper_shell {s : ℝ} (hs : 0 < s) :
    2 * (s * Real.sqrt (6 / 5 - 2 / √5) / (2 * Real.sin (π / 10))) = s * Real.sqrt (16 / 5) := by
  have hpos : 0 < 6 / 5 - 2 / √5 := by
    have : 2 / √5 < 6 / 5 := by
      rw [div_lt_div_iff₀ sqrt5_pos (by norm_num)]; nlinarith [sqrt5_sq, sqrt5_pos]
    linarith
  have hr : s * Real.sqrt (6 / 5 - 2 / √5) ≠ 0 := (mul_pos hs (Real.sqrt_pos.2 hpos)).ne'
  have h1 := caliper_ratio hr
  have h2 := caliper_ratio_shell
  rw [div_eq_iff hr] at h1
  rw [div_eq_iff (Real.sqrt_pos.2 hpos).ne'] at h2
  rw [h1, h2]; ring

/-- **The primitive localized shell of the world** (Paper V, Thm. «Tight-design classification of the localized
shell»): `m` antipodal pairs of unit incidence lines with equal weights (primitive indiscernibility; reversal gives
antipodality), exact for the rank-two carrier Hessian: this is the definition of the localized shell (Eq. `hessianexactness`), not
an input; it is realized (`local_shell_realized`). Every such
shell has `m ≥ 6` (`tight_bound`). The least-cardinality realization is selected (`leastCard`, a declared exclusion:
a shell with more incidences carries incidences that no recorded datum of the carrier requires). -/
structure LocalShell (𝒲 : World) where
  m : ℕ
  u : Fin m → Fin 3 → ℝ
  unit : ∀ a, ∑ i, u a i ^ 2 = 1
  exact : PairHessianExact u
  /-- declared exclusion (Paper V, least cardinality): the side `6` is not a free number but the least admissible
  cardinality, proved a lower bound by `m_ge` (`tight_bound`) and attained by `local_shell_realized` -/
  leastCard : (factorWorld 𝒲.B fun b : Bool => if b then (m : ℝ) else 6).Part 𝒲

namespace LocalShell

variable {𝒲 : World} (L : LocalShell 𝒲)

theorem m_ge : 6 ≤ L.m := tight_bound L.u L.exact

/-- **The shell has six lines**, from the postulate. -/
theorem m_eq (h𝒲 : 𝒲.SingleSubstrate) : L.m = 6 := by
  have h := one_factor (L.leastCard.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h
  exact_mod_cast h

include L in
/-- **The caliper of the primitive shell**, from the postulate: after the sign normalization the transverse contour
along a core line has least separation `r₀ = √(6/5 − 2/√5)` and largest `r_c = √(16/5)`, both attained, so the depth
interval `[s r₀, s r_c]` (Prop. «Depth interval of the shell», at the scale `s` of the shell) has Haar length
`log(1+√5)`. -/
theorem caliper (h𝒲 : 𝒲.SingleSubstrate) :
    ∃ v : Fin 6 → Fin 3 → ℝ, (∀ a, ∑ i, v a i ^ 2 = 1) ∧ PairHessianExact v ∧
      (∀ q q', q ≠ q' → 6 / 5 - 2 / √5 ≤ sep2 (contour v q) (contour v q') ∧
        sep2 (contour v q) (contour v q') ≤ 16 / 5) ∧
      (∃ q q', q ≠ q' ∧ sep2 (contour v q) (contour v q') = 6 / 5 - 2 / √5) ∧
      sep2 (contour v (0, true)) (contour v (0, false)) = 16 / 5 := by
  have hm := m_eq L h𝒲
  obtain ⟨m, u, hunit, hex, _⟩ := L
  simp only at hm
  subst hm
  obtain ⟨v, hvu, hve, hvn⟩ := sign_normalize u hunit hex
  exact ⟨v, hvu, hve, fun q q' h => contour_bounds v hvu hve hvn q q' h, contour_least v hvu hve hvn,
    contour_largest v hvu hvn⟩

end LocalShell

/-- **The defining property is realized with six lines** (`PaperV.ico_exact`, the icosahedral axes), so the
least-cardinality reading of `LocalShell` is consistent with exactness. -/
theorem local_shell_realized : ∃ u : Fin 6 → Fin 3 → ℝ, (∀ a, ∑ i, u a i ^ 2 = 1) ∧ PairHessianExact u :=
  ico_exact

end QEG.Unification.Chain
