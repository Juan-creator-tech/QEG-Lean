module

public import Mathlib

/-!
# Quantum gravity, tanda 19: the packing depth `S_pack = log(1 + √5)` (Paper V chain)

Paper V fixes the localized packing depth from a finite design problem. The primitive incidence
shell is an equal-weighted antipodal set of directions that reproduces the rank-two carrier
Hessian exactly; its least realization has six equiangular lines with `|u_a · u_b|² = 1/5`; the
transverse contour about a primitive axis has least separation `r₀` and largest separation
`r_c = (1 + √5) r₀`; the background-free scale measure is `dr/r`; and the depth is
`log(r_c / r₀) = log(1 + √5)`. This file derives

* `shell_equiangular`: Hessian exactness of six unit lines forces `|u_a · u_b|² = 1/5`
  (the equality case of the tight-design bound);
* `contour_separations`: on the transverse contour `{± π_⊥ u_a}` of an axis with
  `|u_a · n₀|² = 1/5`, every separation lies in `[r₀, r_c]` with
  `r₀² = 6/5 - 2√5/5`, `r_c² = 16/5`, and both values are attained;
* `contour_ratio`: `r_c² = (1 + √5)² r₀²`;
* `haar_density`: a dilation-invariant scale density normalized on the length generator is
  `1/r`;
* `packing_depth`: `∫_{r₀}^{r_c} dr/r = log(1 + √5)`;
* `cube_character`: the returned cube character `q₃ = 1 + α/(1 + 7α + 12α²)` has second-order
  coefficient `-7`, with the exact remainder `(37α³ + 84α⁴)/(1 + 7α + 12α²)`;
* `lambda_range_robust`: the window `λ_QEG ∈ [2.3844, 2.3847]·10⁻⁴⁴` holds for any
  returned factor `1 - 7α² + δ` with `|δ| ≤ 1.5·10⁻⁵`, which contains the cube remainder.
-/

@[expose] public section

namespace QEG.Gravity.Packing

open Real Finset

/-- Euclidean dot product on `ℝ³`. -/
def dot (u v : Fin 3 → ℝ) : ℝ := ∑ i, u i * v i

theorem dot_comm (u v : Fin 3 → ℝ) : dot u v = dot v u := by simp [dot, Fin.sum_univ_three]; ring

/-- Directional readout `s_n(S) = nᵢ S_{ij} nⱼ`. -/
def rd (n : Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, n i * S i j * n j

/-- Trace. -/
def tr (S : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, S i i

/-- Frobenius pairing. -/
def frob (A B : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- Traceless projector `Q(n) = n nᵀ - I/3`. -/
noncomputable def Qm (n : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => n i * n j - if i = j then 1 / ((3 : ℕ) : ℝ) else 0

theorem rd_eq (n : Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℝ) : rd n S = frob (Qm n) S + tr S / 3 := by
  simp [rd, frob, Qm, tr, Fin.sum_univ_three]; ring

theorem frob_Qm (u v : Fin 3 → ℝ) (hu : dot u u = 1) (hv : dot v v = 1) :
    frob (Qm u) (Qm v) = dot u v ^ 2 - 1 / 3 := by
  simp only [frob, Qm, Fin.sum_univ_three, dot] at *
  simp
  linear_combination (-1 / 3 : ℝ) * hu + (-1 / 3 : ℝ) * hv

theorem tr_Qm (u : Fin 3 → ℝ) : tr (Qm u) = dot u u - 1 := by
  simp [tr, Qm, dot, Fin.sum_univ_three]; try ring

/-- Symmetric unit pair `e_i e_jᵀ + e_j e_iᵀ`. -/
def Eij (i j : Fin 3) : Fin 3 → Fin 3 → ℝ :=
  fun k l => (if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)

theorem rd_Eij (n : Fin 3 → ℝ) (i j : Fin 3) : rd n (Eij i j) = 2 * (n i * n j) := by
  fin_cases i <;> fin_cases j <;> simp [rd, Eij, Fin.sum_univ_three] <;> ring

theorem tr_Eij (i j : Fin 3) : tr (Eij i j) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [tr, Eij, Fin.sum_univ_three] <;> norm_num

/-- Equality case of the simplex bound: six numbers with `x_b = 2/3`, sum `0` and sum of
squares `8/15` have every other entry equal to `-2/15`. -/
theorem simplex_entries (x : Fin 6 → ℝ) (b : Fin 6) (hb : x b = 2 / 3) (hs : ∑ a, x a = 0)
    (hq : ∑ a, x a ^ 2 = 8 / 15) : ∀ a, a ≠ b → x a = -2 / 15 := by
  have hexp : ∀ a, (x a + 2 / 15) ^ 2 = x a ^ 2 + 4 / 15 * x a + 4 / 225 := fun a => by ring
  have htot : ∑ a, (x a + 2 / 15) ^ 2 = 144 / 225 := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hq]
    simp; norm_num
  have hrest : ∑ a ∈ univ.erase b, (x a + 2 / 15) ^ 2 = 0 := by
    have := Finset.add_sum_erase univ (fun a => (x a + 2 / 15) ^ 2) (mem_univ b)
    rw [htot, hb] at this; linarith
  intro a hab
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i + 2 / 15))).1 hrest a
    (Finset.mem_erase.2 ⟨hab, mem_univ a⟩)
  have : x a + 2 / 15 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  linarith

/-- **Least shell: equiangular lines.** Six unit lines whose equal-weighted readouts reproduce
the rank-two carrier Hessian, `(1/6) Σ_a s_{u_a}(S) s_{u_a}(T) = (tr S tr T + 2 tr(ST))/15` for
all symmetric `S, T`, satisfy `|u_a · u_b|² = 1/5` for `a ≠ b`. -/
theorem shell_equiangular (u : Fin 6 → Fin 3 → ℝ) (hu : ∀ a, dot (u a) (u a) = 1)
    (hH : ∀ S T : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) → (∀ i j, T i j = T j i) →
      (1 / 6) * ∑ a, rd (u a) S * rd (u a) T = (tr S * tr T + 2 * frob S T) / 15) :
    ∀ a b, a ≠ b → dot (u a) (u b) ^ 2 = 1 / 5 := by
  have hI : ∀ a, rd (u a) (fun i j => if i = j then 1 else 0) = 1 := fun a => by
    have := hu a; simp [rd, Fin.sum_univ_three, dot] at *; linarith
  -- second moment `Σ_a u_a,i u_a,j = 2 δ_ij`
  have hmom : ∀ i j, ∑ a, u a i * u a j = 2 * (if i = j then 1 else 0) := by
    intro i j
    have h := hH (Eij i j) (fun i j => if i = j then 1 else 0)
      (by intro k l; simp only [Eij]; by_cases h1 : k = i <;> by_cases h2 : l = j <;>
            by_cases h3 : k = j <;> by_cases h4 : l = i <;> simp_all)
      (by intro k l; by_cases h : k = l <;> simp [h, eq_comm])
    simp only [hI, mul_one, rd_Eij, tr_Eij] at h
    have htrI : tr (fun i j : Fin 3 => if i = j then (1 : ℝ) else 0) = 3 := by
      simp [tr]; try norm_num
    have hfI : frob (Eij i j) (fun i j => if i = j then 1 else 0) = if i = j then 2 else 0 := by
      fin_cases i <;> fin_cases j <;> simp [frob, Eij, Fin.sum_univ_three] <;> norm_num
    rw [htrI, hfI, ← Finset.mul_sum] at h
    split_ifs at h ⊢ <;> linarith
  have hQsum : ∀ i j, ∑ a, Qm (u a) i j = 0 := by
    intro i j
    simp only [Qm, Finset.sum_sub_distrib, hmom]
    split_ifs <;> simp <;> norm_num
  have hsymQ : ∀ (v : Fin 3 → ℝ) i j, Qm v i j = Qm v j i := by
    intro v i j; simp only [Qm]; rw [mul_comm]; by_cases h : i = j <;> simp [h, eq_comm]
  intro a b hab
  set x : Fin 6 → ℝ := fun c => frob (Qm (u c)) (Qm (u b)) with hx
  have hxb : x b = 2 / 3 := by
    simp only [hx]; rw [frob_Qm _ _ (hu b) (hu b), hu b]; norm_num
  have hxs : ∑ c, x c = 0 := by
    simp only [hx, frob]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, hQsum i j, zero_mul]
  have hxq : ∑ c, x c ^ 2 = 8 / 15 := by
    have h := hH (Qm (u b)) (Qm (u b)) (hsymQ _) (hsymQ _)
    have htr : tr (Qm (u b)) = 0 := by rw [tr_Qm, hu b]; ring
    have hrd : ∀ c, rd (u c) (Qm (u b)) = x c := fun c => by
      rw [rd_eq, htr]; simp [hx]
    simp only [hrd, htr] at h
    rw [frob_Qm _ _ (hu b) (hu b), hu b] at h
    have : ∑ c, x c * x c = ∑ c, x c ^ 2 := by simp [sq]
    rw [this] at h; linarith
  have := simplex_entries x b hxb hxs hxq a hab
  simp only [hx] at this
  rw [frob_Qm _ _ (hu a) (hu b)] at this
  linarith

/-! ## The transverse contour -/

/-- Orthogonal projection onto `n₀^⊥`. -/
def proj (n0 v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => v i - dot v n0 * n0 i

/-- Squared separation of the contour points `s π_⊥ u_a` and `t π_⊥ u_b`. -/
def sep (n0 : Fin 3 → ℝ) (u : Fin 5 → Fin 3 → ℝ) (a b : Fin 5) (s t : ℝ) : ℝ :=
  dot (fun i => s * proj n0 (u a) i - t * proj n0 (u b) i)
    (fun i => s * proj n0 (u a) i - t * proj n0 (u b) i)

theorem sep_eq (n0 : Fin 3 → ℝ) (u : Fin 5 → Fin 3 → ℝ) (hn : dot n0 n0 = 1) (a b : Fin 5)
    (s t : ℝ) :
    sep n0 u a b s t = s ^ 2 * (dot (u a) (u a) - dot (u a) n0 ^ 2)
      + t ^ 2 * (dot (u b) (u b) - dot (u b) n0 ^ 2)
      - 2 * s * t * (dot (u a) (u b) - dot (u a) n0 * dot (u b) n0) := by
  simp only [sep, proj, dot, Fin.sum_univ_three] at *
  linear_combination (s * (u a 0 * n0 0 + u a 1 * n0 1 + u a 2 * n0 2)
    - t * (u b 0 * n0 0 + u b 1 * n0 1 + u b 2 * n0 2)) ^ 2 * hn

theorem le_of_sq_eq {z k : ℝ} (hk : 0 ≤ k) (h : z ^ 2 = k ^ 2) : z ≤ k := by
  nlinarith [sq_nonneg (z - k), sq_nonneg (z + k)]

/-- Four vectors of `ℝ³` have a singular Gram matrix. -/
theorem gram4_det (w : Fin 4 → Fin 3 → ℝ) :
    Matrix.det (Matrix.of fun i j => dot (w i) (w j)) = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![w 0 0, w 0 1, w 0 2, 0],
    ![w 1 0, w 1 1, w 1 2, 0], ![w 2 0, w 2 1, w 2 2, 0], ![w 3 0, w 3 1, w 3 2, 0]]
  have hG : (Matrix.of fun i j => dot (w i) (w j)) = M * M.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, dot, Fin.sum_univ_three]
  have hM : M.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero 3 (fun i => by fin_cases i <;> rfl)
  rw [hG, Matrix.det_mul, hM, zero_mul]

theorem det_equal4 (g : ℝ) :
    Matrix.det (!![1, g, g, g; g, 1, g, g; g, g, 1, g; g, g, g, 1] : Matrix (Fin 4) (Fin 4) ℝ)
      = (1 - g) ^ 3 * (1 + 3 * g) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **Transverse contour.** For a unit axis `n₀` and five unit lines `u_a` with
`|u_a · n₀|² = |u_a · u_b|² = 1/5` (the non-axial lines of the least shell), every separation of
distinct points of the contour `{± π_⊥ u_a}` lies between `r₀² = 6/5 - 2√5/5` and
`r_c² = 16/5`, and both values are attained. -/
theorem contour_separations (n0 : Fin 3 → ℝ) (u : Fin 5 → Fin 3 → ℝ) (hn : dot n0 n0 = 1)
    (hu : ∀ a, dot (u a) (u a) = 1) (hax : ∀ a, dot (u a) n0 ^ 2 = 1 / 5)
    (hab : ∀ a b, a ≠ b → dot (u a) (u b) ^ 2 = 1 / 5) :
    (∀ (a b : Fin 5) (s t : ℝ), s ^ 2 = 1 → t ^ 2 = 1 → (a ≠ b ∨ s ≠ t) →
      6 / 5 - 2 * √5 / 5 ≤ sep n0 u a b s t ∧ sep n0 u a b s t ≤ 16 / 5) ∧
    sep n0 u 0 0 1 (-1) = 16 / 5 ∧
    (∃ (a b : Fin 5) (s t : ℝ), s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ a ≠ b ∧ sep n0 u a b s t = 6 / 5 - 2 * √5 / 5) := by
  have r0 : 0 < √5 := by positivity
  have r2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have r3 : √5 < 3 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro a b s t hs ht hne
    rw [sep_eq n0 u hn, hu a, hu b, hax a, hax b]
    by_cases h : a = b
    · subst h
      have hst : s ≠ t := by rcases hne with h | h; exact absurd rfl h; exact h
      have : s * t = -1 := by
        have : (s - t) * (s + t) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with h1 | h1
        · exact absurd (sub_eq_zero.1 h1) hst
        · have : t = -s := by linarith
          subst this; nlinarith
      have hx2 : dot (u a) n0 * dot (u a) n0 = 1 / 5 := by rw [← sq]; exact hax a
      rw [hu a, hx2]
      constructor <;> nlinarith
    · have hx := hab a b h
      set x := dot (u a) (u b)
      set da := dot (u a) n0
      set db := dot (u b) n0
      have e1 : (s * t * x) ^ 2 = (√5 / 5) ^ 2 := by
        rw [mul_pow, mul_pow, hs, ht, hx, div_pow, r2]; norm_num
      have e2 : (s * t * (da * db)) ^ 2 = (1 / 5) ^ 2 := by
        rw [mul_pow, mul_pow, hs, ht, mul_pow, hax a, hax b]; norm_num
      have f1 := le_of_sq_eq (by positivity) e1
      have f2 := le_of_sq_eq (by positivity) (show (-(s * t * x)) ^ 2 = (√5 / 5) ^ 2 by
        rw [neg_sq]; exact e1)
      have f3 := le_of_sq_eq (by norm_num) e2
      have f4 := le_of_sq_eq (by norm_num) (show (-(s * t * (da * db))) ^ 2 = (1 / 5) ^ 2 by
        rw [neg_sq]; exact e2)
      constructor <;> nlinarith
  · have hx2 : dot (u 0) n0 * dot (u 0) n0 = 1 / 5 := by rw [← sq]; exact hax 0
    rw [sep_eq n0 u hn, hu 0, hax 0, hx2]; norm_num
  · -- some pair has `x · d_a d_b < 0`, by the singular Gram matrix of four vectors
    have key : ∃ a b : Fin 5, a ≠ b ∧
        dot (u a) (u b) * (dot (u a) n0 * dot (u b) n0) < 0 := by
      by_contra hcon
      push Not at hcon
      have pos : ∀ a b : Fin 5, a ≠ b →
          5 * (dot (u a) (u b) * (dot (u a) n0 * dot (u b) n0)) = √5 / 5 := by
        intro a b hab'
        apply le_antisymm
        · apply le_of_sq_eq (by positivity)
          rw [mul_pow, mul_pow, mul_pow, hab a b hab', hax a, hax b, div_pow, r2]; norm_num
        · have hsq : (5 * (dot (u a) (u b) * (dot (u a) n0 * dot (u b) n0))) ^ 2
              = (√5 / 5) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hab a b hab', hax a, hax b, div_pow, r2]; norm_num
          have h0 := hcon a b hab'
          nlinarith
      let v : Fin 5 → Fin 3 → ℝ := fun a i => (√5 * dot (u a) n0) * u a i
      have hvn : ∀ a, dot (v a) n0 = √5 / 5 := by
        intro a
        have : dot (v a) n0 = √5 * dot (u a) n0 ^ 2 := by simp only [v, dot, Fin.sum_univ_three]; ring
        rw [this, hax a]; ring
      have hvv : ∀ a b : Fin 5, a ≠ b → dot (v a) (v b) = √5 / 5 := by
        intro a b hab'
        have : dot (v a) (v b) = √5 ^ 2 *
            (dot (u a) (u b) * (dot (u a) n0 * dot (u b) n0)) := by simp only [v, dot, Fin.sum_univ_three]; ring
        rw [this, r2, pos a b hab']
      have hv1 : ∀ a, dot (v a) (v a) = 1 := by
        intro a
        have : dot (v a) (v a) = √5 ^ 2 * dot (u a) n0 ^ 2 * dot (u a) (u a) := by
          simp only [v, dot, Fin.sum_univ_three]; ring
        rw [this, r2, hax a, hu a]; norm_num
      let w : Fin 4 → Fin 3 → ℝ := ![n0, v 0, v 1, v 2]
      have hW : (Matrix.of fun i j => dot (w i) (w j)) =
          !![1, √5 / 5, √5 / 5, √5 / 5; √5 / 5, 1, √5 / 5, √5 / 5;
            √5 / 5, √5 / 5, 1, √5 / 5; √5 / 5, √5 / 5, √5 / 5, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [w, hn, hvn, hv1, dot_comm n0, hvv _ _ (by decide : (0 : Fin 5) ≠ 1),
            hvv _ _ (by decide : (0 : Fin 5) ≠ 2), hvv _ _ (by decide : (1 : Fin 5) ≠ 0),
            hvv _ _ (by decide : (1 : Fin 5) ≠ 2), hvv _ _ (by decide : (2 : Fin 5) ≠ 0),
            hvv _ _ (by decide : (2 : Fin 5) ≠ 1)]
      have h0 := gram4_det w
      rw [hW, det_equal4] at h0
      have : 0 < (1 - √5 / 5) ^ 3 * (1 + 3 * (√5 / 5)) := by
        have : 0 < 1 - √5 / 5 := by linarith
        positivity
      linarith
    obtain ⟨a, b, hab', hneg⟩ := key
    have hx := hab a b hab'
    have hda := hax a
    have hdb := hax b
    set x := dot (u a) (u b)
    set da := dot (u a) n0
    set db := dot (u b) n0
    have hp : (da * db) ^ 2 = (1 / 5) ^ 2 := by rw [mul_pow, hda, hdb]; norm_num
    by_cases hxs : 0 < x
    · have hx' : x = √5 / 5 := by
        apply le_antisymm (le_of_sq_eq (by positivity) (by rw [hx, div_pow, r2]; norm_num))
        have := le_of_sq_eq (by positivity) (show (-x) ^ 2 = (√5 / 5) ^ 2 by
          rw [neg_sq, hx, div_pow, r2]; norm_num)
        nlinarith
      have hd : da * db = -1 / 5 := by
        have : da * db < 0 := by
          by_contra hc; push Not at hc; nlinarith
        nlinarith [le_of_sq_eq (by norm_num : (0 : ℝ) ≤ 1 / 5)
          (show (-(da * db)) ^ 2 = (1 / 5) ^ 2 by rw [neg_sq]; exact hp)]
      refine ⟨a, b, 1, 1, by norm_num, by norm_num, hab', ?_⟩
      have e : x - da * db = √5 / 5 + 1 / 5 := by rw [hx', hd]; ring
      rw [sep_eq n0 u hn, hu a, hu b, hda, hdb]
      change _ + _ - _ * (x - da * db) = _
      rw [e]; ring
    · have hxn : x < 0 := by
        rcases lt_or_eq_of_le (not_lt.1 hxs) with h | h
        · exact h
        · rw [h] at hx; norm_num at hx
      have hx' : x = -(√5 / 5) := by
        have := le_of_sq_eq (by positivity) (show (-x) ^ 2 = (√5 / 5) ^ 2 by
          rw [neg_sq, hx, div_pow, r2]; norm_num)
        have h2 := le_of_sq_eq (by positivity) (show x ^ 2 = (√5 / 5) ^ 2 by
          rw [hx, div_pow, r2]; norm_num)
        nlinarith
      have hd : da * db = 1 / 5 := by
        have : 0 < da * db := by
          by_contra hc; push Not at hc; nlinarith
        nlinarith [le_of_sq_eq (by norm_num : (0 : ℝ) ≤ 1 / 5) hp]
      refine ⟨a, b, 1, -1, by norm_num, by norm_num, hab', ?_⟩
      have e : x - da * db = -(√5 / 5) - 1 / 5 := by rw [hx', hd]
      rw [sep_eq n0 u hn, hu a, hu b, hda, hdb]
      change _ + _ - _ * (x - da * db) = _
      rw [e]; ring

/-- **Caliper-to-aperture ratio.** `r_c² = (1 + √5)² r₀²`. -/
theorem contour_ratio : (16 : ℝ) / 5 = (1 + √5) ^ 2 * (6 / 5 - 2 * √5 / 5) := by
  have r2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-! ## Scale measure and depth -/

/-- **Haar density.** A scale density `g` invariant under dilations, `t g(t r) = g(r)`, and
normalized on the length generator `D = r ∂_r` at `r = 1`, is `g(r) = 1/r`. -/
theorem haar_density (g : ℝ → ℝ) (hinv : ∀ t r, 0 < t → 0 < r → t * g (t * r) = g r)
    (hD : g 1 = 1) : ∀ r, 0 < r → g r = 1 / r := by
  intro r hr
  have := hinv r 1 hr one_pos
  rw [mul_one, hD] at this
  field_simp; linarith

/-- **The packing depth.** With `r_c = (1 + √5) r₀`, the Haar depth of `[r₀, r_c]` is
`log(1 + √5)`. -/
theorem packing_depth (r0 rc : ℝ) (h0 : 0 < r0) (hc : rc = (1 + √5) * r0) :
    ∫ r in r0..rc, 1 / r = Real.log (1 + √5) := by
  have hpos : 0 < rc := by rw [hc]; positivity
  rw [integral_one_div_of_pos h0 hpos, hc, mul_div_assoc, div_self h0.ne', mul_one]

/-- Ratio form: if `r_c² = 16/5` and `r₀² = 6/5 - 2√5/5` (positive lengths), then
`r_c = (1 + √5) r₀`. -/
theorem caliper_of_squares (r0 rc : ℝ) (h0 : 0 < r0) (hc0 : 0 < rc)
    (hr0 : r0 ^ 2 = 6 / 5 - 2 * √5 / 5) (hrc : rc ^ 2 = 16 / 5) : rc = (1 + √5) * r0 := by
  have h : rc ^ 2 = ((1 + √5) * r0) ^ 2 := by rw [mul_pow, hr0, hrc]; exact contour_ratio
  have : 0 ≤ (1 + √5) * r0 := by positivity
  nlinarith [sq_nonneg (rc - (1 + √5) * r0), sq_nonneg (rc + (1 + √5) * r0)]

/-! ## The returned cube character -/

/-- **Second-order cube character.** `q₃ = 1 + α/(1 + 7α + 12α²)` equals
`1 + α - 7α² + (37α³ + 84α⁴)/(1 + 7α + 12α²)`. -/
theorem cube_character (α : ℝ) (hα : 0 ≤ α) :
    1 + α / (1 + 7 * α + 12 * α ^ 2)
      = 1 + α - 7 * α ^ 2 + (37 * α ^ 3 + 84 * α ^ 4) / (1 + 7 * α + 12 * α ^ 2) := by
  have : 0 < 1 + 7 * α + 12 * α ^ 2 := by positivity
  field_simp; ring

/-- The cube remainder at the carrier point is below `1.5·10⁻⁵`. -/
theorem cube_remainder (α : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 7.30e-3) :
    0 ≤ (37 * α ^ 3 + 84 * α ^ 4) / (1 + 7 * α + 12 * α ^ 2) ∧
    (37 * α ^ 3 + 84 * α ^ 4) / (1 + 7 * α + 12 * α ^ 2) ≤ 1.5e-5 := by
  have hD : 1 ≤ 1 + 7 * α + 12 * α ^ 2 := by nlinarith
  have hD0 : 0 < 1 + 7 * α + 12 * α ^ 2 := by linarith
  have hN : 37 * α ^ 3 + 84 * α ^ 4 ≤ 1.5e-5 := by
    have h3 : α ^ 3 ≤ 7.30e-3 ^ 3 := pow_le_pow_left₀ hα0 hα 3
    have h4 : α ^ 4 ≤ 7.30e-3 ^ 4 := pow_le_pow_left₀ hα0 hα 4
    nlinarith
  constructor
  · positivity
  · rw [div_le_iff₀ hD0]; nlinarith

/-- **Robust quartic window.** For any returned factor `1 - 7α² + δ` with `|δ| ≤ 1.5·10⁻⁵`,
`λ = 1/(4π c⁵ S_pack² (1 - 7α² + δ)²)` lies in `[2.3844, 2.3847]·10⁻⁴⁴`. -/
theorem lambda_range_robust (α δ : ℝ) (hα1 : 7.29e-3 ≤ α) (hα2 : α ≤ 7.30e-3)
    (hδ : |δ| ≤ 1.5e-5) :
    2.3844e-44 ≤
      1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2 + δ) ^ 2) ∧
    1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2 + δ) ^ 2)
      ≤ 2.3847e-44 := by
  have s1 : 1.17435 ≤ Real.log (1 + √5) ∧ Real.log (1 + √5) ≤ 1.17437 := by
    have h1 : 2.2360679 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : √5 ≤ 2.236068 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hφ : 0 < (1 + √5) / 2 := by linarith
    have hsplit : Real.log (1 + √5) = Real.log 2 + Real.log ((1 + √5) / 2) := by
      rw [← Real.log_mul (by norm_num) hφ.ne']; congr 1; ring
    have l2a := Real.log_two_gt_d9
    have l2b := Real.log_two_lt_d9
    have e1 : Real.exp 0.48121 ≤ (1 + √5) / 2 := by
      have := Real.exp_bound' (x := 0.48121) (by norm_num) (by norm_num) (n := 10) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have e2 : (1 + √5) / 2 ≤ Real.exp 0.48122 := by
      have := Real.sum_le_exp_of_nonneg (x := 0.48122) (by norm_num) 10
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have g1 : 0.48121 ≤ Real.log ((1 + √5) / 2) := (Real.le_log_iff_exp_le hφ).2 e1
    have g2 : Real.log ((1 + √5) / 2) ≤ 0.48122 := (Real.log_le_iff_le_exp hφ).2 e2
    rw [hsplit]
    constructor <;> linarith
  obtain ⟨s1, s2⟩ := s1
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  set S := Real.log (1 + √5)
  have hS0 : 0 < S := by linarith
  have ha1 : 0.99961197 ≤ 1 - 7 * α ^ 2 + δ := by nlinarith
  have ha2 : 1 - 7 * α ^ 2 + δ ≤ 0.999643 := by nlinarith
  have hS2a : 1.17435 ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) s1 2
  have hS2b : S ^ 2 ≤ 1.17437 ^ 2 := pow_le_pow_left₀ hS0.le s2 2
  have hA2a : 0.99961197 ^ 2 ≤ (1 - 7 * α ^ 2 + δ) ^ 2 := pow_le_pow_left₀ (by norm_num) ha1 2
  have hA2b : (1 - 7 * α ^ 2 + δ) ^ 2 ≤ 0.999643 ^ 2 := pow_le_pow_left₀ (by linarith) ha2 2
  set D := 4 * π * (299792458 : ℝ) ^ 5 * S ^ 2 * (1 - 7 * α ^ 2 + δ) ^ 2 with hD
  have hc5 : (0 : ℝ) < 299792458 ^ 5 := by positivity
  have hDlo : 4 * 3.141592 * (299792458 : ℝ) ^ 5 * 1.17435 ^ 2 * 0.99961197 ^ 2 ≤ D := by
    rw [hD]; gcongr
  have hDhi : D ≤ 4 * 3.141593 * (299792458 : ℝ) ^ 5 * 1.17437 ^ 2 * 0.999643 ^ 2 := by
    rw [hD]; gcongr
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDlo
  constructor
  · rw [le_div_iff₀ hD0]
    calc 2.3844e-44 * D ≤ 2.3844e-44 * (4 * 3.141593 * (299792458 : ℝ) ^ 5 * 1.17437 ^ 2 *
          0.999643 ^ 2) := by gcongr
      _ ≤ 1 := by norm_num
  · rw [div_le_iff₀ hD0]
    calc (1 : ℝ) ≤ 2.3847e-44 * (4 * 3.141592 * (299792458 : ℝ) ^ 5 * 1.17435 ^ 2 *
          0.99961197 ^ 2) := by norm_num
      _ ≤ 2.3847e-44 * D := by gcongr

end QEG.Gravity.Packing
