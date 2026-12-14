module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Theorem 7.3: the commutant of `SO(n)` on traceless symmetric matrices

The last standard axiom of the formalization, derived. For `n ≥ 3`, a linear map on
matrices that preserves the traceless symmetric ones and commutes with conjugation by
every rotation acts on them as a real scalar. Only three families of rotations are used,
each written as `1 + U M Uᵀ` with `U` the two coordinate columns of a plane:

* the reflection of two axes (`c = -1`, `s = 0`);
* the quarter-turn of a plane (`c = 0`, `s = 1`);
* the rotation with `c = 3/5`, `s = 4/5`.

Their determinant is `c² + s² = 1` by `det(1 + U M Uᵀ) = det(1 + M)`.
-/

namespace QEG.Commutant

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate vector `e x`. -/
def e (x : ι) : ι → ℝ := Pi.single x 1

/-- The two coordinate columns of the plane `(a, b)`. -/
def U (a b : ι) : Matrix ι (Fin 2) ℝ := fun i => ![if i = a then 1 else 0, if i = b then 1 else 0]

/-- The plane block of a rotation minus the identity. -/
def Mr (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c - 1, -s; s, c - 1]

/-- The rotation of the plane `(a, b)`: `e a ↦ c e a + s e b`, `e b ↦ -s e a + c e b`. -/
def rot (a b : ι) (c s : ℝ) : Matrix ι ι ℝ := 1 + U a b * (Mr c s * (U a b)ᵀ)

theorem rot_apply (a b : ι) (c s : ℝ) (i x : ι) :
    rot a b c s i x = (if i = x then 1 else 0) +
      (c - 1) * ((if i = a then 1 else 0) * (if x = a then 1 else 0) +
        (if i = b then 1 else 0) * (if x = b then 1 else 0)) +
      s * ((if i = b then 1 else 0) * (if x = a then 1 else 0) -
        (if i = a then 1 else 0) * (if x = b then 1 else 0)) := by
  simp only [rot, U, Mr, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  ring

theorem UtU {a b : ι} (hab : a ≠ b) : (U a b)ᵀ * U a b = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [U, Matrix.mul_apply, Matrix.transpose_apply, hab, Ne.symm hab, ite_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq]

theorem det_rot {a b : ι} (hab : a ≠ b) (c s : ℝ) : (rot a b c s).det = c ^ 2 + s ^ 2 := by
  rw [rot, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, UtU hab, Matrix.mul_one,
    Matrix.det_fin_two]
  simp [Mr]; ring

theorem rot_transpose (a b : ι) (c s : ℝ) :
    (rot a b c s)ᵀ = 1 + U a b * ((Mr c s)ᵀ * (U a b)ᵀ) := by
  simp [rot, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]

theorem rot_orth {a b : ι} (hab : a ≠ b) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rot a b c s * (rot a b c s)ᵀ = 1 := by
  have hT : (Mr c s)ᵀ = !![c - 1, s; -s, c - 1] := by
    ext p q; fin_cases p <;> fin_cases q <;> rfl
  have key : Mr c s + (Mr c s)ᵀ + Mr c s * (Mr c s)ᵀ = 0 := by
    rw [hT]
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [Mr, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hcs]
  rw [rot_transpose]
  set A := Mr c s
  set V := U a b
  have h1 : (1 + V * (A * Vᵀ)) * (1 + V * (Aᵀ * Vᵀ)) =
      1 + V * ((A + Aᵀ + A * (Vᵀ * V) * Aᵀ) * Vᵀ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  show (1 + V * (A * Vᵀ)) * (1 + V * (Aᵀ * Vᵀ)) = 1
  rw [h1, UtU hab, Matrix.mul_one, key, Matrix.zero_mul, Matrix.mul_zero, add_zero]

theorem rot_mem {a b : ι} (hab : a ≠ b) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rot a b c s ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rot_orth hab hcs, by rw [det_rot hab, hcs]⟩

/-! ## Action on rank-one matrices -/

theorem conj_vecMulVec (R : Matrix ι ι ℝ) (v w : ι → ℝ) :
    R * vecMulVec v w * Rᵀ = vecMulVec (R *ᵥ v) (R *ᵥ w) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem mulVec_e (R : Matrix ι ι ℝ) (x : ι) : R *ᵥ e x = fun i => R i x := by
  funext i
  simp [e, mulVec, dotProduct, Pi.single_apply]

theorem rot_e_a {a b : ι} (hab : a ≠ b) (c s : ℝ) : rot a b c s *ᵥ e a = c • e a + s • e b := by
  rw [mulVec_e]; funext i
  simp only [rot_apply, e, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hab, Ne.symm hab]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp_all

theorem rot_e_b {a b : ι} (hab : a ≠ b) (c s : ℝ) : rot a b c s *ᵥ e b = (-s) • e a + c • e b := by
  rw [mulVec_e]; funext i
  simp only [rot_apply, e, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hab, Ne.symm hab]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp_all

theorem rot_e_other {a b x : ι} (hxa : x ≠ a) (hxb : x ≠ b) (c s : ℝ) : rot a b c s *ᵥ e x = e x := by
  rw [mulVec_e]; funext i
  simp only [rot_apply, e, Pi.single_apply, hxa, hxb, if_false, mul_zero, sub_zero, add_zero]

/-- The off-diagonal unit `S i j = e_i e_jᵀ + e_j e_iᵀ`. -/
def S (i j : ι) : Matrix ι ι ℝ := vecMulVec (e i) (e j) + vecMulVec (e j) (e i)

/-- The diagonal difference `D i j = e_i e_iᵀ - e_j e_jᵀ`. -/
def D (i j : ι) : Matrix ι ι ℝ := vecMulVec (e i) (e i) - vecMulVec (e j) (e j)

theorem S_apply (i j p q : ι) : S i j p q =
    (if p = i then 1 else 0) * (if q = j then 1 else 0) + (if p = j then 1 else 0) * (if q = i then 1 else 0) := by
  simp [S, vecMulVec_apply, e, Pi.single_apply]

theorem S_symm (i j : ι) : (S i j)ᵀ = S i j := by
  ext p q; simp only [Matrix.transpose_apply, S_apply]; ring

theorem S_trace {i j : ι} (hij : i ≠ j) : (S i j).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, S_apply]
  rw [Finset.sum_eq_zero]; intro p _
  by_cases h1 : p = i <;> by_cases h2 : p = j <;> simp_all

theorem S_comm (i j : ι) : S j i = S i j := by simp [S, add_comm]

theorem D_symm (i j : ι) : (D i j)ᵀ = D i j := by
  ext p q; simp [D, vecMulVec_apply, e, Pi.single_apply]; split_ifs <;> simp_all

theorem D_trace (i j : ι) : (D i j).trace = 0 := by
  simp [D, Matrix.trace, Matrix.diag, vecMulVec_apply, e, Pi.single_apply, Finset.sum_ite_eq']

/-! ## Conjugations used -/

theorem conj_flip_i {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rot i k (-1) 0 * S i j * (rot i k (-1) 0)ᵀ = -S i j := by
  rw [S, Matrix.mul_add, Matrix.add_mul, conj_vecMulVec, conj_vecMulVec, rot_e_a hik,
    rot_e_other hij.symm hjk]
  simp only [zero_smul, add_zero, neg_one_smul, neg_vecMulVec, vecMulVec_neg, S, neg_add]

theorem conj_flip_j {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rot j k (-1) 0 * S i j * (rot j k (-1) 0)ᵀ = -S i j := by
  rw [S, Matrix.mul_add, Matrix.add_mul, conj_vecMulVec, conj_vecMulVec, rot_e_a hjk,
    rot_e_other hij hik]
  simp only [zero_smul, add_zero, neg_one_smul, neg_vecMulVec, vecMulVec_neg, S, neg_add]

theorem conj_quarter_move {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rot j k 0 1 * S i j * (rot j k 0 1)ᵀ = S i k := by
  rw [S, Matrix.mul_add, Matrix.add_mul, conj_vecMulVec, conj_vecMulVec, rot_e_a hjk,
    rot_e_other hij hik]
  simp only [zero_smul, zero_add, one_smul, S]

theorem conj_mix {i j : ι} (hij : i ≠ j) (c s : ℝ) :
    rot i j c s * S i j * (rot i j c s)ᵀ = (c ^ 2 - s ^ 2) • S i j - (2 * c * s) • D i j := by
  rw [S, Matrix.mul_add, Matrix.add_mul, conj_vecMulVec, conj_vecMulVec, rot_e_a hij, rot_e_b hij]
  simp only [add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul, S, D, smul_smul]
  module

/-- Entries of a conjugation by the reflection of two axes. -/
theorem flip_entry {x y : ι} (hxy : x ≠ y) (M : Matrix ι ι ℝ) (p q : ι) :
    (rot x y (-1) 0 * M * (rot x y (-1) 0)ᵀ) p q =
      (if p = x ∨ p = y then -1 else 1) * M p q * (if q = x ∨ q = y then -1 else 1) := by
  have hd : rot x y (-1) 0 = diagonal (fun r => if r = x ∨ r = y then -1 else 1) := by
    ext i r
    rw [rot_apply, diagonal_apply]
    by_cases h1 : i = r
    · subst h1; by_cases h2 : i = x <;> by_cases h3 : i = y <;> simp_all
    · by_cases h2 : i = x <;> by_cases h3 : i = y <;> by_cases h4 : r = x <;>
        by_cases h5 : r = y <;> simp_all
  rw [hd, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The entry `(p, q)` of a conjugation by the quarter-turn of the plane `(p, q)`. -/
theorem quarter_entry {p q : ι} (hpq : p ≠ q) (M : Matrix ι ι ℝ) :
    (rot p q 0 1 * M * (rot p q 0 1)ᵀ) p q = -M q p := by
  have hp : ∀ r, rot p q 0 1 p r = -(if r = q then 1 else 0) := by
    intro r; rw [rot_apply]
    by_cases h1 : r = p <;> by_cases h2 : r = q <;> simp_all [eq_comm]
  have hq : ∀ r, rot p q 0 1 q r = if r = p then 1 else 0 := by
    intro r; rw [rot_apply]
    by_cases h1 : r = p <;> by_cases h2 : r = q <;> simp_all [eq_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hp, hq]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

theorem conj_fix {i j x y : ι} (hxy : x ≠ y) (hix : i ≠ x) (hiy : i ≠ y) (hjx : j ≠ x)
    (hjy : j ≠ y) (c s : ℝ) : rot x y c s * S i j * (rot x y c s)ᵀ = S i j := by
  rw [S, Matrix.mul_add, Matrix.add_mul, conj_vecMulVec, conj_vecMulVec, rot_e_other hix hiy,
    rot_e_other hjx hjy]

/-! ## The commutant -/

section Main

variable {T : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ}

theorem sign_sq (P : Prop) [Decidable P] : (if P then (-1 : ℝ) else 1) * (if P then -1 else 1) = 1 := by
  split_ifs <;> norm_num

/-- `T (S i j)` is a multiple of `S i j`. -/
theorem T_S_line (h3 : 3 ≤ Fintype.card ι)
    (hpres : ∀ h : Matrix ι ι ℝ, hᵀ = h → h.trace = 0 → (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup ι ℝ, ∀ h : Matrix ι ι ℝ, hᵀ = h → h.trace = 0 →
      T (R * h * Rᵀ) = R * T h * Rᵀ) {i j : ι} (hij : i ≠ j) :
    T (S i j) = T (S i j) i j • S i j := by
  set M := T (S i j) with hM
  have hsymM : ∀ p q, M p q = M q p := by
    intro p q
    have := congrFun (congrFun (hpres _ (S_symm i j) (S_trace hij)).1 q) p
    simpa [Matrix.transpose_apply] using this
  have hcs1 : (-1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have hcs2 : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  -- reflections through `i` and `x`, `j` and `x`
  have hfi : ∀ x, x ≠ i → x ≠ j → rot i x (-1) 0 * M * (rot i x (-1) 0)ᵀ = -M := by
    intro x hxi hxj
    have := hcomm _ (rot_mem (Ne.symm hxi) hcs1) _ (S_symm i j) (S_trace hij)
    rw [conj_flip_i hij (Ne.symm hxi) (Ne.symm hxj), map_neg] at this
    rw [← this]
  have hfj : ∀ x, x ≠ i → x ≠ j → rot j x (-1) 0 * M * (rot j x (-1) 0)ᵀ = -M := by
    intro x hxi hxj
    have := hcomm _ (rot_mem (Ne.symm hxj) hcs1) _ (S_symm i j) (S_trace hij)
    rw [conj_flip_j hij (Ne.symm hxi) (Ne.symm hxj), map_neg] at this
    rw [← this]
  have hq : ∀ x y, x ≠ y → x ≠ i → x ≠ j → y ≠ i → y ≠ j →
      rot x y 0 1 * M * (rot x y 0 1)ᵀ = M := by
    intro x y hxy hxi hxj hyi hyj
    have := hcomm _ (rot_mem hxy hcs2) _ (S_symm i j) (S_trace hij)
    rw [conj_fix hxy (Ne.symm hxi) (Ne.symm hyi) (Ne.symm hxj) (Ne.symm hyj)] at this
    rw [← this]
  -- an index outside `{i, j}`
  obtain ⟨k, hki, hkj⟩ : ∃ k : ι, k ≠ i ∧ k ≠ j := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset ι) ⊆ {i, j} := by
      intro x _; by_cases hx : x = i
      · simp [hx]
      · simp [hno x hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    have h2 := Finset.card_le_two (a := i) (b := j)
    omega
  -- entries vanish off `{i, j}`
  have hkill : ∀ x y, x ≠ y → (∀ p q, (rot x y (-1) 0 * M * (rot x y (-1) 0)ᵀ) p q = -M p q) →
      ∀ p q, (if p = x ∨ p = y then (-1 : ℝ) else 1) * (if q = x ∨ q = y then -1 else 1) = 1 →
      M p q = 0 := by
    intro x y hxy h p q hpq
    have := h p q
    rw [flip_entry hxy] at this
    have e : (if p = x ∨ p = y then (-1 : ℝ) else 1) * M p q * (if q = x ∨ q = y then -1 else 1) =
        M p q := by
      rw [mul_comm _ (M p q), mul_assoc, hpq, mul_one]
    linarith
  have hfi' : ∀ x, x ≠ i → x ≠ j → ∀ p q, (rot i x (-1) 0 * M * (rot i x (-1) 0)ᵀ) p q = -M p q :=
    fun x hxi hxj p q => by rw [hfi x hxi hxj]; rfl
  have hfj' : ∀ x, x ≠ i → x ≠ j → ∀ p q, (rot j x (-1) 0 * M * (rot j x (-1) 0)ᵀ) p q = -M p q :=
    fun x hxi hxj p q => by rw [hfj x hxi hxj]; rfl
  ext p q
  rw [Matrix.smul_apply, S_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    have : M p p = 0 := hkill i k (Ne.symm hki) (hfi' k hki hkj) p p (by
      rw [sign_sq])
    rw [this]
    by_cases h1 : p = i <;> by_cases h2 : p = j <;> simp_all
  · by_cases hpi : p = i
    · subst hpi
      by_cases hqj : q = j
      · subst hqj; simp [hij]
      · have hqi : q ≠ p := Ne.symm hpq
        have : M p q = 0 := hkill p q hpq (hfi' q hqi hqj) p q (by simp)
        rw [this]; simp [hqj, hqi]
    · by_cases hpj : p = j
      · subst hpj
        by_cases hqi : q = i
        · subst hqi; rw [hsymM]; simp [hij]
        · have hqj : q ≠ p := Ne.symm hpq
          have : M p q = 0 := hkill p q hpq (hfj' q hqi hqj) p q (by simp)
          rw [this]; simp [hqj, hqi, hpi]
      · by_cases hqi : q = i
        · subst hqi
          have : M p q = 0 := hkill q p (Ne.symm hpq) (hfi' p hpi hpj) p q (by simp)
          rw [this]; simp [hpi, hpj]
        · by_cases hqj : q = j
          · subst hqj
            have : M p q = 0 := hkill q p (Ne.symm hpq) (hfj' p hpi hpj) p q (by simp)
            rw [this]; simp [hpi, hpj]
          · have h := congrFun (congrFun (hq p q hpq hpi hpj hqi hqj) p) q
            rw [quarter_entry hpq, hsymM q p] at h
            have : M p q = 0 := by linarith
            rw [this]; simp [hpi, hpj]

end Main

section Main2

theorem sum_delta (f : ι → ι → ℝ) (a b : ι) :
    ∑ p, ∑ q, f p q * ((if a = p then (1 : ℝ) else 0) * (if b = q then 1 else 0)) = f a b := by
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

variable {T : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ}

/-- **The commutant of `SO(n)` on traceless symmetric matrices, `n ≥ 3`.** -/
theorem commutant (h3 : 3 ≤ Fintype.card ι)
    (hpres : ∀ h : Matrix ι ι ℝ, hᵀ = h → h.trace = 0 → (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup ι ℝ, ∀ h : Matrix ι ι ℝ, hᵀ = h → h.trace = 0 →
      T (R * h * Rᵀ) = R * T h * Rᵀ) :
    ∃ c : ℝ, ∀ h : Matrix ι ι ℝ, hᵀ = h → h.trace = 0 → T h = c • h := by
  -- the coefficient on each line
  set lam : ι → ι → ℝ := fun i j => T (S i j) i j with hlam
  have hline : ∀ i j, i ≠ j → T (S i j) = lam i j • S i j := fun i j hij =>
    T_S_line h3 hpres hcomm hij
  have hSij : ∀ i j : ι, i ≠ j → S i j i j = 1 := by
    intro i j hij; rw [S_apply]; simp [hij]
  have hsym : ∀ i j, lam i j = lam j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    have e := congrFun (congrFun (hline i j hij) j) i
    rw [Matrix.smul_apply, S_apply] at e
    simp only [hij, Ne.symm hij, if_true, if_false, mul_zero, zero_add, mul_one, smul_eq_mul] at e
    show lam i j = T (S j i) j i
    rw [S_comm i j, e]
  have hcs2 : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  have hstep : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → lam i j = lam i k := by
    intro i j k hij hik hjk
    have h := hcomm _ (rot_mem hjk hcs2) _ (S_symm i j) (S_trace hij)
    rw [conj_quarter_move hij hik hjk, hline i j hij, Matrix.mul_smul, Matrix.smul_mul,
      conj_quarter_move hij hik hjk, hline i k hik] at h
    have e := congrFun (congrFun h i) k
    simp only [Matrix.smul_apply, hSij i k hik, smul_eq_mul, mul_one] at e
    exact e.symm
  -- a base pair
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b : ι, a ≠ b := by
    by_contra hno; push Not at hno
    have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr hno
    omega
  have hpair : ∀ a b c d, a ≠ b → c ≠ d → lam a b = lam c d := by
    intro a b c d hab hcd
    by_cases hda : d = a
    · subst hda
      have : lam d b = lam d c := by
        by_cases hcb : c = b
        · rw [hcb]
        · exact hstep d b c hab (Ne.symm hcd) (Ne.symm hcb)
      rw [this, hsym]
    · have e1 : lam a b = lam a d := by
        by_cases hdb : d = b
        · rw [hdb]
        · exact hstep a b d hab (Ne.symm hda) (Ne.symm hdb)
      have e2 : lam d a = lam d c := by
        by_cases hca : c = a
        · rw [hca]
        · exact hstep d a c hda (Ne.symm hcd) (Ne.symm hca)
      rw [e1, hsym a d, e2, hsym]
  set c := lam a₀ b₀
  have hS : ∀ i j, i ≠ j → T (S i j) = c • S i j := fun i j hij => by
    rw [hline i j hij, hpair i j a₀ b₀ hij hab₀]
  -- diagonal differences
  have hD : ∀ i j, T (D i j) = c • D i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [D]
    have hcs : (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num
    have h := hcomm _ (rot_mem hij hcs) _ (S_symm i j) (S_trace hij)
    rw [conj_mix hij, map_sub, map_smul, map_smul, hS i j hij, Matrix.mul_smul, Matrix.smul_mul,
      conj_mix hij] at h
    set α : ℝ := (3 / 5) ^ 2 - (4 / 5) ^ 2
    set β : ℝ := 2 * (3 / 5) * (4 / 5)
    have h' : α • (c • S i j) - β • T (D i j) = α • (c • S i j) - β • (c • D i j) := by
      rw [h, smul_sub, smul_comm c α, smul_comm c β]
    have h2 : β • T (D i j) = β • (c • D i j) := sub_right_injective h'
    exact smul_right_injective _ (show β ≠ 0 by norm_num [β]) h2
  -- decomposition of a traceless symmetric matrix
  refine ⟨c, fun h hs ht => ?_⟩
  have hsymh : ∀ p q, h p q = h q p := by
    intro p q; have := congrFun (congrFun hs q) p; simpa [Matrix.transpose_apply] using this
  have htr : ∑ p, h p p = 0 := by simpa [Matrix.trace, Matrix.diag] using ht
  have hall : h = ∑ p, ∑ q, (h p q / 2) • S p q := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, S_apply, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ p, ∑ q, h p q / 2 * ((if a = p then (1 : ℝ) else 0) * (if b = q then 1 else 0)) =
        h a b / 2 := sum_delta (fun p q => h p q / 2) a b
    have h2 : ∑ p, ∑ q, h p q / 2 * ((if a = q then (1 : ℝ) else 0) * (if b = p then 1 else 0)) =
        h b a / 2 := by
      rw [Finset.sum_comm]
      have := sum_delta (fun q p => h p q / 2) a b
      simpa [mul_comm (if a = _ then (1 : ℝ) else 0)] using this
    rw [h1, h2, hsymh b a]; ring
  set A : Matrix ι ι ℝ := ∑ p, ∑ q, if p = q then 0 else (h p q / 2) • S p q
  set B : Matrix ι ι ℝ := ∑ p, (h p p / 2) • S p p
  have hAB : h = A + B := by
    rw [hall, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    have : ∀ q, (h p q / 2) • S p q = (if p = q then (h p q / 2) • S p q else 0) +
        (if p = q then 0 else (h p q / 2) • S p q) := by
      intro q; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun q _ => this q), Finset.sum_add_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _), add_comm]
  have hB : B = ∑ p, h p p • D p a₀ := by
    ext a b
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, S_apply, D, Matrix.sub_apply,
      vecMulVec_apply, e, Pi.single_apply]
    have e1 : ∀ p, h p p / 2 * ((if a = p then 1 else 0) * (if b = p then 1 else 0) +
        (if a = p then 1 else 0) * (if b = p then 1 else 0)) =
        if a = p ∧ b = p then h p p else 0 := by
      intro p; by_cases h1 : a = p <;> by_cases h2 : b = p <;> simp [h1, h2] <;> ring
    have e2 : ∀ p, h p p * ((if a = p then 1 else 0) * (if b = p then 1 else 0) -
        (if a = a₀ then 1 else 0) * (if b = a₀ then 1 else 0)) =
        (if a = p ∧ b = p then h p p else 0) -
          ((if a = a₀ then 1 else 0) * (if b = a₀ then 1 else 0)) * h p p := by
      intro p
      have : (if a = p ∧ b = p then h p p else 0) =
          h p p * ((if a = p then 1 else 0) * (if b = p then 1 else 0)) := by
        by_cases h1 : a = p <;> by_cases h2 : b = p <;> simp [h1, h2]
      rw [this]; ring
    simp only [e1, e2, Finset.sum_sub_distrib, ← Finset.mul_sum, htr, mul_zero, sub_zero]
  have hTA : T A = c • A := by
    simp only [A, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    split_ifs with hpq
    · simp
    · rw [map_smul, hS p q hpq, smul_comm]
  have hTB : T B = c • B := by
    rw [hB, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [map_smul, hD, smul_comm]
  rw [hAB, map_add, hTA, hTB, smul_add]

end Main2

end QEG.Commutant
