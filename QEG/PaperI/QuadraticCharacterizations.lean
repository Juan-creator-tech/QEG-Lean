module

public import QEG.PaperI.PairNeutrality

/-!
# Paper I, Supplement, «Characterizations of the quadratic regime on a definite locus»

* `isotropy_quadratic` (Prop. «Quadratic comparison from unmarked isotropy»): a continuous positive
  `m`-homogeneous comparison whose automorphisms act transitively on `{F = 1}` is `Q^{m/2}` for a
  positive-definite quadratic form `Q`.
* `return_plane_quadratic` (Lemma «A closed return on a plane makes the comparison quadratic
  there»): a nonzero generator of automorphisms of a positive two-homogeneous comparison on a plane
  makes it a positive-definite quadratic form.
* `planewise_pair_neutral` (Prop. «Pair neutrality from plane-wise reflexivity»): plane-wise
  reflexivity gives pair neutrality on the whole increment space, hence a quadratic representative.

The only cited input is `Cited.InvariantInnerProduct`: the automorphism group of a continuous
positive homogeneous function is a compact subgroup of `GL(V)` (it preserves the compact spanning
set `{F = 1}`), hence by Haar averaging conjugate into the orthogonal group.
-/

@[expose] public section

namespace QEG.PaperI.QuadChar

open Matrix

/-- **Invariant inner product for the automorphisms of a definite comparison** (compactness of
`Aut(F)` and Haar averaging; e.g. Knapp, *Lie Groups Beyond an Introduction*, Prop. 4.6). -/
def Cited.InvariantInnerProduct : Prop :=
  ∀ (n : ℕ) (F : (Fin n → ℝ) → ℝ) (m : ℝ), Continuous F → (∀ v, v ≠ 0 → 0 < F v) → 0 < m →
    (∀ c : ℝ, 0 < c → ∀ v, F (c • v) = c ^ m * F v) →
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧
      ∀ M : Matrix (Fin n) (Fin n) ℝ, IsUnit M.det → (∀ v, F (M *ᵥ v) = F v) →
        (T * M * T⁻¹)ᵀ * (T * M * T⁻¹) = 1

theorem dot_orth {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) (x : Fin n → ℝ) :
    (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = x ⬝ᵥ x := by
  have h1 : (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = (x ᵥ* Oᵀ) ⬝ᵥ (O *ᵥ x) := by rw [vecMul_transpose]
  rw [h1, ← dotProduct_mulVec, mulVec_mulVec, hO, one_mulVec]

theorem homog_zero {n : ℕ} (F : (Fin n → ℝ) → ℝ) (m : ℝ) (hm : 0 < m)
    (hhom : ∀ c : ℝ, 0 < c → ∀ v, F (c • v) = c ^ m * F v) : F 0 = 0 := by
  have h := hhom 2 two_pos 0
  rw [smul_zero] at h
  have h1 : (1 : ℝ) < 2 ^ m := Real.one_lt_rpow (by norm_num) hm
  have : (2 ^ m - 1) * F 0 = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (by linarith)

/-- **Proposition «Quadratic comparison from unmarked isotropy».** -/
theorem isotropy_quadratic (hII : Cited.InvariantInnerProduct) {n : ℕ} (hn : 0 < n)
    (F : (Fin n → ℝ) → ℝ) (m : ℝ) (hc : Continuous F) (hpos : ∀ v, v ≠ 0 → 0 < F v) (hm : 0 < m)
    (hhom : ∀ c : ℝ, 0 < c → ∀ v, F (c • v) = c ^ m * F v)
    (htrans : ∀ u v, F u = 1 → F v = 1 →
      ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det ∧ (∀ w, F (A *ᵥ w) = F w) ∧ A *ᵥ u = v) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ ∃ r2 : ℝ, 0 < r2 ∧
      ∀ v, F v = (((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) / r2) ^ (m / 2) := by
  have h0 := homog_zero F m hm hhom
  -- normalization onto the level set
  have hnorm : ∀ v, v ≠ 0 → F ((F v ^ (-1 / m)) • v) = 1 := by
    intro v hv
    have hFv := hpos v hv
    rw [hhom _ (Real.rpow_pos_of_pos hFv _), ← Real.rpow_mul hFv.le,
      show -1 / m * m = -1 by field_simp, Real.rpow_neg_one, inv_mul_cancel₀ hFv.ne']
  obtain ⟨T, hT, horth⟩ := hII n F m hc hpos hm hhom
  have hTinj : ∀ x, T *ᵥ x = 0 → x = 0 := fun x hx => by
    have := congrArg (fun y => T⁻¹ *ᵥ y) hx
    simpa [mulVec_mulVec, nonsing_inv_mul _ hT] using this
  let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h ⟨0, hn⟩
  set u0 := (F e ^ (-1 / m)) • e
  have hu0 : F u0 = 1 := hnorm e he
  have hu0ne : u0 ≠ 0 := fun h => by rw [h, h0] at hu0; exact zero_ne_one hu0
  set r2 := (T *ᵥ u0) ⬝ᵥ (T *ᵥ u0) with hr2d
  have hr2 : 0 < r2 := by
    have : T *ᵥ u0 ≠ 0 := fun h => hu0ne (hTinj _ h)
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (fun h => this (dotProduct_self_eq_zero.mp h.symm))
  refine ⟨T, hT, r2, hr2, fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, h0, mulVec_zero, dotProduct_zero, zero_div, Real.zero_rpow (by positivity)]
  have hFv := hpos v hv
  obtain ⟨A, hA, hAF, hAu⟩ := htrans u0 _ hu0 (hnorm v hv)
  set O := T * A * T⁻¹
  have hO := horth A hA hAF
  have hTA : T *ᵥ ((F v ^ (-1 / m)) • v) = O *ᵥ (T *ᵥ u0) := by
    rw [← hAu, mulVec_mulVec, mulVec_mulVec]
    congr 1
    show T * A = T * A * T⁻¹ * T
    rw [Matrix.mul_assoc (T * A), nonsing_inv_mul _ hT, Matrix.mul_one]
  have hdot : (F v ^ (-1 / m)) ^ 2 * ((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) = r2 := by
    have := congrArg (fun y => y ⬝ᵥ y) hTA
    rw [dot_orth O hO, ← hr2d, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at this
    rw [← this]; ring
  have hpow : (F v ^ (-1 / m)) ^ 2 = F v ^ (-2 / m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hFv.le]; congr 1; push_cast; ring
  have hD : (T *ᵥ v) ⬝ᵥ (T *ᵥ v) ≠ 0 := by
    intro h; rw [h, mul_zero] at hdot; exact hr2.ne' hdot.symm
  have hne : F v ^ (-2 / m) ≠ 0 := (Real.rpow_pos_of_pos hFv _).ne'
  have hinv' : F v ^ (2 / m) = (F v ^ (-2 / m))⁻¹ := by
    rw [show -2 / m = -(2 / m) by ring, Real.rpow_neg hFv.le, inv_inv]
  have hq : ((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) / r2 = F v ^ (2 / m) := by
    rw [hinv', ← hdot, hpow]
    field_simp
  rw [hq, ← Real.rpow_mul hFv.le, show 2 / m * (m / 2) = 1 by field_simp, Real.rpow_one]

/-- The quarter-turn. -/
def Jm : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem Jm_sq : Jm * Jm = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_two]

open scoped Matrix.Norms.Operator in
/-- **`exp(sJ) = cos s + sin s J`** for `J² = -1`. -/
theorem exp_smul_J (s : ℝ) :
    NormedSpace.exp (s • Jm) = Real.cos s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin s • Jm := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (s • Jm)]
  refine HasSum.tsum_eq ?_
  have hJ2 : ∀ k : ℕ, Jm ^ (2 * k) = ((-1 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro k
    rw [pow_mul, sq, Jm_sq, neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, neg_one_pow_eq_pow_mod_two]
  refine HasSum.even_add_odd ?_ ?_
  · convert (Real.hasSum_cos s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ) using 1
    funext k
    rw [smul_pow, hJ2, smul_smul, smul_smul]
    congr 1; push_cast; ring
  · convert (Real.hasSum_sin s).smul_const Jm using 1
    funext k
    rw [smul_pow, pow_succ Jm, hJ2, smul_mul_assoc, Matrix.one_mul, smul_smul, smul_smul]
    congr 1; push_cast; ring

open scoped Matrix.Norms.Operator in
/-- A matrix whose exponentials are all orthogonal is skew. -/
theorem skew_of_orth (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ t : ℝ, (NormedSpace.exp (t • B))ᵀ * NormedSpace.exp (t • B) = 1) : Bᵀ = -B := by
  have heq : ∀ t : ℝ, NormedSpace.exp (t • Bᵀ) = NormedSpace.exp (t • -B) := by
    intro t
    rw [← transpose_smul, Matrix.exp_transpose, smul_neg, Matrix.exp_neg]
    exact (Matrix.inv_eq_left_inv (h t)).symm
  have d1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Bᵀ 0
  have d2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-B) 0
  have d1' := d1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (heq t).symm)
  have := d1'.unique d2
  simpa using this

/-- Rotations act transitively on the circles: every nonzero `w` is `|w| R(φ) e₀`. -/
theorem polar_form (w : Fin 2 → ℝ) (hw : w ≠ 0) :
    ∃ φ r : ℝ, 0 < r ∧ r ^ 2 = w ⬝ᵥ w ∧
      w = r • ((Real.cos φ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin φ • Jm) *ᵥ Pi.single 0 1) := by
  set z : ℂ := ⟨w 0, w 1⟩
  have hz : z ≠ 0 := by
    intro h
    apply hw
    have h0 : w 0 = 0 := by simpa [z] using congrArg Complex.re h
    have h1 : w 1 = 0 := by simpa [z] using congrArg Complex.im h
    funext i; fin_cases i <;> simp [h0, h1]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr' : ‖z‖ ≠ 0 := hr.ne'
  have hre : z.re = w 0 := rfl
  have him : z.im = w 1 := rfl
  refine ⟨Complex.arg z, ‖z‖, hr, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    simp [dotProduct, Fin.sum_univ_two]
  · have hc := Complex.cos_arg hz
    have hs := Complex.sin_arg z
    funext i
    fin_cases i
    · simp [Jm, mulVec, dotProduct, Fin.sum_univ_two, hc, hre]
      field_simp
    · simp [Jm, mulVec, dotProduct, Fin.sum_univ_two, hs, him]
      field_simp

/-- **Lemma «A closed return on a plane makes the comparison quadratic there».** -/
theorem return_plane_quadratic (hII : Cited.InvariantInnerProduct) (F : (Fin 2 → ℝ) → ℝ)
    (hc : Continuous F) (hpos : ∀ v, v ≠ 0 → 0 < F v)
    (hhom : ∀ c : ℝ, 0 < c → ∀ v, F (c • v) = c ^ 2 * F v)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ≠ 0)
    (hinv : ∀ (t : ℝ) v, F (NormedSpace.exp (t • A) *ᵥ v) = F v) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℝ, IsUnit T.det ∧ ∃ c : ℝ, 0 < c ∧
      ∀ v, F v = c * ((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) := by
  have hhom' : ∀ c : ℝ, 0 < c → ∀ v, F (c • v) = c ^ (2 : ℝ) * F v := fun c hc v => by
    rw [Real.rpow_two]; exact hhom c hc v
  have h0 := homog_zero F 2 two_pos hhom'
  obtain ⟨T, hT, horth⟩ := hII 2 F 2 hc hpos two_pos hhom'
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix (Fin 2) (Fin 2) ℝ, A' = T * A * T⁻¹ := ⟨_, rfl⟩
  have hconj : ∀ t : ℝ, NormedSpace.exp (t • A') = T * NormedSpace.exp (t • A) * T⁻¹ := by
    intro t
    rw [← Matrix.exp_conj T (t • A) ((Matrix.isUnit_iff_isUnit_det T).mpr hT), hA']
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have horth' : ∀ t : ℝ, (NormedSpace.exp (t • A'))ᵀ * NormedSpace.exp (t • A') = 1 := by
    intro t
    rw [hconj]
    exact horth _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)) (hinv t)
  have hskew := skew_of_orth A' horth'
  have hA'J : A' = A' 1 0 • Jm := by
    have e := fun i j => congrFun (congrFun hskew i) j
    have e00 := e 0 0; have e11 := e 1 1; have e01 := e 0 1
    simp at e00 e11 e01
    ext i j; fin_cases i <;> fin_cases j <;> simp [Jm] <;> linarith
  obtain ⟨ω, hωd⟩ : ∃ ω, ω = A' 1 0 := ⟨_, rfl⟩
  rw [← hωd] at hA'J
  have hω : ω ≠ 0 := by
    intro h
    apply hA
    have hA'0 : A' = 0 := by rw [hA'J, h, zero_smul]
    have : A = T⁻¹ * A' * T := by
      rw [hA', ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hT, Matrix.one_mul,
        Matrix.mul_assoc, nonsing_inv_mul _ hT, Matrix.mul_one]
    rw [this, hA'0, Matrix.mul_zero, Matrix.zero_mul]
  -- the transported comparison is rotation invariant
  obtain ⟨F', hF'⟩ : ∃ F' : (Fin 2 → ℝ) → ℝ, ∀ w, F' w = F (T⁻¹ *ᵥ w) := ⟨_, fun _ => rfl⟩
  have hrot : ∀ θ w, F' ((Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • Jm) *ᵥ w) =
      F' w := by
    intro θ w
    have he : NormedSpace.exp ((θ / ω) • A') =
        Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • Jm := by
      rw [hA'J, smul_smul, div_mul_cancel₀ θ hω, exp_smul_J]
    rw [← he, hconj, hF', hF', mulVec_mulVec,
      show T⁻¹ * (T * NormedSpace.exp ((θ / ω) • A) * T⁻¹) =
        NormedSpace.exp ((θ / ω) • A) * T⁻¹ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hT, Matrix.one_mul],
      ← mulVec_mulVec, hinv]
  have he0 : (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  have hcpos : 0 < F' (Pi.single 0 1) := by
    rw [hF']
    apply hpos
    intro h
    apply he0
    have := congrArg (fun y => T *ᵥ y) h
    rwa [mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec, mulVec_zero] at this
  have hF'hom : ∀ c' : ℝ, 0 < c' → ∀ w, F' (c' • w) = c' ^ 2 * F' w := fun c' hc' w => by
    rw [hF', hF', mulVec_smul]; exact hhom c' hc' _
  refine ⟨T, hT, F' (Pi.single 0 1), hcpos, fun v => ?_⟩
  have hv' : F v = F' (T *ᵥ v) := by
    rw [hF', mulVec_mulVec, nonsing_inv_mul _ hT, one_mulVec]
  rw [hv']
  obtain ⟨w, hw⟩ : ∃ w, w = T *ᵥ v := ⟨_, rfl⟩
  rw [← hw]
  by_cases hw0 : w = 0
  · rw [hw0, hF', mulVec_zero, h0, dotProduct_zero, mul_zero]
  obtain ⟨φ, r, hr, hr2, hwr⟩ := polar_form w hw0
  calc F' w = F' (r • ((Real.cos φ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin φ • Jm) *ᵥ
        Pi.single 0 1)) := congrArg F' hwr
    _ = r ^ 2 * F' (Pi.single 0 1) := by rw [hF'hom r hr, hrot]
    _ = F' (Pi.single 0 1) * (w ⬝ᵥ w) := by rw [hr2]; ring

/-- **Proposition «Pair neutrality from plane-wise reflexivity».** If every pair lies in a plane
on which some nonzero generator produces automorphisms of `F`, then `F` satisfies pair neutrality
on the whole space, hence is a quadratic form. -/
theorem planewise_pair_neutral (hII : Cited.InvariantInnerProduct) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : V → ℝ) (hc : Continuous F)
    (hpos : ∀ v, v ≠ 0 → 0 < F v) (hhom : ∀ c : ℝ, 0 < c → ∀ v, F (c • v) = c ^ 2 * F v)
    (hplane : ∀ u v : V, ∃ ι : (Fin 2 → ℝ) →L[ℝ] V, Function.Injective ι ∧
      (∃ a b, ι a = u ∧ ι b = v) ∧ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A ≠ 0 ∧
        ∀ (t : ℝ) x, F (ι (NormedSpace.exp (t • A) *ᵥ x)) = F (ι x)) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v := by
  have h0 : F 0 = 0 := by
    have h := hhom 2 two_pos 0
    rw [smul_zero] at h; linarith
  have hP : ∀ u v, F (u + v) + F (u - v) = 2 * F u + 2 * F v := by
    intro u v
    obtain ⟨ι, hι, ⟨a, b, rfl, rfl⟩, A, hA, hinv⟩ := hplane u v
    obtain ⟨T, -, c, -, hq⟩ := return_plane_quadratic hII (F ∘ ι) (hc.comp ι.continuous)
      (fun x hx => hpos _ (fun h => hx (hι (by rw [h, map_zero]))))
      (fun c hc x => by simp only [Function.comp, map_smul]; exact hhom c hc _) A hA hinv
    have e1 : F (ι a + ι b) = (F ∘ ι) (a + b) := by simp
    have e2 : F (ι a - ι b) = (F ∘ ι) (a - b) := by simp
    have e3 : F (ι a) = (F ∘ ι) a := rfl
    have e4 : F (ι b) = (F ∘ ι) b := rfl
    rw [e1, e2, e3, e4, hq, hq, hq, hq]
    simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
      dotProduct_sub, dotProduct_comm (T *ᵥ b) (T *ᵥ a)]
    ring
  obtain ⟨B, -, hsymm, hFB, -⟩ := QEG.PaperI.Pair.pair_neutral_quadratic F hc h0 hP
  exact ⟨B, hsymm, hFB⟩

end QEG.PaperI.QuadChar
