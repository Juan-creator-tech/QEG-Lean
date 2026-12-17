module

public import Mathlib

/-!
# Paper III, development piece: moments of the isotropic direction measure on `S²`

An isotropic direction measure is a probability measure `μ` on `ℝ³` carried by the unit sphere
and invariant under every orthogonal matrix. Its moments are derived from three invariances:

* the reflections `nₖ ↦ -nₖ` kill every monomial with an odd exponent (`odd_moment`);
* the coordinate permutations make the moments symmetric (`perm_moment`);
* the rotation by `π/4` in a coordinate plane gives `⟨n₁⁴⟩ = 3⟨n₁²n₂²⟩` (`rotation_relation`),
  and `Σnᵢ² = 1` closes `⟨nᵢ²⟩ = 1/3`, `⟨n₁⁴⟩ = 1/5`, `⟨n₁²n₂²⟩ = 1/15`.

Consequences (`second_moment_tensor`, `fourth_moment_tensor`):
`⟨nₐn_b⟩ = δₐ_b/3` and `⟨nₐn_bn_cn_d⟩ = (δₐ_bδ_cd + δₐ_cδ_bd + δₐ_dδ_bc)/15`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QEG.PaperIII

/-- An isotropic direction measure on `ℝ³`. -/
structure IsotropicDirections (μ : Measure (Fin 3 → ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  sphere : ∀ᵐ n ∂μ, ∑ i, n i ^ 2 = 1
  invariant : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * A = 1 → μ.map (fun n => A *ᵥ n) = μ

/-- Monomial with exponent vector `e`. -/
def mono (e : Fin 3 → ℕ) (n : Fin 3 → ℝ) : ℝ := ∏ i, n i ^ e i

/-- The moment `⟨∏ nᵢ^{eᵢ}⟩`. -/
noncomputable def moment (μ : Measure (Fin 3 → ℝ)) (e : Fin 3 → ℕ) : ℝ := ∫ n, mono e n ∂μ

variable {μ : Measure (Fin 3 → ℝ)}

theorem mono_continuous (e : Fin 3 → ℕ) : Continuous (mono e) := by
  unfold mono; fun_prop

theorem coord_bound (hμ : IsotropicDirections μ) (i : Fin 3) : ∀ᵐ n ∂μ, |n i| ≤ 1 := by
  filter_upwards [hμ.sphere] with n hn
  have : n i ^ 2 ≤ 1 := by
    rw [← hn]
    exact Finset.single_le_sum (f := fun j => n j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact (sq_le_one_iff_abs_le_one _).mp this

theorem mono_integrable (hμ : IsotropicDirections μ) (e : Fin 3 → ℕ) :
    Integrable (mono e) μ := by
  have := hμ.prob
  refine Integrable.of_bound (mono_continuous e).aestronglyMeasurable 1 ?_
  filter_upwards [coord_bound hμ 0, coord_bound hμ 1, coord_bound hμ 2] with n h0 h1 h2
  have hb : ∀ i, |n i| ≤ 1 := by intro i; fin_cases i <;> assumption
  rw [Real.norm_eq_abs, mono, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
    (fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb i))

theorem integral_invariant (hμ : IsotropicDirections μ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : Aᵀ * A = 1) (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    ∫ n, f (A *ᵥ n) ∂μ = ∫ n, f n ∂μ := by
  have hg : Continuous fun n : Fin 3 → ℝ => A *ᵥ n := by fun_prop
  rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable, hμ.invariant A hA]

/-! ## Reflections -/

/-- Reflection of the `k`-th coordinate. -/
def flip (k : Fin 3) : Fin 3 → ℝ := fun i => if i = k then -1 else 1

theorem flip_orthogonal (k : Fin 3) : (diagonal (flip k))ᵀ * diagonal (flip k) = 1 := by
  rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; unfold flip; split_ifs <;> norm_num

theorem odd_moment (hμ : IsotropicDirections μ) (e : Fin 3 → ℕ) (k : Fin 3) (hk : Odd (e k)) :
    moment μ e = 0 := by
  have hm : ∀ n, mono e (diagonal (flip k) *ᵥ n) = -mono e n := by
    intro n
    simp only [mono, mulVec_diagonal, mul_pow, Finset.prod_mul_distrib]
    have : ∏ i, flip k i ^ e i = -1 := by
      rw [Finset.prod_eq_single k]
      · simp [flip, hk.neg_one_pow]
      · intro i _ hi; simp [flip, hi]
      · simp
    rw [this]; ring
  have h := integral_invariant hμ _ (flip_orthogonal k) (mono e) (mono_continuous e)
  simp only [hm, integral_neg] at h
  unfold moment; linarith

/-! ## Permutations -/

theorem perm_orthogonal (σ : Equiv.Perm (Fin 3)) :
    (σ.toPEquiv.toMatrix : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * σ.toPEquiv.toMatrix = 1 := by
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

theorem perm_moment (hμ : IsotropicDirections μ) (e : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    moment μ (e ∘ σ) = moment μ e := by
  have hm : ∀ n, mono (e ∘ σ) (σ.toPEquiv.toMatrix *ᵥ n) = mono e n := by
    intro n
    rw [PEquiv.toMatrix_toPEquiv_mulVec]
    simp only [mono, Function.comp_apply]
    exact Equiv.prod_comp σ (fun i => n i ^ e i)
  have h := integral_invariant hμ _ (perm_orthogonal σ) (mono (e ∘ σ)) (mono_continuous _)
  simp only [hm] at h
  unfold moment; exact h.symm

/-! ## The values -/

theorem moment_perm' (hμ : IsotropicDirections μ) (e e' : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))
    (h : e' = e ∘ σ) : moment μ e' = moment μ e := by
  rw [h, perm_moment hμ]

theorem integral_sphere (hμ : IsotropicDirections μ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ∀ n, ∑ i, n i ^ 2 = 1 → f n = 1) : ∫ n, f n ∂μ = 1 := by
  have := hμ.prob
  rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (by
    filter_upwards [hμ.sphere] with n hn using hf n hn)]
  simp

theorem mono_eval (e : Fin 3 → ℕ) (n : Fin 3 → ℝ) :
    mono e n = n 0 ^ e 0 * n 1 ^ e 1 * n 2 ^ e 2 := by
  simp [mono, Fin.prod_univ_three]

theorem integral_lin (hμ : IsotropicDirections μ) {k : ℕ} (c : Fin k → ℝ)
    (es : Fin k → Fin 3 → ℕ) :
    ∫ n, ∑ j, c j * mono (es j) n ∂μ = ∑ j, c j * moment μ (es j) := by
  rw [integral_finsetSum _ (fun j _ => (mono_integrable hμ (es j)).const_mul (c j))]
  simp only [integral_const_mul, moment]

/-- `⟨nᵢ²⟩ = 1/3`. -/
theorem second_moment (hμ : IsotropicDirections μ) : moment μ ![2, 0, 0] = 1 / 3 := by
  have h1 : moment μ ![0, 2, 0] = moment μ ![2, 0, 0] :=
    moment_perm' hμ _ _ (Equiv.swap 0 1) (by decide)
  have h2 : moment μ ![0, 0, 2] = moment μ ![2, 0, 0] :=
    moment_perm' hμ _ _ (Equiv.swap 0 2) (by decide)
  have hsum := integral_sphere hμ
    (fun n => ∑ j, ![(1 : ℝ), 1, 1] j * mono (![![2, 0, 0], ![0, 2, 0], ![0, 0, 2]] j) n)
    (fun n hn => by
      simp only [Fin.sum_univ_three, mono_eval] at *
      simp at hn ⊢; linarith)
  rw [integral_lin hμ] at hsum
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero, one_mul] at hsum
  rw [h1, h2] at hsum
  linarith

/-- The rotation by `π/4` in the `(0,1)` plane. -/
noncomputable def rot45 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0; (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0; 0, 0, 1]

theorem rot45_orthogonal : rot45ᵀ * rot45 = 1 := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot45, Matrix.mul_apply, Fin.sum_univ_three, h] <;> norm_num

/-- `⟨n₁⁴⟩ = 3 ⟨n₁² n₂²⟩`. -/
theorem rotation_relation (hμ : IsotropicDirections μ) :
    moment μ ![4, 0, 0] = 3 * moment μ ![2, 2, 0] := by
  have h4 : (Real.sqrt 2)⁻¹ ^ 4 = 1 / 4 := by
    rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hrot : ∀ n : Fin 3 → ℝ, mono ![4, 0, 0] (rot45 *ᵥ n) =
      ∑ j, ![(1 : ℝ) / 4, 1 / 4, 6 / 4, -1, -1] j *
        mono (![![4, 0, 0], ![0, 4, 0], ![2, 2, 0], ![3, 1, 0], ![1, 3, 0]] j) n := by
    intro n
    simp only [Fin.sum_univ_five, mono_eval, rot45]
    simp only [mulVec, dotProduct, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
      cons_val_zero, Fin.sum_univ_three, cons_val_one, neg_mul, cons_val, zero_mul, add_zero,
      pow_zero, mul_one, one_mul, zero_add, Nat.succ_eq_add_one, Nat.reduceAdd, one_div, pow_one]
    rw [show ((Real.sqrt 2)⁻¹ * n 0 + -((Real.sqrt 2)⁻¹ * n 1)) ^ 4 =
      (Real.sqrt 2)⁻¹ ^ 4 * (n 0 - n 1) ^ 4 by ring, h4]
    ring
  have h := integral_invariant hμ _ rot45_orthogonal (mono ![4, 0, 0]) (mono_continuous _)
  simp only [hrot] at h
  rw [integral_lin hμ] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero] at h
  change _ = moment μ _ at h
  rw [odd_moment hμ ![3, 1, 0] 0 (by decide), odd_moment hμ ![1, 3, 0] 0 (by decide),
    moment_perm' hμ ![4, 0, 0] ![0, 4, 0] (Equiv.swap 0 1) (by decide)] at h
  linarith

/-- `⟨n₁⁴⟩ = 1/5` and `⟨n₁²n₂²⟩ = 1/15`. -/
theorem fourth_moments (hμ : IsotropicDirections μ) :
    moment μ ![4, 0, 0] = 1 / 5 ∧ moment μ ![2, 2, 0] = 1 / 15 := by
  have hsq := integral_sphere hμ
    (fun n => ∑ j, ![(1 : ℝ), 1, 1, 2, 2, 2] j *
      mono (![![4, 0, 0], ![0, 4, 0], ![0, 0, 4], ![2, 2, 0], ![2, 0, 2], ![0, 2, 2]] j) n)
    (fun n hn => by
      simp only [Fin.sum_univ_six, Fin.sum_univ_three, mono_eval] at *
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, cons_val_zero, cons_val',
        cons_val_fin_one, cons_val_one, pow_zero, mul_one, cons_val, one_mul] at hn ⊢
      have : (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) ^ 2 = 1 := by rw [hn]; norm_num
      linarith [this])
  rw [integral_lin hμ] at hsq
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero, one_mul] at hsq
  rw [moment_perm' hμ ![4, 0, 0] ![0, 4, 0] (Equiv.swap 0 1) (by decide),
    moment_perm' hμ ![4, 0, 0] ![0, 0, 4] (Equiv.swap 0 2) (by decide),
    moment_perm' hμ ![2, 2, 0] ![2, 0, 2] (Equiv.swap 1 2) (by decide),
    moment_perm' hμ ![2, 2, 0] ![0, 2, 2] (Equiv.swap 0 2) (by decide)] at hsq
  have hr := rotation_relation hμ
  constructor <;> linarith

/-! ## The moment tensors -/

/-- Unit exponent at `a`. -/
def ind (a : Fin 3) : Fin 3 → ℕ := fun i => if i = a then 1 else 0

theorem mono_add (e e' : Fin 3 → ℕ) (n : Fin 3 → ℝ) : mono (e + e') n = mono e n * mono e' n := by
  simp only [mono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mono_ind (a : Fin 3) (n : Fin 3 → ℝ) : mono (ind a) n = n a := by
  unfold mono ind
  rw [Finset.prod_eq_single a (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem second_moment_tensor (hμ : IsotropicDirections μ) (a b : Fin 3) :
    ∫ n, n a * n b ∂μ = if a = b then 1 / 3 else 0 := by
  have hs := second_moment hμ
  have hm : ∫ n, n a * n b ∂μ = moment μ (ind a + ind b) := by
    unfold moment; congr 1; funext n; rw [mono_add, mono_ind, mono_ind]
  rw [hm]
  fin_cases a <;> fin_cases b <;>
  first
  | (rw [odd_moment hμ _ 0 (by decide)]; norm_num)
  | (rw [odd_moment hμ _ 1 (by decide)]; norm_num)
  | (rw [moment_perm' hμ ![2, 0, 0] _ 1 (by decide), hs]; norm_num)
  | (rw [moment_perm' hμ ![2, 0, 0] _ (Equiv.swap 0 1) (by decide), hs]; norm_num)
  | (rw [moment_perm' hμ ![2, 0, 0] _ (Equiv.swap 0 2) (by decide), hs]; norm_num)

theorem fourth_moment_tensor (hμ : IsotropicDirections μ) (a b c d : Fin 3) :
    ∫ n, n a * n b * n c * n d ∂μ =
      ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 15 := by
  obtain ⟨h4, h22⟩ := fourth_moments hμ
  have hm : ∫ n, n a * n b * n c * n d ∂μ = moment μ (ind a + ind b + ind c + ind d) := by
    unfold moment; congr 1; funext n; simp only [mono_add, mono_ind]
  rw [hm]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  first
  | (rw [odd_moment hμ _ 0 (by decide)]; norm_num)
  | (rw [odd_moment hμ _ 1 (by decide)]; norm_num)
  | (rw [moment_perm' hμ ![4, 0, 0] _ 1 (by decide), h4]; norm_num)
  | (rw [moment_perm' hμ ![4, 0, 0] _ (Equiv.swap 0 1) (by decide), h4]; norm_num)
  | (rw [moment_perm' hμ ![4, 0, 0] _ (Equiv.swap 0 2) (by decide), h4]; norm_num)
  | (rw [moment_perm' hμ ![2, 2, 0] _ 1 (by decide), h22]; norm_num)
  | (rw [moment_perm' hμ ![2, 2, 0] _ (Equiv.swap 1 2) (by decide), h22]; norm_num)
  | (rw [moment_perm' hμ ![2, 2, 0] _ (Equiv.swap 0 2) (by decide), h22]; norm_num)

end QEG.PaperIII
