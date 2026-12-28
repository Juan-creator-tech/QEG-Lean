module

public import Mathlib
public import QEG.PaperIV.ReadingTen

/-!
# Paper IV, Supplemental Sections S1 and S11: the electron incidence block and stationary values

* Neutral copies of `IncidenceAndFrames.incidence_dim`, `uniform_mean` (proved here by
  transpositions, without `ChargedFactors`), `orbit_haar`.
* `stationary_schur_hilbert` (Thm S1.1 on a Hilbert slice): for a bounded, self-adjoint, positive
  `H` with bounded inverse `G`, `q' = −Gb` solves `Hq' + b = 0`, the Schur term `⟪b, Gb⟫` is
  nonnegative and vanishes iff `b = 0`.
-/

@[expose] public section

open TensorProduct

namespace QEG.PaperIV.ElectronTen

/-- `ℝ³_fill ⊗ ℝ³_emb ⊗ Ran P_⊥` has dimension `3·3·2 = 18`. -/
theorem incidence_dim :
    Module.finrank ℝ ((Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) = 18 := by
  simp [Module.finrank_tensorProduct]

/-- A weight on the eighteen incidences invariant under all permutations is constant; normalized,
it is `1/18`. -/
theorem uniform_mean (w : Fin 18 → ℝ) (hw : ∀ (σ : Equiv.Perm (Fin 18)) x, w (σ x) = w x)
    (hsum : ∑ x, w x = 1) (x : Fin 18) : w x = 1 / 18 := by
  have hc : ∀ y, w y = w x := fun y => by
    have := hw (Equiv.swap x y) x
    rw [Equiv.swap_apply_left] at this
    exact this
  have : ∑ y : Fin 18, w y = 18 * w x := by
    rw [Finset.sum_congr rfl (fun y _ => hc y)]; simp
  rw [this] at hsum; linarith

/-- The normalized Haar measure `dϑ/π` on `[0, π)` has mass one. -/
theorem orbit_haar : 1 / Real.pi * ∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  exact one_div_mul_cancel Real.pi_ne_zero

open scoped InnerProductSpace

/-- **Theorem S1.1, algebraic step on a Hilbert slice.** -/
theorem stationary_schur_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H G : E →L[ℝ] E) (hHG : ∀ x, H (G x) = x) (hGH : ∀ x, G (H x) = x)
    (hsa : ∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) (hpos : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫_ℝ)
    (b : E) (Eaa : ℝ) :
    H (-(G b)) + b = 0 ∧ Eaa + ⟪b, -(G b)⟫_ℝ = Eaa - ⟪b, G b⟫_ℝ ∧
    0 ≤ ⟪b, G b⟫_ℝ ∧ (⟪b, G b⟫_ℝ = 0 ↔ b = 0) := by
  have key : ⟪b, G b⟫_ℝ = ⟪H (G b), G b⟫_ℝ := by rw [hHG]
  refine ⟨by rw [map_neg, hHG]; abel, by rw [inner_neg_right]; ring, ?_, ?_⟩
  · rw [key]
    by_cases h : G b = 0
    · rw [h]; simp
    · exact (hpos _ h).le
  · constructor
    · intro h0
      by_contra hb
      have hG : G b ≠ 0 := fun h => hb (by rw [← hHG b, h, map_zero])
      have := hpos _ hG
      rw [← key, h0] at this
      exact lt_irrefl _ this
    · rintro rfl; simp


open Matrix

/-- **The polar factor of `M = ST` is trivial only when the arguments commute.** For symmetric `S`, `T`
with `S² = G`, `T² = Ḡ⁻¹` (so `M = G^{1/2}Ḡ^{-1/2}`), if `M = O P` with `P` symmetric and `O = 1`
then `M` is symmetric, `ST = TS`, and `G` commutes with `Ḡ⁻¹`. -/
theorem polar_trivial_commute {n : Type*} [Fintype n] [DecidableEq n] {S T O P : Matrix n n ℝ}
    (hS : Sᵀ = S) (hT : Tᵀ = T) (hP : Pᵀ = P) (hM : S * T = O * P) (hO : O = 1) :
    S * T = T * S ∧ (S * S) * (T * T) = (T * T) * (S * S) := by
  have hsym : (S * T)ᵀ = S * T := by rw [hM, hO, Matrix.one_mul, hP]
  have hc : S * T = T * S := by
    rw [transpose_mul, hS, hT] at hsym; exact hsym.symm
  refine ⟨hc, ?_⟩
  calc S * S * (T * T) = S * (S * T) * T := by simp only [Matrix.mul_assoc]
    _ = S * (T * S) * T := by rw [hc]
    _ = (S * T) * (S * T) := by simp only [Matrix.mul_assoc]
    _ = (T * S) * (T * S) := by rw [hc]
    _ = T * (S * T) * S := by simp only [Matrix.mul_assoc]
    _ = T * (T * S) * S := by rw [hc]
    _ = T * T * (S * S) := by simp only [Matrix.mul_assoc]

/-- `1 + vvᵀ` is positive definite. -/
theorem one_add_rank_one_posDef {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    (1 + vecMulVec v v).PosDef := by
  have h := posSemidef_vecMulVec_self_star v
  rw [show star v = v from star_trivial v] at h
  exact Matrix.PosDef.one.add_posSemidef h

/-- **Products of two positive-definite matrices span all matrices** (the amplitudes
`M = G^{1/2}Ḡ^{-1/2}` generate `ℝⁿ ⊗ ℝⁿ`): every elementary matrix is a linear combination of such
products. -/
theorem products_span {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A ∈ Submodule.span ℝ {M : Matrix n n ℝ | ∃ S T : Matrix n n ℝ, S.PosDef ∧ T.PosDef ∧ M = S * T} := by
  set W := Submodule.span ℝ {M : Matrix n n ℝ | ∃ S T : Matrix n n ℝ, S.PosDef ∧ T.PosDef ∧ M = S * T}
  have mem : ∀ S T : Matrix n n ℝ, S.PosDef → T.PosDef → S * T ∈ W :=
    fun S T hS hT => Submodule.subset_span ⟨S, T, hS, hT, rfl⟩
  have h1 : (1 : Matrix n n ℝ) ∈ W := by
    simpa using mem 1 1 Matrix.PosDef.one Matrix.PosDef.one
  have hD : ∀ i, diagonal (fun k => if k = i then (2 : ℝ) else 1) ∈ W := by
    intro i
    have hpos : (diagonal (fun k => if k = i then (2 : ℝ) else 1)).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun k => by split_ifs <;> norm_num
    simpa using mem _ 1 hpos Matrix.PosDef.one
  have hdiag : ∀ i, single i i (1 : ℝ) ∈ W := by
    intro i
    have e : single i i (1 : ℝ) = diagonal (fun k => if k = i then (2 : ℝ) else 1) - 1 := by
      ext a b
      rw [Matrix.sub_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; by_cases h : i = a
        · subst h; norm_num
        · simp [h, Ne.symm h]
      · simp only [hab, ite_false]; split_ifs with h <;> [exact absurd (h.1.symm.trans h.2) hab; simp]
    rw [e]; exact W.sub_mem (hD i) h1
  have hoff : ∀ i j, i ≠ j → single i j (1 : ℝ) ∈ W := by
    intro i j hij
    have hDp : (diagonal (fun k => if k = i then (2 : ℝ) else 1)).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun k => by split_ifs <;> norm_num
    have hT := one_add_rank_one_posDef (fun k => if k = i ∨ k = j then (1 : ℝ) else 0)
    have e : single i j (1 : ℝ) =
      diagonal (fun k => if k = i then (2 : ℝ) else 1) * (1 + vecMulVec (fun k => if k = i ∨ k = j then 1 else 0) (fun k => if k = i ∨ k = j then 1 else 0))
      - 1 * (1 + vecMulVec (fun k => if k = i ∨ k = j then 1 else 0) (fun k => if k = i ∨ k = j then 1 else 0))
      - (2 : ℝ) • (diagonal (fun k => if k = i then (2 : ℝ) else 1) * 1) + (2 : ℝ) • ((1 : Matrix n n ℝ) * 1) := by
      ext a b
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, diagonal_mul, vecMulVec_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.single_apply, smul_eq_mul]
      rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb
      · simp [hij, Ne.symm hij]; norm_num
      · rcases eq_or_ne b a with rfl | hba
        · simp [hb, Ne.symm hb]; norm_num
        · simp [hb, hba, Ne.symm hba, hij, Ne.symm hij]
          intro h; exact hb h.symm
      · rcases eq_or_ne a b with rfl | hab
        · simp [ha, Ne.symm ha]
        · simp [ha, Ne.symm ha, hab, Ne.symm hab]
      · simp [ha, Ne.symm ha, hb, Ne.symm hb]
    rw [e]
    exact W.add_mem (W.sub_mem (W.sub_mem (mem _ _ hDp hT) (mem _ _ Matrix.PosDef.one hT))
      (W.smul_mem _ (mem _ _ hDp Matrix.PosDef.one))) (W.smul_mem _ (mem _ _ Matrix.PosDef.one Matrix.PosDef.one))
  rw [matrix_eq_sum_single A]
  refine W.sum_mem fun i _ => W.sum_mem fun j _ => ?_
  have : single i j (A i j) = A i j • single i j (1 : ℝ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [this]
  refine W.smul_mem _ ?_
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · exact hoff i j hij

/-- **(E1), uniformity derived from isometry invariance**: a weight on unit incidences invariant under
every norm-preserving map takes the same value on the eighteen frame vectors, so its normalized mean
is uniform. -/
theorem uniform_from_isometry (f : (Fin 18 → ℝ) → ℝ)
    (hf : ∀ Q : Matrix (Fin 18) (Fin 18) ℝ, (∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x) → ∀ x, f (Q *ᵥ x) = f x)
    (hsum : ∑ a, f (Pi.single a 1) = 1) (a : Fin 18) : f (Pi.single a 1) = 1 / 18 := by
  have hu : ∀ b : Fin 18, (Pi.single b (1 : ℝ)) ⬝ᵥ (Pi.single b 1) = 1 := by
    intro b; simp [dotProduct, Pi.single_apply]
  have hc : ∀ b, f (Pi.single b 1) = f (Pi.single a 1) := fun b =>
    QEG.PaperIV.ReadingTen.invariant_weight_const f hf (hu b) (hu a)
  have : ∑ b : Fin 18, f (Pi.single b 1) = 18 * f (Pi.single a 1) := by
    rw [Finset.sum_congr rfl (fun b _ => hc b)]; simp
  rw [this] at hsum; linarith

end QEG.PaperIV.ElectronTen
