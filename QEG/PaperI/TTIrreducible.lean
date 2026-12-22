module

public import QEG.StandardResults
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Paper I: the transverse traceless block is irreducible under the rotations

The tensors `h_{AB}` of the transverse space as a Euclidean space (`TE n`), the rotation `h ↦ Q h Qᵀ`
(`rotT`) and the traceless symmetric tensors (`ttS`). `tt_irr`: for `n ≥ 2` a subspace of the block
invariant under `SO(n)` is `0` or the block. The text takes the irreducibility of the block from its pole
content `ν(W) = 1`; here it is a theorem on the block itself. `tt_all_of_one`: a property that
defines an invariant subspace and holds for one nonzero datum holds for all.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-! ### The tensors of the transverse space as a Euclidean space -/

variable {n : ℕ}

/-- The tensors `h_{AB}` of the transverse space with the Euclidean norm `Σ h_{AB}²`. -/
abbrev TE (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

/-- The matrix of a tensor. -/
def toM : TE n ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun w := Matrix.of fun i j => w (i, j)
  invFun h := WithLp.toLp 2 fun p => h p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem toM_apply (w : TE n) (i j) : toM w i j = w (i, j) := rfl

theorem norm_sq_toM (w : TE n) : ‖w‖ ^ 2 = ((toM w)ᵀ * toM w).trace := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_apply, toM_apply, Real.norm_eq_abs, sq_abs, sq]

/-- The rotation of tensors `h ↦ Q h Qᵀ`. -/
noncomputable def rotT (Q : Matrix (Fin n) (Fin n) ℝ) : TE n →L[ℝ] TE n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => toM.symm (Q * toM w * Qᵀ)
      map_add' := fun a b => by rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun c a => by simp }

theorem toM_rotT (Q : Matrix (Fin n) (Fin n) ℝ) (w : TE n) :
    toM (rotT Q w) = Q * toM w * Qᵀ := toM.apply_symm_apply _

theorem rotT_norm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ)
    (w : TE n) : ‖rotT Q w‖ = ‖w‖ := by
  have hQ1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp
    (mem_specialOrthogonalGroup_iff.mp hQ).1
  have h : ‖rotT Q w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_toM, norm_sq_toM, toM_rotT,
      show (Q * toM w * Qᵀ)ᵀ * (Q * toM w * Qᵀ) = Q * ((toM w)ᵀ * (Qᵀ * Q) * toM w * Qᵀ) by
        simp [transpose_mul, Matrix.mul_assoc], hQ1, Matrix.mul_one, trace_mul_comm,
      Matrix.mul_assoc, hQ1, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem rotT_continuous (w : TE n) : Continuous fun Q : Matrix (Fin n) (Fin n) ℝ => rotT Q w := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  have hc : Continuous fun Q : Matrix (Fin n) (Fin n) ℝ => Q * toM w * Qᵀ :=
    (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose
  exact hc.matrix_elem p.1 p.2

/-- The traceless symmetric tensors. -/
def ttS (n : ℕ) : Submodule ℝ (TE n) where
  carrier := {w | (toM w)ᵀ = toM w ∧ (toM w).trace = 0}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [map_add, transpose_add, h1, h3], by rw [map_add, trace_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨by rw [map_zero, transpose_zero], by rw [map_zero, trace_zero]⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨by rw [map_smul, transpose_smul, h1], by rw [map_smul, trace_smul, h2, smul_zero]⟩

theorem rotT_mem {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) {w : TE n}
    (hw : w ∈ ttS n) : rotT Q w ∈ ttS n := by
  have hQ1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp
    (mem_specialOrthogonalGroup_iff.mp hQ).1
  refine ⟨?_, ?_⟩
  · rw [toM_rotT, transpose_mul, transpose_mul, transpose_transpose, hw.1, Matrix.mul_assoc]
  · rw [toM_rotT, trace_mul_comm, ← Matrix.mul_assoc, hQ1, Matrix.one_mul, hw.2]

/-- An endomorphism of tensors read on matrices. -/
noncomputable def onM (L : TE n →L[ℝ] TE n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap (toM.toLinearMap ∘ₗ L.toLinearMap ∘ₗ toM.symm.toLinearMap)

theorem onM_apply (L : TE n →L[ℝ] TE n) (h : Matrix (Fin n) (Fin n) ℝ) :
    onM L h = toM (L (toM.symm h)) := rfl

/-- Reading tensors as matrices preserves derivatives. -/
theorem toM_deriv {f : ℝ → TE n} {f' : TE n} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => toM (f s)) (toM f') s :=
  (LinearMap.toContinuousLinearMap (toM (n := n)).toLinearMap).hasFDerivAt.comp_hasDerivAt s h

/-- A rotation of tensors as an isometry. -/
noncomputable def rotI {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) :
    TE n →ₗᵢ[ℝ] TE n := ⟨(rotT Q).toLinearMap, fun w => rotT_norm hQ w⟩

theorem rotT_inv {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ)
    (w : TE n) : rotT Q (rotT Qᵀ w) = w := by
  have h1 : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hQ).1
  refine toM.injective ?_
  rw [toM_rotT, toM_rotT, transpose_transpose]
  calc Q * (Qᵀ * toM w * Q) * Qᵀ = (Q * Qᵀ) * toM w * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]

theorem so_transpose_mem {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) :
    Qᵀ ∈ specialOrthogonalGroup (Fin n) ℝ := by
  rw [mem_specialOrthogonalGroup_iff] at hQ ⊢
  refine ⟨(mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_, by rw [det_transpose]; exact hQ.2⟩
  have := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ.1
  simpa using this

/-- The projection on an invariant subspace commutes with the rotations. -/
theorem proj_comm (U : Submodule ℝ (TE n))
    (hU : ∀ Q ∈ specialOrthogonalGroup (Fin n) ℝ, ∀ w ∈ U, rotT Q w ∈ U)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) (w : TE n) :
    U.starProjection (rotT Q w) = rotT Q (U.starProjection w) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hU Q hQ _ (Submodule.starProjection_apply_mem U w)) ?_
  intro u hu
  have h1 := (rotI hQ).inner_map_map (w - U.starProjection w) (rotT Qᵀ u)
  change inner ℝ (rotT Q (w - U.starProjection w)) (rotT Q (rotT Qᵀ u)) = _ at h1
  rw [rotT_inv hQ, map_sub] at h1
  rw [h1]
  exact Submodule.starProjection_inner_eq_zero w _ (hU _ (so_transpose_mem hQ) u hu)

theorem tt_irr_ge_three (hn : 3 ≤ n) (U : Submodule ℝ (TE n)) (hle : U ≤ ttS n)
    (hU : ∀ Q ∈ specialOrthogonalGroup (Fin n) ℝ, ∀ w ∈ U, rotT Q w ∈ U) : U = ⊥ ∨ U = ttS n := by
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    toM.toLinearMap ∘ₗ U.starProjection.toLinearMap ∘ₗ toM.symm.toLinearMap
  have hT : ∀ h, T h = toM (U.starProjection (toM.symm h)) := fun _ => rfl
  obtain ⟨c, hc⟩ := QEG.Std.commutant_sym_traceless n hn T
    (fun h _ _ => hle (Submodule.starProjection_apply_mem U _))
    (fun Q hQ h _ _ => by
      have : toM.symm (Q * h * Qᵀ) = rotT Q (toM.symm h) := toM.injective (by
        rw [toM_rotT, toM.apply_symm_apply, toM.apply_symm_apply])
      rw [hT, hT, this, proj_comm U hU hQ, toM_rotT])
  have hP : ∀ w ∈ ttS n, U.starProjection w = c • w := fun w hw => toM.injective (by
    have := hc (toM w) hw.1 hw.2
    rwa [hT, toM.symm_apply_apply, ← map_smul] at this)
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).1 h0
  have h1 : c = 1 := by
    have h2 := hP u (hle hu)
    rw [Submodule.starProjection_eq_self_iff.mpr hu] at h2
    have h3 : (1 - c) • u = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    have := (smul_eq_zero.mp h3).resolve_right hu0
    linarith
  refine Or.inr (le_antisymm hle fun w hw => ?_)
  have := hP w hw
  rw [h1, one_smul] at this
  exact Submodule.starProjection_eq_self_iff.mp this

/-- For `n = 2` the rotation by `π/4` is a quarter turn of the plane of the block. -/
theorem tt_irr_two (U : Submodule ℝ (TE 2)) (hle : U ≤ ttS 2)
    (hU : ∀ Q ∈ specialOrthogonalGroup (Fin 2) ℝ, ∀ w ∈ U, rotT Q w ∈ U) : U = ⊥ ∨ U = ttS 2 := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff U).1 h0
  set r : ℝ := √2 / 2
  have hr : r * r = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num); simp only [r]; nlinarith
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![r, -r; r, r]
  have hQ : Q ∈ specialOrthogonalGroup (Fin 2) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, by simp [Q, det_fin_two]; linarith⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hJ := hU Q hQ v hv
  have comp : ∀ w ∈ ttS 2, w (1, 0) = w (0, 1) ∧ w (1, 1) = -w (0, 0) := by
    rintro w ⟨h1, h2⟩
    have a := congrFun (congrFun h1 0) 1
    simp only [transpose_apply, toM_apply] at a
    simp only [trace, Fin.sum_univ_two, diag_apply, toM_apply] at h2
    exact ⟨a, by linarith⟩
  obtain ⟨v1, v2⟩ := comp v (hle hv)
  have j00 : (rotT Q v) (0, 0) = -v (0, 1) := by
    rw [← toM_apply, toM_rotT]
    simp only [Q, Matrix.mul_apply, Fin.sum_univ_two, toM_apply, transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, v1, v2]; linear_combination (-2 * v (0,1)) * hr
  have j01 : (rotT Q v) (0, 1) = v (0, 0) := by
    rw [← toM_apply, toM_rotT]
    simp only [Q, Matrix.mul_apply, Fin.sum_univ_two, toM_apply, transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, v1, v2]; linear_combination (2 * v (0,0)) * hr
  obtain ⟨u1, u2⟩ := comp _ (hle hJ)
  have hN : v (0,0) ^ 2 + v (0,1) ^ 2 ≠ 0 := by
    intro h; apply hv0
    have a : v (0,0) = 0 := by nlinarith [sq_nonneg (v (0,0)), sq_nonneg (v (0,1))]
    have b : v (0,1) = 0 := by nlinarith [sq_nonneg (v (0,0)), sq_nonneg (v (0,1))]
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [a, b, v1, v2]
  refine Or.inr (le_antisymm hle fun w hw => ?_)
  obtain ⟨w1, w2⟩ := comp w hw
  have e : w = ((w (0,0) * v (0,0) + w (0,1) * v (0,1)) / (v (0,0) ^ 2 + v (0,1) ^ 2)) • v +
      ((w (0,1) * v (0,0) - w (0,0) * v (0,1)) / (v (0,0) ^ 2 + v (0,1) ^ 2)) • rotT Q v := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [j00, j01, u1, u2, v1, v2, w1, w2] <;> field_simp <;> ring
  rw [e]
  exact U.add_mem (U.smul_mem _ hv) (U.smul_mem _ hJ)

/-- **Irreducibility of the TT block under `SO(n)`, `n ≥ 2`.** -/
theorem tt_irr (hn : 2 ≤ n) (U : Submodule ℝ (TE n)) (hle : U ≤ ttS n)
    (hU : ∀ Q ∈ specialOrthogonalGroup (Fin n) ℝ, ∀ w ∈ U, rotT Q w ∈ U) : U = ⊥ ∨ U = ttS n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact tt_irr_two U hle hU
  · exact tt_irr_ge_three h U hle hU

/-- **What holds for one returned datum holds for the block**: an invariant subspace of transverse traceless
matrices with a nonzero element contains all of them. -/
theorem tt_all_of_one (hn : 2 ≤ n) (U : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hle : ∀ h ∈ U, hᵀ = h ∧ h.trace = 0)
    (hU : ∀ Q ∈ specialOrthogonalGroup (Fin n) ℝ, ∀ h ∈ U, Q * h * Qᵀ ∈ U)
    {h₀ : Matrix (Fin n) (Fin n) ℝ} (h0 : h₀ ∈ U) (hne : h₀ ≠ 0) (h : Matrix (Fin n) (Fin n) ℝ)
    (hs : hᵀ = h) (ht : h.trace = 0) : h ∈ U := by
  have hmem : ∀ w, w ∈ U.comap (toM (n := n)).toLinearMap ↔ toM w ∈ U := fun _ => Iff.rfl
  rcases tt_irr hn (U.comap (toM (n := n)).toLinearMap) (fun w hw => hle _ hw)
    (fun Q hQ w hw => by rw [hmem, toM_rotT]; exact hU Q hQ _ hw) with e | e
  · exfalso
    have h1 : toM.symm h₀ ∈ U.comap (toM (n := n)).toLinearMap := by
      rw [hmem, toM.apply_symm_apply]; exact h0
    rw [e, Submodule.mem_bot] at h1
    exact hne (by simpa using congrArg toM h1)
  · have h1 : toM.symm h ∈ ttS n := ⟨by rw [toM.apply_symm_apply, hs], by rw [toM.apply_symm_apply, ht]⟩
    rw [← e, hmem, toM.apply_symm_apply] at h1
    exact h1

end QEG.PaperI
