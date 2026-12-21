module

public import QEG.PaperI.HistoryRealization

/-!
# Paper I, Theorem «Joint selection of signature, history direction and dimension», converse

The «if» direction on the TT block: with two transverse directions (`D = 4`), the generator of the
helicity rotation `A_pol h = (ω/2)(J h − h J)` preserves the TT block, is natural under the full
spatial stabilizer `SO(2)` with trivial character, is nonzero, and satisfies the primitive one-pole
equation `A_pol² = −ω²` (`tt_return_exists_two`). So the history clause can be met on a nonzero
TT block of dimension four, as the theorem states.
-/

@[expose] public section

open Matrix

namespace QEG.PaperI


/-- The generator of the helicity rotation on the TT block of two transverse directions. -/
noncomputable def ttGen (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun h := (ω / 2) • (!![0, -1; 1, 0] * h - h * !![0, -1; 1, 0])
  map_add' a b := by simp only [Matrix.mul_add, Matrix.add_mul]; rw [← smul_add]; congr 1; abel
  map_smul' c a := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    rw [smul_comm, ← smul_sub]

theorem ttGen_sq (ω : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ) (hs : hᵀ = h) (ht : h.trace = 0) :
    ttGen ω (ttGen ω h) = (-ω ^ 2) • h := by
  have h10 : h 1 0 = h 0 1 := by
    have := congrFun (congrFun hs 0) 1; simpa [transpose_apply] using this
  have h11 : h 1 1 = -h 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two] at ht; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ttGen, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10, h11] <;> ring

theorem ttGen_tt (ω : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ) (hs : hᵀ = h) :
    (ttGen ω h)ᵀ = ttGen ω h ∧ (ttGen ω h).trace = 0 := by
  have h10 : h 1 0 = h 0 1 := by
    have := congrFun (congrFun hs 0) 1; simpa [transpose_apply] using this
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ttGen, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, transpose_apply, h10] <;>
      left <;> ring
  · have e : ∀ v : Fin 2 → ℝ, (v ᵥ* h) = fun j => v 0 * h 0 j + v 1 * h 1 j := fun v => by
      funext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    simp [ttGen, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10, Matrix.sub_apply, e]
    ring

theorem ttGen_natural (ω : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ) :
    ttGen ω (Q * h * Qᵀ) = Q * ttGen ω h * Qᵀ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hQ
  obtain ⟨hO, hd⟩ := hQ
  rw [Matrix.mem_orthogonalGroup_iff] at hO
  have hO' : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hO
  -- `Q` commutes with the rotation generator
  have hc : !![(0:ℝ), -1; 1, 0] * Q = Q * !![0, -1; 1, 0] := by
    have e1 := congrFun (congrFun hO 0) 0
    have e2 := congrFun (congrFun hO 0) 1
    have e3 := congrFun (congrFun hO 1) 1
    have e4 := congrFun (congrFun hO' 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply] at e1 e2 e3 e4
    rw [Matrix.det_fin_two] at hd
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (Q 0 0 - Q 1 1), sq_nonneg (Q 0 1 + Q 1 0)]
  have hcT : Qᵀ * !![(0:ℝ), -1; 1, 0] = !![0, -1; 1, 0] * Qᵀ := by
    have := congrArg (fun X => Qᵀ * X * Qᵀ) hc
    simp only [Matrix.mul_assoc] at this
    rw [hO, Matrix.mul_one] at this
    rw [← Matrix.mul_assoc, hO', Matrix.one_mul] at this
    exact this
  simp only [ttGen, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  rw [show !![(0:ℝ), -1; 1, 0] * (Q * h * Qᵀ) = Q * (!![0, -1; 1, 0] * h) * Qᵀ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc],
    show Q * h * Qᵀ * !![(0:ℝ), -1; 1, 0] = Q * (h * !![0, -1; 1, 0]) * Qᵀ by
      rw [Matrix.mul_assoc, hcT]; simp only [Matrix.mul_assoc]]


/-- **Theorem «Joint selection …», direction «⇐» on the TT block.** For every `ω > 0` the TT block
of two transverse directions carries a nonzero return generator, TT-preserving, natural under
`SO(2)` with trivial character, satisfying `A² = −ω²` (`m R'' + k R = 0` with `ω² = k/m`). -/
theorem tt_return_exists_two (ω : ℝ) (hω : ω ≠ 0) :
    ∃ Ag : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      (∀ h, hᵀ = h → (Ag h)ᵀ = Ag h ∧ (Ag h).trace = 0) ∧
      (∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ h, Ag (Q * h * Qᵀ) = Q * Ag h * Qᵀ) ∧
      (∀ h, hᵀ = h → h.trace = 0 → Ag (Ag h) = (-ω ^ 2) • h) ∧
      ∃ h, hᵀ = h ∧ h.trace = 0 ∧ Ag h ≠ 0 := by
  refine ⟨ttGen ω, fun h hs => ttGen_tt ω h hs, fun Q hQ h => ttGen_natural ω Q hQ h,
    fun h hs ht => ttGen_sq ω h hs ht, !![1, 0; 0, -1], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace, Fin.sum_univ_two]
  · intro h0
    have := congrFun (congrFun h0 0) 1
    simp [ttGen, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact hω this

end QEG.PaperI
