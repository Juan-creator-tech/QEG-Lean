module

public import QEG.PaperI.ModalDegrees

/-!
# Paper I, Theorem «Rank-one active scaling»: the homomorphism `π_QEG` (l. 3645-3681)

Laboratory dimensions `L^a T^b M^c` are the vectors `(a, b, c) ∈ ℤ³`. The active dilations form one group
(`rank_one_active_scaling_derived`), so each mechanical quantity has one integer weight; `π_QEG` sends `L`, `T`, `M`
to `1`. Its kernel has rank two, spanned by the classes of a velocity `L T⁻¹` and of a length per unit mass `L M⁻¹`
(`piQEG_ker`). Evaluated on the dimensions of mass and action it gives the degrees of the modal table at `D = 4`:
`p_m = 1` and `p_𝒮 = D − 2 = 2` (`piQEG_degrees`).
-/

@[expose] public section

namespace QEG.PaperI

/-- `π_QEG(L^a T^b M^c) = a + b + c` -/
def piQEG : (Fin 3 → ℤ) →+ ℤ where
  toFun v := v 0 + v 1 + v 2
  map_zero' := by simp
  map_add' v w := by simp; ring

/-- the dimensions `L`, `T`, `M` -/
def dimL : Fin 3 → ℤ := ![1, 0, 0]
def dimT : Fin 3 → ℤ := ![0, 1, 0]
def dimM : Fin 3 → ℤ := ![0, 0, 1]

theorem piQEG_generators : piQEG dimL = 1 ∧ piQEG dimT = 1 ∧ piQEG dimM = 1 := by
  simp [piQEG, dimL, dimT, dimM]

/-- **The kernel of `π_QEG` is spanned by a velocity `L T⁻¹` and a length per unit mass `L M⁻¹`.** -/
theorem piQEG_ker (v : Fin 3 → ℤ) :
    piQEG v = 0 ↔ ∃ a b : ℤ, v = a • (dimL - dimT) + b • (dimL - dimM) := by
  constructor
  · intro h
    have h' : v 0 + v 1 + v 2 = 0 := h
    refine ⟨-v 1, -v 2, funext fun i => ?_⟩
    fin_cases i <;> simp [dimL, dimT, dimM] <;> omega
  · rintro ⟨a, b, rfl⟩
    simp [piQEG, dimL, dimT, dimM]

/-- **`π_QEG` gives the degrees of the modal table at `D = 4`**: mass `M` has weight `p_m = 1`, and action
`M L² T⁻¹` has weight `p_𝒮 = D − 2 = 2`, the degrees of `modal_degree_table`. -/
theorem piQEG_degrees (D pm : ℤ) (hD : D = 4) (hpm : pm = D - 3) :
    piQEG dimM = pm ∧ piQEG (dimM + 2 • dimL - dimT) = D - 2 := by
  subst hD; subst hpm
  constructor <;> simp [piQEG, dimL, dimT, dimM]

end QEG.PaperI
