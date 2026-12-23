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

/-- **The weights are `π_QEG` of the laboratory dimensions** (l. 3675-3677). With the modal action of degree `D − 2`
(`modal_degree_table`, from the field action) and `D = 4` (`JointRealization.dimension_four`), the derived weights of
position and time (`1`, the generator of the dilations), of mass (`p_m`) and of action (`p_𝒮 = D − 2`) are `π_QEG` of
`L`, `T`, `M` and `M L² T⁻¹`. -/
theorem piQEG_degrees (m K J : ℝ) (hm : m ≠ 0) (hK : K ≠ 0) (hJ : J ≠ 0) (D pm pK pJ : ℤ)
    (hhom : ∀ q : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∀ lam : ℝ, 0 < lam →
        modalAction (lam ^ pm * m) (lam ^ pK * K) (lam ^ pJ * J) (dil lam q) =
          lam ^ (D - 2) * modalAction m K J q) (hD : D = 4) :
    piQEG dimL = 1 ∧ piQEG dimT = 1 ∧ piQEG dimM = pm ∧ piQEG (dimM + 2 • dimL - dimT) = D - 2 ∧ pJ = 0 := by
  obtain ⟨-, -, -, h4⟩ := modal_degree_table m K J hm hK hJ D pm pK pJ hhom
  obtain ⟨hpm, -, hpJ, hS, -, -⟩ := h4 hD
  refine ⟨by simp [piQEG, dimL], by simp [piQEG, dimT], ?_, ?_, hpJ⟩
  · rw [hpm]; simp [piQEG, dimM]
  · rw [hS]; simp [piQEG, dimL, dimT, dimM]

/-- **A quantity of degree zero is invariant under every dilation** (l. 3679-3681): its weight `π_QEG` vanishes
exactly when `λ^{π_QEG}` is `1` for every `λ > 0`, so its laboratory numeral depends only on the choice of units. -/
theorem degree_zero_invariant (v : Fin 3 → ℤ) :
    piQEG v = 0 ↔ ∀ lam : ℝ, 0 < lam → lam ^ piQEG v = 1 := by
  constructor
  · intro h lam _; rw [h, zpow_zero]
  · intro h
    have h2 := h 2 two_pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℝ) ^ piQEG v < 1 := zpow_lt_one_of_neg₀ (by norm_num) hlt
      linarith
    · have : 1 < (2 : ℝ) ^ piQEG v := one_lt_zpow₀ (by norm_num) hgt
      linarith

end QEG.PaperI
