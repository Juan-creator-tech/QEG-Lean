module

public import Mathlib

/-!
# Paper IV, Supplement: the primitive neutral descendant (neutral copy, Mathlib only)

* `invariant_projector` (Supp. Prop. `prop:qegneutraldescendant`(V1)): a projector of `ℝ³` invariant
  under every rotation, marked by no constructed datum, is `0` or the isotropic closure `1`, with one
  neutral incidence per direction (rotations `S1`, `S2`, `Cy` of `SO(3)`, `mem_SO3`);
* `neutrino_mass` (Supp. Prop. `thm:qegneutrinoCOne`): three incidences each with `α`, the residue
  `N_g = 1/4` once and a rank-one unit-character vertex give `m_ν = ¼m_eα³(1 + α)`, `C₁^ν = 1`;
* `neutral_alternatives`: no residue, two passages through `N_g`, or one factor `α` fewer or more,
  all differ.
-/

@[expose] public section
namespace QEG.PaperIV.NeutralDescendantN
open Matrix

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

theorem mem_SO3 (R : M3) (hR : Rᵀ * R = 1) (hd : R.det = 1) :
    R ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  exact ⟨by simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hR, hd⟩

def S1 : M3 := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
def S2 : M3 := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
def Cy : M3 := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

theorem S1_SO : S1 ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  mem_SO3 _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [S1, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [S1, det_fin_three])
theorem S2_SO : S2 ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  mem_SO3 _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [S2, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [S2, det_fin_three])
theorem Cy_SO : Cy ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  mem_SO3 _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [Cy, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Cy, det_fin_three])

/-- **A rotation-invariant closure projector is `0` or `1`** (Supp. Prop.
`prop:qegneutraldescendant`(V1)): a projector of `ℝ³` that commutes with every rotation (it is marked
by no constructed datum) is `0` or the isotropic closure `1`. -/
theorem invariant_projector (P : M3) (hP : P * P = P)
    (hinv : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R * P * Rᵀ = P) : P = 0 ∨ P = 1 := by
  have h1 := hinv S1 S1_SO; have h2 := hinv S2 S2_SO; have h3 := hinv Cy Cy_SO
  have e : ∀ i j, P i j = P i j := fun _ _ => rfl
  have g1 := fun i j => congrFun (congrFun h1 i) j
  have g2 := fun i j => congrFun (congrFun h2 i) j
  have g3 := fun i j => congrFun (congrFun h3 i) j
  simp only [S1, S2, Cy, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply] at g1 g2 g3
  have o01 := g1 0 1; have o02 := g1 0 2; have o10 := g1 1 0; have o20 := g1 2 0
  have o12 := g2 1 2; have o21 := g2 2 1
  have d0 := g3 0 0; have d1 := g3 1 1
  simp at o01 o02 o10 o20 o12 o21 d0 d1
  have hc : P = P 0 0 • (1 : M3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hsq := congrFun (congrFun hP 0) 0
  rw [hc] at hsq; simp [Matrix.mul_apply, Fin.sum_univ_three] at hsq
  have : P 0 0 = 0 ∨ P 0 0 = 1 := by
    have : P 0 0 * (P 0 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases this with h | h
  · left; rw [hc, h, zero_smul]
  · right; rw [hc, h, one_smul]

/-- **(V1)–(V2) and the unit-character correction** (Supp. Props. `prop:qegneutraldescendant`,
`thm:qegneutrinoCOne`): three incidences each with one factor `α`, the residue `N_g = 1/4` passed
once, and one rank-one vertex of unit character (trace one): `m_ν = ¼ m_e α³ (1 + α)` at first order,
`C₁^ν = 1`. -/
theorem neutrino_mass (me α : ℝ) :
    (1 / 4 : ℝ) * α * α * α * me * (1 + (1 : Matrix (Fin 1) (Fin 1) ℝ).trace * α) =
      1 / 4 * me * α ^ 3 * (1 + α) := by
  rw [Matrix.trace_one, Fintype.card_fin]; push_cast; ring

/-- **Excluded readings** (Remark `rem:neutralalternativesize`): no residue, two passages through
`N_g`, or one factor `α` fewer or more change the mass by `4`, `1/4`, `α⁻¹` and `α`. -/
theorem neutral_alternatives (me α : ℝ) (hme : me ≠ 0) (hα : α ≠ 0) (hα1 : α ≠ 1) :
    me * α ^ 3 ≠ 1 / 4 * me * α ^ 3 ∧ 1 / 16 * me * α ^ 3 ≠ 1 / 4 * me * α ^ 3 ∧
      1 / 4 * me * α ^ 2 ≠ 1 / 4 * me * α ^ 3 ∧ 1 / 4 * me * α ^ 4 ≠ 1 / 4 * me * α ^ 3 := by
  have h3 : me * α ^ 3 ≠ 0 := by positivity
  refine ⟨fun h => h3 (by linarith), fun h => h3 (by linarith), fun h => ?_, fun h => ?_⟩
  · have : me * α ^ 2 * (1 - α) = 0 := by linear_combination 4 * h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h3 (by rw [show me * α ^ 3 = me * α ^ 2 * α by ring, h', zero_mul])
    · exact hα1 (by linarith)
  · have : me * α ^ 3 * (α - 1) = 0 := by linear_combination 4 * h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h3 h'
    · exact hα1 (by linarith)

/-- **The descendant is the heaviest neutrino** (Suppl. Cor. «Primitive neutral descendant»): every
further neutral construction composes it with `k ≥ 1` primitive insertions, each with a factor
`α ∈ (0,1)`, so its mass `αᵏ m` is smaller. -/
theorem further_insertion_lighter {m α : ℝ} (hm : 0 < m) (h0 : 0 < α) (h1 : α < 1) {k : ℕ}
    (hk : 1 ≤ k) : α ^ k * m < m := by
  have : α ^ k < 1 := pow_lt_one₀ h0.le h1 (by omega)
  nlinarith

end QEG.PaperIV.NeutralDescendantN
