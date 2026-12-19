module

public import Mathlib

/-!
# Paper IV: the director plane and its flat characters

Proposition `prop:chargedplaneorbit`, Proposition `prop:qegIVv29directorcharacter`,
Theorem `thm:spinstatistics`, Proposition `prop:qegIVcarrierinteger` (the homotopy groups are cited):

* `halfturn_action`, `quarterturn_action`: the half-turn acts on `(ε₊, ε×)` by `diag(1,−1)` and a
  rotation by `π/4` acts as the quarter turn `I`;
* `monodromy_anticommutes`: `I² = −1`, `T_πI = −IT_π`, `det T_π = −1`;
* `character_square`, `multiplier_null`: every flat character is `+1` on `γ_π²` and on null loops;
* `antipodal_degree_three`: the two lifts `S³ → S³` have the same degree.
-/

@[expose] public section

namespace QEG.PaperIV.DirectorPlane
open Matrix

/-- The transverse half-turn about `e₁`, the quarter-turn rotation of the tensor plane, and the
polarization basis `ε₊ = e₁e₁ − e₂e₂`, `ε× = e₁e₂ + e₂e₁`. -/
def Rhalf : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def epsPlus : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def epsCross : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
noncomputable def Rquarter : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2); Real.sqrt 2 / 2, Real.sqrt 2 / 2]

/-- **Real-plane monodromy** (Prop. `prop:chargedplaneorbit`): the half-turn acts on the tensor plane
by `ε₊ ↦ ε₊`, `ε× ↦ −ε×`, i.e. `T_π = diag(1, −1)`. -/
theorem halfturn_action :
    Rhalf * epsPlus * Rhalfᵀ = epsPlus ∧ Rhalf * epsCross * Rhalfᵀ = -epsCross := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Rhalf, epsPlus, epsCross, Matrix.mul_apply, Fin.sum_univ_two]

/-- A rotation by `π/4` in space rotates the tensor plane by `π/2`: `ε₊ ↦ ε×`, `ε× ↦ −ε₊`; the
quarter turn `I` of the tensor plane is this action. -/
theorem quarterturn_action :
    Rquarter * epsPlus * Rquarterᵀ = epsCross ∧ Rquarter * epsCross * Rquarterᵀ = -epsPlus := by
  have h : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Rquarter, epsPlus, epsCross, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]

/-- In the basis `(ε₊, ε×)`: `T_π = diag(1,−1)`, `I` the quarter turn, `I² = −1`, `T_πI = −IT_π` and
`det T_π = −1`: the plane bundle is nonorientable and `I` is a complex structure only on locally
oriented charts, conjugated by a change of local orientation. -/
theorem monodromy_anticommutes :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let I : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    I * I = -1 ∧ T * I = -(I * T) ∧ T.det = -1 := by
  intro T I
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [I, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T, I, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [T, Matrix.det_fin_two]

/-- **Flat characters on the director orbit** (Prop. `prop:qegIVv29directorcharacter`): a character
with `χ(γ_π) = ±1` takes `+1` on the `2π` rotation `γ_π²`. -/
theorem character_square {G : Type*} [Group G] (χ : G →* ℤˣ) (γ : G) : χ (γ ^ 2) = 1 := by
  rw [map_pow]; exact Int.units_sq (χ γ)

/-- **Rotation multiplier** (Thm. `thm:spinstatistics`): a character maps a null loop to `+1`. -/
theorem multiplier_null {G : Type*} [Group G] (χ : G →* ℤˣ) {g : G} (hg : g = 1) : χ g = 1 := by
  rw [hg, map_one]

/-- **Both lifts have the same degree** (Prop. `prop:qegIVcarrierinteger`): the antipodal map of
`S^n` has degree `(−1)^{n+1}`, which is `+1` for `n = 3`. -/
theorem antipodal_degree_three : (-1 : ℤ) ^ (3 + 1) = 1 := by norm_num

end QEG.PaperIV.DirectorPlane
