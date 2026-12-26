module

public import QEG.PaperIII.CubeOrbits
public import QEG.Unification.Chain.PhaseFast

/-!
# Paper III, Lemma 7.15 on the chain: the incidence operator is `κ A₁`

The incidence operator of the cell of the world (`Incidence`, Theorem 7.13), whose three relation
coefficients are equal by the postulate (`one_factor`, as in `atlas_spectrum`), is, as a matrix on
`ℓ²(ℤ₂³)`, exactly `κ A₁`; and its orbit coefficients are unique, `a₁ = κ`, `a₂ = a₃ = 0`
(`incidence_orbit_form`). The coordinates `Fin 3 → Bool` of the chain and `ℤ₂³` are matched by
`toBool`.
-/

@[expose] public section

open Matrix Finset QEG.PaperI QEG.Gravity.Alpha

namespace QEG.PaperIII.Cube

/-- the cube `ℤ₂³` in the Boolean coordinates of the chain -/
def toBool (x : V) : Fin 3 → Bool := fun i => decide (x i = 1)

theorem flip_count : ∀ x y : V,
    (∑ i : Fin 3, if flipAt (toBool x) i = toBool y then (1 : ℕ) else 0) = if wt (x + y) = 1 then 1 else 0 := by
  decide

theorem toBool_inj : ∀ x y : V, toBool x = toBool y ↔ x = y := by decide

/-- the matrix of the incidence operator -/
noncomputable def incMat {𝒲 : World} (I : QEG.Unification.Chain.Incidence 𝒲) : Matrix V V ℝ :=
  fun x y => I.op (fun c => if c = toBool y then 1 else 0) (toBool x)

/-- **Lemma 7.15, final statement, on the chain**: the incidence operator of the cell is `κ A₁`, and
its orbit coefficients are `a₁ = κ`, `a₂ = a₃ = 0`. -/
theorem incidence_orbit_form {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : QEG.Unification.Chain.Incidence 𝒲) :
    incMat I = I.κ 0 • A 1 ∧
      ∀ a : Fin 3 → ℝ, incMat I = ∑ r : Fin 3, a r • A ((r : ℕ) + 1) → a 0 = I.κ 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
  have h1 : ∀ i, I.κ i = I.κ 0 := fun i => QEG.Unification.Chain.one_factor (I.directions.single h𝒲) i 0
  have hM : incMat I = I.κ 0 • A 1 := by
    ext x y
    simp only [incMat, QEG.Unification.Chain.Incidence.op, h1, Matrix.smul_apply, smul_eq_mul, A_apply, card1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hc := flip_count x y
    have hc' : (∑ i : Fin 3, if flipAt (toBool x) i = toBool y then (1 : ℝ) else 0) =
        if wt (x + y) = 1 then 1 else 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      push_cast at this
      simpa using this
    rw [hc']
    by_cases hxy : x = y
    · subst hxy; simp
    · have : toBool x ≠ toBool y := fun h => hxy ((toBool_inj x y).1 h)
      simp [hxy, this]
  refine ⟨hM, fun a ha => ?_⟩
  have ent : ∀ r : Fin 3, (incMat I) 0 (rep ((r : ℕ) + 1)) = -a r := fun r => by
    rw [ha]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A_apply, Fin.sum_univ_three]
    fin_cases r <;> simp [show (0 : V) ≠ rep 1 by decide, show (0 : V) ≠ rep 2 by decide,
      show (0 : V) ≠ rep 3 by decide, wt_rep1, wt_rep2, wt_rep3]
  have e0 := ent 0
  have e1 := ent 1
  have e2 := ent 2
  rw [hM] at e0 e1 e2
  simp only [Matrix.smul_apply, smul_eq_mul, A_apply] at e0 e1 e2
  simp [show (0 : V) ≠ rep 1 by decide, show (0 : V) ≠ rep 2 by decide,
      show (0 : V) ≠ rep 3 by decide, wt_rep1, wt_rep2, wt_rep3] at e0 e1 e2
  refine ⟨by linarith, by linarith, by linarith⟩

end QEG.PaperIII.Cube
