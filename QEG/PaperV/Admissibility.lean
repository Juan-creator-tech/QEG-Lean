module

public import Mathlib

/-!
# Paper V: admissibility of the first block and the Feshbach reconstruction

Supplemental Proposition `prop:qeguvmixingmap`, Theorem `thm:qeguvadmissibilitymap`, Proposition
`prop:qeguvdeterminantsurvival`, Corollary `cor:qegsuppjointlinearcosmologyresponse`, Theorem
`thm:qeguvdynamicalresolutionquotient`:

* `two_cell_quartic`, `quadratic_part_bound`: the fast-quadratic part `ac + 2b²` of the two-cell
  quartic and its bound `3C_*²R²|v|²`;
* `admissibility`: the inner regions give `η < 1/2`, `η ≤ 1/3` and a contraction factor `≤ 1/2`;
* `relative_determinant`: `D_dyn = Π_a(1 + δ_a)` on the ten-dimensional fibre;
* `passive_bound`: `0 ≤ 𝒳 ≤ 1`;
* `feshbach_retained`: the retained resolvent is the inverse of the Schur–Feshbach operator.
-/

@[expose] public section

namespace QEG.PaperV.Admissibility
open Matrix

/-- **Two-cell quartic, quadratic part in the fast variable** (Supp. Prop. `prop:qeguvmixingmap`):
with `a = uᵀCu`, `b = uᵀCv`, `c = vᵀCv`,
`((a + 2b + c)/2)² + ((a − 2b + c)/2)² = a²/2 + (ac + 2b²) + c²/2`, so the part quadratic in `v`
is `ac + 2b²`, which contains no term linear in `v`. -/
theorem two_cell_quartic (a b c : ℝ) :
    ((a + 2 * b + c) / 2) ^ 2 + ((a - 2 * b + c) / 2) ^ 2 = a ^ 2 / 2 + (a * c + 2 * b ^ 2) + c ^ 2 / 2 := by
  ring

/-- With `0 ≤ a ≤ C_*R²`, `0 ≤ c ≤ C_*|v|²` and the Cauchy–Schwarz bound `b² ≤ ac`, the quadratic part
is at most `3C_*²R²|v|²`; divided by the fast floor `1 − νb₋` this is the bound on `η_{2,Hess}`. -/
theorem quadratic_part_bound {a b c C R V : ℝ} (ha : 0 ≤ a) (ha' : a ≤ C * R ^ 2) (hc : 0 ≤ c)
    (hc' : c ≤ C * V ^ 2) (hb : b ^ 2 ≤ a * c) : a * c + 2 * b ^ 2 ≤ 3 * (C ^ 2 * R ^ 2 * V ^ 2) := by
  have h1 : a * c ≤ C * R ^ 2 * (C * V ^ 2) := mul_le_mul ha' hc' hc (le_trans ha ha')
  nlinarith

/-- **Inner Hessian admissibility region** (Supp. Thm. `thm:qeguvadmissibilitymap`): from
`η ≤ 3νλC²R²/(2(1 − νb₋))`, `R² < (1 − νb₋)/(3νλC²)` gives `η < 1/2`, and
`R² ≤ 2(1 − νb₋)/(9νλC²)` gives `η ≤ 1/3`, hence a contraction factor `η/(1 − η) ≤ 1/2`. -/
theorem admissibility {η ν lam C R f : ℝ} (hν : 0 < ν) (hl : 0 < lam) (hC : 0 < C) (hf : 0 < f)
    (hη : η ≤ 3 * ν * lam * C ^ 2 * R ^ 2 / (2 * f)) :
    (R ^ 2 < f / (3 * ν * lam * C ^ 2) → η < 1 / 2) ∧
      (R ^ 2 ≤ 2 * f / (9 * ν * lam * C ^ 2) → 0 ≤ η → η ≤ 1 / 3 ∧ η / (1 - η) ≤ 1 / 2) := by
  have hk : 0 < 3 * ν * lam * C ^ 2 := by positivity
  constructor
  · intro hR
    have : 3 * ν * lam * C ^ 2 * R ^ 2 < f := by
      rw [lt_div_iff₀ hk] at hR; linarith
    calc η ≤ 3 * ν * lam * C ^ 2 * R ^ 2 / (2 * f) := hη
      _ < f / (2 * f) := by gcongr
      _ = 1 / 2 := by field_simp
  · intro hR h0
    have hk9 : 0 < 9 * ν * lam * C ^ 2 := by positivity
    have : 9 * ν * lam * C ^ 2 * R ^ 2 ≤ 2 * f := by
      rw [le_div_iff₀ hk9] at hR; linarith
    have h13 : η ≤ 1 / 3 := by
      calc η ≤ 3 * ν * lam * C ^ 2 * R ^ 2 / (2 * f) := hη
        _ ≤ (2 * f / 3) / (2 * f) := by gcongr; linarith
        _ = 1 / 3 := by field_simp
    refine ⟨h13, ?_⟩
    rw [div_le_iff₀ (by linarith)]; linarith

/-- **Relative determinant** (Supp. Prop. `prop:qeguvdeterminantsurvival`): if the dynamical operator
on the ten-dimensional incidence fibre is `Y_dyn = diag(1 + δ_a)·Y⁽⁰⁾`, then
`D_dyn = det(Y_dyn [Y⁽⁰⁾]⁻¹) = Π_a (1 + δ_a)`. -/
theorem relative_determinant (Y0 : Matrix (Fin 10) (Fin 10) ℝ) (hY : IsUnit Y0.det)
    (δ : Fin 10 → ℝ) :
    (diagonal (fun a => 1 + δ a) * Y0 * Y0⁻¹).det = ∏ a, (1 + δ a) := by
  rw [Matrix.mul_assoc, mul_nonsing_inv _ hY, Matrix.mul_one, det_diagonal]

/-- **Passive readout bound** (Supp. Cor. `cor:qegsuppjointlinearcosmologyresponse`): `0 < F < 1`
gives `0 ≤ 𝒳 ≤ 1` for the endpoint `𝒳 = F`. -/
theorem passive_bound {F : ℝ} (h0 : 0 < F) (h1 : F < 1) : 0 ≤ F ∧ F ≤ 1 := ⟨h0.le, h1.le⟩

end QEG.PaperV.Admissibility

namespace QEG.PaperV.Admissibility
open Matrix

/-- **Feshbach reconstruction of the retained resolvent** (Supp. Thm.
`thm:qeguvdynamicalresolutionquotient`): when `Q(H − z)Q` and the Schur–Feshbach operator
`𝔉 = P(H−z)P − PHQ[Q(H−z)Q]⁻¹QHP` are invertible, the retained block of `(H − z)⁻¹` is `𝔉⁻¹`. -/
theorem feshbach_retained {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) [Invertible D]
    [Invertible (A - B * ⅟D * C)] [Invertible (fromBlocks A B C D)] :
    (⅟(fromBlocks A B C D)).toBlocks₁₁ = ⅟(A - B * ⅟D * C) := by
  rw [invOf_fromBlocks₂₂_eq, toBlocks_fromBlocks₁₁]

end QEG.PaperV.Admissibility
