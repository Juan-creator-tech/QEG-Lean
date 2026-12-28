module

public import Mathlib

/-!
# Paper IV, Theorem 13.4: stresses and bounded curvature of the regular core
(neutral copy of the corresponding part of `Partials3`)
-/

@[expose] public section

open Filter Topology Matrix

namespace QEG.PaperIV.RegularCoreN

/-! ## Regular static metric: stresses and bounded curvature (Thm. `thm:regularbh`) -/

/-- **Bounded curvature components**: for `f = 1 − r_s r²/(r³ + r_c³)` the orthonormal-frame
curvature components `(1 − f)/r²`, `f'/r` and `f''` are bounded on `r > 0` (by `r_s/r_c³`,
`2r_s/r_c³`, `7r_s/r_c³`), so every polynomial curvature invariant is bounded. -/
theorem regular_curvature_bounded {rs rc : ℝ} (hrs : 0 < rs) (hrc : 0 < rc) {r : ℝ} (hr : 0 < r) :
    let D := r ^ 3 + rc ^ 3
    |rs * r ^ 2 / D / r ^ 2| ≤ rs / rc ^ 3 ∧
    |rs * (2 * rc ^ 3 - r ^ 3) / D ^ 2| ≤ 2 * rs / rc ^ 3 ∧
    |rs * (2 * rc ^ 6 - 14 * rc ^ 3 * r ^ 3 + 2 * r ^ 6) / D ^ 3| ≤ 7 * rs / rc ^ 3 := by
  intro D
  have ha : 0 < rc ^ 3 := by positivity
  have hr3 : 0 < r ^ 3 := by positivity
  have hD : 0 < D := by positivity
  have hDa : rc ^ 3 ≤ D := by simp only [D]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show rs * r ^ 2 / D / r ^ 2 = rs / D by field_simp, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left hrs.le ha hDa
  · have hb : |2 * rc ^ 3 - r ^ 3| ≤ 2 * D := by
      rw [abs_le]; constructor <;> simp only [D] <;> linarith
    rw [abs_div, abs_mul, abs_of_pos hrs, abs_of_pos (by positivity : 0 < D ^ 2)]
    calc rs * |2 * rc ^ 3 - r ^ 3| / D ^ 2 ≤ rs * (2 * D) / D ^ 2 := by
          gcongr
      _ = 2 * rs / D := by field_simp
      _ ≤ 2 * rs / rc ^ 3 := div_le_div_of_nonneg_left (by positivity) ha hDa
  · have hb : |2 * rc ^ 6 - 14 * rc ^ 3 * r ^ 3 + 2 * r ^ 6| ≤ 7 * D ^ 2 := by
      have e : D ^ 2 = rc ^ 6 + 2 * rc ^ 3 * r ^ 3 + r ^ 6 := by simp only [D]; ring
      have h6 : 0 ≤ rc ^ 3 * r ^ 3 := by positivity
      have h6' : 0 ≤ rc ^ 6 := by positivity
      have h6'' : 0 ≤ r ^ 6 := by positivity
      rw [abs_le, e]; constructor <;> nlinarith
    rw [abs_div, abs_mul, abs_of_pos hrs, abs_of_pos (by positivity : 0 < D ^ 3)]
    calc rs * |2 * rc ^ 6 - 14 * rc ^ 3 * r ^ 3 + 2 * r ^ 6| / D ^ 3 ≤ rs * (7 * D ^ 2) / D ^ 3 := by
          gcongr
      _ = 7 * rs / D := by field_simp
      _ ≤ 7 * rs / rc ^ 3 := div_le_div_of_nonneg_left (by positivity) ha hDa

/-- **Stresses of the compliance profile**: with `m(r) = Mr³/(r³ + r_c³)`, the Einstein equations
of a static spherically symmetric metric `f = 1 − 2Gm/(c²r)` (`ρ = m'/(4πr²)`, `p_r = −ρc²`,
`p_t = −c²m''/(8πr)`, standard) give `ρ = 3Mr_c³/(4π(r³ + r_c³)²)` and
`p_t/(ρc²) = (2r³ − r_c³)/(r³ + r_c³)`. -/
theorem regular_stresses {M rc c : ℝ} (hM : 0 < M) (hrc : 0 < rc) (hc : 0 < c) {r : ℝ}
    (hr : 0 < r) :
    let D := r ^ 3 + rc ^ 3
    let m := fun s : ℝ => M * s ^ 3 / (s ^ 3 + rc ^ 3)
    let m1 := fun s : ℝ => 3 * M * rc ^ 3 * s ^ 2 / (s ^ 3 + rc ^ 3) ^ 2
    HasDerivAt m (m1 r) r ∧
    HasDerivAt m1 (6 * M * rc ^ 3 * r * (rc ^ 3 - 2 * r ^ 3) / D ^ 3) r ∧
    m1 r / (4 * Real.pi * r ^ 2) = 3 * M * rc ^ 3 / (4 * Real.pi * D ^ 2) ∧
    (-(c ^ 2 * (6 * M * rc ^ 3 * r * (rc ^ 3 - 2 * r ^ 3) / D ^ 3)) / (8 * Real.pi * r)) /
        (c ^ 2 * (m1 r / (4 * Real.pi * r ^ 2))) = (2 * r ^ 3 - rc ^ 3) / D := by
  intro D m m1
  have hD : 0 < D := by positivity
  have hDs : ∀ s : ℝ, 0 < s → 0 < s ^ 3 + rc ^ 3 := fun s hs => by positivity
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnum : HasDerivAt (fun s : ℝ => M * s ^ 3) (M * (3 * r ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).const_mul M
    have hden : HasDerivAt (fun s : ℝ => s ^ 3 + rc ^ 3) (3 * r ^ 2) r := by
      simpa using (hasDerivAt_pow 3 r).add_const (rc ^ 3)
    convert hnum.div hden (hDs r hr).ne' using 1
    simp only [m1]; field_simp; ring
  · have hnum : HasDerivAt (fun s : ℝ => 3 * M * rc ^ 3 * s ^ 2) (3 * M * rc ^ 3 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (3 * M * rc ^ 3)
    have hden : HasDerivAt (fun s : ℝ => (s ^ 3 + rc ^ 3) ^ 2)
        (6 * r ^ 5 + 6 * rc ^ 3 * r ^ 2) r := by
      have h6 := hasDerivAt_pow 6 r
      have h3 := (hasDerivAt_pow 3 r).const_mul (2 * rc ^ 3)
      have := (h6.add h3).add_const (rc ^ 6)
      convert this using 1
      · funext s; simp only [Pi.add_apply]; ring
      · push_cast; ring
    convert hnum.div hden (pow_ne_zero 2 (hDs r hr).ne') using 1
    simp only [D]; field_simp; ring
  · simp only [m1, D]; field_simp
  · simp only [m1, D]; field_simp; ring


end QEG.PaperIV.RegularCoreN
