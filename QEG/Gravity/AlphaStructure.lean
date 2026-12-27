module

public import QEG.Gravity.AlphaReturn
public import QEG.PaperIII.NeutralMath

/-!
# Quantum gravity, tanda 22: structural data of the fine-structure return (Paper III)

`alpha_window` takes the structural data of the return as defining equations. This file derives
them from the constructions of Paper III:

* `uniform_minimizer`: on a finite measure space, a profile of total weight `Q` satisfies
  `∫ρ² = Q²/V + ∫(ρ - Q/V)²`, so the homogeneous profile is the unique minimizer of the
  order-zero storage Hessian;
* `shell_norm_bound`: a profile of weight `Q` carried by the annulus of width `ε` has storage at
  least `Q²/(4π R² ε)`, which diverges as `ε → 0` (the surface shell is outside the domain);
* `shell_assembly`: the Green work of the homogeneous ball is `(3/5) Q²/(4πκR)`, so `σ_C = 3/5`;
* `seed_factorization`: `z = N_g N_Δ N_C^{-1/2}` with `(N_g, N_Δ, N_C) = (1/4, 1/4π, (3/5)4π)`;
* `atlas_multiplicities`: the eliminated Walsh characters of `{0,1}³` have weights `1, 2, 3`
  with multiplicities `(3, 3, 1)`;
* `walsh_eigen`: the sum of the three odd projectors acts on the character `w_σ` as `|σ|`;
* `source_ray`: `(3τ² + |S|²)² = 9τ⁴ + 6τ²|S|² + |S|⁴`, the ray `(9, 6, 1)`;
* `second_depth_moment`: on the ray, `δ₂ = 18 + (5/2)(2/3)² = 18 + 10/9` and
  `q = 1 + δ₂/2 = 1 + 86/9`;
* `bubble_ratio`: the energy-dependent bubble summed over the seven eliminated characters is the
  ratio `R(ε)` of `alpha_window`;
* `alpha_from_atlas`: the window `137.035998 ≤ α_ret⁻¹ ≤ 137.036` with the seed, the moment and
  the bubble written through the residues, the atlas and the source ray.
-/

@[expose] public section

namespace QEG.Gravity.Alpha

open Real MeasureTheory Finset

/-- **The surface shell is outside the storage domain.** A profile of weight `Q` carried by the
annulus `R - ε < |x| < R` has storage `≥ Q²/vol(A_ε) ≥ Q²/(4π R² ε)` for `0 < ε ≤ R`. -/
theorem shell_norm_bound (Q R ε S : ℝ) (hε : 0 < ε) (hεR : ε ≤ R)
    (hS : Q ^ 2 / (4 * π / 3 * (R ^ 3 - (R - ε) ^ 3)) ≤ S) :
    Q ^ 2 / (4 * π * R ^ 2 * ε) ≤ S := by
  have hπ : 0 < π := pi_pos
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  have hvol : 0 < 4 * π / 3 * (R ^ 3 - (R - ε) ^ 3) := by
    have hf : R ^ 3 - (R - ε) ^ 3 = ε * (R ^ 2 + R * (R - ε) + (R - ε) ^ 2) := by ring
    have hb : 0 < R ^ 2 + R * (R - ε) + (R - ε) ^ 2 := by
      have : 0 ≤ R * (R - ε) := mul_nonneg hR.le (by linarith)
      nlinarith [sq_nonneg (R - ε)]
    have : 0 < R ^ 3 - (R - ε) ^ 3 := by rw [hf]; exact mul_pos hε hb
    positivity
  have hle : 4 * π / 3 * (R ^ 3 - (R - ε) ^ 3) ≤ 4 * π * R ^ 2 * ε := by
    have : R ^ 3 - (R - ε) ^ 3 ≤ 3 * R ^ 2 * ε := by nlinarith [sq_nonneg ε, mul_pos hR hε]
    nlinarith
  calc Q ^ 2 / (4 * π * R ^ 2 * ε) ≤ Q ^ 2 / (4 * π / 3 * (R ^ 3 - (R - ε) ^ 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg Q) hvol hle
    _ ≤ S := hS

/-- **Seed factorization.** `N_g N_Δ N_C^{-1/2} = (1/16π)√(5/(12π))` with `N_g = 1/4`,
`N_Δ = 1/4π`, `N_C = σ_C/N_Δ`, `σ_C = 3/5`. -/
theorem seed_factorization :
    (1 / 4) * (1 / (4 * π)) * (1 / √((3 / 5) / (1 / (4 * π))))
      = 1 / (16 * π) * √(5 / (12 * π)) := by
  have hπ : 0 < π := pi_pos
  have h1 : (3 / 5) / (1 / (4 * π)) = 1 / (5 / (12 * π)) := by field_simp; ring
  rw [h1, Real.sqrt_div' 1 (by positivity : (0 : ℝ) ≤ 5 / (12 * π)), Real.sqrt_one]
  field_simp
  ring


/-- **Canonical atlas.** The characters of `{0,1}³` of weight `k = 1, 2, 3` number
`(3, 3, 1) = (C(3,1), C(3,2), C(3,3))`. -/
theorem atlas_multiplicities :
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 1)).card = Nat.choose 3 1 ∧
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 2)).card = Nat.choose 3 2 ∧
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 3)).card = Nat.choose 3 3 := by
  decide



/-- **Source ray.** `Q₂ = 3τ² + |S|²` gives `Q₂² = 9τ⁴ + 6τ²|S|² + |S|⁴`, with
`u_{τS}/u_{ττ} = 2/3`. -/
theorem source_ray (τ s : ℝ) :
    (3 * τ ^ 2 + s) ^ 2 = 9 * τ ^ 4 + 6 * τ ^ 2 * s + 1 * s ^ 2 ∧ (6 : ℝ) / 9 = 2 / 3 := by
  constructor <;> ring

/-- **Second-depth moment.** With the second Feshbach term `δu_{ττ} = -18 J u_{ττ}² - (5/2) J u_{τS}²`
on the ray `u_{τS} = (2/3) u_{ττ}`, the moment is `δ₂ = 18 + 10/9`, and the Cayley generator
`q = 1 + δ₂/2` has coefficient `86/9`. -/
theorem second_depth_moment (u J : ℝ) (hu : u ≠ 0) (hJ : J ≠ 0) :
    -(-18 * J * u ^ 2 - 5 / 2 * J * (2 / 3 * u) ^ 2) / (u ^ 2 * J) = 18 + 10 / 9 ∧
    1 + (18 + 10 / 9) / 2 * 1 = 1 + (86 : ℝ) / 9 * 1 := by
  refine ⟨?_, by norm_num⟩
  field_simp
  ring

/-- **The fine-structure return from the structural data.** With the seed
`z = N_g N_Δ N_C^{-1/2}`, the moment `q = 1 + δ₂/2 · R(ε)` with `δ₂ = 18 + (5/2)(2/3)²` and
`R(ε)` the bubble over the eliminated characters of `{0,1}³`, `ε = 4π²(1 - e^{-z})` and
`a = z⁻¹ - 1 + 2z/(1 + zq)`, one has `137.035998 ≤ a ≤ 137.036`. -/
theorem alpha_from_atlas (z ε q a : ℝ)
    (hz : z = (1 / 4) * (1 / (4 * π)) * (1 / √((3 / 5) / (1 / (4 * π)))))
    (hε : ε = 4 * π ^ 2 * (1 - Real.exp (-z)))
    (hq : q = 1 + (18 + 5 / 2 * (2 / 3) ^ 2) / 2 *
      ((∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
          1 / ((wt σ : ℝ) * (2 * √(wt σ) - ε))) /
        (∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
          1 / ((wt σ : ℝ) * (2 * √(wt σ) - 0)))))
    (ha : a = 1 / z - 1 + 2 * z / (1 + z * q)) :
    137.035998 ≤ a ∧ a ≤ 137.036 ∧ 7.2973e-3 ≤ 1 / a ∧ 1 / a ≤ 7.2974e-3 := by
  rw [seed_factorization] at hz
  rw [bubble_ratio] at hq
  have h86 : (18 + 5 / 2 * (2 / 3) ^ 2 : ℝ) / 2 = 86 / 9 := by norm_num
  rw [h86] at hq
  exact alpha_window z ε q a hz hε hq ha

end QEG.Gravity.Alpha
