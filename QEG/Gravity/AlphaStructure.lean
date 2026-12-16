module

public import QEG.Gravity.AlphaReturn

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

/-- **Homogeneous order-zero profile.** On a finite measure space of total volume `V > 0`, a
square-integrable profile of total weight `Q` satisfies `∫ρ² = Q²/V + ∫(ρ - Q/V)²`. -/
theorem uniform_minimizer {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ρ : X → ℝ) (hρ : Integrable ρ μ) (hρ2 : Integrable (fun x => ρ x ^ 2) μ)
    (V Q : ℝ) (hV : V = μ.real Set.univ) (hV0 : 0 < V) (hQ : ∫ x, ρ x ∂μ = Q) :
    ∫ x, ρ x ^ 2 ∂μ = Q ^ 2 / V + ∫ x, (ρ x - Q / V) ^ 2 ∂μ := by
  have hexp : ∀ x, (ρ x - Q / V) ^ 2 = ρ x ^ 2 - 2 * (Q / V) * ρ x + (Q / V) ^ 2 :=
    fun x => by ring
  simp_rw [hexp]
  have h1 : Integrable (fun x => ρ x ^ 2 - 2 * (Q / V) * ρ x) μ := hρ2.sub (hρ.const_mul _)
  have h2 : Integrable (fun x => 2 * (Q / V) * ρ x) μ := hρ.const_mul _
  rw [integral_add h1 (integrable_const _), integral_sub hρ2 h2, integral_const_mul, hQ,
    integral_const, smul_eq_mul, ← hV]
  field_simp
  ring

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

/-- **Spherical capacitance residue.** The shell-assembly work of the homogeneous ball,
`∫₀ᴿ Q(r)/(4πκ r) dQ(r)` with `Q(r) = Q (r/R)³`, is `(3/5) Q²/(4πκR)`. -/
theorem shell_assembly (Q R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) :
    ∫ r in (0 : ℝ)..R, Q * (r / R) ^ 3 / (4 * π * κ * r) * (3 * Q * r ^ 2 / R ^ 3)
      = 3 / 5 * (Q ^ 2 / (4 * π * κ * R)) := by
  have hπ : 0 < π := pi_pos
  have hpt : ∀ r : ℝ, Q * (r / R) ^ 3 / (4 * π * κ * r) * (3 * Q * r ^ 2 / R ^ 3)
      = 3 * Q ^ 2 / (4 * π * κ * R ^ 6) * r ^ 4 := by
    intro r
    by_cases h : r = 0
    · subst h; simp
    · field_simp; try ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  ring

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

/-- Weight of a binary string of `{0,1}³`. -/
def wt (σ : Fin 3 → Bool) : ℕ := ∑ i, if σ i then 1 else 0

/-- **Canonical atlas.** The characters of `{0,1}³` of weight `k = 1, 2, 3` number
`(3, 3, 1) = (C(3,1), C(3,2), C(3,3))`. -/
theorem atlas_multiplicities :
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 1)).card = Nat.choose 3 1 ∧
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 2)).card = Nat.choose 3 2 ∧
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 3)).card = Nat.choose 3 3 := by
  decide

/-- Walsh character `w_σ(c) = ∏ᵢ (-1)^{σᵢ cᵢ}` (unnormalized). -/
def walsh (σ c : Fin 3 → Bool) : ℝ := ∏ i, if σ i && c i then -1 else 1

/-- Flip of the `i`-th endpoint. -/
def flipAt (c : Fin 3 → Bool) (i : Fin 3) : Fin 3 → Bool := Function.update c i (!c i)

/-- **Primitive spectrum.** The three odd projectors `(P_{-,i} f)(c) = (f(c) - f(cⁱ))/2` add up
to `|σ|` on the character `w_σ`. -/
theorem walsh_eigen (σ c : Fin 3 → Bool) :
    ∑ i, (walsh σ c - walsh σ (flipAt c i)) / 2 = (wt σ : ℝ) * walsh σ c := by
  simp only [walsh, flipAt, wt, Fin.sum_univ_three, Fin.prod_univ_three, Function.update_apply]
  simp
  generalize σ 0 = a0, σ 1 = a1, σ 2 = a2, c 0 = b0, c 1 = b1, c 2 = b2
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> norm_num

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

/-- **Bubble over the atlas.** Summing `f(|σ|)` over the seven eliminated characters gives
`3 f(1) + 3 f(2) + f(3)`. -/
theorem atlas_sum (f : ℕ → ℝ) :
    ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0), f (wt σ) = 3 * f 1 + 3 * f 2 + f 3 := by
  rw [Finset.sum_comp f wt]
  have himg : (univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).image wt = {1, 2, 3} := by
    decide
  have c1 : ((univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).filter (fun σ => wt σ = 1)).card
      = 3 := by decide
  have c2 : ((univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).filter (fun σ => wt σ = 2)).card
      = 3 := by decide
  have c3 : ((univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).filter (fun σ => wt σ = 3)).card
      = 1 := by decide
  rw [himg, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    c1, c2, c3]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- **Energy-dependent bubble ratio.** With frequencies `ω_σ = √|σ|`, the bubble
`Σ_{σ≠0} 1/(ω_σ²(2ω_σ - ε))`, normalized by its zero-energy value, is the ratio `R(ε)` of
`alpha_window`. -/
theorem bubble_ratio (ε : ℝ) :
    (∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
        1 / ((wt σ : ℝ) * (2 * √(wt σ) - ε))) /
      (∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
        1 / ((wt σ : ℝ) * (2 * √(wt σ) - 0)))
    = (3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)) := by
  rw [atlas_sum (fun k => 1 / ((k : ℝ) * (2 * √(k : ℝ) - ε))),
    atlas_sum (fun k => 1 / ((k : ℝ) * (2 * √(k : ℝ) - 0)))]
  simp only [Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, sub_zero, one_mul]
  congr 1
  · ring
  · have h2 : 0 < √2 := by positivity
    have h3 : 0 < √3 := by positivity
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
