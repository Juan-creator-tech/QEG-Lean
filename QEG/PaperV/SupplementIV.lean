module

public import Mathlib
public import QEG.PaperV.SupplementII

/-!
# Paper V, Supplemental Material: fourth block

* Exact spectral, symmetry and nesting properties of the block map (iii), (iv):
  `feshbach_gauge`, `feshbach_nested`.
* Exact local Hessian and local admissibility: `radW_partials`, `radial_hessian_floor`,
  `directional_hessian_floor`.
* Equilibrium asymmetry coefficients: `hasSum_alt_zeta_two`, `chiPlus_series`,
  `chiPlus_integral`, `chi_plus_zero` (`χ₊(0) = 1/6`; `χ₋(0) = 1/3` is in the second block).
* SI representative of the causal cell: `si_cell_representative`.
* Shear Hessian and cosmological curvature: `shear_hessian_matching`.
* Oriented fine-structure amplitude of one primitive record: `oriented_amplitude`.
* Localized and returned Maxwell triples: `maxwell_triples`.
* Finite Einstein-pole data (physical gap): `einstein_pole_gap`.
-/

@[expose] public section

open Real Filter Topology MeasureTheory Set

namespace QEG.PaperV

section FeshbachII
open Matrix

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
  [DecidableEq c]

/-- **Nested blocking** (Feshbach–Schur transitivity): eliminating the fast blocks at once equals
eliminating them in two steps. -/
theorem feshbach_nested (A : Matrix a a ℝ) (B : Matrix a b ℝ) (C : Matrix a c ℝ)
    (B' : Matrix b a ℝ) (D : Matrix b b ℝ) (E : Matrix b c ℝ)
    (C' : Matrix c a ℝ) (E' : Matrix c b ℝ) (F : Matrix c c ℝ)
    [Invertible F] [Invertible (D - E * ⅟F * E')] [Invertible (fromBlocks D E E' F)] :
    A - fromCols B C * ⅟(fromBlocks D E E' F) * fromRows B' C'
      = (A - C * ⅟F * C') - (B - C * ⅟F * E') * ⅟(D - E * ⅟F * E') * (B' - E * ⅟F * C') := by
  rw [invOf_fromBlocks₂₂_eq]
  simp only [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  set S := ⅟(D - E * ⅟F * E')
  set G := ⅟F
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- **Gauge preservation**: a block-diagonal generator commuting with `H` commutes with its
Feshbach map. -/
theorem feshbach_gauge (A : Matrix a a ℝ) (B : Matrix a b ℝ) (B' : Matrix b a ℝ)
    (D : Matrix b b ℝ) (C₁ : Matrix a a ℝ) (C₂ : Matrix b b ℝ) (hD : IsUnit D.det)
    (hA : C₁ * A = A * C₁) (hB : C₁ * B = B * C₂) (hB' : C₂ * B' = B' * C₁)
    (hDc : C₂ * D = D * C₂) :
    C₁ * (A - B * D⁻¹ * B') = (A - B * D⁻¹ * B') * C₁ := by
  have hinv : C₂ * D⁻¹ = D⁻¹ * C₂ := by
    have h1 : D⁻¹ * D = 1 := nonsing_inv_mul D hD
    have h2 : D * D⁻¹ = 1 := mul_nonsing_inv D hD
    calc C₂ * D⁻¹ = D⁻¹ * D * C₂ * D⁻¹ := by rw [h1, Matrix.one_mul]
      _ = D⁻¹ * (C₂ * D) * D⁻¹ := by rw [hDc]; simp only [Matrix.mul_assoc]
      _ = D⁻¹ * C₂ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, hA]
  congr 1
  calc C₁ * (B * D⁻¹ * B') = B * C₂ * D⁻¹ * B' := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    _ = B * D⁻¹ * (C₂ * B') := by rw [Matrix.mul_assoc B, hinv]; simp only [Matrix.mul_assoc]
    _ = B * D⁻¹ * B' * C₁ := by rw [hB']; simp only [Matrix.mul_assoc]

end FeshbachII


/-- The radial potential `W(x, r)` of the trace–shear block. -/
noncomputable def radW (a b lam κ x r : ℝ) : ℝ :=
  a / 2 * x ^ 2 + b / 2 * r ^ 2 + lam / 4 * (x ^ 2 + κ * r ^ 2) ^ 2

/-- **Exact local Hessian**: first and second partial derivatives of the radial potential. -/
theorem radW_partials (a b lam κ x r : ℝ) :
    HasDerivAt (fun x => radW a b lam κ x r) (a * x + lam * x * (x ^ 2 + κ * r ^ 2)) x ∧
    HasDerivAt (fun r => radW a b lam κ x r) (b * r + lam * κ * r * (x ^ 2 + κ * r ^ 2)) r ∧
    HasDerivAt (fun x => a * x + lam * x * (x ^ 2 + κ * r ^ 2)) (a + lam * (3 * x ^ 2 + κ * r ^ 2)) x ∧
    HasDerivAt (fun r => a * x + lam * x * (x ^ 2 + κ * r ^ 2)) (2 * lam * κ * x * r) r ∧
    HasDerivAt (fun r => b * r + lam * κ * r * (x ^ 2 + κ * r ^ 2))
      (b + lam * κ * (x ^ 2 + 3 * κ * r ^ 2)) r := by
  have hx2 := hasDerivAt_pow 2 x
  have hr2 := hasDerivAt_pow 2 r
  have hx3 := hasDerivAt_pow 3 x
  have hr3 := hasDerivAt_pow 3 r
  have hx4 := hasDerivAt_pow 4 x
  have hr4 := hasDerivAt_pow 4 r
  have hid := hasDerivAt_id x
  have hidr := hasDerivAt_id r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := ((hx2.const_mul (a / 2)).add_const (b / 2 * r ^ 2)).add
      (((hx4.add ((hx2.const_mul (2 * κ * r ^ 2)))).add_const (κ ^ 2 * r ^ 4)).const_mul (lam / 4))
    convert this using 1
    · funext y; simp only [radW, Pi.add_apply]; ring
    · push_cast; ring
  · have := ((hr2.const_mul (b / 2)).const_add (a / 2 * x ^ 2)).add
      ((((hr4.const_mul (κ ^ 2)).add (hr2.const_mul (2 * κ * x ^ 2))).const_add (x ^ 4)).const_mul (lam / 4))
    convert this using 1
    · funext y; simp only [radW, Pi.add_apply]; ring
    · push_cast; ring
  · have := (hid.const_mul a).add ((hx3.add (hid.const_mul (κ * r ^ 2))).const_mul lam)
    convert this using 1
    · funext y; simp only [Pi.add_apply, id]; ring
    · push_cast; ring
  · have := ((hr2.const_mul (lam * x * κ)).const_add (a * x + lam * x ^ 3))
    convert this using 1
    · funext y; ring
    · push_cast; ring
  · have := (hidr.const_mul b).add ((hr3.const_mul (lam * κ ^ 2)).add (hidr.const_mul (lam * κ * x ^ 2)))
    convert this using 1
    · funext y; simp only [Pi.add_apply, id]; ring
    · push_cast; ring

/-- **Hessian floor** of the trace–radial-shear block. -/
theorem radial_hessian_floor {a b lam κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < lam)
    (hκ : 0 < κ) (x r v₁ v₂ : ℝ) :
    min a b * (v₁ ^ 2 + v₂ ^ 2) ≤
      (a + lam * (3 * x ^ 2 + κ * r ^ 2)) * v₁ ^ 2 + 2 * (2 * lam * κ * x * r) * v₁ * v₂
        + (b + lam * κ * (x ^ 2 + 3 * κ * r ^ 2)) * v₂ ^ 2 ∧
    min a b ≤ b + lam * κ * (x ^ 2 + κ * r ^ 2) := by
  have hma := min_le_left a b
  have hmb := min_le_right a b
  constructor
  · have hsq : 0 ≤ (3 * x ^ 2 + κ * r ^ 2) * v₁ ^ 2 + 4 * κ * x * r * v₁ * v₂
        + κ * (x ^ 2 + 3 * κ * r ^ 2) * v₂ ^ 2 := by
      nlinarith [sq_nonneg (x * v₁ + κ * r * v₂), sq_nonneg (x * v₁), sq_nonneg (κ * r * v₂),
        mul_nonneg hκ.le (sq_nonneg (r * v₁ + x * v₂))]
    nlinarith [mul_nonneg hl.le hsq, mul_nonneg (sub_nonneg.mpr hma) (sq_nonneg v₁),
      mul_nonneg (sub_nonneg.mpr hmb) (sq_nonneg v₂)]
  · have : 0 ≤ lam * κ * (x ^ 2 + κ * r ^ 2) := by positivity
    linarith

/-- **Directional Hessian floor** of the full potential: along `(v₀, w)` at `(x, S)` the second
derivative `a v₀² + b|w|² + (λ/2)(2xv₀ + 2κ⟨S,w⟩)² + λ q (v₀² + κ|w|²)` dominates
`min(a,b)(v₀² + |w|²)`. -/
theorem directional_hessian_floor {a b lam κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < lam)
    (hκ : 0 < κ) (x v₀ s₀ s₁ s₂ : ℝ) (hs₀ : 0 ≤ s₀) (hs₂ : 0 ≤ s₂) :
    min a b * (v₀ ^ 2 + s₂) ≤ a * v₀ ^ 2 + b * s₂ + lam / 2 * (2 * x * v₀ + 2 * κ * s₁) ^ 2
      + lam * (x ^ 2 + κ * s₀) * (v₀ ^ 2 + κ * s₂) := by
  have hma := min_le_left a b
  have hmb := min_le_right a b
  have h1 : 0 ≤ lam / 2 * (2 * x * v₀ + 2 * κ * s₁) ^ 2 := by positivity
  have h2 : 0 ≤ lam * (x ^ 2 + κ * s₀) * (v₀ ^ 2 + κ * s₂) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hma) (sq_nonneg v₀), mul_nonneg (sub_nonneg.mpr hmb) hs₂]

/-- `Σ (−1)ⁿ / n² = −π²/12`. -/
theorem hasSum_alt_zeta_two : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (1 / (n : ℝ) ^ 2)) (-(π ^ 2 / 12)) := by
  set g : ℕ → ℝ := fun n => ((-1 : ℝ) ^ n + 1) * (1 / (n : ℝ) ^ 2)
  have hsupp : ∀ n ∉ Set.range (fun m : ℕ => 2 * m), g n = 0 := by
    intro n hn
    have hodd : Odd n := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | h
      · exact absurd ⟨m, show 2 * m = n by omega⟩ hn
      · exact h
    simp [g, hodd.neg_one_pow]
  have hcomp : HasSum (g ∘ fun m : ℕ => 2 * m) (π ^ 2 / 12) := by
    have := hasSum_zeta_two.mul_left (1 / 2)
    convert this using 1
    · funext m; simp only [Function.comp, g, pow_mul, neg_one_sq, one_pow]; push_cast
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · field_simp; ring
    · ring
  have hg : HasSum g (π ^ 2 / 12) :=
    (Function.Injective.hasSum_iff (fun a b h => by omega) hsupp).mp hcomp
  have := hg.sub hasSum_zeta_two
  convert this using 1
  · funext n; simp only [g]; ring
  · ring

/-- `x² eˣ/(eˣ + 1)² = −Σₙ (−1)ⁿ n x² e^{−nx}`. -/
theorem chiPlus_series (x : ℝ) (hx : 0 < x) :
    ∑' n : ℕ, -((-1 : ℝ) ^ n * ((n : ℝ) * (x ^ 2 * exp (-((n : ℝ) * x)))))
      = x ^ 2 * exp x / (exp x + 1) ^ 2 := by
  have hr : ‖-exp (-x)‖ < 1 := by
    rw [norm_neg, Real.norm_of_nonneg (exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ n : ℕ, -((-1 : ℝ) ^ n * ((n : ℝ) * (x ^ 2 * exp (-((n : ℝ) * x)))))
      = -x ^ 2 * ((n : ℝ) * (-exp (-x)) ^ n) := by
    intro n; rw [neg_pow (exp (-x)) n, ← exp_natCast_mul]; ring_nf
  simp only [hterm]
  rw [tsum_mul_left, (hasSum_coe_mul_geometric_of_norm_lt_one hr).tsum_eq]
  have hE : exp x ≠ 0 := (exp_pos x).ne'
  have hE1 : exp x + 1 ≠ 0 := by positivity
  rw [exp_neg]
  have key : 1 - -(exp x)⁻¹ = (exp x + 1) / exp x := by field_simp; ring
  rw [key]
  field_simp

/-- `∫₀^∞ x² eˣ/(eˣ + 1)² dx = π²/6`. -/
theorem chiPlus_integral :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * exp x / (exp x + 1) ^ 2 = π ^ 2 / 6 := by
  let F : ℕ → ℝ → ℝ := fun n x => -((-1 : ℝ) ^ n * ((n : ℝ) * (x ^ 2 * exp (-((n : ℝ) * x)))))
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · exact (((moment_two_integrable _ (by exact_mod_cast hn)).const_mul (n : ℝ)).const_mul
        ((-1 : ℝ) ^ n)).neg
  have hval : ∀ n, ∫ x in Ioi (0 : ℝ), F n x = -((-1 : ℝ) ^ n * (2 * (1 / (n : ℝ) ^ 2))) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [F]; rw [integral_neg, integral_const_mul, integral_const_mul, moment_two _ hn']
      field_simp
  have hnorm : ∀ n, ∫ x in Ioi (0 : ℝ), ‖F n x‖ = 2 * (1 / (n : ℝ) ^ 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : ∀ x, ‖F n x‖ = (n : ℝ) * (x ^ 2 * exp (-((n : ℝ) * x))) := fun x => by
      simp only [F, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_eq_abs]
      rw [abs_of_nonneg hn'.le, sq_abs, abs_of_pos (exp_pos _)]
    simp only [this]; rw [integral_const_mul, moment_two _ hn']; field_simp
  have hsum : HasSum (fun n : ℕ => 2 * (1 / (n : ℝ) ^ 2)) (2 * (π ^ 2 / 6)) :=
    hasSum_zeta_two.mul_left 2
  have hS : Summable fun n => ∫ x in Ioi (0 : ℝ), ‖F n x‖ := by
    simp only [hnorm]; exact hsum.summable
  have hmain := hasSum_integral_of_summable_integral_norm hint hS
  simp only [hval] at hmain
  have halt : HasSum (fun n : ℕ => -((-1 : ℝ) ^ n * (2 * (1 / (n : ℝ) ^ 2)))) (π ^ 2 / 6) := by
    have := (hasSum_alt_zeta_two.mul_left 2).neg
    convert this using 1
    · funext n; ring
    · ring
  have heq : ∫ x in Ioi (0 : ℝ), (∑' n, F n x) = ∫ x in Ioi (0 : ℝ), x ^ 2 * exp x / (exp x + 1) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => chiPlus_series x hx
  rw [← heq, hmain.unique halt]

/-- **Fermionic asymmetry coefficient** `χ₊(0) = 1/6`. -/
theorem chi_plus_zero :
    1 / π ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * exp x / (exp x + 1) ^ 2 = 1 / 6 := by
  rw [chiPlus_integral]; have := pi_pos.ne'; field_simp


/-- **SI representative of the causal cell**: `ℓ_UV`, `ħ_bulk`, `E_*` in joules and in GeV. -/
theorem si_cell_representative :
    let c : ℝ := 299792458
    (1.11265005605e-17 < 1 / c ^ 2 ∧ 1 / c ^ 2 < 1.11265005606e-17) ∧
    (1.23799014723e-34 < 1 / c ^ 4 ∧ 1 / c ^ 4 < 1.23799014724e-34) ∧
    (3.33564095198e-9 < 1 / c ∧ 1 / c < 3.33564095199e-9) ∧
    (20.8194332709 < 1 / c / (1.602176634e-19 * 1e9) ∧
      1 / c / (1.602176634e-19 * 1e9) < 20.8194332710) := by
  intro c; norm_num [c]

/-- **Shear Hessian and cosmological curvature**: `1/(16πGc) = 0.99426…` (CODATA 2022 `G`). -/
theorem shear_hessian_matching :
    0.994268 < 1 / (16 * π * 6.67430e-11 * 299792458) ∧
      1 / (16 * π * 6.67430e-11 * 299792458) < 0.994269 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- **Oriented fine-structure amplitude**: `|ℤ₂³| = 8` and `8π α_ret³ = 9.7664·10⁻⁶`. -/
theorem oriented_amplitude :
    Fintype.card (Fin 3 → ZMod 2) = 8 ∧
    9.76635e-6 < 8 * π * (1 / 137.035999199 : ℝ) ^ 3 ∧
      8 * π * (1 / 137.035999199 : ℝ) ^ 3 < 9.76645e-6 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  refine ⟨by simp, ?_, ?_⟩ <;> norm_num <;> nlinarith

/-- **Localized and returned Maxwell triples**: both charge invariants are unchanged. -/
theorem maxwell_triples {D ħ c q A s : ℝ} (hD : D ≠ 0) (hs : 0 < s) (hħ : ħ ≠ 0) (hc : c ≠ 0) :
    (D * q) ^ 2 / ((D * ħ) * (D * c)) = q ^ 2 / (ħ * c) ∧
    (q / √s) ^ 2 / ((ħ / s) * c) = q ^ 2 / (ħ * c) ∧
    (q / √s) * (A / √s) / (ħ / s) = q * A / ħ := by
  have hss : √s ^ 2 = s := sq_sqrt hs.le
  have hs0 : √s ≠ 0 := (sqrt_pos.mpr hs).ne'
  have hs' := hs.ne'
  refine ⟨by field_simp, ?_, ?_⟩
  · rw [div_pow, hss]; field_simp
  · rw [div_mul_div_comm, ← sq, hss]; field_simp

/-- **Finite Einstein-pole data**: `Δ_phys = E_* min{1, √(3νa₀)} = E_* √(3νa₀) > 0`. -/
theorem einstein_pole_gap {E ν a : ℝ} (hE : 0 < E) (hν : 0 < ν) (ha : 0 < a)
    (h : 3 * ν * a ≤ 1) :
    E * min 1 (√(3 * ν * a)) = E * √(3 * ν * a) ∧ 0 < E * √(3 * ν * a) := by
  have hle : √(3 * ν * a) ≤ 1 := by rw [sqrt_le_one]; exact h
  refine ⟨by rw [min_eq_right hle], ?_⟩
  have : 0 < √(3 * ν * a) := sqrt_pos.mpr (by positivity)
  positivity

end QEG.PaperV
