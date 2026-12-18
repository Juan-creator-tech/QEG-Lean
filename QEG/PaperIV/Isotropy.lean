module

public import Mathlib

/-!
# Paper IV: isotropic orientation averages on `S²`

Infrastructure for the orientation averages used across Paper IV: the normalized Haar average
`sphAvg` over the unit sphere in spherical coordinates, its linearity, and the second and fourth
moments `⟨nᵢnⱼ⟩ = δᵢⱼ/3`, `⟨nᵢ⁴⟩ = 1/5`.

* Moments: `sph_second`, `sph_fourth`; linearity: `sphAvg_sub`, `sphAvg_add`, `sphAvg_neg`,
  `sphAvg_const`, `sphAvg_const_mul`.
* Isotropic transverse retention (main text): `transverse_retention`, `retention_trace`.
* Localization weight of the isotropic closure (main text): `localization_weight`.
* Isotropic mean and extremes of the director weight (Supplement): `director_isotropic_mean`,
  `director_extremes`.
* Planck flux factor and transverse mode count (main text): `hemisphere_flux`, `mode_count`.
-/

@[expose] public section

open Real intervalIntegral

namespace QEG.PaperIV

/-- `∫₀^π (a + b cos²θ + c cos⁴θ) sin θ dθ = 2a + 2b/3 + 2c/5`. -/
lemma th_int (a b c : ℝ) :
    ∫ θ in (0:ℝ)..π, (a + b * cos θ ^ 2 + c * cos θ ^ 4) * sin θ = 2 * a + 2 * b / 3 + 2 * c / 5 := by
  have h : ∀ θ ∈ Set.uIcc (0:ℝ) π, HasDerivAt (fun θ => -(a * cos θ + b / 3 * cos θ ^ 3 + c / 5 * cos θ ^ 5))
      ((a + b * cos θ ^ 2 + c * cos θ ^ 4) * sin θ) θ := by
    intro θ _
    have hc := hasDerivAt_cos θ
    have := (((hc.const_mul a).add ((hc.pow 3).const_mul (b / 3))).add ((hc.pow 5).const_mul (c / 5))).neg
    convert this using 1; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

lemma ph_one : ∫ _ in (0:ℝ)..2 * π, (1 : ℝ) = 2 * π := by simp
lemma ph_cos : ∫ φ in (0:ℝ)..2 * π, cos φ = 0 := by simp
lemma ph_sin : ∫ φ in (0:ℝ)..2 * π, sin φ = 0 := by simp
lemma ph_cos2 : ∫ φ in (0:ℝ)..2 * π, cos φ ^ 2 = π := by rw [integral_cos_sq]; simp
lemma ph_sin2 : ∫ φ in (0:ℝ)..2 * π, sin φ ^ 2 = π := by rw [integral_sin_sq]; simp
lemma ph_cossin : ∫ φ in (0:ℝ)..2 * π, cos φ * sin φ = 0 := by
  have h : ∀ φ ∈ Set.uIcc (0:ℝ) (2 * π), HasDerivAt (fun φ => sin φ ^ 2 / 2) (cos φ * sin φ) φ := by
    intro φ _; have := ((hasDerivAt_sin φ).pow 2).div_const 2; convert this using 1; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]; simp
lemma ph_cos4 : ∫ φ in (0:ℝ)..2 * π, cos φ ^ 4 = 3 * π / 4 := by
  have := integral_cos_pow (a := 0) (b := 2 * π) (n := 2)
  norm_num at this; rw [this]; ring
lemma ph_sin4 : ∫ φ in (0:ℝ)..2 * π, sin φ ^ 4 = 3 * π / 4 := by
  have := integral_sin_pow (a := 0) (b := 2 * π) (n := 2)
  norm_num at this; rw [this]; ring

/-- The unit vector in spherical coordinates. -/
noncomputable def sph (θ φ : ℝ) : Fin 3 → ℝ := ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- The isotropic (normalized Haar) average over `S²`. -/
noncomputable def sphAvg (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  1 / (4 * π) * ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, f (sph θ φ) * sin θ

lemma sph_cont : Continuous fun p : ℝ × ℝ => sph p.1 p.2 := by
  unfold sph; fun_prop

lemma sphAvg_sub {f g : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sphAvg (fun n => f n - g n) = sphAvg f - sphAvg g := by
  unfold sphAvg
  have hF : ∀ h : (Fin 3 → ℝ) → ℝ, Continuous h →
      Continuous fun θ : ℝ => ∫ φ in (0:ℝ)..2 * π, h (sph θ φ) * sin θ := by
    intro h hh
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (hh.comp sph_cont).mul (continuous_sin.comp continuous_fst)
  have inner : ∀ θ, ∫ φ in (0:ℝ)..2 * π, (f (sph θ φ) - g (sph θ φ)) * sin θ
      = (∫ φ in (0:ℝ)..2 * π, f (sph θ φ) * sin θ) - ∫ φ in (0:ℝ)..2 * π, g (sph θ φ) * sin θ := by
    intro θ
    rw [← integral_sub]
    · congr 1; funext φ; ring
    all_goals apply Continuous.intervalIntegrable
    · exact (hf.comp (sph_cont.comp (by fun_prop : Continuous fun φ : ℝ => (θ, φ)))).mul continuous_const
    · exact (hg.comp (sph_cont.comp (by fun_prop : Continuous fun φ : ℝ => (θ, φ)))).mul continuous_const
  simp only [inner]
  rw [integral_sub ((hF f hf).intervalIntegrable _ _) ((hF g hg).intervalIntegrable _ _)]; ring

lemma sphAvg_const (c : ℝ) : sphAvg (fun _ => c) = c := by
  unfold sphAvg
  have : ∀ θ, ∫ φ in (0:ℝ)..2 * π, c * sin θ = 2 * π * c * sin θ := fun θ => by simp; ring
  simp only [this, integral_const_mul, integral_sin]
  have := pi_pos.ne'; simp; field_simp; ring

@[simp] lemma sph0 (θ φ : ℝ) : sph θ φ 0 = sin θ * cos φ := rfl
@[simp] lemma sph1 (θ φ : ℝ) : sph θ φ 1 = sin θ * sin φ := rfl
@[simp] lemma sph2 (θ φ : ℝ) : sph θ φ 2 = cos θ := rfl

/-- Averages of separated integrands `g(θ) h(φ)`. -/
lemma sphAvg_sep {f : (Fin 3 → ℝ) → ℝ} (g h : ℝ → ℝ) (hfg : ∀ θ φ, f (sph θ φ) = g θ * h φ) :
    sphAvg f = 1 / (4 * π) * ((∫ φ in (0:ℝ)..2 * π, h φ) * ∫ θ in (0:ℝ)..π, g θ * sin θ) := by
  unfold sphAvg
  have e : ∀ θ, ∫ φ in (0:ℝ)..2 * π, f (sph θ φ) * sin θ = (∫ φ in (0:ℝ)..2 * π, h φ) * (g θ * sin θ) := by
    intro θ
    simp only [hfg]
    rw [show (fun φ => g θ * h φ * sin θ) = fun φ => (g θ * sin θ) * h φ by funext φ; ring,
      integral_const_mul]; ring
  simp only [e, integral_const_mul]

/-- Second moments: `⟨nᵢ nⱼ⟩ = δᵢⱼ/3`. -/
theorem sph_second (i j : Fin 3) : sphAvg (fun n => n i * n j) = if i = j then 1 / 3 else 0 := by
  have hpi := pi_pos.ne'
  have hs2 : ∫ θ in (0:ℝ)..π, sin θ ^ 2 * sin θ = 4 / 3 := by
    rw [show (fun θ => sin θ ^ 2 * sin θ) = fun θ => (1 + (-1) * cos θ ^ 2 + 0 * cos θ ^ 4) * sin θ by
      funext θ; rw [sin_sq]; ring, th_int]; norm_num
  have hc2 : ∫ θ in (0:ℝ)..π, cos θ ^ 2 * sin θ = 2 / 3 := by
    rw [show (fun θ => cos θ ^ 2 * sin θ) = fun θ => (0 + 1 * cos θ ^ 2 + 0 * cos θ ^ 4) * sin θ by
      funext θ; ring, th_int]; norm_num
  fin_cases i <;> fin_cases j
  · rw [sphAvg_sep (fun θ => sin θ ^ 2) (fun φ => cos φ ^ 2) (fun θ φ => by simp; ring), ph_cos2, hs2]
    simp; field_simp
  · rw [sphAvg_sep (fun θ => sin θ ^ 2) (fun φ => cos φ * sin φ) (fun θ φ => by simp; ring), ph_cossin]; simp
  · rw [sphAvg_sep (fun θ => sin θ * cos θ) (fun φ => cos φ) (fun θ φ => by simp; ring), ph_cos]; simp
  · rw [sphAvg_sep (fun θ => sin θ ^ 2) (fun φ => cos φ * sin φ) (fun θ φ => by simp; ring), ph_cossin]; simp
  · rw [sphAvg_sep (fun θ => sin θ ^ 2) (fun φ => sin φ ^ 2) (fun θ φ => by simp; ring), ph_sin2, hs2]
    simp; field_simp
  · rw [sphAvg_sep (fun θ => sin θ * cos θ) (fun φ => sin φ) (fun θ φ => by simp; ring), ph_sin]; simp
  · rw [sphAvg_sep (fun θ => sin θ * cos θ) (fun φ => cos φ) (fun θ φ => by simp; ring), ph_cos]; simp
  · rw [sphAvg_sep (fun θ => sin θ * cos θ) (fun φ => sin φ) (fun θ φ => by simp; ring), ph_sin]; simp
  · rw [sphAvg_sep (fun θ => cos θ ^ 2) (fun _ => 1) (fun θ φ => by simp; ring), ph_one, hc2]
    simp; field_simp; ring

/-- Fourth moments: `⟨n₁⁴ + n₂⁴ + n₃⁴⟩ = 3/5`. -/
theorem sph_fourth : sphAvg (fun n => n 0 ^ 4) = 1 / 5 ∧ sphAvg (fun n => n 1 ^ 4) = 1 / 5 ∧
    sphAvg (fun n => n 2 ^ 4) = 1 / 5 := by
  have hpi := pi_pos.ne'
  have hs4 : ∫ θ in (0:ℝ)..π, sin θ ^ 4 * sin θ = 16 / 15 := by
    rw [show (fun θ => sin θ ^ 4 * sin θ) = fun θ => (1 + (-2) * cos θ ^ 2 + 1 * cos θ ^ 4) * sin θ by
      funext θ; rw [show sin θ ^ 4 = (sin θ ^ 2) ^ 2 by ring, sin_sq]; ring, th_int]; norm_num
  have hc4 : ∫ θ in (0:ℝ)..π, cos θ ^ 4 * sin θ = 2 / 5 := by
    rw [show (fun θ => cos θ ^ 4 * sin θ) = fun θ => (0 + 0 * cos θ ^ 2 + 1 * cos θ ^ 4) * sin θ by
      funext θ; ring, th_int]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [sphAvg_sep (fun θ => sin θ ^ 4) (fun φ => cos φ ^ 4) (fun θ φ => by simp; ring), ph_cos4, hs4]
    field_simp; ring
  · rw [sphAvg_sep (fun θ => sin θ ^ 4) (fun φ => sin φ ^ 4) (fun θ φ => by simp; ring), ph_sin4, hs4]
    field_simp; ring
  · rw [sphAvg_sep (fun θ => cos θ ^ 4) (fun _ => 1) (fun θ φ => by simp), ph_one, hc4]
    field_simp; ring

lemma sphAvg_neg {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) :
    sphAvg (fun n => -g n) = -sphAvg g := by
  have := sphAvg_sub (f := fun _ => (0:ℝ)) continuous_const hg
  simp only [zero_sub] at this; rw [this, sphAvg_const]; ring

lemma sphAvg_add {f g : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sphAvg (fun n => f n + g n) = sphAvg f + sphAvg g := by
  have := sphAvg_sub (g := fun n => -g n) hf hg.neg
  simp only [sub_neg_eq_add] at this; rw [this, sphAvg_neg hg]; ring

lemma sphAvg_const_mul (c : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    sphAvg (fun n => c * f n) = c * sphAvg f := by
  unfold sphAvg
  have e : ∀ θ, ∫ φ in (0:ℝ)..2 * π, c * f (sph θ φ) * sin θ = c * ∫ φ in (0:ℝ)..2 * π, f (sph θ φ) * sin θ := by
    intro θ; rw [← integral_const_mul]; congr 1; funext φ; ring
  simp only [e, integral_const_mul]; ring

/-- Main text, Lemma «Isotropic transverse retention»: the orientation average of the
transverse projector `1 - n ⊗ n` is `(2/3)·1`. -/
theorem transverse_retention (i j : Fin 3) :
    sphAvg (fun n => (if i = j then (1:ℝ) else 0) - n i * n j) = 2 / 3 * (if i = j then 1 else 0) := by
  rw [sphAvg_sub continuous_const (by fun_prop), sphAvg_const, sph_second]
  split_ifs <;> norm_num

/-- Trace of the averaged transverse projector: two, i.e. rank two retained isotropically. -/
theorem retention_trace :
    ∑ i : Fin 3, sphAvg (fun n => (1:ℝ) - n i * n i) = 2 := by
  simp only [Fin.sum_univ_three]
  have h := fun i => transverse_retention i i
  simp only [ite_true] at h
  rw [h 0, h 1, h 2]; norm_num

/-- Supplement, Proposition «Primitive director and the electric upper shell»: the
normalized isotropic mean of the director weight `(3/2)∑ nᵢ⁴ − 1/2` is `2/5`. -/
theorem director_isotropic_mean :
    sphAvg (fun n => 3 / 2 * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) - 1 / 2) = 2 / 5 := by
  obtain ⟨h0, h1, h2⟩ := sph_fourth
  rw [sphAvg_sub (by fun_prop) continuous_const, sphAvg_const, sphAvg_const_mul,
    sphAvg_add (by fun_prop) (by fun_prop), sphAvg_add (by fun_prop) (by fun_prop), h0, h1, h2]
  norm_num

/-- Isotropic flux through a plane: the outgoing hemisphere average of `cos θ` is `1/4`,
so `j = (c/4) u`. -/
theorem hemisphere_flux :
    1 / (4 * π) * ∫ θ in (0:ℝ)..π / 2, ∫ _ in (0:ℝ)..2 * π, cos θ * sin θ = 1 / 4 := by
  have e : ∀ θ, ∫ _ in (0:ℝ)..2 * π, cos θ * sin θ = 2 * π * (cos θ * sin θ) := fun θ => by simp; ring
  simp only [e, integral_const_mul]
  have h : ∀ θ ∈ Set.uIcc (0:ℝ) (π / 2), HasDerivAt (fun θ => sin θ ^ 2 / 2) (cos θ * sin θ) θ := by
    intro θ _; have := ((hasDerivAt_sin θ).pow 2).div_const 2; convert this using 1; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  simp; field_simp

/-- Transverse mode count: two polarizations in the shell `4πk² dk` per `(2π)³`, with
`ω = c k`, give `ω² dω / (π² c³)`. -/
theorem mode_count {c ω : ℝ} (hc : 0 < c) :
    2 * (4 * π * (ω / c) ^ 2 * (1 / c)) / (2 * π) ^ 3 = ω ^ 2 / (π ^ 2 * c ^ 3) := by
  have := pi_pos.ne'; field_simp; ring

/-- Main text, Proposition «Localization weight of the isotropic closure»: with the trace
weights `W(1) = 3` and `W(P_⊥) = 2` (rank-two transverse projector of a unit direction), the
weight relative to the electron ground closure is `α⁻¹·3/2 = 3/(2α)`. -/
theorem localization_weight (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) {a : ℝ} (ha : a ≠ 0) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 ∧
    (1 - Matrix.vecMulVec n n : Matrix (Fin 3) (Fin 3) ℝ).trace = 2 ∧
    a⁻¹ * (1 : Matrix (Fin 3) (Fin 3) ℝ).trace / (1 - Matrix.vecMulVec n n).trace = 3 / (2 * a) := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp
  have h2 : (1 - Matrix.vecMulVec n n : Matrix (Fin 3) (Fin 3) ℝ).trace = 2 := by
    rw [Matrix.trace_sub, h1, Matrix.trace_vecMulVec]
    simp only [dotProduct] at hn ⊢; linarith
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; field_simp


/-- Extremes of the director weight: the value `1` exactly on cube-edge axes, the value `0`
exactly on body diagonals. -/
theorem director_extremes (x y z : ℝ) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (3 / 2 * (x ^ 4 + y ^ 4 + z ^ 4) - 1 / 2 = 1 ↔
      (x ^ 2 = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y ^ 2 = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z ^ 2 = 1)) ∧
    (3 / 2 * (x ^ 4 + y ^ 4 + z ^ 4) - 1 / 2 = 0 ↔
      x ^ 2 = 1 / 3 ∧ y ^ 2 = 1 / 3 ∧ z ^ 2 = 1 / 3) := by
  constructor
  · constructor
    · intro h
      have hs : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 = 0 := by nlinarith
      have p1 := mul_nonneg (sq_nonneg x) (sq_nonneg y)
      have p2 := mul_nonneg (sq_nonneg y) (sq_nonneg z)
      have p3 := mul_nonneg (sq_nonneg z) (sq_nonneg x)
      have h1 : x ^ 2 * y ^ 2 = 0 := by linarith
      have h2 : y ^ 2 * z ^ 2 = 0 := by linarith
      have h3 : z ^ 2 * x ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h1 with hx | hy
      · have hx0 : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx
        rcases mul_eq_zero.mp h2 with hy | hz
        · have hy0 : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy
          right; right; refine ⟨hx0, hy0, ?_⟩; subst hx0 hy0; linarith
        · have hz0 : z = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
          right; left; refine ⟨hx0, ?_, hz0⟩; subst hx0 hz0; linarith
      · have hy0 : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy
        rcases mul_eq_zero.mp h3 with hz | hx
        · have hz0 : z = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
          left; refine ⟨?_, hy0, hz0⟩; subst hy0 hz0; linarith
        · have hx0 : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx
          right; right; refine ⟨hx0, hy0, ?_⟩; subst hx0 hy0; linarith
    · rintro (⟨hx, rfl, rfl⟩ | ⟨rfl, hy, rfl⟩ | ⟨rfl, rfl, hz⟩)
      · rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; norm_num
      · rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]; norm_num
      · rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz]; norm_num
  · constructor
    · intro h
      have hsum : (x ^ 2 - y ^ 2) ^ 2 + (y ^ 2 - z ^ 2) ^ 2 + (z ^ 2 - x ^ 2) ^ 2 = 0 := by nlinarith
      have p1 := sq_nonneg (x ^ 2 - y ^ 2)
      have p2 := sq_nonneg (y ^ 2 - z ^ 2)
      have p3 := sq_nonneg (z ^ 2 - x ^ 2)
      have a1 : (x ^ 2 - y ^ 2) ^ 2 = 0 := by linarith
      have a2 : (y ^ 2 - z ^ 2) ^ 2 = 0 := by linarith
      have b1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp a1
      have b2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp a2
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx, hy, hz⟩
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, show y ^ 4 = (y ^ 2) ^ 2 by ring,
        show z ^ 4 = (z ^ 2) ^ 2 by ring, hx, hy, hz]; norm_num

end QEG.PaperIV
