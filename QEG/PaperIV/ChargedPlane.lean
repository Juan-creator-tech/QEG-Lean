module

public import Mathlib

/-!
# Paper IV, Section 4: the populated charged plane

* The weight-two plane and its exact norm: `wS`, `rotZ`, `weight_two_plane`.
* Exact quartic storage on the source plane: `plane_storage`.
* Trace coordinate in the affine marked chart: `plane_logdet`, `plane_affine_posdef`.
* Phase moment and charge lattice: `phase_moment`.
* Gauss variational principle (radial charge): `gauss_radial`.
* Prescribed-norm multiplier and completed square: `prescribed_norm`,
  `prescribed_norm_curvature`.
* Logarithmic cost of an unscreened winding: `unscreened_log`.
* Radial and vector masses, critical-coupling criterion: `critical_coupling`.
* Vacuum masses and the global Bogomolny completion: `bogomolny_potential`,
  `bogomolny_gradient`, `bps_condition`.
* Charge conjugation: `charge_conjugation`.
* Relative energy on the prescribed-norm shell: `shell_relative_energy`.
* Norm deficit of a critical vortex (scaling): `norm_deficit_scaling`.
-/

@[expose] public section

open Real Matrix MeasureTheory

namespace QEG.PaperIV

/-- The weight-two traceless tensor `S(Y)` of `Y = x + I y`. -/
noncomputable def wS (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x / 2, y / 2, 0; y / 2, -x / 2, 0; 0, 0, 0]

noncomputable def rotZ (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos φ, -sin φ, 0; sin φ, cos φ, 0; 0, 0, 1]

/-- **The weight-two plane and its exact norm.** -/
theorem weight_two_plane (x y φ : ℝ) :
    (wS x y).trace = 0 ∧ (wS x y * wS x y).trace = (x ^ 2 + y ^ 2) / 2 ∧
    rotZ φ * wS x y * (rotZ φ)ᵀ
      = wS (cos (2 * φ) * x - sin (2 * φ) * y) (sin (2 * φ) * x + cos (2 * φ) * y) := by
  refine ⟨by simp [wS, Matrix.trace_fin_three]; ring, ?_, ?_⟩
  · simp [wS, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · rw [cos_two_mul', sin_two_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wS, rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **Exact quartic storage on the source plane**: `q = ½|Y|²`, `W = (c₄/4)|Y|⁴`. -/
theorem plane_storage (c x y : ℝ) :
    let q := ((wS x y).trace) ^ 2 + (wS x y * wS x y).trace
    q = (x ^ 2 + y ^ 2) / 2 ∧ c * q ^ 2 = c / 4 * (x ^ 2 + y ^ 2) ^ 2 := by
  intro q
  have h : q = (x ^ 2 + y ^ 2) / 2 := by
    simp only [q]; simp [wS, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; ring
  exact ⟨h, by rw [h]; ring⟩

/-- **Trace coordinate in the affine marked chart**: `det(1 + S(Y)) = 1 − |Y|²/4`. -/
theorem plane_logdet (x y : ℝ) : (1 + wS x y).det = 1 - (x ^ 2 + y ^ 2) / 4 := by
  simp [wS, Matrix.det_fin_three]; ring

/-- The affine chart is positive for `|Y| < 2`. -/
theorem plane_affine_posdef {x y : ℝ} (h : x ^ 2 + y ^ 2 < 4) : 0 < (1 + wS x y).det := by
  rw [plane_logdet]; linarith

/-- **Prescribed-norm multiplier and completed square.** -/
theorem prescribed_norm (c₂ c₄ v q : ℝ) :
    let η := 2 * c₂ + 4 * c₄ * v ^ 2
    let Vt := fun q : ℝ => c₂ * q + c₄ * q ^ 2 - η / 2 * (q - v ^ 2)
    Vt q - Vt (v ^ 2) = c₄ * (q - v ^ 2) ^ 2 ∧
    (c₂ + 2 * c₄ * v ^ 2) - η / 2 = 0 := by
  intro η Vt; simp only [Vt, η]; constructor <;> ring

/-- Radial curvature `8c₄v²` of the completed square. -/
theorem prescribed_norm_curvature (c₄ v u : ℝ) :
    HasDerivAt (fun u : ℝ => 4 * c₄ * (u ^ 2 - v ^ 2) * u) (c₄ * (12 * u ^ 2 - 4 * v ^ 2)) u ∧
    c₄ * (12 * v ^ 2 - 4 * v ^ 2) = 8 * c₄ * v ^ 2 := by
  constructor
  · have := ((hasDerivAt_pow 3 u).const_mul (4 * c₄)).sub ((hasDerivAt_id u).const_mul (4 * c₄ * v ^ 2))
    convert this using 1
    · funext s; simp; ring
    · simp; ring
  · ring

/-- **Radial and vector masses** and the **critical-coupling criterion**. -/
theorem critical_coupling {c₄ K κ v r D : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hv : 0 < v) (hr : 0 < r)
    (hD : 0 < D) :
    let μh2 := 8 * c₄ * v ^ 2 / κ
    let μb2 := κ * v ^ 2 / K
    μh2 / μb2 = 8 * c₄ * K / κ ^ 2 ∧
    (8 * (c₄ / r ^ 4) * (r * v) ^ 2 / (κ / r ^ 2) = μh2 ∧
      (κ / r ^ 2) * (r * v) ^ 2 / K = μb2) ∧
    (μh2 / μb2 = 1 ↔ 8 * c₄ * K = κ ^ 2) ∧
    (c₄ = 1 / (8 * D) → μh2 / μb2 = K / (D * κ ^ 2)) := by
  intro μh2 μb2
  have hv0 := hv.ne'; have hκ0 := hκ.ne'; have hK0 := hK.ne'; have hr0 := hr.ne'
  have hratio : μh2 / μb2 = 8 * c₄ * K / κ ^ 2 := by simp only [μh2, μb2]; field_simp
  refine ⟨hratio, ⟨by simp only [μh2]; field_simp, by simp only [μb2]; field_simp⟩, ?_, ?_⟩
  · rw [hratio, div_eq_one_iff_eq (by positivity)]
  · intro hc; rw [hratio, hc]; field_simp

/-- **Vacuum masses and the Bogomolny completion**: potential and magnetic parts of the identity,
and the global BPS condition. -/
theorem bogomolny_potential {K κ v q B Vh : ℝ} (hK : K ≠ 0) :
    K / 2 * B ^ 2 + Vh
      = K / 2 * (B - κ / (2 * K) * (v ^ 2 - q)) ^ 2 + κ / 2 * (v ^ 2 - q) * B
        + (Vh - κ ^ 2 / (8 * K) * (q - v ^ 2) ^ 2) := by
  field_simp; ring

/-- Gradient part: `|D₁Y|² + |D₂Y|² = |D₊Y|² + q B + ∂₁j₂ − ∂₂j₁`, written with the first-order
expansion of the curl of the current (`B` cancels between the two). -/
theorem bogomolny_gradient (y₁ y₂ p₁₁ p₁₂ p₂₁ p₂₂ a₁ a₂ : ℝ) :
    let d₁r := p₁₁ + a₁ * y₂
    let d₁i := p₂₁ - a₁ * y₁
    let d₂r := p₁₂ + a₂ * y₂
    let d₂i := p₂₂ - a₂ * y₁
    let q₁ := 2 * (y₁ * p₁₁ + y₂ * p₂₁)
    let q₂ := 2 * (y₁ * p₁₂ + y₂ * p₂₂)
    (d₁r ^ 2 + d₁i ^ 2 + d₂r ^ 2 + d₂i ^ 2)
      = (d₁r - d₂i) ^ 2 + (d₁i + d₂r) ^ 2
        + (2 * (p₁₁ * p₂₂ - p₂₁ * p₁₂) - a₂ * q₁ + a₁ * q₂) := by
  intro d₁r d₁i d₂r d₂i q₁ q₂
  simp only [d₁r, d₁i, d₂r, d₂i, q₁, q₂]; ring

/-- **Global BPS condition** for the quartic: the remainder vanishes off the vacuum iff
`8c₄K = κ²`. -/
theorem bps_condition {c₄ K κ v q : ℝ} (hK : K ≠ 0) :
    (c₄ * (q - v ^ 2) ^ 2 - κ ^ 2 / (8 * K) * (q - v ^ 2) ^ 2 = 0 ∧ q ≠ v ^ 2) →
      8 * c₄ * K = κ ^ 2 := by
  rintro ⟨h, hq⟩
  have hq2 : (q - v ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq)
  have : (c₄ - κ ^ 2 / (8 * K)) * (q - v ^ 2) ^ 2 = 0 := by linarith
  have h2 := (mul_eq_zero.mp this).resolve_right hq2
  field_simp at h2; linarith

/-- **Gauss variational principle**: radial potential of a charge `Q` inside a grounded ball. -/
theorem gauss_radial {Q c Rout r : ℝ} (hc : c ≠ 0) (hr : 0 < r) :
    let φ := fun r : ℝ => Q / (4 * π * c) * (1 / r - 1 / Rout)
    HasDerivAt φ (-(Q / (4 * π * c)) / r ^ 2) r ∧
    -c * (4 * π * r ^ 2) * (-(Q / (4 * π * c)) / r ^ 2) = Q ∧ φ Rout = 0 := by
  intro φ
  have hπ := pi_pos.ne'
  refine ⟨?_, by field_simp, by simp [φ]⟩
  have := ((hasDerivAt_inv hr.ne').sub_const (1 / Rout)).const_mul (Q / (4 * π * c))
  convert this using 1
  · funext s; simp [φ, one_div]
  · field_simp

/-- **Phase moment and charge lattice**. -/
theorem phase_moment {κ u w a ħ q : ℝ} (hκ : 0 < κ) (hu : 0 < u) (hħ : ħ ≠ 0) (hq : q ≠ 0) :
    let J := κ * u ^ 2 * (w - a)
    let ρ := q / ħ * J
    J ^ 2 / (2 * κ * u ^ 2) = κ * u ^ 2 / 2 * (w - a) ^ 2 ∧
    J ^ 2 / (2 * κ * u ^ 2) = ħ ^ 2 * ρ ^ 2 / (2 * κ * q ^ 2 * u ^ 2) ∧
    (∀ n : ℤ, q / ħ * (ħ * n) = q * n) := by
  intro J ρ
  have hκ0 := hκ.ne'; have hu0 := hu.ne'
  refine ⟨by simp only [J]; field_simp, by simp only [ρ]; field_simp, fun n => by field_simp⟩

/-- **Logarithmic cost of an unscreened winding** at constant amplitude. -/
theorem unscreened_log {κ v rc L : ℝ} (n : ℤ) (hrc : 0 < rc) (hL : rc < L) :
    ∫ r in rc..L, κ / 2 * (v ^ 2 * n ^ 2 / r ^ 2) * (2 * π * r)
      = π * κ * v ^ 2 * n ^ 2 * log (L / rc) := by
  have hL0 : 0 < L := hrc.trans hL
  have : ∀ r ∈ Set.uIcc rc L, κ / 2 * (v ^ 2 * n ^ 2 / r ^ 2) * (2 * π * r)
      = (π * κ * v ^ 2 * n ^ 2) * r⁻¹ := by
    intro r hr
    have hr0 : 0 < r := by
      rcases Set.mem_uIcc.mp hr with h | h <;> linarith [h.1]
    field_simp
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hrc hL0]

/-- **Charge conjugation** `(Y, a) ↦ (Ȳ, −a)` preserves every density of the Abelian–Higgs energy:
the covariant derivative is conjugated, `B ↦ −B`, `|Y|²` is unchanged. -/
theorem charge_conjugation (Y p : ℂ) (a B : ℝ) :
    (starRingEnd ℂ p - Complex.I * (-a : ℝ) * starRingEnd ℂ Y) = starRingEnd ℂ (p - Complex.I * a * Y) ∧
    Complex.normSq (starRingEnd ℂ (p - Complex.I * a * Y)) = Complex.normSq (p - Complex.I * a * Y) ∧
    (-B) ^ 2 = B ^ 2 ∧ Complex.normSq (starRingEnd ℂ Y) = Complex.normSq Y := by
  refine ⟨?_, Complex.normSq_conj _, by ring, Complex.normSq_conj _⟩
  simp [map_sub, map_mul, Complex.conj_I]

/-- **Relative energy on the prescribed-norm shell.** -/
theorem shell_relative_energy {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (c₂ c₄ v : ℝ) (q : α → ℝ) (hq : Integrable q μ) (hq2 : Integrable (fun x => q x ^ 2) μ)
    (hshell : ∫ x, q x ∂μ = v ^ 2 * μ.real Set.univ) :
    ∫ x, ((c₂ * q x + c₄ * q x ^ 2) - (c₂ * v ^ 2 + c₄ * (v ^ 2) ^ 2)) ∂μ
      = c₄ * ∫ x, (q x - v ^ 2) ^ 2 ∂μ := by
  have hpt : ∀ x, (c₂ * q x + c₄ * q x ^ 2) - (c₂ * v ^ 2 + c₄ * (v ^ 2) ^ 2)
      = (c₂ + 2 * c₄ * v ^ 2) * (q x - v ^ 2) + c₄ * (q x - v ^ 2) ^ 2 := fun x => by ring
  simp_rw [hpt]
  have hi1 : Integrable (fun x => (c₂ + 2 * c₄ * v ^ 2) * (q x - v ^ 2)) μ :=
    (hq.sub (integrable_const _)).const_mul _
  have hi2 : Integrable (fun x => c₄ * (q x - v ^ 2) ^ 2) μ := by
    have : (fun x => (q x - v ^ 2) ^ 2) = fun x => q x ^ 2 - 2 * v ^ 2 * q x + v ^ 4 := by
      funext x; ring
    rw [show (fun x => c₄ * (q x - v ^ 2) ^ 2) = fun x => c₄ * (q x ^ 2 - 2 * v ^ 2 * q x + v ^ 4) by
      funext x; ring]
    exact ((hq2.sub (hq.const_mul _)).add (integrable_const _)).const_mul _
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_sub hq (integrable_const _), hshell, integral_const, smul_eq_mul]
  ring

/-- **Norm deficit of a critical vortex** (change of scale): with `ℓ² = K/(κ v²)`, a deficit
`4π|n|` in the scaled variables gives `4π|n|K/κ`. -/
theorem norm_deficit_scaling {K κ v ℓ n : ℝ} (hκ : 0 < κ) (hv : 0 < v) (hℓ : ℓ ^ 2 = K / (κ * v ^ 2)) :
    v ^ 2 * ℓ ^ 2 * (4 * π * |n|) = 4 * π * |n| * K / κ := by
  rw [hℓ]; field_simp

end QEG.PaperIV
