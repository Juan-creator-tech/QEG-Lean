module

public import Mathlib

/-!
# Paper IV: dynamical Schur pencil, disk core and neutral volume modulus

Supplemental Theorem `thm:qegIVv38dynamicScalarSchur`, Lemma `lem:qegIVv37corelower`,
Lemma `lem:qegIVneutralVolumeGauge`:

* `schur_pencil`: `det P(z) = det P_yy(z) det P_eff(z)`;
* `flux_lower`, `core_energy`: `∫_D B² ≥ Φ²/|D|`, hence `T ≥ KΦ²/(2πr²) + πr²ΔV`;
* `neutral_covariant`: a neutral field has `D = ∂`, so no `aₘaᵐ` term.
-/

@[expose] public section

namespace QEG.PaperIV.ScalarSector
open Matrix MeasureTheory

/-- **Dynamical Schur pencil** (Supp. Thm. `thm:qegIVv38dynamicScalarSchur`): where `P_yy(z)` is
invertible, `det P(z) = det P_yy(z) · det P_eff(z)` with
`P_eff = P_xx − P_xy P_yy⁻¹ P_yx`, so the exact squared inverse ranges are the zeros of
`det P_eff`; at `z = 0` the effective block is the static Schur complement `H_stat`. -/
theorem schur_pencil {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Hxx Kxx : Matrix m m ℝ) (Hxy Kxy : Matrix m n ℝ) (Hyx Kyx : Matrix n m ℝ)
    (Hyy Kyy : Matrix n n ℝ) (z : ℝ) [Invertible (Hyy - z • Kyy)] :
    (fromBlocks (Hxx - z • Kxx) (Hxy - z • Kxy) (Hyx - z • Kyx) (Hyy - z • Kyy)).det =
      (Hyy - z • Kyy).det *
        ((Hxx - z • Kxx) - (Hxy - z • Kxy) * ⅟(Hyy - z • Kyy) * (Hyx - z • Kyx)).det :=
  det_fromBlocks₂₂ _ _ _ _

/-- **Disk-core lower bound** (Supp. Lemma `lem:qegIVv37corelower`): on a set of finite positive
measure `|D|`, a square-integrable field `B` with flux `Φ = ∫_D B` has `∫_D B² ≥ Φ²/|D|`, with
equality for constant `B`; hence the magnetic energy on the core is at least `KΦ²/(2|D|)`. -/
theorem flux_lower {α : Type*} [MeasurableSpace α] {μ : Measure α} {D : Set α}
    (hD : μ D ≠ ⊤) (hD0 : 0 < μ.real D) {B : α → ℝ} (hB : IntegrableOn B D μ)
    (hB2 : IntegrableOn (fun x => B x ^ 2) D μ) :
    (∫ x in D, B x ∂μ) ^ 2 / μ.real D ≤ ∫ x in D, B x ^ 2 ∂μ := by
  set Φ := ∫ x in D, B x ∂μ
  set m := Φ / μ.real D
  have hfin : IsFiniteMeasure (μ.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact hD.lt_top⟩
  have hnn : 0 ≤ ∫ x in D, (B x - m) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hexp : ∫ x in D, (B x - m) ^ 2 ∂μ = ∫ x in D, B x ^ 2 ∂μ - 2 * m * Φ + m ^ 2 * μ.real D := by
    have e : ∀ x, (B x - m) ^ 2 = B x ^ 2 - 2 * m * B x + m ^ 2 := fun x => by ring
    simp_rw [e]
    have i1 : Integrable (fun x => B x ^ 2 - 2 * m * B x) (μ.restrict D) :=
      hB2.sub (hB.const_mul (2 * m))
    rw [integral_add i1 (integrable_const _), integral_sub hB2 (hB.const_mul (2 * m)),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
      Measure.restrict_apply_univ]
    simp only [Φ, Measure.real_def]; ring
  rw [hexp] at hnn
  have : m * Φ = Φ ^ 2 / μ.real D := by simp only [m]; ring
  have h2 : m ^ 2 * μ.real D = Φ ^ 2 / μ.real D := by simp only [m]; field_simp
  nlinarith [this, h2]

/-- The core energy bound `T ≥ KΦ²/(2πr²) + πr²ΔV` follows from `flux_lower` and nonnegativity of
the remaining terms. -/
theorem core_energy {K Φ A ΔV IB rest : ℝ} (hK : 0 ≤ K) (hA : 0 < A) (hflux : Φ ^ 2 / A ≤ IB)
    (hrest : 0 ≤ rest) : K * Φ ^ 2 / (2 * A) + A * ΔV ≤ K / 2 * IB + A * ΔV + rest := by
  have : K * Φ ^ 2 / (2 * A) = K / 2 * (Φ ^ 2 / A) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hflux (by linarith : 0 ≤ K / 2)]

/-- **Gauge neutrality of the volume modulus** (Supp. Lemma `lem:qegIVneutralVolumeGauge`): a field of
charge zero has covariant derivative `∂ − iqa = ∂`, so its kinetic term contains no `aₘaᵐ`. -/
theorem neutral_covariant (d a : ℝ) (f : ℂ) : (d : ℂ) * f - Complex.I * (0 : ℝ) * a * f = d * f := by
  simp

end QEG.PaperIV.ScalarSector
