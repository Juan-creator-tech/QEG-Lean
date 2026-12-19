module

public import Mathlib

/-!
# Paper V, Supplement: the oriented amplitude of one primitive record

Supp. Cor. `cor:qegalphaorientedfactor8`:

* `transl`, `delta`, `readout_unique`: a linear endpoint readout covariant under translations with a
  sign character and with unit normalization is `Σ_b χ(b)x_b`;
* `pure_sector`, `endpoint_group_card`, `record_amplitude`: on a pure character sector it is
  `|G|c`, `|ℤ₂³| = 8`, and the record amplitude is `8·πα³`.
-/

@[expose] public section
namespace QEG.PaperV.RecordAmplitude
open Real

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Translation of an endpoint profile `x : G → ℝ` by `t`. -/
def transl (t : G) (x : G → ℝ) : G → ℝ := fun b => x (b + t)

/-- The point profile at `b`. -/
def delta (b : G) : G → ℝ := fun c => if c = b then 1 else 0

/-- **The unique additive orientation-covariant readout** (Supp. Cor. `cor:qegalphaorientedfactor8`):
a linear readout `L` of endpoint profiles that is covariant under endpoint translations with a sign
character `χ` (`L(τ_t x) = χ(t)L(x)`, `χ(t)² = 1`) and has unit normalization `L(δ₀) = 1` is
`L(x) = Σ_b χ(b)x_b`. -/
theorem readout_unique (L : (G → ℝ) →ₗ[ℝ] ℝ) (χ : G → ℝ) (hχ : ∀ t, χ t ^ 2 = 1)
    (hcov : ∀ t x, L (transl t x) = χ t * L x) (hnorm : L (delta 0) = 1) (x : G → ℝ) :
    L x = ∑ b, χ b * x b := by
  have hδ : ∀ b, L (delta b) = χ b := by
    intro b
    have h := hcov b (delta b)
    have e : transl b (delta b) = delta 0 := by
      funext c; simp [transl, delta, add_eq_right]
    rw [e, hnorm] at h
    have := hχ b
    linear_combination (-(L (delta b))) * this + (-(χ b)) * h
  have hx : x = ∑ b, x b • delta b := by
    funext c; simp [delta, Finset.sum_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, hδ, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

omit [AddCommGroup G] [DecidableEq G] in
/-- On a pure character sector `x = c·χ` the readout is `|G|·c`; for the endpoint group `ℤ₂³` it is
`8c`, and the record amplitude is `8·πα³`. -/
theorem pure_sector (χ : G → ℝ) (hχ : ∀ t, χ t ^ 2 = 1) (c : ℝ) :
    ∑ b, χ b * (c * χ b) = Fintype.card G * c := by
  have : ∀ b, χ b * (c * χ b) = c := fun b => by linear_combination c * hχ b
  simp [this, Finset.sum_const, Finset.card_univ]

theorem endpoint_group_card : Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 := by
  simp [Fintype.card_prod, ZMod.card]

theorem record_amplitude (α : ℝ) :
    (Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) : ℝ) * (π * α ^ 3) = 8 * π * α ^ 3 := by
  rw [endpoint_group_card]; push_cast; ring

end QEG.PaperV.RecordAmplitude
