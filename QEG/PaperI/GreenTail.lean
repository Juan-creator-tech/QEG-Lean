module

public import QEG.PaperI.Quotient
public import QEG.Green4
public import Mathlib.Analysis.Convolution

/-!
# Paper I, §5: the universal infrared static Green tail, part (iii)

The static scalar response is *derived*, not defined:

* `weak_scalar_equation`: the two weak Euler–Lagrange equations of the static scalar action
  (`static_scalar_from_seed`, stationarity in `φ` and `τ` against test variations) combine into
  `−2zΔφ = J^{uu} + J_⊥` weakly;
* `G0_locallyIntegrable`, `potential_continuous`, `potential_decay`: the Newtonian potential of a
  continuous compactly supported source is continuous and `O(1/r)`;
* `static_scalar_unique`: with Weyl's lemma and Liouville's theorem (`Cited.WeylLiouville`), every
  locally integrable decaying weak solution equals `(1/8πz) ∫ ρ_eff(y)/|x − y| dy` almost
  everywhere. The tail `Q₀/(8πz r) + O(r⁻²)` of that expression is `QEG.Tail.static_tail`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory QEG.Green Real

/-- **Weyl's lemma and Liouville's theorem** (cited): a locally integrable weakly harmonic
function on `ℝ³` that is `O(1/r)` at infinity vanishes almost everywhere. -/
def Cited.WeylLiouville : Prop :=
  ∀ u : E3 → ℝ, LocallyIntegrable u →
    (∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ∫ x, u x * lap f x = 0) →
    (∃ C R : ℝ, ∀ x : E3, R ≤ ‖x‖ → |u x| ≤ C / ‖x‖) → ∀ᵐ x, u x = 0

/-- Test functions: `C²` with compact support. -/
theorem test_integrable {u : E3 → ℝ} (hu : LocallyIntegrable u) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) : Integrable (fun x => u x * lap f x) := by
  have := hu.integrable_smul_right_of_hasCompactSupport (continuous_lap hf) (hasCompactSupport_lap hcs)
  simpa [smul_eq_mul] using this

/-- **The weak scalar equation.** Stationarity of the static scalar action
`z(¼|∇τ|² − ∇τ·∇φ) + J^{uu}φ + ½J_⊥τ` against test variations of `φ` and of `τ` reads, after
integration by parts, `z∫τΔf + ∫J^{uu}f = 0` and `−½z∫τΔf + z∫φΔf + ½∫J_⊥ f = 0`; together they
give `∫φ(−2zΔf) = ∫(J^{uu} + J_⊥) f`. -/
theorem weak_scalar_equation {z : ℝ} {τ φ ρ JT : E3 → ℝ} (hρ : Continuous ρ)
    (hρs : HasCompactSupport ρ) (hJ : Continuous JT) (hJs : HasCompactSupport JT)
    (hEφ : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      z * (∫ x, τ x * lap f x) + (∫ x, ρ x * f x) = 0)
    (hEτ : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      -(1 / 2) * z * (∫ x, τ x * lap f x) + z * (∫ x, φ x * lap f x) + (1 / 2) * (∫ x, JT x * f x) = 0)
    (f : E3 → ℝ) (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ x, φ x * (-2 * z * lap f x) = ∫ x, (ρ x + JT x) * f x := by
  have h1 := hEφ f hf hcs
  have h2 := hEτ f hf hcs
  have hint1 : Integrable fun x => ρ x * f x :=
    (hρ.mul hf.continuous).integrable_of_hasCompactSupport (hρs.mul_right)
  have hint2 : Integrable fun x => JT x * f x :=
    (hJ.mul hf.continuous).integrable_of_hasCompactSupport (hJs.mul_right)
  have e1 : ∫ x, φ x * (-2 * z * lap f x) = -2 * z * ∫ x, φ x * lap f x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x, (ρ x + JT x) * f x = (∫ x, ρ x * f x) + ∫ x, JT x * f x := by
    rw [← integral_add hint1 hint2]; congr 1; funext x; ring
  rw [e1, e2]
  linarith

/-- **`1/(4πr)` is locally integrable on `ℝ³`.** -/
theorem G0_locallyIntegrable : LocallyIntegrable G0 := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  have hcut := (integrable_G0_cut R).integrableOn (s := k)
  refine hcut.congr_fun (fun x hx => ?_) hk.measurableSet
  have : ‖x‖ ≤ R := by simpa using hR hx
  simp [this]

/-- The Newtonian potential as a convolution. -/
theorem potential_eq_convolution (ρ : E3 → ℝ) (x : E3) :
    ∫ y, G0 (x - y) * ρ y = MeasureTheory.convolution ρ G0 (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
  rw [convolution_lsmul]; congr 1; funext y; rw [smul_eq_mul, mul_comm]

/-- **The Newtonian potential of a continuous compactly supported source is continuous.** -/
theorem potential_continuous {ρ : E3 → ℝ} (hρ : Continuous ρ) (hρs : HasCompactSupport ρ) :
    Continuous fun x => ∫ y, G0 (x - y) * ρ y := by
  have := hρs.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ G0_locallyIntegrable
  convert this using 1; funext x; exact potential_eq_convolution ρ x

/-- **The Newtonian potential is `O(1/r)`.** If `ρ` vanishes outside the ball of radius `R`,
`|∫ G0(x − y) ρ(y) dy| ≤ (∫|ρ|)/(2π‖x‖)` for `‖x‖ ≥ 2R`. -/
theorem potential_decay {ρ : E3 → ℝ} (hρ : Continuous ρ) (hρs : HasCompactSupport ρ) {R : ℝ}
    (hR : 0 < R) (hsupp : ∀ y : E3, R < ‖y‖ → ρ y = 0) (x : E3) (hx : 2 * R ≤ ‖x‖) :
    |∫ y, G0 (x - y) * ρ y| ≤ (∫ y, |ρ y|) / (2 * π * ‖x‖) := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hbound : ∀ y, ‖G0 (x - y) * ρ y‖ ≤ |ρ y| / (2 * π * ‖x‖) := by
    intro y
    by_cases hy : R < ‖y‖
    · rw [hsupp y hy]; simp
    · push Not at hy
      have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y; linarith
      have hxy0 : 0 < ‖x - y‖ := by linarith
      rw [Real.norm_eq_abs, abs_mul, G0, abs_of_pos (by positivity)]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have := abs_nonneg (ρ y)
      nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * π) this)]
  have hint : Integrable fun y => |ρ y| / (2 * π * ‖x‖) :=
    ((hρ.abs.integrable_of_hasCompactSupport hρs.abs).div_const _)
  calc |∫ y, G0 (x - y) * ρ y| = ‖∫ y, G0 (x - y) * ρ y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, |ρ y| / (2 * π * ‖x‖) := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hbound)
    _ = (∫ y, |ρ y|) / (2 * π * ‖x‖) := integral_div _ _

/-- **Proposition «Universal infrared static Green tail», (iii): the static scalar is derived.**
Every locally integrable `O(1/r)` weak solution of `−2zΔφ = ρ_eff` (the scalar equation of the
static action, `weak_scalar_equation`) equals the potential `(1/8πz) ∫ ρ_eff(y)/|x − y| dy`
almost everywhere. -/
theorem static_scalar_unique (hWL : Cited.WeylLiouville) {ρ : E3 → ℝ} (hρ : Continuous ρ)
    (hρs : HasCompactSupport ρ) {R : ℝ} (hR : 0 < R) (hsupp : ∀ y : E3, R < ‖y‖ → ρ y = 0)
    {z : ℝ} (hz : 0 < z) {φ : E3 → ℝ} (hφ : LocallyIntegrable φ)
    (hdec : ∃ C R' : ℝ, ∀ x : E3, R' ≤ ‖x‖ → |φ x| ≤ C / ‖x‖)
    (hweak : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      ∫ x, φ x * (-2 * z * lap f x) = ∫ y, ρ y * f y) :
    ∀ᵐ x, φ x = (1 / (8 * π * z)) * ∫ y, ρ y / ‖x - y‖ := by
  set Φ : E3 → ℝ := fun x => (1 / (8 * π * z)) * ∫ y, ρ y / ‖x - y‖
  have hΦeq : ∀ x, Φ x = (1 / (2 * z)) * ∫ y, G0 (x - y) * ρ y := by
    intro x
    simp only [Φ]
    have e : ∫ y, ρ y / ‖x - y‖ = 4 * π * ∫ y, G0 (x - y) * ρ y := by
      rw [← integral_const_mul]; congr 1; funext y
      simp only [G0]; field_simp
    rw [e]; field_simp; ring
  have hΦc : Continuous Φ := by
    have : Φ = fun x => (1 / (2 * z)) * ∫ y, G0 (x - y) * ρ y := funext hΦeq
    rw [this]; exact continuous_const.mul (potential_continuous hρ hρs)
  have hu : LocallyIntegrable (fun x => φ x - Φ x) := hφ.sub hΦc.locallyIntegrable
  have hharm : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      ∫ x, (φ x - Φ x) * lap f x = 0 := by
    intro f hf hcs
    have hsol := static_potential_solves hρ hρs hz.ne' hf hcs
    have hA := test_integrable hφ hf hcs
    have hB := test_integrable hΦc.locallyIntegrable hf hcs
    have e1 : ∫ x, (φ x - Φ x) * lap f x = (∫ x, φ x * lap f x) - ∫ x, Φ x * lap f x := by
      rw [← integral_sub hA hB]; congr 1; funext x; ring
    have e2 : ∫ x, φ x * (-2 * z * lap f x) = -2 * z * ∫ x, φ x * lap f x := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    have e3 : ∫ x, Φ x * (-2 * z * lap f x) = -2 * z * ∫ x, Φ x * lap f x := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    have h1 := hweak f hf hcs
    rw [e2] at h1
    have h2 : ∫ x, Φ x * (-2 * z * lap f x) = ∫ y, ρ y * f y := hsol
    rw [e3] at h2
    rw [e1]
    have : -2 * z * ((∫ x, φ x * lap f x) - ∫ x, Φ x * lap f x) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by nlinarith)
  have hdecu : ∃ C R' : ℝ, ∀ x : E3, R' ≤ ‖x‖ → |φ x - Φ x| ≤ C / ‖x‖ := by
    obtain ⟨C, R', hC⟩ := hdec
    refine ⟨C + (1 / (2 * z)) * ((∫ y, |ρ y|) / (2 * π)), max R' (2 * R), fun x hx => ?_⟩
    have hx1 : R' ≤ ‖x‖ := le_trans (le_max_left _ _) hx
    have hx2 : 2 * R ≤ ‖x‖ := le_trans (le_max_right _ _) hx
    have hxpos : 0 < ‖x‖ := by linarith
    have hΦb : |Φ x| ≤ (1 / (2 * z)) * ((∫ y, |ρ y|) / (2 * π)) / ‖x‖ := by
      rw [hΦeq, abs_mul, abs_of_pos (by positivity)]
      have := potential_decay hρ hρs hR hsupp x hx2
      calc 1 / (2 * z) * |∫ y, G0 (x - y) * ρ y|
          ≤ 1 / (2 * z) * ((∫ y, |ρ y|) / (2 * π * ‖x‖)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / (2 * z) * ((∫ y, |ρ y|) / (2 * π)) / ‖x‖ := by field_simp
    calc |φ x - Φ x| ≤ |φ x| + |Φ x| := abs_sub _ _
      _ ≤ C / ‖x‖ + (1 / (2 * z)) * ((∫ y, |ρ y|) / (2 * π)) / ‖x‖ := add_le_add (hC x hx1) hΦb
      _ = (C + (1 / (2 * z)) * ((∫ y, |ρ y|) / (2 * π))) / ‖x‖ := by ring
  filter_upwards [hWL _ hu hharm hdecu] with x hx
  exact sub_eq_zero.mp hx

/-- **Part (iv): the transverse-vector and TT responses are derived the same way.** In those
blocks the static action gives `−zΔA = J` weakly (with `J = −J^{uA}` or `J^{TT}`); every locally
integrable decaying solution is the potential `(1/4πz) ∫ J(y)/|x − y| dy`, whose tails
(`O(r⁻²)` for a conserved current, `O(r⁻³)` for a conserved stress) are
`QEG.Tail2.vector_tail` and `QEG.Tail2.tt_tail`. -/
theorem block_response_unique (hWL : Cited.WeylLiouville) {J : E3 → ℝ} (hJ : Continuous J)
    (hJs : HasCompactSupport J) {R : ℝ} (hR : 0 < R) (hsupp : ∀ y : E3, R < ‖y‖ → J y = 0)
    {z : ℝ} (hz : 0 < z) {A : E3 → ℝ} (hA : LocallyIntegrable A)
    (hdec : ∃ C R' : ℝ, ∀ x : E3, R' ≤ ‖x‖ → |A x| ≤ C / ‖x‖)
    (hweak : ∀ f : E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      ∫ x, A x * (-z * lap f x) = ∫ y, J y * f y) :
    ∀ᵐ x, A x = (1 / (4 * π * z)) * ∫ y, J y / ‖x - y‖ := by
  have h := static_scalar_unique hWL hJ hJs hR hsupp (z := z / 2) (by positivity) hA hdec
    (fun f hf hcs => by rw [← hweak f hf hcs]; congr 1; funext x; ring)
  filter_upwards [h] with x hx
  rw [hx]; congr 1; field_simp; ring

end QEG.PaperI
