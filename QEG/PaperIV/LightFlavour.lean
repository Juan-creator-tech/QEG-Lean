module

public import Mathlib
public import QEG.PaperIV.MatrixFunctions

/-!
# Paper IV, Supplement: light flavours, isostasy and the nucleon scale

* `cell_stiffness`, `cell_dimensions`, `stiffness_amplitude`, `down_mass`, `stiffness_alternatives`,
  `weight_alternatives` (Supp. Prop. `prop:qeglightflavour`): `g = det e^{α1₉} = e^{9α}`, the amplitude
  `e^{9α/2}`, `m_d = (2/3)αm_N e^{9α/2}`, and the excluded stiffness and weight readings (the exterior
  fraction `5/6` of `m_u` is `QEG.PaperIV.exterior_fraction`);
* `leading_ratio`, `impedance_inverse`, `ratio_coefficients` (Supp. Prop. `thm:qegupquark`): the
  leading `m_d/m_u = (4/5)√(12π/5)` and the coefficients `47/10`, `1921/200 - d_Z`;
* `core_pressure`, `equal_pressure`, `isostatic_ratio`, `longitudinal_compliance`,
  `fourth_root_slope`, `uniform_ball_msr`, `proton_core_radius`, `interchanged_ratio` (Supp. Props.
  `prop:qegisostasy`, `prop:qeglightflavourisostasy`): `p = a/(4πR⁴) = k/V`,
  `(R_p/R_e)⁴ = 3/(10πα²F_L)`, `F_L = 1 - α/3 + α²/9`, slope `1/12`, `R_p = √(5/3)r_p`;
* `nucleon_scale` (Supp. Cor. `cor:qegewnucleonscale`): the core values with `M = m_N/α`.
-/

@[expose] public section
namespace QEG.PaperIV.LightFlavour
open Real Matrix

/-- **Stiffness of the unmarked cell** (Supp. Prop. `prop:qeglightflavour`): the unmarked complement
`E₉ = 𝟑 ⊕ 𝟏 ⊕ 𝟓` of the energy line in `E₁₀ = Sym²(ℝ^{1,3})` carries `K = e^α 1₉`, and its scalar
stiffness is `g = det K = det e^{α1₉} = e^{tr α1₉} = e^{9α}`. -/
theorem cell_stiffness (α : ℝ) :
    (NormedSpace.exp (α • (1 : Matrix (Fin 9) (Fin 9) ℝ))).det = exp (9 * α) := by
  rw [QEG.PaperIV.det_exp_symm _ (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
  simp [trace_smul, trace_one]; ring

theorem cell_dimensions : 3 + 1 + 5 = 9 ∧ 9 + 1 = 10 := by norm_num

/-- By (P4) the direct storage branch carries the amplitude `g^{1/2} = e^{9α/2}`. -/
theorem stiffness_amplitude (α : ℝ) : Real.sqrt (exp (9 * α)) = exp (9 / 2 * α) := by
  rw [show 9 * α = 9 / 2 * α + 9 / 2 * α by ring, exp_add, Real.sqrt_mul_self (exp_pos _).le]

/-- **The residual projections** (Supp. Prop. `prop:qeglightflavour`): the isotropic residue
carries the exterior fraction `5/6` of the uniform storage once through the impedance,
`m_u = (5/6)m_N/Z`; the deviatoric residue carries one gate `α`, the trace weight `2/3` and the
amplitude of the cell stiffness, `m_d = (2/3)αm_N e^{9α/2}`. -/
theorem down_mass (α mN : ℝ) :
    2 / 3 * α * mN * Real.sqrt (exp (9 * α)) = 2 / 3 * α * mN * exp (9 / 2 * α) := by
  rw [stiffness_amplitude]

/-- **Excluded stiffness readings** (Remark `rem:lightalternativesize`): no stiffness `1`, the modal
factor `e^{α/2}`, the full character `e^{9α}`, the ten coordinates `e^{5α}`, the six spatial
coordinates `e^{3α}` and the determinant on the range of `P_dev`, `e^{5α/2}`, all differ from
`e^{9α/2}` for `α ≠ 0`. -/
theorem stiffness_alternatives {α : ℝ} (hα : α ≠ 0) :
    ∀ k ∈ ({0, 1 / 2, 9, 5, 3, 5 / 2} : Finset ℝ), exp (k * α) ≠ exp (9 / 2 * α) := by
  intro k hk he
  have := Real.exp_injective he
  have hk' : k = 9 / 2 := by
    have : (k - 9 / 2) * α = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hα
  subst hk'; norm_num at hk

/-- **Excluded weights and passages**: the inverse weight `3/2` and the amplitude weight `(2/3)^{1/2}`
differ from the trace weight `2/3`; carrying the interior storage (exterior fraction `1`) or a second
passage through the impedance differs from `(5/6)m_N/Z`. -/
theorem weight_alternatives {mN Z : ℝ} (hmN : mN ≠ 0) (hZ : Z ≠ 0) (hZ1 : Z ≠ 1) :
    (3 / 2 : ℝ) ≠ 2 / 3 ∧ Real.sqrt (2 / 3) ≠ 2 / 3 ∧ mN / Z ≠ 5 / 6 * mN / Z ∧
      5 / 6 * mN / Z ^ 2 ≠ 5 / 6 * mN / Z := by
  refine ⟨by norm_num, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := Real.sq_sqrt (show (0:ℝ) ≤ 2 / 3 by norm_num); rw [h] at this; norm_num at this
  · field_simp at h; exact hmN (by linarith)
  · field_simp at h; exact hZ1 h.symm

/-! ### Light-flavour expansions (Supp. Prop. `thm:qegupquark`) -/

/-- The leading ratio `m_d/m_u = (2/3)αm_N / ((5/6)αm_N/√(12π/5)) = (4/5)√(12π/5)`, independent
of `m_N`. -/
theorem leading_ratio {α mN : ℝ} (hα : α ≠ 0) (hm : mN ≠ 0) :
    (2 / 3 * α * mN) / (5 / 6 * α * mN / Real.sqrt (12 * π / 5)) = 4 / 5 * Real.sqrt (12 * π / 5) := by
  have hs : Real.sqrt (12 * π / 5) ≠ 0 := by have := pi_pos; positivity
  field_simp; ring

/-- Second-order inversion of the impedance series: `[1 + α/5 - (71/50 + d)α²]⁻¹ = 1 - α/5 +
(73/50 + d)α² + O(α³)`, as the polynomial identity of the truncations. -/
theorem impedance_inverse (d a : ℝ) :
    (1 + a / 5 - (71 / 50 + d) * a ^ 2) * (1 - a / 5 + (73 / 50 + d) * a ^ 2) =
      1 + a ^ 3 * ((73 / 50 + d) / 5 + (71 / 50 + d) / 5 - (71 / 50 + d) * (73 / 50 + d) * a) := by
  ring

/-- Coefficients of `m_d/m_u`: first order `9/2 + 1/5 = 47/10`, second order
`81/8 + 9/10 + 1/25 - 73/50 = 1921/200` (minus `d_Z`). -/
theorem ratio_coefficients :
    (9 / 2 : ℝ) + 1 / 5 = 47 / 10 ∧ (81 / 8 : ℝ) + 9 / 10 + 1 / 25 - 73 / 50 = 1921 / 200 := by
  norm_num

/-! ### Static isostasy and the size hierarchy (Supp. Props. `prop:qegisostasy`,
`prop:qeglightflavourisostasy`) -/

/-- **Equal effective pressure**: for a core of energy `a/R`, the pressure `-dE/dV` with
`V = 4πR³/3` is `a/(4πR⁴)`, equal to `k/V` with the dilation stiffness `k = a/(3R)`. -/
theorem core_pressure {a R : ℝ} (hR : 0 < R) :
    (a / R ^ 2) / (4 * π * R ^ 2) = a / (4 * π * R ^ 4) ∧
      a / (3 * R) / (4 * π * R ^ 3 / 3) = a / (4 * π * R ^ 4) := by
  have := pi_pos.ne'
  constructor <;> field_simp

theorem equal_pressure {ae ap Re Rp : ℝ} (hRe : 0 < Re) (hRp : 0 < Rp) (hae : 0 < ae)
    (h : ae / (4 * π * Re ^ 4) = ap / (4 * π * Rp ^ 4)) : (Rp / Re) ^ 4 = ap / ae := by
  have := pi_pos.ne'
  field_simp at h ⊢; linarith

/-- **The isostatic ratio**: with `E_e = ½G_long/R_e`, `E_p = (3/5)(K_e/c²)/R_p`,
`K_e/c² = μ/(4π)` and `G_long = μα²F_L`, `(R_p/R_e)⁴ = 3/(10πα²F_L)`. -/
theorem isostatic_ratio {μ α F : ℝ} (hμ : μ ≠ 0) (hα : α ≠ 0) (hF : F ≠ 0) :
    (3 / 5 * (μ / (4 * π))) / (1 / 2 * (μ * α ^ 2 * F)) = 3 / (10 * π * α ^ 2 * F) := by
  have := pi_pos.ne'; field_simp; ring

/-- The homogeneous longitudinal compliance `F_L = G_long/(μα²) = 1 - α/3 + α²/9 + O(α³)`: the
truncated series satisfy `(1 + 4α + 49α²/16)(1 - α/3 + α²/9) = 1 + 11α/3 + 265α²/144 + O(α³)`. -/
theorem longitudinal_compliance (a : ℝ) :
    (1 + 4 * a + 49 / 16 * a ^ 2) * (1 - a / 3 + a ^ 2 / 9) =
      1 + 11 / 3 * a + 265 / 144 * a ^ 2 + a ^ 3 * (-83 / 144 + 49 / 144 * a) := by ring

/-- The fourth root of `1/F_L` has first-order coefficient `1/12`. -/
theorem fourth_root_slope :
    HasDerivAt (fun a : ℝ => (1 - a / 3) ^ (-(1 / 4 : ℝ))) (1 / 12) 0 := by
  have h1 : HasDerivAt (fun a : ℝ => 1 - a / 3) (-(1 / 3)) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).div_const 3).const_sub 1
  have := h1.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl (by norm_num))
  convert this using 1; norm_num

/-- **The proton core radius**: the mean square radius of the uniform ball is
`∫₀^R r⁴ / ∫₀^R r² = 3R²/5`, so `R_p = √(5/3) r_p`. -/
theorem uniform_ball_msr {R : ℝ} (hR : 0 < R) :
    (∫ r in (0:ℝ)..R, r ^ 4) / ∫ r in (0:ℝ)..R, r ^ 2 = 3 / 5 * R ^ 2 := by
  rw [integral_pow, integral_pow]; field_simp; ring

theorem proton_core_radius {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (h : 3 / 5 * R ^ 2 = r ^ 2) :
    R = Real.sqrt (5 / 3) * r := by
  have : R ^ 2 = 5 / 3 * r ^ 2 := by linarith
  rw [← Real.sqrt_sq hR.le, this, Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le]

/-- **The interchanged channel assignment**: reading the transverse closure through the Coulomb
residue and the cavity through the longitudinal one gives `(R_p/R_e)⁴ = 24πα²F_L/5`, of order `α²`
instead of `α⁻²`; (P2) excludes it. -/
theorem interchanged_ratio {μ α F : ℝ} (hμ : μ ≠ 0) :
    (3 / 5 * (μ * α ^ 2 * F)) / (1 / 2 * (μ / (4 * π))) = 24 * π * α ^ 2 * F / 5 := by
  have := pi_pos.ne'; field_simp; ring

/-! ### Electroweak core values on the nucleon scale (Supp. Cor. `cor:qegewnucleonscale`) -/

/-- With `M = m_N/α`: `m_{Z,core} = M F_Z/√2 = m_N F_Z/(√2α)`, `m_{W,core} = 5M/(8F_Z) =
5m_N/(8αF_Z)` and `m_H = MF_Z/F_μ = m_N F_Z/(αF_μ)`. -/
theorem nucleon_scale {mN α FZ Fμ : ℝ} (hα : α ≠ 0) (hZ : FZ ≠ 0) (hμ : Fμ ≠ 0) :
    mN / α * FZ / Real.sqrt 2 = mN * FZ / (Real.sqrt 2 * α) ∧
      5 * (mN / α) / (8 * FZ) = 5 * mN / (8 * α * FZ) ∧
      mN / α * FZ / Fμ = mN * FZ / (α * Fμ) := by
  have : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

end QEG.PaperIV.LightFlavour
