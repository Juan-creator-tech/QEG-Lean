module

public import Mathlib
public import QEG.PaperIV.EnergyReduction

/-!
# Paper IV: the absorbing trace channel and the thermal couplings

Proposition `prop:rayleigh`, Proposition `hyp:absorbingtrace`, Theorem `thm:secondlaw`,
Corollary `cor:qegIVgravithermal`, Proposition `prop:recoverednodoubledressing`:

* `ohmic_coefficient`, `gap_no_friction`: a square-root threshold gives the Ohmic coefficient `γ`,
  a spectral gap gives none (Sokhotski–Plemelj, cited);
* `eigenchannel_range`: the regular common-cone eigenchannel has `Z_S > 0`, `μ² ≥ 0`;
* `hasDerivAt_dotProduct`, `hasDerivAt_mulVec`, `energy_decay`: the trace energy decays at the rate
  `-γ|∂ₜΘ|²` (finite realization; the semigroup on the energy space by Lumer–Phillips, cited);
* `entropy_production`: the Gibbs reservoir produces entropy `γ|∂ₜΘ|²/ϑ_B ≥ 0`;
* `gravithermal`, `first_order_check`: `G_* = k_B c²α² D_G/(F_T F̂_Z²)` and its first-order check;
* `single_elimination`: the Walsh variables are eliminated once, `K_X^eff = J_Xᵀ(K_aa − K_aqK_qq⁻¹K_qa)J_X`.
-/

@[expose] public section

namespace QEG.PaperIV.ThermalChannel
open Matrix

/-- **Ohmic coefficient of a square-root threshold** (Prop. `prop:rayleigh`): for a spectral density
`w(λ) = (γ/π)λ^{1/2}` the boundary value `πw(ω²)` divided by `ω` is `γ` for every `ω > 0`. -/
theorem ohmic_coefficient {γ ω : ℝ} (hω : 0 < ω) :
    Real.pi * ((γ / Real.pi) * Real.sqrt (ω ^ 2)) / ω = γ := by
  rw [Real.sqrt_sq hω.le]; field_simp

/-- A spectral gap above zero (`w = 0` on `(0, l0)`) gives `γ = 0`: the quotient vanishes for
`ω² < l0`. -/
theorem gap_no_friction {w : ℝ → ℝ} {l0 ω : ℝ} (hgap : ∀ l, 0 < l → l < l0 → w l = 0) (hω : 0 < ω)
    (hsmall : ω ^ 2 < l0) : Real.pi * w (ω ^ 2) / ω = 0 := by
  rw [hgap _ (by positivity) hsmall]; simp

/-- Product rule for the dot product of two curves in `ℝⁿ`. -/
theorem hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {f' g' : n → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have hfi := hasDerivAt_pi.mp hf
  have hgi := hasDerivAt_pi.mp hg
  have := HasDerivAt.sum (u := Finset.univ) fun i _ => (hfi i).mul (hgi i)
  simp only [dotProduct]
  convert this using 1
  · funext s; simp
  · rw [← Finset.sum_add_distrib]

/-- Derivative of `A θ` along a curve. -/
theorem hasDerivAt_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℝ) {θ : ℝ → n → ℝ} {w : n → ℝ}
    {t : ℝ} (hθ : HasDerivAt θ w t) : HasDerivAt (fun s => A *ᵥ θ s) (A *ᵥ w) t := by
  have hθi := hasDerivAt_pi.mp hθ
  refine hasDerivAt_pi.mpr fun i => ?_
  have := HasDerivAt.sum (u := Finset.univ) fun j _ => (hθi j).const_mul (A i j)
  simp only [mulVec, dotProduct]
  convert this using 1
  funext s; simp

/-- **Energy dissipation** (Thm. `thm:secondlaw`), on a finite realization of the trace channel:
for `θ' = v`, `τv' = -v - DAθ` with `A` symmetric, the energy `E = γ/2(τ|v|² + D⟨θ, Aθ⟩)` has
`E' = -γ|v|²`. -/
theorem energy_decay {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : Aᵀ = A) {γ τ D : ℝ}
    (hτ : τ ≠ 0) {θ v : ℝ → n → ℝ} {t : ℝ} (hθ : HasDerivAt θ (v t) t)
    (hv : HasDerivAt v (τ⁻¹ • (-(v t) - D • (A *ᵥ θ t))) t) :
    HasDerivAt (fun s => γ / 2 * (τ * (v s ⬝ᵥ v s) + D * (θ s ⬝ᵥ (A *ᵥ θ s))))
      (-γ * (v t ⬝ᵥ v t)) t := by
  have h1 := hasDerivAt_dotProduct hv hv
  have h2 := hasDerivAt_dotProduct hθ (hasDerivAt_mulVec A hθ)
  have := ((h1.const_mul τ).add (h2.const_mul D)).const_mul (γ / 2)
  convert this using 1
  have hs : θ t ⬝ᵥ (A *ᵥ v t) = v t ⬝ᵥ (A *ᵥ θ t) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  rw [hs]
  simp only [dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_neg,
    neg_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ θ t) (v t)]
  field_simp
  ring

/-- **Reservoir entropy production**: a Gibbs reservoir at energy temperature `ϑ_B > 0` receiving the
dissipated power `γ|v|²` has `ṡ_B = γ|v|²/ϑ_B ≥ 0` and `Ṡ_B = k_B ṡ_B ≥ 0`. -/
theorem entropy_production {γ ϑ kB P : ℝ} (hγ : 0 ≤ γ) (hϑ : 0 < ϑ) (hk : 0 ≤ kB) (hP : 0 ≤ P) :
    0 ≤ γ * P / ϑ ∧ 0 ≤ kB * (γ * P / ϑ) := by
  have : 0 ≤ γ * P / ϑ := div_nonneg (mul_nonneg hγ hP) hϑ.le
  exact ⟨this, mul_nonneg hk this⟩

/-- **Thermal and gravitational couplings** (Cor. `cor:qegIVgravithermal`): from
`k_B = (μ/c²)F_T` and `G_* = D_G μα²/F̂_Z²`, eliminating `μ`, `G_* = k_B c²α² D_G/(F_T F̂_Z²)`. -/
theorem gravithermal {kB G μ c α FT FZ DG : ℝ} (hc : c ≠ 0) (hT : FT ≠ 0) (hZ : FZ ≠ 0)
    (hk : kB = μ / c ^ 2 * FT) (hG : G = DG * μ * α ^ 2 / FZ ^ 2) :
    G = kB * c ^ 2 * α ^ 2 * (DG / (FT * FZ ^ 2)) := by
  rw [hk, hG]; field_simp

/-- The first-order check: `(58/5 − √3) − 38/5 + √3 − 2/5 = 18/5`. -/
theorem first_order_check : (58 / 5 - Real.sqrt 3) - 38 / 5 + Real.sqrt 3 - 2 / 5 = 18 / 5 := by
  ring

/-- **Single elimination of the returned cochain** (Prop. `prop:recoverednodoubledressing`): at the
stationary Walsh value `q = -K_qq⁻¹K_qa a` the block form reduces to the Schur form, and on cochains
`a = J_Xu` the reduced block is `J_Xᵀ(K_aa − K_aqK_qq⁻¹K_qa)J_X`. -/
theorem single_elimination {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
    (Kaa : Matrix m m ℝ) (Kaq : Matrix m n ℝ) (Kqq S : Matrix n n ℝ) (hK : Kqqᵀ = Kqq)
    (hS : Kqq * S = 1) (J : Matrix m p ℝ) (u : p → ℝ) :
    (J *ᵥ u) ⬝ᵥ (Kaa *ᵥ (J *ᵥ u)) + 2 * ((J *ᵥ u) ⬝ᵥ (Kaq *ᵥ (-(S *ᵥ (Kaqᵀ *ᵥ (J *ᵥ u)))))) +
        (-(S *ᵥ (Kaqᵀ *ᵥ (J *ᵥ u)))) ⬝ᵥ (Kqq *ᵥ (-(S *ᵥ (Kaqᵀ *ᵥ (J *ᵥ u))))) =
      u ⬝ᵥ ((Jᵀ * (Kaa - Kaq * S * Kaqᵀ) * J) *ᵥ u) := by
  have h := QEG.PaperIV.EnergyReduction.complete_square Kaa Kaq Kqq S hK hS (J *ᵥ u) 0
  simp only [add_zero, mulVec_zero, dotProduct_zero] at h
  rw [h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Jᵀ, vecMul_transpose]

end QEG.PaperIV.ThermalChannel

namespace QEG.PaperIV.ThermalChannel

/-- **Regular common-cone eigenchannel** (Prop. `hyp:absorbingtrace`(A1)): with `Z_S = c²κ_Θ > 0` and
`H_S ≥ 0`, the squared inverse range `μ² = H_S/Z_S` is nonnegative. -/
theorem eigenchannel_range {c κ H : ℝ} (hc : c ≠ 0) (hκ : 0 < κ) (hH : 0 ≤ H) :
    0 < c ^ 2 * κ ∧ 0 ≤ H / (c ^ 2 * κ) := by
  have : 0 < c ^ 2 * κ := by positivity
  exact ⟨this, div_nonneg hH this.le⟩

end QEG.PaperIV.ThermalChannel
