module

public import Mathlib

/-!
# Paper IV, Theorem 4.7 and Corollary 4.10: fixed-charge minimizer and Thomson shell

* `fixed_charge_minimizer`: on a real Hilbert space, `½‖ρ‖² + ½c(ρ,ρ)` with `c` continuous, symmetric,
  positive semidefinite has, on the affine hyperplane `ℓ(ρ) = Q` (`ℓ ≠ 0` continuous), a unique
  minimizer, characterized by `⟪ρ, ·⟫ + c(ρ, ·) = Λℓ` (Lax–Milgram for `⟪·,·⟫ + c`);
* `minimizer_invariant`: an isometry preserving `c` and `ℓ` fixes it (radial profiles);
* `phase_chart_values`: the two densities keep their values in the phase chart;
* `thomson_abstract`, `shell_energy`: Thomson minimality from a vanishing cross term and positive
  definiteness, and the shell energy `Q²/(8πc_V R)` in both charts.
-/

@[expose] public section

open InnerProductSpace

namespace QEG.PaperIV.FixedCharge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Energy `½‖ρ‖² + ½ c(ρ,ρ)`. -/
noncomputable def fcEnergy (c : H →L[ℝ] H →L[ℝ] ℝ) (ρ : H) : ℝ := (‖ρ‖ ^ 2 + c ρ ρ) / 2

omit [CompleteSpace H] in
theorem expand (c : H →L[ℝ] H →L[ℝ] ℝ) (hsym : ∀ x y, c x y = c y x) (ρ h : H) :
    fcEnergy c (ρ + h) = fcEnergy c ρ + (inner ℝ ρ h + c ρ h) + fcEnergy c h := by
  unfold fcEnergy
  rw [norm_add_sq_real]; simp only [map_add, add_apply]
  rw [hsym h ρ]; ring

theorem fixed_charge_minimizer (c : H →L[ℝ] H →L[ℝ] ℝ) (hsym : ∀ x y, c x y = c y x)
    (hpos : ∀ x, 0 ≤ c x x) (ℓ : H →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (Q : ℝ) :
    ∃ ρ : H, ℓ ρ = Q ∧ (∃ Λ : ℝ, ∀ h, inner ℝ ρ h + c ρ h = Λ * ℓ h) ∧
      ∀ σ, ℓ σ = Q → σ ≠ ρ → fcEnergy c ρ < fcEnergy c σ := by
  -- the bilinear form `B = ⟪·,·⟫ + c` is coercive
  let iSL : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have hi : ∀ x y, iSL x y = inner ℝ x y := fun x y => rfl
  set B : H →L[ℝ] H →L[ℝ] ℝ := iSL + c
  have hB : IsCoercive B := ⟨1, one_pos, fun x => by
    simp only [B, add_apply, hi, real_inner_self_eq_norm_sq,
      one_mul]; nlinarith [hpos x]⟩
  -- Riesz representative of `ℓ` for `B` (Lax–Milgram)
  set w := (hB.continuousLinearEquivOfBilin).symm (toDual ℝ H |>.symm ℓ)
  have hw : ∀ h, B w h = ℓ h := by
    intro h
    have := hB.continuousLinearEquivOfBilin_apply (hB.continuousLinearEquivOfBilin.symm
      ((toDual ℝ H).symm ℓ)) h
    simp only [ContinuousLinearEquiv.apply_symm_apply, toDual_symm_apply] at this
    rw [← this]
  have hBw : ∀ h, inner ℝ w h + c w h = ℓ h := by
    intro h; have := hw h; simpa [B, hi] using this
  have hw0 : w ≠ 0 := by
    intro h0; apply hℓ; ext h; rw [← hBw h, h0]; simp
  have hlw : 0 < ℓ w := by
    rw [← hBw w, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.mpr hw0; nlinarith [hpos w]
  set Λ := Q / ℓ w
  refine ⟨Λ • w, ?_, ⟨Λ, fun h => ?_⟩, fun σ hσ hne => ?_⟩
  · simp only [map_smul, smul_eq_mul, Λ]; field_simp
  · simp only [inner_smul_left, map_smul, smul_apply, smul_eq_mul,
      RCLike.conj_to_real]
    rw [← hBw h]; ring
  · set h := σ - Λ • w
    have hσ' : σ = Λ • w + h := by simp [h]
    have hlh : ℓ h = 0 := by
      simp only [h, map_sub, map_smul, smul_eq_mul, hσ, Λ]; field_simp; ring
    have hstat : inner ℝ (Λ • w) h + c (Λ • w) h = 0 := by
      simp only [inner_smul_left, map_smul, smul_apply, smul_eq_mul,
        RCLike.conj_to_real]
      rw [← mul_add, hBw h, hlh, mul_zero]
    have hh0 : h ≠ 0 := by intro h0; apply hne; rw [hσ', h0, add_zero]
    have hpos' : 0 < fcEnergy c h := by
      unfold fcEnergy; have := norm_pos_iff.mpr hh0; nlinarith [hpos h]
    rw [hσ', expand c hsym, hstat]; linarith

omit [CompleteSpace H] in
/-- **Symmetry of the minimizer**: a linear isometry preserving `c` and `ℓ` fixes the unique
minimizer (used for radial `u`). -/
theorem minimizer_invariant (c : H →L[ℝ] H →L[ℝ] ℝ) (ℓ : H →L[ℝ] ℝ) (Q : ℝ) (ρ : H)
    (hρ : ℓ ρ = Q) (hmin : ∀ σ, ℓ σ = Q → σ ≠ ρ → fcEnergy c ρ < fcEnergy c σ)
    (R : H →ₗᵢ[ℝ] H) (hc : ∀ x y, c (R x) (R y) = c x y) (hℓR : ∀ x, ℓ (R x) = ℓ x) :
    R ρ = ρ := by
  by_contra hne
  have h1 := hmin (R ρ) (by rw [hℓR, hρ]) hne
  have : fcEnergy c (R ρ) = fcEnergy c ρ := by simp [fcEnergy, hc]
  linarith

/-- **Thomson-type minimality** (Cor 4.10, abstract form): if the cross term `c(σ, ν)` vanishes for
every admissible difference `ν` and `c` is positive definite, then `σ` is the unique minimizer of
`½c(μ,μ)` among the admissible `μ = σ + ν`. -/
theorem thomson_abstract {M : Type*} [AddCommGroup M] [Module ℝ M] (c : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, c x y = c y x) (hpd : ∀ x, x ≠ 0 → 0 < c x x) (σ ν : M)
    (hcross : c σ ν = 0) :
    c (σ + ν) (σ + ν) / 2 = c σ σ / 2 + c ν ν / 2 ∧ (ν ≠ 0 → c σ σ / 2 < c (σ + ν) (σ + ν) / 2) := by
  have e : c (σ + ν) (σ + ν) = c σ σ + 2 * c σ ν + c ν ν := by
    simp only [map_add, LinearMap.add_apply]; rw [hsym ν σ]; ring
  rw [e, hcross]
  exact ⟨by ring, fun h => by have := hpd ν h; linarith⟩

/-- Energy of the uniform shell: `½ Q · Q/(4πc_V R) = Q²/(8πc_V R)`, and its value in the phase
chart with `c_V = Kq_*²/ħ²` and charge `(ħ/q_*)Q`. -/
theorem shell_energy (Q cV R K q ħ : ℝ) (hcV : cV = K * q ^ 2 / ħ ^ 2) (hq : q ≠ 0) (hħ : ħ ≠ 0) :
    1 / 2 * Q * (Q / (4 * Real.pi * cV * R)) = Q ^ 2 / (8 * Real.pi * cV * R) ∧
      Q ^ 2 / (8 * Real.pi * cV * R) = (ħ / q * Q) ^ 2 / (8 * Real.pi * K * R) := by
  constructor
  · ring
  · rw [hcV]; field_simp

/-- **Phase chart** (Thm 4.7): with `ρ = (q_*/ħ)J` and `c_V = Kq_*²/ħ²` the two densities of the
fixed-charge energy keep their values, with stiffness `K` and source `J`. -/
theorem phase_chart_values (ħ q κ u K J J' : ℝ) (hq : q ≠ 0) (hħ : ħ ≠ 0) (hκ : κ ≠ 0) (hu : u ≠ 0)
    (hK : K ≠ 0) :
    ħ ^ 2 * (q / ħ * J) ^ 2 / (κ * q ^ 2 * u ^ 2) = J ^ 2 / (κ * u ^ 2) ∧
      1 / (8 * Real.pi * (K * q ^ 2 / ħ ^ 2)) * ((q / ħ * J) * (q / ħ * J')) =
        1 / (8 * Real.pi * K) * (J * J') := by
  constructor <;> field_simp

end QEG.PaperIV.FixedCharge
