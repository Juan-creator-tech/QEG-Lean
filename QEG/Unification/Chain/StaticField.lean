module

public import QEG.Unification.Chain.Constants
public import QEG.Unification.Chain.PhaseSeed

/-!
# The static response of the joint action to a unit source of the phase

**Starting point**: `maxwell_iff` (`FieldEquations`), Maxwell's equations of the joint action with a current.

On the flat metric `s η` a static connection `a₀ = Ψ(|x|²)`, `aᵢ = 0`, answers a spherical charge density `q σ(|x|²)` of total charge `q` contained in the radius `r₀`. If it is stationary for the joint action and decays,
then outside the charge it is `q/(4πZ) · 1/r`, with `Z = −4z` the stiffness of the action (`static_response`; Paper II, the static residue of the phase action). For `q = ħ` the residue is `α` (`static_alpha`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

/-- the square of the distance to the origin of the space -/
def rad2 (x : X) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

/-- the static connection with the potential `Ψ(|x|²)` -/
def staticA (Ψ : ℝ → ℝ) : Fin 4 → X → ℝ := fun ν x => if ν = 0 then Ψ (rad2 x) else 0

/-- the current of a charge at rest with density `q σ(|x|²)` -/
def staticJ (q : ℝ) (σ : ℝ → ℝ) : Fin 4 → X → ℝ := fun ν x => if ν = 0 then q * σ (rad2 x) else 0

theorem rad2_deriv (x : X) : HasFDerivAt rad2 ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 + (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2 +
    (2 * x 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3 : X →L[ℝ] ℝ) x := by
  have h : ∀ i : Fin 4, HasFDerivAt (fun y : X => y i ^ 2) ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i : X →L[ℝ] ℝ) x := fun i => by
    have := (hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2
    refine this.congr_fderiv ?_
    ext v; simp
  exact ((h 1).add (h 2)).add (h 3)

/-- the spatial coordinate, zero on the time direction -/
def spc (μ : Fin 4) (x : X) : ℝ := if μ = 0 then 0 else x μ

theorem dd_rad {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (μ : Fin 4) (x : X) : dd (fun y => f (rad2 y)) μ x = 2 * spc μ x * f' (rad2 x) := by
  have h := (hf (rad2 x)).comp_hasFDerivAt x (rad2_deriv x)
  unfold dd
  rw [show (fun y => f (rad2 y)) = f ∘ rad2 from rfl, h.fderiv]
  fin_cases μ <;> simp [spc] <;> ring

theorem rad2_smooth {k : WithTop ℕ∞} : ContDiff ℝ k rad2 := by unfold rad2; fun_prop

/-- **The static Maxwell equations** on `s η`: the divergence of the field of the static connection is the radial Laplacian of the potential, and its space components vanish. -/
theorem static_divergence {s z : ℝ} (hs : s ^ 2 = 1) {Ψ Ψ' Ψ'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt Ψ (Ψ' t) t) (h2 : ∀ t, HasDerivAt Ψ' (Ψ'' t) t) (ν : Fin 4) (x : X) :
    ∑ μ, dd (fdens (fun _ : X => -4 * z * Real.sqrt |(s • eta).det|) (invF fun _ : X => s • eta) (staticA Ψ) μ ν) μ x = if ν = 0 then -(-4 * z) * (6 * Ψ' (rad2 x) + 4 * rad2 x * Ψ'' (rad2 x)) else 0 := by
  have hdet : Real.sqrt |(s • eta).det| = 1 := by
    rw [det_smul, eta_det, Fintype.card_fin, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; norm_num
  have hinv : (s • eta)⁻¹ = s • eta := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hs, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [eta, Matrix.mul_apply, Matrix.diagonal_apply]
  have hd0 : ∀ μ, dd (staticA Ψ 0) μ = fun x => 2 * spc μ x * Ψ' (rad2 x) := fun μ => funext fun x => by
    have : staticA Ψ 0 = fun y => Ψ (rad2 y) := by funext y; simp [staticA]
    rw [this]; exact dd_rad h1 μ x
  have hdi : ∀ ν, ν ≠ 0 → ∀ μ x, dd (staticA Ψ ν) μ x = 0 := fun ν hν μ x => by
    have : staticA Ψ ν = fun _ => 0 := by funext y; simp [staticA, hν]
    rw [this]; simp [dd]
  -- the field strength density
  have hf : ∀ μ, fdens (fun _ : X => -4 * z * Real.sqrt |(s • eta).det|) (invF fun _ : X => s • eta) (staticA Ψ) μ 0 = fun x => -(-4 * z) * (2 * spc μ x * Ψ' (rad2 x)) := fun μ => by
    funext x
    have hc : ∀ ρ, curv (staticA Ψ) ρ 0 x = 2 * spc ρ x * Ψ' (rad2 x) := fun ρ => by
      unfold curv; by_cases hρ : ρ = 0
      · subst hρ; simp [spc]
      · rw [hd0, hdi ρ hρ, sub_zero]
    unfold fdens invF
    simp only [hinv, hdet]
    have e : ∑ ρ, ∑ τ, (s • eta) μ ρ * (s • eta) 0 τ * curv (staticA Ψ) ρ τ x = (s • eta) μ μ * (s • eta) 0 0 * curv (staticA Ψ) μ 0 x := by
      rw [Finset.sum_eq_single μ (fun ρ _ hρ => Finset.sum_eq_zero fun τ _ => by simp [eta, Matrix.diagonal_apply_ne' _ hρ]) (by simp),
        Finset.sum_eq_single 0 (fun τ _ hτ => by simp [eta, Matrix.diagonal_apply_ne' _ hτ]) (by simp)]
    rw [e, hc]
    have e2 : (s • eta) μ μ * (s • eta) 0 0 * (2 * spc μ x) = -(2 * spc μ x) := by
      fin_cases μ <;> simp [eta, spc] <;> linear_combination (2 * x _) * hs
    linear_combination (-4 * z * Ψ' (rad2 x)) * e2
  have hd : ∀ μ, dd (fun x => -(-4 * z) * (2 * spc μ x * Ψ' (rad2 x))) μ x = if μ = 0 then 0 else -(-4 * z) * (2 * Ψ' (rad2 x) + 4 * spc μ x ^ 2 * Ψ'' (rad2 x)) := fun μ => by
    by_cases hμ : μ = 0
    · subst hμ
      have : (fun x : X => -(-4 * z) * (2 * spc 0 x * Ψ' (rad2 x))) = fun _ => 0 := by funext y; simp [spc]
      rw [this]; simp [dd]
    · have e : ∀ y : X, spc μ y = y μ := fun y => by simp [spc, hμ]
      simp only [hμ, ite_false, e]
      have k1 : HasFDerivAt (fun y : X => y μ) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) x := hasFDerivAt_apply μ x
      have k2 : HasFDerivAt (fun y : X => Ψ' (rad2 y)) _ x := (h2 (rad2 x)).comp_hasFDerivAt x (rad2_deriv x)
      have k3 : HasFDerivAt (fun x : X => -(-4 * z) * (2 * x μ * Ψ' (rad2 x))) _ x := ((k1.const_mul 2).mul k2).const_mul (-(-4 * z))
      have k4 := dd_rad h2 μ x
      unfold dd at k4 ⊢
      rw [k2.fderiv] at k4
      rw [k3.fderiv]
      simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_eq_same] at k4 ⊢
      rw [e] at k4
      linear_combination (-(-4 * z) * (2 * x μ)) * k4
  by_cases hν : ν = 0
  · subst hν
    simp only [hf, hd, ite_true]
    rw [Fin.sum_univ_four]
    simp [spc, rad2]; ring
  · simp only [hν, ite_false]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ = 0
    · subst hμ
      have hg : fdens (fun _ : X => -4 * z * Real.sqrt |(s • eta).det|) (invF fun _ : X => s • eta) (staticA Ψ) 0 ν = fun x => -4 * z * ((s • eta) 0 0 * (s • eta) ν ν * -(2 * spc ν x * Ψ' (rad2 x))) := by
        funext y
        unfold fdens invF
        simp only [hinv, hdet]
        rw [Finset.sum_eq_single 0 (fun ρ _ hρ => Finset.sum_eq_zero fun τ _ => by simp [eta, Matrix.diagonal_apply_ne' _ hρ]) (by simp),
          Finset.sum_eq_single ν (fun τ _ hτ => by simp [eta, Matrix.diagonal_apply_ne' _ hτ]) (by simp)]
        unfold curv; rw [hd0, hdi ν hν]; ring
      rw [hg]
      -- it does not depend on the time
      have hr : ∀ (y : X) (t : ℝ), rad2 (y + t • Pi.single 0 1) = rad2 y := fun y t => by simp [rad2]
      have hc : ∀ (y : X) (t : ℝ), spc ν (y + t • Pi.single 0 1) = spc ν y := fun y t => by simp [spc, hν]
      let F : X → ℝ := fun x => -4 * z * ((s • eta) 0 0 * (s • eta) ν ν * -(2 * spc ν x * Ψ' (rad2 x)))
      by_cases hF : DifferentiableAt ℝ F x
      · have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single 0 1 : X)) (Pi.single 0 1) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : X)).const_add x
        have h3 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • (Pi.single 0 1 : X)) := by simpa using hF.hasFDerivAt
        have h4 := h3.comp_hasDerivAt (0 : ℝ) hl
        have h5 : (F ∘ fun t : ℝ => x + t • (Pi.single 0 1 : X)) = fun _ => F x := funext fun t => by simp only [F, Function.comp, hr, hc]
        rw [h5] at h4
        exact h4.unique (hasDerivAt_const _ _)
      · show fderiv ℝ F x _ = 0
        rw [fderiv_zero_of_not_differentiableAt hF]; rfl
    · have hg : fdens (fun _ : X => -4 * z * Real.sqrt |(s • eta).det|) (invF fun _ : X => s • eta) (staticA Ψ) μ ν = fun _ => 0 := by
        funext y
        unfold fdens invF
        simp only [hinv, hdet]
        rw [Finset.sum_eq_single μ (fun ρ _ hρ => Finset.sum_eq_zero fun τ _ => by simp [eta, Matrix.diagonal_apply_ne' _ hρ]) (by simp),
          Finset.sum_eq_single ν (fun τ _ hτ => by simp [eta, Matrix.diagonal_apply_ne' _ hτ]) (by simp)]
        unfold curv; rw [hdi ν hν, hdi μ hμ]; ring
      rw [hg]; simp [dd]

/-- **The equation of the static potential**: the static connection is stationary for the joint action with the charge density `q σ` exactly when `−Z ΔΨ = q σ`, in the radial form. -/
theorem static_equation {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {Ψ Ψ' Ψ'' σ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (h1 : ∀ t, HasDerivAt Ψ (Ψ' t) t)
    (h2 : ∀ t, HasDerivAt Ψ' (Ψ'' t) t) (hσ : Continuous σ) (q : ℝ) :
    (∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 (fun _ => s • eta) (staticJ q σ) (staticA Ψ) φ) 0 = 0) ↔
      ∀ t, 0 ≤ t → -4 * z * (6 * Ψ' t + 4 * t * Ψ'' t) = -(q * σ t) := by
  have hG : SheetField s fun _ : X => s • eta := ⟨fun _ _ => contDiff_const, fun _ => ⟨1, by simp, by simp⟩⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have ha : ∀ ν, ContDiff ℝ 2 (staticA Ψ ν) := fun ν => by
    unfold staticA; by_cases hν : ν = 0
    · simp only [hν, ite_true]; exact hΨ.comp rad2_smooth
    · simp only [hν, ite_false]; exact contDiff_const
  have hJ : ∀ ν, Continuous (staticJ q σ ν) := fun ν => by
    unfold staticJ; by_cases hν : ν = 0
    · simp only [hν, ite_true]; exact continuous_const.mul (hσ.comp (rad2_smooth (k := 0)).continuous)
    · simp only [hν, ite_false]; exact continuous_const
  rw [maxwell_iff h hs hG ha hJ]
  constructor
  · intro hM t ht
    have h3 := hM 0 ![0, Real.sqrt t, 0, 0]
    have hx : rad2 ![0, Real.sqrt t, 0, 0] = t := by simp [rad2, Real.sq_sqrt ht]
    rw [static_divergence hs h1 h2, ite_eq_left rfl, hx] at h3
    simp only [staticJ, ite_true, hx] at h3
    linarith
  · intro hE ν x
    rw [static_divergence hs h1 h2]
    unfold staticJ
    by_cases hν : ν = 0
    · simp only [hν, ite_true]
      have := hE (rad2 x) (by unfold rad2; positivity)
      linarith
    · simp only [hν, ite_false]

/-- **The static response of the joint action**: outside a charge `q` it is `q/(4πZ) · 1/r`, `Z = −4z`. -/
theorem static_response {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) {Ψ σ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (hσ : Continuous σ) (q : ℝ) {r₀ : ℝ} (h0 : 0 < r₀)
    (hout : ∀ r, r₀ ≤ r → σ (r ^ 2) = 0) (htot : ∫ r in (0 : ℝ)..r₀, 4 * Real.pi * r ^ 2 * σ (r ^ 2) = 1) (hdec : Filter.Tendsto Ψ Filter.atTop (nhds 0))
    (hst : ∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 (fun _ => s • eta) (staticJ q σ) (staticA Ψ) φ) 0 = 0) :
    ∀ r, r₀ ≤ r → Ψ (r ^ 2) = q / (4 * Real.pi * (-4 * z)) / r := by
  have hπ := Real.pi_pos
  have h1 : ∀ t, HasDerivAt Ψ (deriv Ψ t) t := fun t => (hΨ.differentiable (by norm_num) t).hasDerivAt
  have hΨ' : ContDiff ℝ 1 (deriv Ψ) := ((contDiff_succ_iff_deriv (n := 1)).1 (by rw [one_add_one_eq_two]; exact hΨ)).2.2
  have h2 : ∀ t, HasDerivAt (deriv Ψ) (deriv (deriv Ψ) t) t := fun t => (hΨ'.differentiable (by norm_num) t).hasDerivAt
  have heq := (static_equation h hs hΨ h1 h2 hσ q).1 hst
  -- the flux through the sphere of radius `r`
  have hF : ∀ r : ℝ, HasDerivAt (fun r => -4 * z * (8 * Real.pi * r ^ 3 * deriv Ψ (r ^ 2))) (-(q * (4 * Real.pi * r ^ 2 * σ (r ^ 2)))) r := fun r => by
    have k1 : HasDerivAt (fun r : ℝ => deriv Ψ (r ^ 2)) (deriv (deriv Ψ) (r ^ 2) * (2 * r)) r := by
      have := (h2 (r ^ 2)).comp r (hasDerivAt_pow 2 r)
      refine this.congr_deriv ?_; simp
    refine ((((hasDerivAt_pow 3 r).const_mul (8 * Real.pi)).mul k1).const_mul (-4 * z)).congr_deriv ?_
    have := heq (r ^ 2) (sq_nonneg r)
    simp only [Nat.cast_ofNat]
    linear_combination (4 * Real.pi * r ^ 2) * this
  have hcs : Continuous fun r : ℝ => 4 * Real.pi * r ^ 2 * σ (r ^ 2) := by fun_prop
  have hflux : ∀ r, r₀ ≤ r → -4 * z * (8 * Real.pi * r ^ 3 * deriv Ψ (r ^ 2)) = -q := fun r hr => by
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r) (fun t _ => hF t) ((continuous_const.mul hcs).neg.intervalIntegrable _ _)
    have k2 : ∫ t in (0 : ℝ)..r, -(q * (4 * Real.pi * t ^ 2 * σ (t ^ 2))) = -q := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals (hcs.intervalIntegrable 0 r₀) (hcs.intervalIntegrable r₀ r), htot]
      have : ∫ t in r₀..r, 4 * Real.pi * t ^ 2 * σ (t ^ 2) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => by
          rw [Set.uIcc_of_le hr] at ht; simp only [hout t ht.1, mul_zero]]
        simp
      rw [this]; ring
    rw [k2] at k; simp at k; linarith
  have hZ : -4 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  -- the potential and its limit
  have hd : ∀ r, r₀ ≤ r → HasDerivAt (fun r => Ψ (r ^ 2) - q / (4 * Real.pi * (-4 * z)) / r) 0 r := fun r hr => by
    have hr0 : r ≠ 0 := (h0.trans_le hr).ne'
    have k1 : HasDerivAt (fun r : ℝ => Ψ (r ^ 2)) (deriv Ψ (r ^ 2) * (2 * r)) r := by
      have := (h1 (r ^ 2)).comp r (hasDerivAt_pow 2 r)
      refine this.congr_deriv ?_; simp
    have k2 : HasDerivAt (fun r : ℝ => q / (4 * Real.pi * (-4 * z)) / r) (-(q / (4 * Real.pi * (-4 * z))) / r ^ 2) r := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using (hasDerivAt_inv hr0).const_mul (q / (4 * Real.pi * (-4 * z)))
    refine (k1.sub k2).congr_deriv ?_
    have k3 := hflux r hr
    have k4 : deriv Ψ (r ^ 2) = -q / (-4 * z * (8 * Real.pi * r ^ 3)) := by
      rw [eq_div_iff (by positivity)]; linear_combination k3
    rw [k4]; field_simp; ring
  intro r hr
  have hc : ∀ b, r < b → Ψ (r ^ 2) - q / (4 * Real.pi * (-4 * z)) / r = Ψ (b ^ 2) - q / (4 * Real.pi * (-4 * z)) / b := fun b hb =>
    (constant_of_has_deriv_right_zero (f := fun r => Ψ (r ^ 2) - q / (4 * Real.pi * (-4 * z)) / r) (a := r) (b := b) (fun x hx => (hd x (hr.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hr.trans hx.1)).hasDerivWithinAt) b ⟨hb.le, le_rfl⟩).symm
  have hlim : Filter.Tendsto (fun b : ℝ => Ψ (b ^ 2) - q / (4 * Real.pi * (-4 * z)) / b) Filter.atTop (nhds (0 - 0)) :=
    (hdec.comp (Filter.tendsto_pow_atTop two_ne_zero)).sub (Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id)
  have hlim' : Filter.Tendsto (fun b : ℝ => Ψ (b ^ 2) - q / (4 * Real.pi * (-4 * z)) / b) Filter.atTop (nhds (Ψ (r ^ 2) - q / (4 * Real.pi * (-4 * z)) / r)) :=
    tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_gt_atTop r] with b hb using hc b hb)
  have := tendsto_nhds_unique hlim' hlim
  linarith

/-- **The residue of the response to the unit character source is `α`.** -/
theorem static_alpha (z ħ : ℝ) : ħ / (4 * Real.pi * (-4 * z)) = alphaPh z ħ := by
  unfold alphaPh
  rw [show 4 * Real.pi * (-4 * z) = -(16 * Real.pi * z) by ring, div_neg, neg_div]

end QEG.Unification.Chain
