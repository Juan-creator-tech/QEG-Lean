module

public import QEG.Unification.Chain.Calibration
public import QEG.PaperIII.PhaseCell
public import QEG.PaperIII.ReturnBlock
public import QEG.Gravity.AlphaStructure
public import QEG.Green4

/-!
# The primitive phase response (Paper III, Section 6, from the postulate of Paper I)

**Starting points**: the postulate `World.SingleSubstrate` (`no_uncaused_difference`, `one_factor`); `gluing_quarter`, `storage_domain_ball` (Paper III); the unit-flux solution.

The one pass of the phase is a chain of three maps, each with one number:
* `gluing_number`: the closed cell records no orthonormal presentation of its pair of boundary legs, so the gluing map is invariant under `U(2)` and is the identity on what carries no
  presentation; the matrix element of a phase generator is `N_g = 1/4`;
* `green_number`: the static field of unit flux is `N_Δ/r`, `N_Δ = 1/(4π)`;
* `storage_number`: the domain of the storage cell is a ball, its weight is constant, the density of least storage is uniform and its assembly work is `N_C κ C²/R` in the coordinate `C` of the static field,
  `N_C = 12π/5`.
An amplitude is stored through the positive square root of the compliance, so the one-pass amplitude is `z = N_g N_Δ N_C^{-1/2} = (1/16π)√(5/12π)` (`seed_value`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperI QEG.PaperIII.Phase Real

/-! ### the closed cell -/

/-- the value of the glued operator on the presentation `U` of the pair of legs: nothing recorded distinguishes the presentations -/
noncomputable def cellWorld (Bearer : Type) (Γ : (W →ₗ[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W)) : World where
  B := Bearer
  ι := (W →ₗ[ℝ] W) × W × W
  X _ := unitaryGroup (Fin 2) ℂ
  D _ := Unit
  desc _ _ := ()
  O i U := rinner i.2.1 (Γ (conjU U.1 i.1) i.2.2)

/-- the value of the glued operator against the operator itself, for the operators that carry no presentation: gluing removes no datum from them -/
noncomputable def unmarkedWorld (Bearer : Type) (Γ : (W →ₗ[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W)) : World where
  B := Bearer
  ι := {A : W →ₗ[ℝ] W // ∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U A = A} × W × W
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O i b := rinner i.2.1 ((if b then Γ i.1.1 else i.1.1) i.2.2)

/-- **The closed phase cell of the world `𝒲`** (Paper III, Lemma 6.4): the linear gluing map with its two readings. -/
structure PhaseCell (𝒲 : World) where
  Γ : (W →ₗ[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W)
  frames : (cellWorld 𝒲.B Γ).Part 𝒲
  unmarked : (unmarkedWorld 𝒲.B Γ).Part 𝒲

theorem rinner_sep {x y : W} (h : ∀ v, rinner v x = rinner v y) : x = y := by
  have h1 := h (x - y)
  have h2 : rinner (x - y) (x - y) = 0 := by
    have : rinner (x - y) (x - y) = rinner (x - y) x - rinner (x - y) y := by simp only [rinner, dotProduct_sub, Complex.sub_re]
    rw [this, h1, sub_self]
  have h3 : ‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2 = 0 := by
    rw [← h2]
    simp only [rinner, dotProduct, Fin.sum_univ_two, Complex.add_re, Pi.star_apply]
    rw [re_star_mul_self, re_star_mul_self]
  have a := sq_nonneg ‖(x - y) 0‖
  have b := sq_nonneg ‖(x - y) 1‖
  have a0 : (x - y) 0 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a))
  have b0 : (x - y) 1 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) b))
  have h4 : ∀ i, (x - y) i = 0 := fun i => by
    fin_cases i
    · exact a0
    · exact b0
  exact sub_eq_zero.1 (funext h4)

/-- **`N_g = 1/4`**, from the postulate: the matrix element of the glued projector of any phase generator. -/
theorem gluing_number {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (C : PhaseCell 𝒲) {ξ : W} (hξ : star ξ ⬝ᵥ ξ = 1) (ℓ : W →ₗ[ℝ] ℝ) (b : W) (hb : ℓ b = 1) :
    ℓ (C.Γ (proj ξ) b) = 1 / 4 := by
  refine carrier_quarter C.Γ (fun U hU A => ?_) (fun X hX => ?_) ξ hξ ℓ b hb
  · refine LinearMap.ext fun w => rinner_sep fun v => ?_
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := one_mem _
    have := World.no_uncaused_difference (C.frames.single h𝒲) (A, v, w) (x := ⟨U, hU⟩) (y := ⟨1, h1⟩) rfl
    have h2 : conjU 1 A = A := by refine LinearMap.ext fun v => ?_; simp [conjU]
    simpa only [cellWorld, h2] using this
  · refine LinearMap.ext fun w => rinner_sep fun v => ?_
    simpa only [unmarkedWorld, ite_true, Bool.false_eq_true, ite_false] using
      World.no_uncaused_difference (C.unmarked.single h𝒲) (⟨X, hX⟩, v, w) (x := true) (y := false) rfl

/-! ### the static field of unit flux -/

/-- **`N_Δ = 1/(4π)`**: a static field that depends on the distance, vanishes at infinity and has unit flux through every sphere is `(1/4π)/r`. -/
theorem green_number {Φ Φ' : ℝ → ℝ} (hd : ∀ r, 0 < r → HasDerivAt Φ (Φ' r) r) (hflux : ∀ r, 0 < r → -(4 * π * r ^ 2 * Φ' r) = 1)
    (hinf : Filter.Tendsto Φ Filter.atTop (nhds 0)) : ∀ r, 0 < r → Φ r = 1 / (4 * π) / r := by
  have hπ := Real.pi_pos
  have h1 : ∀ r, 0 < r → HasDerivAt (fun r => Φ r - 1 / (4 * π) / r) 0 r := fun r hr => by
    have h2 : HasDerivAt (fun r : ℝ => 1 / (4 * π) / r) (-(1 / (4 * π)) / r ^ 2) r := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using (hasDerivAt_inv hr.ne').const_mul (1 / (4 * π))
    refine ((hd r hr).sub h2).congr_deriv ?_
    have h3 := hflux r hr
    have h4 : Φ' r = -(1 / (4 * π)) / r ^ 2 := by field_simp; linarith
    rw [h4]; ring
  have hc : ∀ a b, 0 < a → a < b → Φ a - 1 / (4 * π) / a = Φ b - 1 / (4 * π) / b := by
    intro a b ha hab
    have := constant_of_has_deriv_right_zero (f := fun r => Φ r - 1 / (4 * π) / r) (a := a) (b := b)
      (fun x hx => (h1 x (ha.trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx => (h1 x (ha.trans_le hx.1)).hasDerivWithinAt) b ⟨hab.le, le_rfl⟩
    exact this.symm
  intro r hr
  have hlim : Filter.Tendsto (fun b => Φ b - 1 / (4 * π) / b) Filter.atTop (nhds (0 - 0)) :=
    hinf.sub (Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id)
  have h5 : Filter.Tendsto (fun b => Φ b - 1 / (4 * π) / b) Filter.atTop (nhds (Φ r - 1 / (4 * π) / r)) :=
    tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_gt_atTop r] with b hb using hc r b hr hb)
  have := tendsto_nhds_unique h5 hlim
  linarith

/-! ### the storage cell -/

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
/-- whether a point belongs to the support of the cell: what is recorded of the point is its distance to the source -/
noncomputable def supportWorld (Bearer : Type) (D : Set E3) : World where
  B := Bearer
  ι := Unit
  X _ := E3
  D _ := ℝ
  desc _ x := ‖x‖
  O _ x := if x ∈ D then 1 else 0

/-- **The storage cell of the world `𝒲`** (Paper III, Lemmas 6.11–6.13): a localized connected support containing the source, a positive local weight, and the source density of least storage for its total. -/
structure StorageCell (𝒲 : World) where
  D : Set E3
  isOpen : IsOpen D
  bounded : Bornology.IsBounded D
  connected : IsPreconnected D
  centre : (0 : E3) ∈ D
  /-- the weight of the local quadratic form of the source density -/
  weight : E3 → ℝ
  positive : ∀ x ∈ D, 0 < weight x
  /-- no recorded datum distinguishes the points of the support by their weight -/
  homogeneous : (factorWorld 𝒲.B fun x : D => weight x).Part 𝒲
  support : (supportWorld 𝒲.B D).Part 𝒲
  /-- the source density -/
  dens : E3 → ℝ
  dens_int : IntegrableOn dens D
  dens_sq : IntegrableOn (fun x => dens x ^ 2) D
  /-- its storage is the least one for its total -/
  least : ∀ f : E3 → ℝ, IntegrableOn f D → IntegrableOn (fun x => f x ^ 2) D → ∫ x in D, f x = ∫ x in D, dens x →
    ∫ x in D, weight x * dens x ^ 2 ≤ ∫ x in D, weight x * f x ^ 2

/-- **The support is a ball and the weight is one number**, from the postulate. -/
theorem storage_ball {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StorageCell 𝒲) : (∃ R : ℝ, 0 < R ∧ S.D = Metric.ball 0 R) ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ S.D, S.weight x = κ := by
  classical
  refine ⟨QEG.PaperIII.storage_domain_ball S.D S.isOpen S.bounded S.connected S.centre fun R _ x hx => ?_, S.weight 0, S.positive _ S.centre,
    fun x hx => one_factor (S.homogeneous.single h𝒲) ⟨x, hx⟩ ⟨0, S.centre⟩⟩
  by_contra hn
  have := World.no_uncaused_difference (S.support.single h𝒲) () (x := (x : E3)) (y := R x) (R.norm_map x).symm
  simp [supportWorld, hx, hn] at this

/-- **The profile of least storage is uniform**: `∫ρ² = Q²/V + ∫(ρ − Q/V)²`. -/
theorem storage_profile {R : ℝ} (hR : 0 < R) {ρ : E3 → ℝ} (h1 : IntegrableOn ρ (Metric.ball 0 R)) (h2 : IntegrableOn (fun x => ρ x ^ 2) (Metric.ball 0 R)) :
    ∫ x in Metric.ball (0 : E3) R, ρ x ^ 2 = (∫ x in Metric.ball (0 : E3) R, ρ x) ^ 2 / volume.real (Metric.ball (0 : E3) R) +
      ∫ x in Metric.ball (0 : E3) R, (ρ x - (∫ y in Metric.ball (0 : E3) R, ρ y) / volume.real (Metric.ball (0 : E3) R)) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) R)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hv : volume.real (Metric.ball (0 : E3) R) = (volume.restrict (Metric.ball (0 : E3) R)).real Set.univ := by simp [Measure.real]
  have hv0 : 0 < volume.real (Metric.ball (0 : E3) R) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hR).ne' measure_ball_lt_top.ne
  exact QEG.Gravity.Alpha.uniform_minimizer _ ρ h1 h2 _ _ hv hv0 rfl

/-- the source inside the radius `r` -/
noncomputable def StorageCell.enclosed {𝒲 : World} (S : StorageCell 𝒲) (r : ℝ) : ℝ := ∫ x in Metric.ball (0 : E3) r, S.dens x

/-- the work of assembling the source shell by shell in its static field `(1/4πκ) Q(r)/r` -/
noncomputable def StorageCell.work {𝒲 : World} (S : StorageCell 𝒲) (κ R : ℝ) : ℝ := ∫ r in (0 : ℝ)..R, 1 / (4 * π) / r * (S.enclosed r / κ) * deriv S.enclosed r

/-- **The density of least storage is uniform**: the source inside the radius `r` is `Q (r/R)³`. -/
theorem storage_enclosed {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StorageCell 𝒲) {R : ℝ} (hR : 0 < R) (hD : S.D = Metric.ball 0 R) {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    S.enclosed r = S.enclosed R * (r / R) ^ 3 := by
  obtain ⟨-, κ, hκ, hw⟩ := storage_ball h𝒲 S
  have hB : MeasurableSet (Metric.ball (0 : E3) R) := measurableSet_ball
  have h1 := S.dens_int; have h2 := S.dens_sq; have h3 := S.least
  rw [hD] at h1 h2 h3 hw
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) R)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hv0 : 0 < volume.real (Metric.ball (0 : E3) R) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hR).ne' measure_ball_lt_top.ne
  set V := volume.real (Metric.ball (0 : E3) R) with hV
  set Q := ∫ x in Metric.ball (0 : E3) R, S.dens x with hQ
  have hc : ∫ _ in Metric.ball (0 : E3) R, Q / V = Q := by
    rw [setIntegral_const, smul_eq_mul, ← hV]; field_simp
  have pull : ∀ f : E3 → ℝ, ∫ x in Metric.ball (0 : E3) R, S.weight x * f x ^ 2 = κ * ∫ x in Metric.ball (0 : E3) R, f x ^ 2 := fun f => by
    rw [← integral_const_mul]; exact setIntegral_congr_fun hB fun x hx => by simp only [hw x hx]
  have h4 := h3 (fun _ => Q / V) (integrable_const _) (integrable_const _) hc
  rw [pull, pull] at h4
  have h5 := le_of_mul_le_mul_left h4 hκ
  have hv : V = (volume.restrict (Metric.ball (0 : E3) R)).real Set.univ := by simp [hV, Measure.real]
  have h6 := QEG.Gravity.Alpha.uniform_minimizer _ S.dens h1 h2 V Q hv hv0 rfl
  have h7 : ∫ _ in Metric.ball (0 : E3) R, (Q / V) ^ 2 = Q ^ 2 / V := by rw [setIntegral_const, smul_eq_mul, ← hV]; field_simp
  have h8 : ∫ x in Metric.ball (0 : E3) R, (S.dens x - Q / V) ^ 2 = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun x => sq_nonneg _)
  have i8 : IntegrableOn (fun x => (S.dens x - Q / V) ^ 2) (Metric.ball (0 : E3) R) := by
    refine ((h2.sub (h1.const_mul (2 * (Q / V)))).add (integrable_const ((Q / V) ^ 2))).congr (Filter.Eventually.of_forall fun x => ?_)
    show S.dens x ^ 2 - 2 * (Q / V) * S.dens x + (Q / V) ^ 2 = _; ring
  have h9 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) i8).1 h8
  have h10 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E3) R), S.dens x = Q / V := h9.mono fun x hx => by
    have : (S.dens x - Q / V) ^ 2 = 0 := hx
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hvol : ∀ r : ℝ, 0 ≤ r → volume.real (Metric.ball (0 : E3) r) = r ^ 3 * (π * 4 / 3) := fun r hr => by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  show ∫ x in Metric.ball (0 : E3) r, S.dens x = Q * (r / R) ^ 3
  have h11 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E3) r), S.dens x = Q / V := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hrR) h10
  rw [integral_congr_ae h11, setIntegral_const, smul_eq_mul, hvol r hr, hV, hvol R hR.le]
  have := Real.pi_pos
  field_simp

/-- **`N_C = 12π/5`**: the assembly work of the cell is `(12π/5) κ C²/R` in the field coordinate `C = Q/(4πκ)`. -/
theorem storage_number {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StorageCell 𝒲) {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hD : S.D = Metric.ball 0 R) :
    S.work κ R = 12 * π / 5 * (κ * (S.enclosed R / (4 * π * κ)) ^ 2 / R) := by
  have hπ := Real.pi_pos
  have h1 : S.work κ R = ∫ r in (0 : ℝ)..R, S.enclosed R * (r / R) ^ 3 / (4 * π * κ * r) * (3 * S.enclosed R * r ^ 2 / R ^ 3) := by
    unfold StorageCell.work
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h2 : deriv S.enclosed r = 3 * S.enclosed R * r ^ 2 / R ^ 3 := by
      have h3 : S.enclosed =ᶠ[nhds r] fun r => S.enclosed R * (r / R) ^ 3 := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx using storage_enclosed h𝒲 S hR hD hx.1.le hx.2.le
      rw [h3.deriv_eq]
      have := (((hasDerivAt_id r).div_const R).pow 3).const_mul (S.enclosed R)
      rw [show (fun r => S.enclosed R * (r / R) ^ 3) = fun y => S.enclosed R * ((fun x => id x / R) ^ 3) y from rfl, this.deriv]
      simp; field_simp
    have hr0 := hr.1.ne'
    simp only [h2, storage_enclosed h𝒲 S hR hD hr.1.le hr.2.le]
    field_simp
  rw [h1, QEG.Gravity.Alpha.shell_assembly _ R κ hR hκ]
  field_simp
  ring

/-! ### one pass -/

/-- **The one-pass amplitude** of the three numbers: source, propagation, and the determination `ρ` of the storage form, the positive number with `ρ² N_C = 1`. -/
theorem seed_value {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ^ 2 * (12 * π / 5) = 1) : 1 / 4 * (1 / (4 * π)) * ρ = 1 / (16 * π) * √(5 / (12 * π)) := by
  have hπ := Real.pi_pos
  have h2 : ρ = √(5 / (12 * π)) := by
    have h3 : 5 / (12 * π) = ρ ^ 2 := by
      field_simp; linarith
    rw [h3, Real.sqrt_sq h0.le]
  rw [h2]; ring

end QEG.Unification.Chain
