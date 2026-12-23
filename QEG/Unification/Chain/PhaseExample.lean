module

public import QEG.Unification.Chain.StaticConstants
public import QEG.PaperIII.GluingMap
public import QEG.PaperI.OnePostulateWitness

/-!
# A phase carrier and a homogeneous cell

The readings of `PhaseCarrier`, `StaticCell` and `alpha_value` are fulfilled together: the gluing map of Paper III, the static field `1/(4πr)`, the uniform ball, the integral over the history interval, and equal coefficients.
`PhaseKey` lists them; every one satisfies the postulate (`read_single`), and a world that has them as parts has a phase carrier (`phaseEx`).
-/

@[expose] public section

namespace QEG.Unification.Chain.Example

open MeasureTheory Matrix QEG.PaperI QEG.PaperIII.Phase

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- the readings of the example -/
inductive PhaseKey
  | cell | unmarked | weight | support | share
  | loop (g : ℝ)
  | incidence | sites | directions

/-- the coefficient of the storage of the example -/
noncomputable def siteD : (Fin 3 → Bool) → ℝ := fun _ => 1

/-- the reading of each key, on a given type of bearers -/
noncomputable def phaseRead (B : Type) : PhaseKey → World
  | .cell => cellWorld B gluingMap
  | .unmarked => unmarkedWorld B gluingMap
  | .weight => factorWorld B fun _ : Metric.ball (0 : E3) 1 => (1 : ℝ)
  | .support => supportWorld B (Metric.ball (0 : E3) 1)
  | .share => factorWorld B fun _ : Bool => (1 / 2 : ℝ)
  | .loop g => factorWorld B fun o : Option {v : Fin 2 → ℝ // v ⬝ᵥ v = 1} => o.elim g fun v => v.1 ⬝ᵥ (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v.1
  | .incidence => factorWorld B fun _ : Fin 3 => (1 : ℝ)
  | .sites => factorWorld B fun c => leastE (siteD c) 1
  | .directions => factorWorld B fun _ : Metric.sphere (0 : E3) 1 => (1 : ℝ)

theorem factor_single {B V : Type} (hB : ∃ b : B, ∀ a, a = b) {r : V → ℝ} (h : ∀ v w, r v = r w) : (factorWorld B r).SingleSubstrate :=
  World.singleSubstrate_iff.2 ⟨hB, fun _ x y _ => h x y⟩

theorem read_single {B : Type} (hB : ∃ b : B, ∀ a, a = b) (k : PhaseKey) : (phaseRead B k).SingleSubstrate := by
  cases k with
  | cell => exact World.singleSubstrate_iff.2 ⟨hB, fun i x y _ => by
      show rinner i.2.1 (gluingMap (conjU x.1 i.1) i.2.2) = rinner i.2.1 (gluingMap (conjU y.1 i.1) i.2.2)
      rw [gluingMap_invariant _ x.2, gluingMap_invariant _ y.2]⟩
  | unmarked => exact World.singleSubstrate_iff.2 ⟨hB, fun i (x y : Bool) _ => by
      have h : ∀ b : Bool, (if b then gluingMap i.1.1 else i.1.1) = i.1.1 := fun b => by cases b <;> simp [gluingMap_fix _ i.1.2]
      show rinner i.2.1 ((if x then gluingMap i.1.1 else i.1.1) i.2.2) = rinner i.2.1 ((if y then gluingMap i.1.1 else i.1.1) i.2.2)
      rw [h, h]⟩
  | weight => exact factor_single hB fun _ _ => rfl
  | support => exact World.singleSubstrate_iff.2 ⟨hB, fun _ (x y : E3) h => by
      have h' : ‖x‖ = ‖y‖ := h
      simp only [phaseRead, supportWorld, mem_ball_zero_iff, h']⟩
  | share => exact factor_single hB fun _ _ => rfl
  | loop g =>
    have h : ∀ o : Option {v : Fin 2 → ℝ // v ⬝ᵥ v = 1}, (o.elim g fun v => v.1 ⬝ᵥ (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v.1) = g := fun o => by
      rcases o with _ | v
      · rfl
      · show v.1 ⬝ᵥ (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v.1 = g
        rw [smul_mulVec, one_mulVec, dotProduct_smul, v.2, smul_eq_mul, mul_one]
    exact factor_single hB fun v w => by rw [h, h]
  | incidence => exact factor_single hB fun _ _ => rfl
  | sites => exact factor_single hB fun _ _ => rfl
  | directions => exact factor_single hB fun _ _ => rfl

variable {𝒲 : World} (P : ∀ k, (phaseRead 𝒲.B k).Part 𝒲)

/-- the source of the uniform ball that stores one unit of work -/
noncomputable def unitDens : ℝ := 3 * Real.sqrt (5 / (12 * Real.pi))

noncomputable def storeEx : StorageCell 𝒲 where
  D := Metric.ball 0 1
  isOpen := Metric.isOpen_ball
  bounded := Metric.isBounded_ball
  connected := (convex_ball _ _).isPreconnected
  centre := by simp
  weight _ := 1
  positive _ _ := one_pos
  homogeneous := P .weight
  support := P .support
  dens _ := unitDens
  dens_int := integrableOn_const measure_ball_lt_top.ne
  dens_sq := integrableOn_const measure_ball_lt_top.ne
  least f h1 h2 h3 := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hv0 : 0 < volume.real (Metric.ball (0 : E3) 1) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have hv : volume.real (Metric.ball (0 : E3) 1) = (volume.restrict (Metric.ball (0 : E3) 1)).real Set.univ := by simp [Measure.real]
    have h := QEG.Gravity.Alpha.uniform_minimizer _ f h1 h2 _ _ hv hv0 h3
    have h4 : 0 ≤ ∫ x in Metric.ball (0 : E3) 1, (f x - (∫ _ in Metric.ball (0 : E3) 1, unitDens) / volume.real (Metric.ball (0 : E3) 1)) ^ 2 := integral_nonneg fun x => sq_nonneg _
    simp only [one_mul]
    rw [h]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right h4)
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    field_simp

theorem storeEx_enclosed : (storeEx P).enclosed 1 = 4 * Real.pi * Real.sqrt (5 / (12 * Real.pi)) := by
  show ∫ _ in Metric.ball (0 : E3) 1, unitDens = _
  rw [setIntegral_const, smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul]
  have := Real.pi_pos
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp [unitDens]; ring

/-- the history determination of the example: the integral -/
noncomputable def meanL : C(unitInterval, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := meanP
    map_add' := fun f g => by
      have hc : ∀ f : C(unitInterval, ℝ), Continuous fun t : ℝ => f (Set.projIcc 0 1 zero_le_one t) := fun f => f.continuous.comp continuous_projIcc
      exact intervalIntegral.integral_add ((hc f).intervalIntegrable _ _) ((hc g).intervalIntegrable _ _)
    map_smul' := fun c f => intervalIntegral.integral_const_mul c _ } 1 fun f => by
  rw [one_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := fun t => f (Set.projIcc 0 1 zero_le_one t)) (C := ‖f‖) fun t _ => f.norm_coe_le_norm _
  rw [sub_zero, abs_one, mul_one] at this
  exact this

noncomputable def historyEx : HistoryReading 𝒲 where
  P := meanL
  one := by show meanP 1 = 1; simp [meanP]
  share _ := 1 / 2
  glue f := meanP_half f
  shares := P .share

noncomputable def sitesEx : CellStorage 𝒲 where
  H := ℝ
  d := siteD
  ne _ := one_ne_zero
  sites := P .sites

/-- the quarter turn of the sine -/
noncomputable def quarterEx : QuarterTurn where
  y := Real.sin
  v := Real.cos
  vel := Real.hasDerivAt_sin
  acc := Real.hasDerivAt_cos
  start := Real.sin_zero
  moves := by simp
  x := Real.pi / 2
  x_pos := by have := Real.pi_pos; positivity
  turn := Real.cos_pi_div_two
  first t h1 h2 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩).ne'

/-- **A phase carrier** in every world that satisfies the postulate and has the readings of the example. -/
noncomputable def phaseEx (h𝒲 : 𝒲.SingleSubstrate) : PhaseCarrier 𝒲 where
  cell := ⟨gluingMap, P .cell, P .unmarked⟩
  ξ := e1
  unitGen := by simp [e1, dotProduct, Fin.sum_univ_two]
  det := { toFun := fun v => rinner e1 v, map_add' := fun v w => by simp [rinner, dotProduct_add], map_smul' := fun r v => by simp [rinner, dotProduct, Fin.sum_univ_two]; ring }
  inj := e1
  paired := by simp [rinner, e1, dotProduct, Fin.sum_univ_two]
  Φ r := 1 / (4 * Real.pi) / r
  Φ' r := -(1 / (4 * Real.pi)) / r ^ 2
  field' r hr := by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using (hasDerivAt_inv hr.ne').const_mul (1 / (4 * Real.pi))
  flux r hr := by have := Real.pi_pos; field_simp
  decay := Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
  store := storeEx P
  R := 1
  R_pos := one_pos
  ball := rfl
  κ := 1
  κ_pos := one_pos
  unitStore := by
    rw [storage_number h𝒲 (storeEx P) one_pos one_pos rfl, storeEx_enclosed]
    have := Real.pi_pos
    have h : Real.sqrt (5 / (12 * Real.pi)) ^ 2 = 5 / (12 * Real.pi) := Real.sq_sqrt (by positivity)
    rw [show 4 * Real.pi * Real.sqrt (5 / (12 * Real.pi)) / (4 * Real.pi * 1) = Real.sqrt (5 / (12 * Real.pi)) by field_simp, h]
    field_simp
  unitPos := by rw [storeEx_enclosed]; have := Real.pi_pos; positivity
  history := historyEx P
  Z₀ := 4 / Real.sqrt (5 / (12 * Real.pi))
  Z₀_pos := by have := Real.pi_pos; positivity
  Φ₀ r := Real.sqrt (5 / (12 * Real.pi)) / (16 * Real.pi) / r
  Φ₀' r := -(Real.sqrt (5 / (12 * Real.pi)) / (16 * Real.pi)) / r ^ 2
  bareField r hr := by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using (hasDerivAt_inv hr.ne').const_mul (Real.sqrt (5 / (12 * Real.pi)) / (16 * Real.pi))
  bareFlux r hr := by
    have := Real.pi_pos
    have h : 0 < Real.sqrt (5 / (12 * Real.pi)) := Real.sqrt_pos.2 (by positivity)
    field_simp; norm_num
  bareDecay := Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
  once _ r := Real.sqrt (5 / (12 * Real.pi)) / (16 * Real.pi) / r
  bZ := (World.singleSubstrate_iff.1 h𝒲).1.choose
  bP := (World.singleSubstrate_iff.1 h𝒲).1.choose
  once_stiff _ _ := rfl
  once_pass r hr := by
    have := Real.pi_pos
    rw [storeEx_enclosed, gluing_number h𝒲 ⟨gluingMap, P .cell, P .unmarked⟩ (ξ := e1) (by simp [e1, dotProduct, Fin.sum_univ_two]) _ e1 (by simp [rinner, e1, dotProduct, Fin.sum_univ_two])]
    field_simp; norm_num
  loop := ⟨_, P (.loop _), quarterEx⟩
  incidence := ⟨fun _ => 1, fun _ => one_pos, P .incidence⟩
  sites := sitesEx P

/-- the homogeneous cell with equal weights -/
def staticEx : StaticCell 𝒲 := ⟨fun _ => 1, fun _ => one_pos, P .directions⟩

end QEG.Unification.Chain.Example
