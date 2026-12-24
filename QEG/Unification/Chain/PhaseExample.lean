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
  | scalar (g : ℝ)
  | leak (z : ℝ)
  | endpoint
  | rest (p : {p : ℝ × ℝ × ℝ // p.2.2 = p.1 + p.2.1 * p.1 * p.2.2})
  | incidence | sites | directions

/-- the coefficient of the storage of the example -/
noncomputable def siteD : (Fin 3 → Bool) → ℝ := fun _ => 1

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

/-- the quarter turn of the sine -/
noncomputable def quarterEx : QuarterTurn where
  ω := 1
  ω_pos := one_pos
  y := Real.sin
  v := Real.cos
  vel t := by simpa using Real.hasDerivAt_sin t
  acc t := by simpa using Real.hasDerivAt_cos t
  start := Real.sin_zero
  moves := by simp
  period := by simp
  primitive T h0 h1 h := by
    obtain ⟨-, hc⟩ := h
    rw [Real.cos_zero] at hc
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff T).1 hc
    have hπ := Real.pi_pos
    have h0' : (0 : ℝ) < n := by nlinarith
    have h1' : (n : ℝ) < 1 := by nlinarith
    have : (0 : ℤ) < n := by exact_mod_cast h0'
    have : n < (1 : ℤ) := by exact_mod_cast h1'
    omega
  x := Real.pi / 2
  x_pos := by have := Real.pi_pos; positivity
  noConj t h0 h1 := (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'

/-- the endpoint of the example's interval is the only one with its record -/
theorem quarterEx_endpoint (t : {t : ℝ // 0 < t ∧ quarterEx.marks t = quarterEx.marks quarterEx.x ∧
    (t ∈ quarterEx.marks t ↔ quarterEx.x ∈ quarterEx.marks quarterEx.x)}) : t.1 = Real.pi / 2 := by
  obtain ⟨t, h0, hm, hi⟩ := t
  have hx : quarterEx.x ∈ quarterEx.marks quarterEx.x := ⟨by have := Real.pi_pos; change 0 < Real.pi / 2; positivity,
    le_rfl, Or.inr (by change Real.cos (Real.pi / 2) = 0; exact Real.cos_pi_div_two)⟩
  have ht : t ∈ quarterEx.marks quarterEx.x := hm ▸ hi.2 hx
  obtain ⟨ht0, htx, hz⟩ := ht
  change t ≤ Real.pi / 2 at htx
  change Real.sin t = 0 ∨ Real.cos t = 0 at hz
  exact (marked_iff ht0 (by linarith [Real.pi_pos])).1 hz

/-- the reading of each key, on a given type of bearers -/
noncomputable def phaseRead (B : Type) : PhaseKey → World
  | .cell => cellWorld B gluingMap
  | .unmarked => unmarkedWorld B gluingMap
  | .weight => factorWorld B fun _ : Metric.ball (0 : E3) 1 => (1 : ℝ)
  | .support => supportWorld B (Metric.ball (0 : E3) 1)
  | .share => factorWorld B fun _ : Bool => (1 / 2 : ℝ)
  | .loop g => factorWorld B fun o : Option {v : Fin 2 → ℝ // v ⬝ᵥ v = 1} => o.elim g fun v => v.1 ⬝ᵥ (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v.1
  | .scalar g => factorWorld B fun b : Bool => if b then g else g
  | .leak z => leakWorld B z (fun δ => (1 + δ * z)⁻¹) meanL
  | .endpoint => factorWorld B fun t : {t : ℝ // 0 < t ∧ quarterEx.marks t = quarterEx.marks quarterEx.x ∧
      (t ∈ quarterEx.marks t ↔ quarterEx.x ∈ quarterEx.marks quarterEx.x)} => quarterEx.responseAt t
  | .rest p => restWorld B p.1.1 p.1.2.1 (fun r : {r : ℝ // 1 ≤ r} => p.1.1 / r.1) fun x r => x * p.1.2.2 / r.1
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
  | scalar g => exact factor_single hB fun v w => by cases v <;> cases w <;> rfl
  | leak z => exact leak_single hB z (by show meanP 1 = 1; simp [meanP])
  | endpoint =>
    refine factor_single hB fun v w => ?_
    change quarterEx.responseAt v.1 = quarterEx.responseAt w.1
    rw [quarterEx_endpoint v, quarterEx_endpoint w]
  | rest p => exact rest_single hB one_pos p.2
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
  shearW := 1
  oneShear := P (.scalar 1)

/-- the determination of the example -/
noncomputable def detEx : PaperIII.Phase.W →ₗ[ℝ] ℝ :=
  { toFun := fun v => rinner e1 v, map_add' := fun v w => by simp [rinner, dotProduct_add], map_smul' := fun r v => by simp [rinner, dotProduct, Fin.sum_univ_two]; ring }

/-- the one-pass amplitude of the example -/
noncomputable def passEx : ℝ := detEx (gluingMap (proj e1) e1) * (1 / (4 * Real.pi) / 1) * ((storeEx P).enclosed 1 / (4 * Real.pi * 1))

theorem passEx_pos (h𝒲 : 𝒲.SingleSubstrate) : 0 < passEx P := by
  have hg : detEx (gluingMap (proj e1) e1) = 1 / 4 :=
    gluing_number h𝒲 ⟨gluingMap, P .cell, P .unmarked⟩ (by simp [e1, dotProduct, Fin.sum_univ_two]) detEx e1
      (by simp [detEx, rinner, e1, dotProduct, Fin.sum_univ_two])
  have := Real.pi_pos
  rw [passEx, hg, storeEx_enclosed]
  positivity

/-- the directed amplitude of the example, `(x + y)/√2` -/
noncomputable def ampEx : DirectedAmplitude where
  L := (√2)⁻¹ • (LinearMap.fst ℝ RetSp RetSp + LinearMap.snd ℝ RetSp RetSp)
  natural U x y := by simp [map_add, map_smul]

/-- the boundary pair of the example: unit dual weight, the amplitudes `(x ± y)/√2` and the Cayley transfer -/
noncomputable def boundaryEx {z : ℝ} (hz : 0 ≤ z) (v : RetSp) : BoundaryTransfer 𝒲 z v where
  dualWeight := 1
  oneWeight := P (.scalar 1)
  incoming := ampEx
  orthonormal x y := by
    simp only [ampEx, reversal, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      norm_smul, mul_pow, one_mul]
    rw [← sub_eq_add_neg, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
    have h := parallelogram_law_with_norm ℝ x y
    nlinarith [h]
  oriented x := by
    simp only [ampEx, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, add_zero,
      zero_add, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    positivity
  transfer := cayley z v
  carries x := by
    simp only [ampEx, reversal, effort, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, map_smul]
    rw [cayley_eq hz, rankOne_apply, smul_smul]
    rw [(QEG.Gravity.Cayley.cayley_transfer v x z hz).1]
    simp only [rankOne_apply, smul_smul, sub_eq_add_neg, neg_smul]

/-- **A phase carrier** in every world that satisfies the postulate and has the readings of the example. -/
noncomputable def phaseEx (h𝒲 : 𝒲.SingleSubstrate) : PhaseCarrier 𝒲 where
  cell := ⟨gluingMap, P .cell, P .unmarked⟩
  ξ := e1
  unitGen := by simp [e1, dotProduct, Fin.sum_univ_two]
  det := detEx
  inj := e1
  paired := by simp [detEx, rinner, e1, dotProduct, Fin.sum_univ_two]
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
  pass := _
  onePass := P (.scalar _)
  retain := fun δ => (1 + δ * passEx P)⁻¹
  leak := P (.leak _)
  history := historyEx P
  g := _
  oneScalar := P (.scalar _)
  loop := ⟨_, P (.loop _), quarterEx, P .endpoint⟩
  incidence := ⟨fun _ => 1, fun _ => one_pos, P .incidence⟩
  sites := sitesEx P
  boundary := boundaryEx P (passEx_pos P h𝒲).le _

/-- the homogeneous cell with equal weights -/
def staticEx : StaticCell 𝒲 := ⟨fun _ => 1, fun _ => one_pos, P .directions⟩

end QEG.Unification.Chain.Example
