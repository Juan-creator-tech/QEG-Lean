module

public import QEG.PaperI.FirstCause
public import QEG.PaperI.Bridge
public import QEG.PaperI.Comparison
public import QEG.PaperI.Rigidity
public import QEG.PaperI.Reciprocity

/-!
# Paper I: the model of the principle and its master theorems

`CarrierModel` consists of a carrier (`Principle.lean`), a chart of increments with the primitive
comparison `F`, and the configurations with the response `resp`. Its fields are of three kinds:

* the postulate, `single`, at the unmarked stage: there is exactly one substrate, prior to everything
  (`World.SingleSubstrate` of `FirstCause.lean`, for the quantities of the carrier);
* the regularity classes `R_reg` and `R_resp` of the paper: `F_cont`, `F_null`, `F_ne`, `resp_cont`,
  `Reg_open`, and the shape of the regular locus (`Reg_cone`, `zero_not_reg`);
* clause (d), as the definition of the primitive comparison: the first reversible scalar grade
  (`F_grade`);
* definitions: the space of increments and of configurations, the action of relabellings on
  configurations (`relab`), and the response as a covector (`resp`).

Parity, the ratio identity, relabelling naturality, the vanishing of closed circulations and the
behaviour of the response under dilations are theorems, from `single`.
-/

@[expose] public section

namespace QEG.PaperI

open QEG QEG.Readings

/-- **The model of the single principle.** -/
structure CarrierModel extends Carrier where
  /-- The candidate bearers; that there is exactly one is a consequence of the postulate. -/
  Bearer : Type
  /-- The chart of increments. -/
  V : Type
  [ng : NormedAddCommGroup V]
  [ns : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [nt : Nontrivial V]
  /-- The primitive comparison. -/
  F : V → ℝ
  /-- `R_reg`: the comparison depends continuously on the increment. -/
  F_cont : Continuous F
  /-- No change, no comparison. -/
  F_null : F 0 = 0
  /-- A comparison is recorded. -/
  F_ne : F ≠ 0
  /-- Definition of the primitive comparison: the first reversible scalar grade (Prop.
  «Consequences of the single substrate», (d)). -/
  F_grade : ∃ k, GradeLE k F ∧
    ∀ k' (F' : V → ℝ), Reversible F' → GradeLE k' F' → F' ≠ 0 → k ≤ k'
  /-- The presentations of the carrier are its configurations: a normed real space on which the
  relabellings act by continuous linear maps (pullback). -/
  [cg : NormedAddCommGroup toCarrier.Pres]
  [cs : NormedSpace ℝ toCarrier.Pres]
  relab : toCarrier.G →* (toCarrier.Pres →L[ℝ] toCarrier.Pres)
  relab_smul : ∀ (g : toCarrier.G) (x : toCarrier.Pres), g • x = relab g x
  /-- The retained response of the carrier: a covector at each configuration. -/
  resp : toCarrier.Pres → toCarrier.Pres →L[ℝ] ℝ
  /-- The regular locus of `R_resp` (the nondegenerate configurations): an open cone, stable
  under the common dilation of all increments. -/
  Reg : Set toCarrier.Pres
  Reg_open : IsOpen Reg
  Reg_cone : ∀ t : ℝ, 0 < t → ∀ G ∈ Reg, t • G ∈ Reg
  /-- The configuration `0` carries no comparison and is not regular. -/
  zero_not_reg : (0 : toCarrier.Pres) ∉ Reg
  /-- `R_resp`: on the regular locus the response depends continuously on the configuration. -/
  resp_cont : ContinuousOn resp Reg
  /-- **The postulate**: there is exactly one substrate, prior to everything. -/
  single : (carrierWorld Bearer (toCarrier.Aut 0) F resp Reg).SingleSubstrate

attribute [instance] CarrierModel.ng CarrierModel.ns CarrierModel.fd CarrierModel.nt
  CarrierModel.cg CarrierModel.cs

/-- The stage of the constructions: the unmarked one, before any change. -/
abbrev CarrierModel.n (_ : CarrierModel) : ℕ := 0

/-- The configuration space of a model: its presentations. -/
abbrev CarrierModel.Cfg (M : CarrierModel) : Type := M.Pres

namespace CarrierModel

variable (M : CarrierModel)

/-- The response pairing is invariant under the automorphisms of the stage (from the postulate). -/
theorem resp_recorded : InvariantFun (M.toCarrier.stage M.n) (fun p : M.Pres × M.Pres =>
    M.resp p.1 p.2) := fun g hg p => response_natural M.single ⟨g, hg⟩ p.1 p.2

/-- The circulation of the response around every regular closed history vanishes (from the
postulate). -/
theorem circ_zero (l : List M.Pres) (hl : l.head? = l.getLast?) (hreg : PolySeg M.Reg l) :
    polyInt M.resp l = 0 := circulation_zero M.single l hl hreg

/-- The circulation is a function of the recorded distinctions of the history. -/
theorem circ_recorded : ∃ f : Multiset (Sym2 M.Pres) → ℝ, ∀ l : List M.Pres,
    l.head? = l.getLast? → PolySeg M.Reg l → polyInt M.resp l = f ↑(Carrier.histDist l) :=
  ⟨fun _ => 0, fun l hl hreg => M.circ_zero l hl hreg⟩

/-- The response is the derivative of the accumulated response along a short step. -/
theorem step_deriv {G : M.Pres} (hG : G ∈ M.Reg) (h : M.Pres) :
    HasDerivAt (fun e : ℝ => polyInt M.resp [G, G + e • h]) (M.resp G h) 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp M.Reg_open G hG
  have hF := history_action_exists Metric.isOpen_ball
    ((convex_ball G r).starConvex (Metric.mem_ball_self hr)) (Metric.mem_ball_self hr) M.resp
    (M.resp_cont.mono hsub) (fun a b c ha hb hc =>
      carrier_circulation_zero_seg M.resp M.Reg (triangle_recorded M.resp M.Reg M.circ_recorded)
        (ha.trans hsub) (hb.trans hsub) (hc.trans hsub)) G (Metric.mem_ball_self hr)
  have hline : HasDerivAt (fun e : ℝ => G + e • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add G
  have hF' : HasFDerivAt (fun G' => segInt M.resp G G') (M.resp G) (G + (0 : ℝ) • h) := by
    simpa using hF
  have := hF'.comp_hasDerivAt (0 : ℝ) hline
  simpa [polyInt, Function.comp_def] using this

/-- Short steps are regular. -/
theorem step_regular {G : M.Pres} (hG : G ∈ M.Reg) (h : M.Pres) :
    ∀ᶠ e : ℝ in nhds 0, PolySeg M.Reg [G, G + e • h] := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp M.Reg_open G hG
  have hc : ContinuousAt (fun e : ℝ => G + e • h) 0 := by fun_prop
  have hb : ∀ᶠ e : ℝ in nhds 0, G + e • h ∈ Metric.ball G r :=
    hc.eventually_mem (by simpa using Metric.ball_mem_nhds G hr)
  filter_upwards [hb] with e he
  exact ⟨((convex_ball G r).segment_subset (Metric.mem_ball_self hr) he).trans hsub, trivial⟩

/-- **Clause (f) on the response** (from the postulate): a common dilation of all increments changes the
response pairing by one positive factor. -/
theorem dil (lam : ℝ) (hl : 0 < lam) : ∃ c : ℝ, 0 < c ∧
    ∀ G ∈ M.Reg, ∀ h : M.Cfg, M.resp (lam ^ 2 • G) (lam ^ 2 • h) = c * M.resp G h := by
  by_cases h0 : ∃ m : List M.Pres, PolySeg M.Reg m ∧ polyInt M.resp m ≠ 0
  · obtain ⟨m, hm, hne⟩ := h0
    set χ : ℝ → ℝ := fun t => polyInt M.resp (m.map (t ^ 2 • ·)) / polyInt M.resp m with hχ
    have key : ∀ t : ℝ, 0 < t → ∀ G ∈ M.Reg, ∀ h : M.Cfg,
        M.resp (t ^ 2 • G) (t ^ 2 • h) = χ t * M.resp G h := by
      intro t ht G hG h
      have d1 := M.step_deriv (M.Reg_cone _ (by positivity : (0 : ℝ) < t ^ 2) _ hG) (t ^ 2 • h)
      have d2 := (M.step_deriv hG h).const_mul (χ t)
      refine d1.unique (d2.congr_of_eventuallyEq ?_)
      filter_upwards [M.step_regular hG h] with e he
      have := accumulated_dilation M.single M.Reg_cone t ht he hm hne
      rw [← this]
      simp only [List.map_cons, List.map_nil, smul_add, smul_comm (t ^ 2) e h]
    have hacc : ∀ t : ℝ, 0 < t → ∀ l, PolySeg M.Reg l →
        polyInt M.resp (l.map (t ^ 2 • ·)) = χ t * polyInt M.resp l := fun t ht l hl =>
      accumulated_dilation M.single M.Reg_cone t ht hl hm hne
    have hinv : ∀ t : ℝ, 0 < t → χ t ≠ 0 := by
      intro t ht h
      have h1 := hacc t ht _ (polySeg_smul M.Reg_cone (by positivity : (0 : ℝ) < t⁻¹ ^ 2) hm)
      rw [h, zero_mul, List.map_map] at h1
      have h2 : (fun x : M.Pres => t ^ 2 • x) ∘ (fun x => t⁻¹ ^ 2 • x) = id := by
        funext x
        simp only [Function.comp, smul_smul, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_smul, id]
      rw [h2, List.map_id] at h1
      exact hne h1
    refine ⟨χ lam, ?_, fun G hG h => key lam hl G hG h⟩
    -- `χ(λ) = χ(√λ)²`
    have hs := Real.sqrt_pos.mpr hl
    have h1 := hacc (√lam) hs _
      (polySeg_smul M.Reg_cone (by positivity : (0 : ℝ) < √lam ^ 2) hm)
    have h2 : (fun x : M.Pres => √lam ^ 2 • x) ∘ (fun x => √lam ^ 2 • x) =
        fun x => lam ^ 2 • x := by
      funext x
      simp only [Function.comp, smul_smul, Real.sq_sqrt hl.le, ← pow_two]
    rw [List.map_map, h2, hacc lam hl m hm, hacc (√lam) hs m hm, ← mul_assoc] at h1
    rw [mul_right_cancel₀ hne h1]
    exact mul_self_pos.mpr (hinv _ hs)
  · push Not at h0
    have hz : ∀ G ∈ M.Reg, ∀ h, M.resp G h = 0 := by
      intro G hG h
      refine (M.step_deriv hG h).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [M.step_regular hG h] with e he
      exact h0 _ he
    exact ⟨1, one_pos, fun G hG h => by
      rw [hz _ (M.Reg_cone _ (by positivity) _ hG) _, hz _ hG _, mul_zero]⟩

/-- **Reversal parity, derived.** -/
theorem F_reversible : Reversible M.F :=
  ⟨M.F_cont, M.F_null, comparison_even M.single⟩

/-- **The primitive comparison in the sense of (d).** -/
theorem F_primitive : PrimitiveComparison M.F :=
  ⟨M.F_reversible, M.F_ne, M.F_grade⟩

/-- **Master theorem 1: «Quadratic comparison».** The primitive comparison of the carrier is the
diagonal of a symmetric bilinear form, has refinement character `t²` (and positive degree from
the unit-free value line), and satisfies the parallelogram identity. -/
theorem quadratic_comparison :
    (∃ B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, M.F v = B v v) ∧
      (∀ t v, M.F (t • v) = t ^ 2 * M.F v) ∧
      (∀ u v, M.F (u + v) + M.F (u - v) - 2 * M.F u - 2 * M.F v = 0) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 < t → ∀ v, M.F (t • v) = t ^ m * M.F v := by
  obtain ⟨hB, ht, hp⟩ := quadratic_comparison_from_d M.F_primitive
  refine ⟨hB, ht, hp, ?_⟩
  obtain ⟨w, hw⟩ := Function.ne_iff.mp M.F_ne
  exact (comparison_character M.single M.F_cont M.F_null ⟨w, hw⟩).2

/-- **Theorem «Bilinear reconstruction», on the model.** The comparison is reconstructed from its
values by polarization: there is a symmetric bilinear `G` with `F(v) = G(v, v)` and
`G(u, v) = (F(u + v) − F(u − v))/4` (the half of the Hessian of `F`). -/
theorem bilinear_reconstruction :
    ∃ B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ v, M.F v = B v v) ∧
      ∀ u v, B u v = (M.F (u + v) - M.F (u - v)) / 4 := by
  obtain ⟨⟨B, hBs, hB⟩, -⟩ := M.quadratic_comparison
  refine ⟨B, hBs, hB, fun u v => ?_⟩
  rw [hB, hB, polarization_unique B hBs u v]

/-- **The level of the comparison is rigid.** The comparison is a quadratic form, congruent to one
of the finitely many weighted sums of squares with weights in `{−1, 0, 1}` (the discrete label of
its orbit; Sylvester). -/
theorem comparison_rigid :
    ∃ Q : QuadraticForm ℝ M.V, (∀ v, Q v = M.F v) ∧
      ∃ w : Fin (Module.finrank ℝ M.V) → SignType,
        QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ fun i => (w i : ℝ)) := by
  obtain ⟨⟨B, -, hB⟩, -⟩ := M.quadratic_comparison
  refine ⟨LinearMap.BilinMap.toQuadraticMap B, fun v => by simp [hB], ?_⟩
  exact quadratic_finitely_many_orbits _

/-- **Master theorem 2: «Closed primitive returns make the response reciprocal».** The
circulation of the response around every closed history of regular configurations vanishes; the response is the gradient
of a history action; wherever it is differentiable its derivative is symmetric. -/
theorem reciprocal_response :
    (∀ a b c, segment ℝ a b ⊆ M.Reg → segment ℝ b c ⊆ M.Reg → segment ℝ c a ⊆ M.Reg →
      triCirc M.resp (a, b, c) = 0) ∧
    (∀ G ∈ M.Reg, ∃ U ∈ nhds G, ∃ S : M.Cfg → ℝ, ∀ G' ∈ U, HasFDerivAt S (M.resp G') G') ∧
    ∀ G ∈ M.Reg, ∀ (E' : M.Cfg →L[ℝ] M.Cfg →L[ℝ] ℝ), HasFDerivAt M.resp E' G →
      ∀ h k, E' h k = E' k h := by
  have hcirc : ∀ a b c, segment ℝ a b ⊆ M.Reg → segment ℝ b c ⊆ M.Reg → segment ℝ c a ⊆ M.Reg →
      triCirc M.resp (a, b, c) = 0 :=
    fun a b c h1 h2 h3 => carrier_circulation_zero_seg M.resp M.Reg (triangle_recorded M.resp M.Reg M.circ_recorded) h1 h2 h3
  have hball : ∀ G ∈ M.Reg, ∃ r > 0, Metric.ball G r ⊆ M.Reg :=
    fun G hG => Metric.isOpen_iff.mp M.Reg_open G hG
  refine ⟨hcirc, fun G hG => ?_, fun G hG E' hd h k => ?_⟩
  · obtain ⟨r, hr, hsub⟩ := hball G hG
    refine ⟨Metric.ball G r, Metric.ball_mem_nhds G hr, fun G' => segInt M.resp G G', ?_⟩
    exact history_action_exists Metric.isOpen_ball ((convex_ball G r).starConvex (Metric.mem_ball_self hr))
      (Metric.mem_ball_self hr) M.resp (M.resp_cont.mono hsub) (fun a b c ha hb hc => hcirc a b c (ha.trans hsub) (hb.trans hsub) (hc.trans hsub))
  · obtain ⟨r, hr, hsub⟩ := hball G hG
    exact reciprocity Metric.isOpen_ball ((convex_ball G r).starConvex (Metric.mem_ball_self hr))
      (Metric.mem_ball_self hr) M.resp (M.resp_cont.mono hsub) (fun a b c ha hb hc => hcirc a b c (ha.trans hsub) (hb.trans hsub) (hc.trans hsub))
      (Metric.mem_ball_self hr) hd h k

/-- **The response is natural under the automorphisms of the stage**, by clause (a) applied to the
response pairing and the product action of relabellings on (state, variation). -/
theorem resp_natural (g : M.G) (hg : g ∈ M.Aut M.n) (G h : M.Cfg) :
    M.resp (M.relab g G) (M.relab g h) = M.resp G h := by
  have := M.resp_recorded g hg (G, h)
  simpa [Prod.smul_mk, M.relab_smul] using this

/-- **Master theorem 3: «Carrier relabelling naturality».** Every relabelling that is an
automorphism of the stage (at the unmarked stage, every relabelling: `aut_zero`) leaves a history
action unchanged, with compatible reference normalization, on any open star-shaped region of
regular configurations that it maps into itself (the history actions of master theorem 2). -/
theorem relabelling_naturality_model (s : Set M.Cfg) (hs : IsOpen s) (G₀ : M.Cfg)
    (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s) (S : M.Cfg → ℝ)
    (hS : ∀ G ∈ s, HasFDerivAt S (M.resp G) G)
    (g : M.G) (hg : g ∈ M.Aut M.n) (hgs : ∀ G ∈ s, M.relab g G ∈ s)
    (hnorm : S (M.relab g G₀) = S G₀) {G : M.Cfg} (hG : G ∈ s) :
    S (M.relab g G) = S G :=
  relabelling_naturality_on hs hstar hG₀ M.resp S hS (M.relab g) hgs
    (M.resp_natural g hg) hnorm hG

end CarrierModel

end QEG.PaperI
