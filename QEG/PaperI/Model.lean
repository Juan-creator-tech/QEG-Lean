module

public import QEG.PaperI.Bridge
public import QEG.PaperI.Comparison
public import QEG.PaperI.Rigidity
public import QEG.PaperI.Reciprocity

/-!
# Paper I: the model of the principle and its master theorems

`CarrierModel` is the formal reading of the single principle, entered once. It extends `Carrier`
(one bearer, its relabellings, its recorded distinctions; clauses (a), (b), (c), (e), (f) are
theorems of `Principle.lean`) by the data on which the paper's constructions act, each field being
a clause of the Proposition «Consequences of the single substrate» read on that datum:

* `V`: the chart of increments, on which the symmetries act (`IncrementAction`: the unmarked
  reversal is `v ↦ −v`, the common dilation is `v ↦ c v`);
* `χ`: the action of the symmetries on the value line of recorded scalars; the line carries no
  unit (clause (f)), so an automorphism changes values at most by a common positive factor;
* `F`: the primitive comparison, a recorded scalar of the stage (clause (a): its values are data
  of the record, so the automorphisms of the stage act on it only through the value line), of the
  regularity class `R_reg` (the analytic form of (a) and (c)), null on the null increment, not
  identically null, and realized at the first reversible grade (clause (d)).

Every theorem of this file has a `CarrierModel` (and standard cited facts) as its only hypotheses.
-/

@[expose] public section

namespace QEG.PaperI

open QEG QEG.Readings

/-- **The model of the single principle.** -/
structure CarrierModel extends Carrier where
  /-- The stage at which the constructions are carried out. -/
  n : ℕ
  /-- The chart of increments. -/
  V : Type
  [ng : NormedAddCommGroup V]
  [ns : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [nt : Nontrivial V]
  [act : MulAction toCarrier.Sym V]
  [inc : toCarrier.IncrementAction V]
  /-- The action of the symmetries on the unit-free value line. -/
  χ : toCarrier.Sym → ℝ
  χ_pos : ∀ s, 0 < χ s
  /-- The primitive comparison. -/
  F : V → ℝ
  /-- (a), (f): a recorded scalar on a unit-free value line. -/
  F_recorded : ∀ s ∈ (toCarrier.symStage n).Aut, ∀ v, F (s • v) = χ s * F v
  /-- `R_reg`: the comparison depends continuously on the increment. -/
  F_cont : Continuous F
  /-- No change, no comparison. -/
  F_null : F 0 = 0
  /-- A comparison is recorded. -/
  F_ne : F ≠ 0
  /-- (d): the primitive comparison is realized at the first reversible scalar grade. -/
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
  /-- (a): the response pairing of a state and a variation is a recorded scalar of the stage, so
  the automorphisms of the complete data leave it unchanged. -/
  resp_recorded : InvariantFun (toCarrier.stage n) (fun p : toCarrier.Pres × toCarrier.Pres =>
    resp p.1 p.2)
  /-- (a), (e): the circulation of the response around a closed history of regular
  configurations is an output of that history, hence a function of the distinctions it
  records. -/
  circ_recorded : ∃ f : Multiset (Sym2 toCarrier.Pres) → ℝ, ∀ a ∈ Reg, ∀ b ∈ Reg, ∀ c ∈ Reg,
    triCirc resp (a, b, c) = f ↑(Carrier.histDist [a, b, c, a])

attribute [instance] CarrierModel.ng CarrierModel.ns CarrierModel.fd CarrierModel.nt
  CarrierModel.act CarrierModel.inc CarrierModel.cg CarrierModel.cs

/-- The configuration space of a model: its presentations. -/
abbrev CarrierModel.Cfg (M : CarrierModel) : Type := M.Pres

namespace CarrierModel

variable (M : CarrierModel)

/-- The comparison is a recorded scalar on a unit-free value line. -/
theorem F_unitFree : M.toCarrier.UnitFree M.n M.F :=
  fun s hs => ⟨M.χ s, M.χ_pos s, M.F_recorded s hs⟩

/-- **Reversal parity, derived.** -/
theorem F_reversible : Reversible M.F :=
  ⟨M.F_cont, M.F_null, M.toCarrier.unitFree_even M.F_unitFree⟩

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
  exact (M.toCarrier.carrier_refinement_character M.F_unitFree M.F_cont M.F_null ⟨w, hw⟩).2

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
    (∀ a ∈ M.Reg, ∀ b ∈ M.Reg, ∀ c ∈ M.Reg, triCirc M.resp (a, b, c) = 0) ∧
    (∀ G ∈ M.Reg, ∃ U ∈ nhds G, ∃ S : M.Cfg → ℝ, ∀ G' ∈ U, HasFDerivAt S (M.resp G') G') ∧
    ∀ G ∈ M.Reg, ∀ (E' : M.Cfg →L[ℝ] M.Cfg →L[ℝ] ℝ), HasFDerivAt M.resp E' G →
      ∀ h k, E' h k = E' k h := by
  have hcirc : ∀ a ∈ M.Reg, ∀ b ∈ M.Reg, ∀ c ∈ M.Reg, triCirc M.resp (a, b, c) = 0 :=
    fun a ha b hb c hc => carrier_circulation_zero_on M.resp M.Reg M.circ_recorded ha hb hc
  have hball : ∀ G ∈ M.Reg, ∃ r > 0, Metric.ball G r ⊆ M.Reg :=
    fun G hG => Metric.isOpen_iff.mp M.Reg_open G hG
  refine ⟨hcirc, fun G hG => ?_, fun G hG E' hd h k => ?_⟩
  · obtain ⟨r, hr, hsub⟩ := hball G hG
    refine ⟨Metric.ball G r, Metric.ball_mem_nhds G hr, fun G' => segInt M.resp G G', ?_⟩
    exact history_action_exists Metric.isOpen_ball ((convex_ball G r).starConvex (Metric.mem_ball_self hr))
      (Metric.mem_ball_self hr) M.resp (M.resp_cont.mono hsub) (fun a b c ha hb hc => hcirc a (hsub (ha (left_mem_segment ℝ a b))) b (hsub (hb (left_mem_segment ℝ b c))) c (hsub (hc (left_mem_segment ℝ c a))))
  · obtain ⟨r, hr, hsub⟩ := hball G hG
    exact reciprocity Metric.isOpen_ball ((convex_ball G r).starConvex (Metric.mem_ball_self hr))
      (Metric.mem_ball_self hr) M.resp (M.resp_cont.mono hsub) (fun a b c ha hb hc => hcirc a (hsub (ha (left_mem_segment ℝ a b))) b (hsub (hb (left_mem_segment ℝ b c))) c (hsub (hc (left_mem_segment ℝ c a))))
      (Metric.mem_ball_self hr) hd h k

/-- **The global single-valued action of the model** (Theorem «Sequential neutrality and the lifted
action»): from any regular reference state `G₀`, `𝒮(G) = ∫_{[G₀, G]} resp` has `D𝒮 = resp` on the
whole regular set; the periods vanish by the recorded circulation. -/
theorem global_action {G₀ : M.Cfg} (hG₀ : G₀ ∈ M.Reg) :
    ∀ G ∈ M.Reg, HasFDerivAt (fun G => segInt M.resp G₀ G) (M.resp G) G :=
  global_history_action M.Reg_open hG₀ M.resp M.resp_cont M.reciprocal_response.1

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
