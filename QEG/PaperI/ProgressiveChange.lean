module

public import QEG.PaperI.FirstCause

/-!
# Paper I, clause (c): change is progressive (l. 452-453, 1013-1021)

«Change is progressive: a difference is reached through the differences that compose it» (clause (c)). «A finite
change reached without smaller ones preceding it would be a jump, that is, a difference recorded before the
differences that compose it. Hence comparisons and responses are continuous» (l. 1015-1020).

`progressiveWorld g` presents the datum read at a point `x` and the same datum composed, from a point `y 0`, of the
smaller differences along any approach `y → x` whose differences add up. The two have one description. The value is
read on the bounded chart `arctan` of the value line, so that every approach has a value. The postulate makes `g`
continuous (`continuous_of_progressive`).
-/

@[expose] public section

namespace QEG.PaperI

open Filter Topology

/-- the approaches to a point along which the differences of `arctan ∘ g` add up -/
def Approach {T : Type} [PseudoMetricSpace T] (g : T → ℝ) : Type :=
  {p : T × (ℕ → T) // Tendsto p.2 atTop (𝓝 p.1) ∧
    Summable fun k => |Real.arctan (g (p.2 (k + 1))) - Real.arctan (g (p.2 k))|}

/-- The datum at a point (`true`) and the datum composed of the differences that reach it (`false`). -/
noncomputable def progressiveWorld (Bearer : Type) {T : Type} [PseudoMetricSpace T] (g : T → ℝ) : World where
  B := Bearer
  ι := Approach g
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O i r := if r then Real.arctan (g i.1.1) else
    Real.arctan (g (i.1.2 0)) + ∑' k, (Real.arctan (g (i.1.2 (k + 1))) - Real.arctan (g (i.1.2 k)))

/-- a convergent sequence has a subsequence whose differences are absolutely summable -/
theorem exists_summable_subseq {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Summable fun k => |a (φ (k + 1)) - a (φ k)| := by
  have hev : ∀ k : ℕ, ∀ᶠ m in atTop, |a m - L| ≤ (1 / 2 : ℝ) ^ k := fun k => by
    have := (Metric.tendsto_atTop.1 h) ((1 / 2 : ℝ) ^ k) (by positivity)
    obtain ⟨N, hN⟩ := this
    exact eventually_atTop.2 ⟨N, fun m hm => (hN m hm).le⟩
  obtain ⟨φ, hφ, hb⟩ := extraction_forall_of_eventually hev
  refine ⟨φ, hφ, Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
    ((summable_geometric_two).mul_left 2)⟩
  calc |a (φ (k + 1)) - a (φ k)| ≤ |a (φ (k + 1)) - L| + |a (φ k) - L| := by
        have := abs_add_le (a (φ (k + 1)) - L) (L - a (φ k))
        rw [abs_sub_comm L] at this
        calc _ = |a (φ (k + 1)) - L + (L - a (φ k))| := by ring_nf
          _ ≤ _ := this
    _ ≤ (1 / 2) ^ (k + 1) + (1 / 2) ^ k := add_le_add (hb _) (hb _)
    _ ≤ 2 * (1 / 2) ^ k := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

/-- the telescoping sum of absolutely summable differences of a convergent sequence -/
theorem telescope {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) (hs : Summable fun k => |a (k + 1) - a k|) :
    a 0 + ∑' k, (a (k + 1) - a k) = L := by
  have hs' : Summable fun k => a (k + 1) - a k := hs.of_abs
  have hp : Tendsto (fun n => ∑ k ∈ Finset.range n, (a (k + 1) - a k)) atTop (𝓝 (L - a 0)) := by
    simp only [Finset.sum_range_sub]
    exact h.comp (tendsto_add_atTop_nat 0) |>.sub_const _ |>.congr (fun n => by simp)
  have := tendsto_nhds_unique hs'.hasSum.tendsto_sum_nat hp
  rw [this]; ring

/-- **Comparisons and responses are continuous**, from the postulate on `progressiveWorld`. -/
theorem continuous_of_progressive {Bearer T : Type} [PseudoMetricSpace T] {g : T → ℝ}
    (h : (progressiveWorld Bearer g).SingleSubstrate) : Continuous g := by
  set f : T → ℝ := fun x => Real.arctan (g x) with hf
  have hfc : Continuous f := by
    refine continuous_iff_seqContinuous.2 fun {y x} hy => ?_
    by_contra hno
    have hfreq' : ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ dist (f (y n)) (f x) := by
      rw [Metric.tendsto_atTop] at hno
      push_neg at hno
      obtain ⟨ε, hε, H⟩ := hno
      exact ⟨ε, hε, frequently_atTop.2 H⟩
    obtain ⟨ε, hε, hfreq⟩ := hfreq'
    obtain ⟨ψ, hψ, hψε⟩ := extraction_of_frequently_atTop hfreq
    have hbd : ∀ n, |f (y (ψ n))| ≤ Real.pi / 2 := fun n => by
      rw [abs_le]; exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    obtain ⟨L, -, χ, hχ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Real.pi / 2))
      (x := fun n => f (y (ψ n))) (fun n => by simpa [Metric.mem_closedBall, dist_zero_right] using hbd n)
    obtain ⟨φ, hφ, hsum⟩ := exists_summable_subseq hL
    set z : ℕ → T := fun k => y (ψ (χ (φ k)))
    have hz : Tendsto z atTop (𝓝 x) := hy.comp ((hψ.comp hχ).comp hφ).tendsto_atTop
    have hzL : Tendsto (fun k => f (z k)) atTop (𝓝 L) := hL.comp hφ.tendsto_atTop
    have h1 := World.no_uncaused_difference h (⟨(x, z), hz, hsum⟩ : Approach g) (x := true) (y := false) rfl
    simp only [progressiveWorld, if_true, Bool.false_eq_true, if_false] at h1
    have h2 : f x = L := h1.trans (telescope hzL hsum)
    have h3 : ∀ k, ε ≤ dist (f (z k)) (f x) := fun k => hψε _
    have h4 : Tendsto (fun k => dist (f (z k)) (f x)) atTop (𝓝 0) := by
      rw [h2]; exact (tendsto_iff_dist_tendsto_zero).1 hzL
    exact absurd (ge_of_tendsto' h4 h3) (not_le.2 hε)
  have e : g = fun x => Real.tan (f x) := funext fun x => (Real.tan_arctan _).symm
  rw [e]
  exact Real.continuousOn_tan_Ioo.comp_continuous hfc fun x =>
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- The postulate holds on `progressiveWorld g` for a continuous `g`: the reading is consistent. -/
theorem progressive_single {Bearer T : Type} [PseudoMetricSpace T] {g : T → ℝ} (hB : ∃ b : Bearer, ∀ a, a = b)
    (hg : Continuous g) : (progressiveWorld Bearer g).SingleSubstrate := by
  refine World.singleSubstrate_iff.2 ⟨hB, fun i x y _ => ?_⟩
  have hc : ∀ r : Bool, (progressiveWorld Bearer g).O i r = Real.arctan (g i.1.1) := fun r => by
    cases r
    · exact telescope ((Real.continuous_arctan.comp hg).continuousAt.tendsto.comp i.2.1) i.2.2
    · rfl
  exact (hc x).trans (hc y).symm

/-- **The response is continuous**: on each point `G₀` of the regular locus, the response is read by its distance to
the response at `G₀`, and that reading is progressive. -/
theorem continuousOn_of_progressive {Bearer C D : Type} [NormedAddCommGroup C] [NormedAddCommGroup D] {resp : C → D}
    {Reg : Set C} (h : ∀ G₀ : Reg, (progressiveWorld Bearer fun G : Reg => ‖resp G - resp G₀‖).SingleSubstrate) :
    ContinuousOn resp Reg := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_iff_continuousAt.2 fun G₀ => ?_
  have hc := (continuous_of_progressive (h G₀)).continuousAt (x := G₀)
  simp only [sub_self, norm_zero, ContinuousAt] at hc
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact hc

/-- the reading of the response is consistent when the response is continuous -/
theorem progressive_single_resp {Bearer C D : Type} [NormedAddCommGroup C] [NormedAddCommGroup D] {resp : C → D}
    {Reg : Set C} (hB : ∃ b : Bearer, ∀ a, a = b) (hc : ContinuousOn resp Reg) (G₀ : Reg) :
    (progressiveWorld Bearer fun G : Reg => ‖resp G - resp G₀‖).SingleSubstrate :=
  progressive_single hB ((continuousOn_iff_continuous_restrict.1 hc).sub continuous_const).norm

end QEG.PaperI
