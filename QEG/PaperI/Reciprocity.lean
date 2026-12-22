module

public import QEG.PaperI.Geometry
public import QEG.Reciprocity

/-!
# Paper I, §3: reciprocity, the history action, persistence, locality of representations

The response is a one-form `𝓔 : C → C →L[ℝ] ℝ` on a chart `s` of configurations (open, and
star-shaped about a reference state `G₀`). Its accumulated response along the segment from `a` to
`b` is `segInt 𝓔 a b = ∫₀¹ 𝓔(a + t(b − a))[b − a] dt`.

* `segInt_reverse`: the accumulated response is odd under reversal of the history.
* `closed_circulation_zero`: a closed history and its reversal are two presentations of one closed
  return (reversal is an automorphism of its complete data), so the physical scalar output is even;
  with oddness it vanishes (Theorem «Closed primitive returns make the response reciprocal»,
  equation `qegclosedreturncirculation`).
* `history_action_exists`: with zero circulation, `𝒮(G) = segInt 𝓔 G₀ G` satisfies `D𝒮 = 𝓔`
  (equation `qegactionfromresponsepath`; Theorem «Sequential neutrality and the lifted action»).
* `reciprocity`: then `D𝓔_G[h](k) = D𝓔_G[k](h)` (equation `qegreciprocity`, `Ω_𝓔 = 0`).
* `history_action_unique`: the action is unique up to an additive constant.
* `persistence_multiplier`: Proposition «Persistence supplies a positive variational
  representative» (with the stability of linear systems with bounded orbits, cited).
* `relabelling_naturality`: Corollary «Carrier relabelling naturality».
* `mediation_germ_local`: Theorem «Regional mediation as a sufficient locality criterion» (the
  germ-locality step; the Peetre–Slovák theorem is cited).
* `source_pairing`: Proposition «Canonical cotangent source pairing».
-/

@[expose] public section

namespace QEG.PaperI

open Set Filter Topology intervalIntegral

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The response accumulated along the segment from `a` to `b`. -/
noncomputable def segInt (𝓔 : C → C →L[ℝ] ℝ) (a b : C) : ℝ :=
  ∫ t in (0 : ℝ)..1, 𝓔 (a + t • (b - a)) (b - a)

/-- **The accumulated response is odd under reversal.** -/
theorem segInt_reverse (𝓔 : C → C →L[ℝ] ℝ) (a b : C) : segInt 𝓔 b a = -segInt 𝓔 a b := by
  unfold segInt
  have h : ∀ t : ℝ, 𝓔 (b + t • (a - b)) (a - b) = -𝓔 (a + (1 - t) • (b - a)) (b - a) := fun t => by
    have e1 : b + t • (a - b) = a + (1 - t) • (b - a) := by
      rw [sub_smul, one_smul]; abel_nf; module
    rw [e1, show a - b = -(b - a) by abel, map_neg]
  simp_rw [h]
  rw [intervalIntegral.integral_neg]
  congr 1
  have := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => 𝓔 (a + t • (b - a)) (b - a)) (a := 0) (b := 1) 1
  simp only [sub_zero, sub_self] at this
  rw [this, intervalIntegral.integral_symm, intervalIntegral.integral_symm 0 1]

/-- The circulation around the closed triangular history `a → b → c → a`. -/
noncomputable def triCirc (𝓔 : C → C →L[ℝ] ℝ) (abc : C × C × C) : ℝ :=
  segInt 𝓔 abc.1 abc.2.1 + segInt 𝓔 abc.2.1 abc.2.2 + segInt 𝓔 abc.2.2 abc.1

/-- The reversal of a closed triangular history. -/
def triRev : Equiv.Perm (C × C × C) where
  toFun abc := (abc.1, abc.2.2, abc.2.1)
  invFun abc := (abc.1, abc.2.2, abc.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The circulation is odd under reversal.** -/
theorem triCirc_rev (𝓔 : C → C →L[ℝ] ℝ) (abc : C × C × C) :
    triCirc 𝓔 (triRev abc) = -triCirc 𝓔 abc := by
  obtain ⟨a, b, c⟩ := abc
  simp only [triCirc, triRev, Equiv.coe_fn_mk]
  rw [segInt_reverse 𝓔 c a, segInt_reverse 𝓔 b c, segInt_reverse 𝓔 a b]
  ring

/-- **Theorem «Closed primitive returns make the response reciprocal», zero circulation.** At the
primitive unmarked stage the two senses of a closed history start from and return the same recorded
datum and differ only by an orientation that no datum records: reversal is an automorphism of the
complete data of the closed return. The circulation, a physical scalar output, is therefore even;
being odd, it vanishes. -/
theorem closed_circulation_zero (𝓔 : C → C →L[ℝ] ℝ) (S : Stage (Equiv.Perm (C × C × C)))
    (hrev : triRev ∈ S.Aut) (hphys : InvariantFun S (triCirc 𝓔)) (abc : C × C × C) :
    triCirc 𝓔 abc = 0 :=
  QEG.circulation_zero S triRev hrev (triCirc 𝓔) (triCirc_rev 𝓔) hphys abc

variable {s : Set C} {G₀ : C}

/-- **The history action.** On an open chart `s` star-shaped about `G₀`, if the response is
continuous on `s` and has zero circulation around every closed triangular history with edges in
`s`, then `𝒮(G) = segInt 𝓔 G₀ G` satisfies `D𝒮 = 𝓔` on `s`. -/
theorem history_action_exists (hs : IsOpen s) (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s)
    (𝓔 : C → C →L[ℝ] ℝ) (hc : ContinuousOn 𝓔 s)
    (hcirc : ∀ a b c, segment ℝ a b ⊆ s → segment ℝ b c ⊆ s → segment ℝ c a ⊆ s →
      triCirc 𝓔 (a, b, c) = 0) :
    ∀ G ∈ s, HasFDerivAt (fun G => segInt 𝓔 G₀ G) (𝓔 G) G := by
  intro G hG
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs G hG
  -- the increment of `𝒮` is the response accumulated along the segment `G → G + x`
  have hinc : ∀ x, ‖x‖ < r → segInt 𝓔 G₀ (G + x) - segInt 𝓔 G₀ G = segInt 𝓔 G (G + x) := by
    intro x hx
    have hGx : G + x ∈ s := hball (by simpa [dist_eq_norm] using hx)
    have h1 : segment ℝ G₀ G ⊆ s := hstar.segment_subset hG
    have h2 : segment ℝ G (G + x) ⊆ s := fun y hy => hball <| by
      have := (convex_ball G r).segment_subset (Metric.mem_ball_self hr)
        (by simpa [dist_eq_norm] using hx) hy
      exact this
    have h3 : segment ℝ (G + x) G₀ ⊆ s := by
      rw [segment_symm]; exact hstar.segment_subset hGx
    have := hcirc G₀ G (G + x) h1 h2 h3
    simp only [triCirc] at this
    rw [segInt_reverse 𝓔 G₀ (G + x)] at this
    linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  -- continuity of `𝓔` at `G`
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hc G hG) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C) (lt_min hr hδ)] with x hx
  rw [mem_ball_zero_iff] at hx
  have hxr : ‖x‖ < r := lt_of_lt_of_le hx (min_le_left _ _)
  have hxδ : ‖x‖ < δ := lt_of_lt_of_le hx (min_le_right _ _)
  rw [hinc x hxr]
  simp only [segInt, add_sub_cancel_left]
  have hcont : ContinuousOn (fun t : ℝ => 𝓔 (G + t • x) x) (uIcc 0 1) := by
    have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, G + t • x ∈ s := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc t * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact ht.2
        _ < r := by rw [one_mul]; exact hxr
    exact ((hc.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
      hseg).clm_apply continuousOn_const)
  have hint : (∫ t in (0 : ℝ)..1, 𝓔 (G + t • x) x) - 𝓔 G x =
      ∫ t in (0 : ℝ)..1, (𝓔 (G + t • x) - 𝓔 G) x := by
    simp only [ContinuousLinearMap.sub_apply]
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
    simp
  rw [hint]
  calc ‖∫ t in (0 : ℝ)..1, (𝓔 (G + t • x) - 𝓔 G) x‖ ≤ ε * ‖x‖ * |1 - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        have hmem : G + t • x ∈ s := hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht.1]
          calc t * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact ht.2
            _ < r := by rw [one_mul]; exact hxr
        have hd : dist (G + t • x) G < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
          calc t * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact ht.2
            _ < δ := by rw [one_mul]; exact hxδ
        have := hδc hmem hd
        rw [dist_eq_norm] at this
        calc ‖(𝓔 (G + t • x) - 𝓔 G) x‖ ≤ ‖𝓔 (G + t • x) - 𝓔 G‖ * ‖x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ε * ‖x‖ := by gcongr
    _ = ε * ‖x‖ := by simp

/-- **The single-valued global action** (Theorem «Sequential neutrality and the lifted action»,
gluing and vanishing periods), generic form. When the circulation of every closed triangular history
with vertices in the open set `s` vanishes, `𝒮(G) = ∫_{[G₀, G]} 𝓔` satisfies `D𝒮 = 𝓔` on all of
`s`, with no star-convexity. The model's recorded circulation only covers regular histories
(segments in `Reg`), so this lemma is not instantiated on the model: there the global action goes
through `GlobalAction.global_action` with vanishing periods. -/
theorem global_history_action (hs : IsOpen s) (hG₀ : G₀ ∈ s)
    (𝓔 : C → C →L[ℝ] ℝ) (hc : ContinuousOn 𝓔 s)
    (hcirc : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, triCirc 𝓔 (a, b, c) = 0) :
    ∀ G ∈ s, HasFDerivAt (fun G => segInt 𝓔 G₀ G) (𝓔 G) G := by
  intro G hG
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs G hG
  -- the increment of `𝒮` is the response accumulated along the segment `G → G + x`
  have hinc : ∀ x, ‖x‖ < r → segInt 𝓔 G₀ (G + x) - segInt 𝓔 G₀ G = segInt 𝓔 G (G + x) := by
    intro x hx
    have hGx : G + x ∈ s := hball (by simpa [dist_eq_norm] using hx)
    have := hcirc G₀ hG₀ G hG (G + x) hGx
    simp only [triCirc] at this
    rw [segInt_reverse 𝓔 G₀ (G + x)] at this
    linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  -- continuity of `𝓔` at `G`
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hc G hG) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C) (lt_min hr hδ)] with x hx
  rw [mem_ball_zero_iff] at hx
  have hxr : ‖x‖ < r := lt_of_lt_of_le hx (min_le_left _ _)
  have hxδ : ‖x‖ < δ := lt_of_lt_of_le hx (min_le_right _ _)
  rw [hinc x hxr]
  simp only [segInt, add_sub_cancel_left]
  have hcont : ContinuousOn (fun t : ℝ => 𝓔 (G + t • x) x) (uIcc 0 1) := by
    have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, G + t • x ∈ s := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc t * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact ht.2
        _ < r := by rw [one_mul]; exact hxr
    exact ((hc.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
      hseg).clm_apply continuousOn_const)
  have hint : (∫ t in (0 : ℝ)..1, 𝓔 (G + t • x) x) - 𝓔 G x =
      ∫ t in (0 : ℝ)..1, (𝓔 (G + t • x) - 𝓔 G) x := by
    simp only [ContinuousLinearMap.sub_apply]
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
    simp
  rw [hint]
  calc ‖∫ t in (0 : ℝ)..1, (𝓔 (G + t • x) - 𝓔 G) x‖ ≤ ε * ‖x‖ * |1 - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        have hmem : G + t • x ∈ s := hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht.1]
          calc t * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact ht.2
            _ < r := by rw [one_mul]; exact hxr
        have hd : dist (G + t • x) G < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
          calc t * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact ht.2
            _ < δ := by rw [one_mul]; exact hxδ
        have := hδc hmem hd
        rw [dist_eq_norm] at this
        calc ‖(𝓔 (G + t • x) - 𝓔 G) x‖ ≤ ‖𝓔 (G + t • x) - 𝓔 G‖ * ‖x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ε * ‖x‖ := by gcongr
    _ = ε * ‖x‖ := by simp

/-- **Reciprocity** (`Ω_𝓔 = 0`). If moreover the response is differentiable at `G ∈ s`, its
derivative is symmetric: `D𝓔_G[h](k) = D𝓔_G[k](h)`. -/
theorem reciprocity (hs : IsOpen s) (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s)
    (𝓔 : C → C →L[ℝ] ℝ) (hc : ContinuousOn 𝓔 s)
    (hcirc : ∀ a b c, segment ℝ a b ⊆ s → segment ℝ b c ⊆ s → segment ℝ c a ⊆ s →
      triCirc 𝓔 (a, b, c) = 0)
    {G : C} (hG : G ∈ s) {𝓔' : C →L[ℝ] C →L[ℝ] ℝ} (hd : HasFDerivAt 𝓔 𝓔' G) (h k : C) :
    𝓔' h k = 𝓔' k h := by
  have hS := history_action_exists hs hstar hG₀ 𝓔 hc hcirc
  have hev : ∀ᶠ y in 𝓝 G, HasFDerivAt (fun G => segInt 𝓔 G₀ G) (𝓔 y) y :=
    Filter.eventually_of_mem (hs.mem_nhds hG) hS
  exact second_derivative_symmetric_of_eventually hev hd h k

/-- **Uniqueness of the history action up to an additive constant** on a star-shaped chart. -/
theorem history_action_unique (hs : IsOpen s) (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s)
    (𝓔 : C → C →L[ℝ] ℝ) (S₁ S₂ : C → ℝ) (h₁ : ∀ G ∈ s, HasFDerivAt S₁ (𝓔 G) G)
    (h₂ : ∀ G ∈ s, HasFDerivAt S₂ (𝓔 G) G) {G : C} (hG : G ∈ s) :
    S₁ G - S₂ G = S₁ G₀ - S₂ G₀ := by
  set f : ℝ → ℝ := fun t => S₁ (G₀ + t • (G - G₀)) - S₂ (G₀ + t • (G - G₀))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, G₀ + t • (G - G₀) ∈ s := fun t ht => by
    have := hstar hG (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring : 1 - t + t = 1)
    convert this using 1; simp only [smul_sub]; module
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 t := fun t ht => by
    have hp : HasDerivAt (fun t : ℝ => G₀ + t • (G - G₀)) (G - G₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (G - G₀)).const_add G₀
    have h1 := (h₁ _ (hseg t ht)).comp_hasDerivAt t hp
    have h2 := (h₂ _ (hseg t ht)).comp_hasDerivAt t hp
    have h3 := h1.sub h2
    rw [sub_self] at h3
    exact h3
  have hcont : ContinuousOn f (Icc 0 1) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have := hconst 1 ⟨zero_le_one, le_rfl⟩
  simpa [f] using this

/-! ## Persistence supplies a positive variational representative -/

open Matrix

/-- **Stability of linear systems** (classical; cited): if every solution of `ü + W u = 0` is
bounded in both history directions, then `W = P⁻¹ D P` with `D` diagonal and positive. -/
def Cited.BoundedOrbitsDiagonal : Prop :=
  ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ),
    (∀ u : ℝ → Fin n → ℝ, (∀ t, HasDerivAt (deriv u) (-(W.mulVec (u t))) t) →
      (∀ t, HasDerivAt u (deriv u t) t) → ∃ B, ∀ t, ‖u t‖ ≤ B) →
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), P.det ≠ 0 ∧ (∀ i, 0 < d i) ∧
      W = P⁻¹ * Matrix.diagonal d * P

/-- **Proposition «Persistence supplies a positive variational representative».** If
`W = M⁻¹ K = P⁻¹ D P` with `D` positive diagonal, the multiplier `A = Pᵀ P` is symmetric positive
definite and `A W = Pᵀ D P` is symmetric positive definite: the solution set of `ü + W u = 0` is
the Euler–Lagrange system of `½ ∫ (⟨u̇, A u̇⟩ − ⟨u, A W u⟩)`. -/
theorem persistence_multiplier {n : ℕ} (W P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hP : P.det ≠ 0) (hd : ∀ i, 0 < d i) (hW : W = P⁻¹ * Matrix.diagonal d * P) :
    (Pᵀ * P).PosDef ∧ (Pᵀ * P * W)ᵀ = Pᵀ * P * W ∧ (Pᵀ * P * W).PosDef := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hAW : Pᵀ * P * W = Pᵀ * Matrix.diagonal d * P := by
    rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Pᵀ P P⁻¹,
      Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hPinj : Function.Injective P.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det P).mpr hu)
  have hD : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  refine ⟨?_, ?_, ?_⟩
  · simpa using (Matrix.PosDef.one).conjTranspose_mul_mul_same (B := P) hPinj
  · rw [hAW]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [hAW]
    simpa [Matrix.mul_assoc] using hD.conjTranspose_mul_mul_same (B := P) hPinj

/-! ## Carrier relabelling naturality -/

/-- **Corollary «Carrier relabelling naturality».** A relabelling `Φ` of the chart under which the
response is natural (`𝓔(Φ G)[Φ h] = 𝓔(G)[h]`) leaves the history action unchanged, with compatible
reference normalization `𝒮(Φ G₀) = 𝒮(G₀)`. -/
theorem relabelling_naturality (hs : IsOpen s) (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s)
    (𝓔 : C → C →L[ℝ] ℝ) (S : C → ℝ) (hS : ∀ G, HasFDerivAt S (𝓔 G) G) (Φ : C →L[ℝ] C)
    (hnat : ∀ G h, 𝓔 (Φ G) (Φ h) = 𝓔 G h) (hnorm : S (Φ G₀) = S G₀) {G : C} (hG : G ∈ s) :
    S (Φ G) = S G := by
  have h₁ : ∀ G ∈ s, HasFDerivAt (S ∘ Φ) (𝓔 G) G := fun G _ => by
    have := (hS (Φ G)).comp G Φ.hasFDerivAt
    convert this using 1
    ext h; simp [hnat]
  have := history_action_unique hs hstar hG₀ 𝓔 (S ∘ Φ) S h₁ (fun G _ => hS G) hG
  simp only [Function.comp, hnorm, sub_self] at this
  linarith

/-- **Corollary «Carrier relabelling naturality», on a region.** Local form of
`relabelling_naturality`: on an open star-shaped region `s` mapped into itself by the relabelling,
a history action of the response on `s` is unchanged by the relabelling. -/
theorem relabelling_naturality_on (hs : IsOpen s) (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s)
    (𝓔 : C → C →L[ℝ] ℝ) (S : C → ℝ) (hS : ∀ G ∈ s, HasFDerivAt S (𝓔 G) G) (Φ : C →L[ℝ] C)
    (hΦ : ∀ G ∈ s, Φ G ∈ s)
    (hnat : ∀ G h, 𝓔 (Φ G) (Φ h) = 𝓔 G h) (hnorm : S (Φ G₀) = S G₀) {G : C} (hG : G ∈ s) :
    S (Φ G) = S G := by
  have h₁ : ∀ G ∈ s, HasFDerivAt (S ∘ Φ) (𝓔 G) G := fun G hG' => by
    have := (hS (Φ G) (hΦ G hG')).comp G Φ.hasFDerivAt
    convert this using 1
    ext h; simp [hnat]
  have := history_action_unique hs hstar hG₀ 𝓔 (S ∘ Φ) S h₁ hS hG
  simp only [Function.comp, hnorm, sub_self] at this
  linarith

/-- **The response is natural under relabellings of an unmarked region, from the stage.** In an
unmarked region every relabelling is an automorphism of the complete data (`hAut`), and the
response pairing `𝓔(G)[h]` is a recorded scalar of the pair (state, variation), hence invariant
under the automorphisms (`hobs`, recorded data only). -/
theorem response_natural_from_stage {H : Type*} [Group H] [MulAction H (C × C)] (S : Stage H)
    (hAut : S.Aut = ⊤) (𝓔 : C → C →L[ℝ] ℝ) (hobs : InvariantFun S (fun p : C × C => 𝓔 p.1 p.2))
    (g : H) (Φ : C →L[ℝ] C) (hact : ∀ p : C × C, g • p = (Φ p.1, Φ p.2)) (G h : C) :
    𝓔 (Φ G) (Φ h) = 𝓔 G h := by
  have := hobs g (by rw [hAut]; trivial) (G, h)
  rw [hact] at this
  exact this

/-! ## Regional mediation and locality -/

section Mediation

variable {X : Type*} [TopologicalSpace X] {M N : Type*}

/-- **Definition «Regional mediation».** For every region `U` and every `x` in it, changing the
carrier outside `U` while leaving it fixed on `U` does not change the response at `x` (every
`V ⋐ U` of the paper is covered pointwise). -/
def RegionalMediation (𝓡 : (X → M) → X → N) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∀ G G' : X → M, (∀ y ∈ U, G y = G' y) → 𝓡 G x = 𝓡 G' x

/-- A response that depends only on the germ of the carrier at each point. -/
def GermLocal (𝓡 : (X → M) → X → N) : Prop :=
  ∀ (x : X) (G G' : X → M), (∀ᶠ y in 𝓝 x, G y = G' y) → 𝓡 G x = 𝓡 G' x

/-- **Theorem «Regional mediation as a sufficient locality criterion», germ-locality.** Two
configurations with the same germ at `x` agree on an open neighbourhood of `x`; regional
mediation makes the carrier outside it irrelevant at `x`. -/
theorem mediation_germ_local {𝓡 : (X → M) → X → N} (h : RegionalMediation 𝓡) :
    GermLocal 𝓡 := by
  intro x G G' hGG'
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp hGG'
  exact h U hUo x hxU G G' (fun y hy => hUsub hy)

end Mediation

/-! ## The canonical cotangent source pairing -/

/-- **Proposition «Canonical cotangent source pairing».** A marked source is a covector `J`; its
coupling `𝒮_src[G] = ⟨J, G − G₀⟩` has differential `⟨J, ·⟩` at every state. -/
theorem source_pairing (J : C →L[ℝ] ℝ) (G₀ G : C) :
    HasFDerivAt (fun G => J (G - G₀)) J G := by
  exact J.hasFDerivAt.comp G ((hasFDerivAt_id G).sub_const G₀)

end QEG.PaperI
