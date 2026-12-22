module

public import QEG.PaperI.FirstCause
public import QEG.PaperI.SectionWitness

/-!
# Paper I, consistency: the response of a natural potential

* `pr S Reg`: the response `fderiv S` on the regular locus, and `0` outside it;
* `single_of_potential`: the postulate holds for the response of an invariant potential of degree one under dilations;
* `pr_hasFDerivAt`: its derivative is the Hessian of the potential;
* `nem_contDiffOn`: superposition with a smooth function is smooth in the sup norm.
-/

@[expose] public section

namespace QEG.PaperI.EH

section potential
open QEG.PaperI QEG Set Witness
variable {C G : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [Group G] [MulAction G C]
open Classical in
/-- the response of a potential -/
noncomputable def pr (S : C → ℝ) (Reg : Set C) (x : C) : C →L[ℝ] ℝ := if x ∈ Reg then fderiv ℝ S x else 0
theorem pr_seg {S : C → ℝ} {Reg : Set C} (hO : IsOpen Reg) (hS : ContDiffOn ℝ 1 S Reg) (p q : C) (h : segment ℝ p q ⊆ Reg) :
    segInt (pr S Reg) p q = S q - S p := by
  have hm : ∀ t ∈ Set.uIcc (0:ℝ) 1, p + t • (q - p) ∈ Reg := fun t ht => h (by
    rw [segment_eq_image']; rw [Set.uIcc_of_le zero_le_one] at ht; exact ⟨t, ht, rfl⟩)
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => S (p + t • (q - p))) (pr S Reg (p + t • (q - p)) (q - p)) t := fun t ht => by
    rw [pr, ite_eq_left (hm t ht)]
    have h1 := ((hS.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds (hm t ht))).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    exact h1.comp_hasDerivAt t h2
  have hc : ContinuousOn (fun t : ℝ => pr S Reg (p + t • (q - p)) (q - p)) (Set.uIcc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => fderiv ℝ S (p + t • (q - p)) (q - p)) (Set.uIcc 0 1) :=
      ((hS.continuousOn_fderiv_of_isOpen hO le_rfl).comp (by fun_prop) hm).clm_apply continuousOn_const
    exact h1.congr fun t ht => by simp only [pr, ite_eq_left (hm t ht)]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simpa [segInt] using this
theorem pr_poly {S : C → ℝ} {Reg : Set C} (hO : IsOpen Reg) (hS : ContDiffOn ℝ 1 S Reg) : ∀ l : List C, PolySeg Reg l →
    polyInt (pr S Reg) l = (l.getLast?.map S).getD 0 - (l.head?.map S).getD 0
  | [], _ => by simp [polyInt]
  | [p], _ => by simp [polyInt]
  | p :: q :: l, h => by
    rw [polyInt, pr_seg hO hS p q h.1, pr_poly hO hS (q :: l) h.2, List.getLast?_cons_cons]
    simp
/-- **The postulate for the response of a natural homogeneous potential.** -/
theorem single_of_potential {V : Type} [AddCommGroup V] [Module ℝ V] {F : V → ℝ} (hF : ∀ v, F (-v) = F v)
    (hF2 : ∀ (s : ℝ) v, F (s • v) = s ^ 2 * F v) (T : G → C →L[ℝ] C) (hT : ∀ g x, g • x = T g x) {S : C → ℝ} {Reg : Set C} (hO : IsOpen Reg)
    (hS : ContDiffOn ℝ 1 S Reg) (hR : ∀ (g : G), ∀ x ∈ Reg, g • x ∈ Reg) (hN : ∀ (g : G), ∀ x ∈ Reg, S (g • x) = S x)
    (hC : ∀ s : ℝ, 0 < s → ∀ x ∈ Reg, s • x ∈ Reg) (hD : ∀ s : ℝ, 0 < s → ∀ x ∈ Reg, S (s • x) = s * S x) :
    (carrierWorld Unit G F (pr S Reg) Reg).SingleSubstrate := by
  have hR' : ∀ (g : G) x, g • x ∈ Reg ↔ x ∈ Reg := fun g x => ⟨fun h => by simpa using hR g⁻¹ _ h, hR g x⟩
  have hC' : ∀ s : ℝ, 0 < s → ∀ x, s • x ∈ Reg ↔ x ∈ Reg := fun s hs x =>
    ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using hC s⁻¹ (inv_pos.2 hs) _ h, hC s hs x⟩
  have hd : ∀ x ∈ Reg, HasFDerivAt S (fderiv ℝ S x) x := fun x hx =>
    ((hS.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
  have nat : ∀ (g : G) x k, pr S Reg (g • x) (g • k) = pr S Reg x k := fun g x k => by
    by_cases hx : x ∈ Reg
    · rw [pr, pr, ite_eq_left hx, ite_eq_left ((hR' g x).2 hx)]
      have h1 : HasFDerivAt (fun y => S (T g y)) ((fderiv ℝ S (g • x)).comp (T g)) x := by
        have := hd _ ((hR' g x).2 hx); rw [hT] at this ⊢; exact this.comp x (T g).hasFDerivAt
      have h2 := (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => by
        show S y = S (T g y)
        rw [← hT, hN g y hy])).unique (hd x hx)
      rw [← h2, hT g k]; rfl
    · rw [pr, pr, ite_eq_right hx, ite_eq_right (fun h => hx ((hR' g x).1 h))]; rfl
  have dil : ∀ s : ℝ, 0 < s → ∀ x k, pr S Reg (s • x) (s • k) = s * pr S Reg x k := fun s hs x k => by
    by_cases hx : x ∈ Reg
    · rw [pr, pr, ite_eq_left hx, ite_eq_left ((hC' s hs x).2 hx)]
      have h1 : HasFDerivAt (fun y => S (s • y)) ((fderiv ℝ S (s • x)).comp (s • ContinuousLinearMap.id ℝ C)) x :=
        (hd _ ((hC' s hs x).2 hx)).comp x (s • ContinuousLinearMap.id ℝ C).hasFDerivAt
      have h2 := (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => (hD s hs y hy).symm)).unique ((hd x hx).const_mul s)
      exact congrArg (fun L : C →L[ℝ] ℝ => L k) h2
    · rw [pr, pr, ite_eq_right hx, ite_eq_right (fun h => hx ((hC' s hs x).1 h))]; simp
  refine ratioWorld_single ?_ (fun i s => if i = 0 then s ^ 2 else s) (fun i s hs => by split_ifs <;> positivity) ?_
  · intro i
    fin_cases i
    · rintro (a : V) (b : V) (rfl : b = -a)
      exact hF a
    · rintro (a : C × C) b ⟨g, rfl⟩
      exact nat g a.1 a.2
    · rintro ⟨l, hl⟩ ⟨m, hm⟩ hd
      have hd' : Outputs.describe l = Outputs.describe m := hd
      have h1 : l.head? = m.head? := congrArg Prod.fst hd'
      have h2 : l.getLast? = m.getLast? := congrArg (fun z => z.2.1) hd'
      change polyInt (pr S Reg) m = polyInt (pr S Reg) l
      rw [pr_poly hO hS l hl, pr_poly hO hS m hm, h1, h2]
  · intro i s
    fin_cases i
    · rintro (a : V) (b : V) hs (rfl : b = s • a)
      exact hF2 s a
    · rintro (a : C × C) b hs (rfl : b = (s • a.1, s • a.2))
      exact dil s hs a.1 a.2
    · rintro ⟨l, hl⟩ ⟨m, hm⟩ hs (rfl : m = l.map (s • ·))
      change polyInt (pr S Reg) (l.map (s • ·)) = s * polyInt (pr S Reg) l
      have seg : ∀ p q, segInt (pr S Reg) (s • p) (s • q) = s * segInt (pr S Reg) p q := fun p q => by
        unfold segInt
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [← dil s hs, ← smul_sub, smul_comm t s, ← smul_add]
      clear hm hl
      induction l with
      | nil => simp [polyInt]
      | cons p l ih =>
        cases l with
        | nil => simp [polyInt]
        | cons q l => simp only [List.map_cons, polyInt, seg, mul_add] at ih ⊢; rw [ih]
/-- the Hessian of the potential is the derivative of the response -/
theorem pr_hasFDerivAt {S : C → ℝ} {Reg : Set C} (hO : IsOpen Reg) (hS : ContDiffOn ℝ 2 S Reg) {x : C} (hx : x ∈ Reg) :
    HasFDerivAt (pr S Reg) (fderiv ℝ (fderiv ℝ S) x) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ S) x :=
    ((hS.contDiffAt (hO.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact h1.hasFDerivAt.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => ite_eq_left hy)
theorem pr_continuousOn {S : C → ℝ} {Reg : Set C} (hO : IsOpen Reg) (hS : ContDiffOn ℝ 2 S Reg) : ContinuousOn (pr S Reg) Reg :=
  fun _ hx => (pr_hasFDerivAt hO hS hx).continuousAt.continuousWithinAt
end potential

section superposition
open Set Metric BoundedContinuousFunction Topology
variable {X E F : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- configurations with values in a compact subset of `U` -/
def Dom (X : Type) [TopologicalSpace X] (U : Set E) : Set (X →ᵇ E) := {G | ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x, G x ∈ K}
theorem dom_nhds {U : Set E} (hU : IsOpen U) {G : X →ᵇ E} (hG : G ∈ Dom X U) :
    ∃ δ > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x, closedBall (G x) δ ⊆ K := by
  obtain ⟨K, hK, hKU, h⟩ := hG
  obtain ⟨δ, hδ, h1⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨δ, hδ, _, hK.cthickening, h1, fun x => closedBall_subset_cthickening (h x) δ⟩
theorem dom_open {U : Set E} (hU : IsOpen U) : IsOpen (Dom X U) := by
  refine Metric.isOpen_iff.2 fun G hG => ?_
  obtain ⟨δ, hδ, K, hK, hKU, h⟩ := dom_nhds hU hG
  refine ⟨δ, hδ, fun H hH => ⟨K, hK, hKU, fun x => h x ?_⟩⟩
  exact (dist_coe_le_dist x).trans (le_of_lt hH)
open Classical in
/-- the superposition operator -/
noncomputable def nem (U : Set E) (f : E → F) (G : X →ᵇ E) : X →ᵇ F :=
  if h : Continuous (fun x => f (G x)) ∧ ∃ C, ∀ x, ‖f (G x)‖ ≤ C then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (G x)) h.1 h.2.choose h.2.choose_spec else 0
theorem nem_apply {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) {G : X →ᵇ E} (hG : G ∈ Dom X U) (x : X) :
    nem U f G x = f (G x) := by
  obtain ⟨K, hK, hKU, h⟩ := hG
  have h1 : Continuous fun x => f (G x) := hf.comp_continuous G.continuous fun x => hKU (h x)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKU)
  rw [nem, dif_pos ⟨h1, C, fun x => hC _ (h x)⟩]; rfl
/-- pointwise application, as a bounded bilinear map -/
noncomputable def app : (X →ᵇ (E →L[ℝ] F)) →L[ℝ] (X →ᵇ E) →L[ℝ] (X →ᵇ F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : X →ᵇ (E →L[ℝ] F)) (h : X →ᵇ E) => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => A x (h x))
        (A.continuous.clm_apply h.continuous) (‖A‖ * ‖h‖) fun x => (A x).le_of_opNorm_le_of_le (A.norm_coe_le_norm x) (h.norm_coe_le_norm x))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp))
    1 fun A h => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      exact (A x).le_of_opNorm_le_of_le (A.norm_coe_le_norm x) (h.norm_coe_le_norm x)
theorem app_apply (A : X →ᵇ (E →L[ℝ] F)) (h : X →ᵇ E) (x : X) : app A h x = A x (h x) := rfl
theorem nem_hasFDerivAt {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U) {G : X →ᵇ E} (hG : G ∈ Dom X U) :
    HasFDerivAt (nem (X := X) U f) (app (nem U (fderiv ℝ f) G)) G := by
  obtain ⟨δ, hδ, K, hK, hKU, h⟩ := dom_nhds hU hG
  have hd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hu := hK.uniformContinuousOn_of_continuous (hd.mono hKU)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : X →ᵇ E) (lt_min hδ hη)] with H hH
  have hn : ‖H‖ < min δ η := by simpa using hH
  have hHx : ∀ x, ‖H x‖ < min δ η := fun x => (H.norm_coe_le_norm x).trans_lt hn
  have hGH : G + H ∈ Dom X U := ⟨K, hK, hKU, fun x => h x (by
    simpa [mem_closedBall, dist_eq_norm] using (hHx x).le.trans (min_le_left _ _))⟩
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  have e : (nem U f (G + H) - nem U f G - app (nem U (fderiv ℝ f) G) H) x =
      f (G x + H x) - f (G x) - fderiv ℝ f (G x) (H x) := by
    simp only [BoundedContinuousFunction.sub_apply, app_apply]
    rw [nem_apply hU hf.continuousOn hGH, nem_apply hU hf.continuousOn hG, nem_apply hU hd hG]; rfl
  rw [e]
  have hr : ‖H x‖ ≤ min δ η := (hHx x).le
  have hsub : ∀ y ∈ closedBall (G x) ‖H x‖, y ∈ K := fun y hy => h x (closedBall_subset_closedBall (hr.trans (min_le_left _ _)) hy)
  have := (convex_closedBall (G x) ‖H x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (f' := fderiv ℝ f)
    (φ := fderiv ℝ f (G x)) (C := ε) (x := G x) (y := G x + H x)
    (fun y hy => ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hKU (hsub y hy)))).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy => by
      rw [← dist_eq_norm]
      refine (hu y (hsub y hy) (G x) (h x (mem_closedBall_self hδ.le)) ?_).le
      exact (mem_closedBall.1 hy).trans_lt ((hHx x).trans_le (min_le_right _ _)))
    (mem_closedBall_self (norm_nonneg _)) (by simp [mem_closedBall, dist_eq_norm])
  rw [add_sub_cancel_left] at this
  exact this.trans (mul_le_mul_of_nonneg_left (H.norm_coe_le_norm x) hε.le)
/-- **superposition is smooth in the sup norm** -/
theorem nem_contDiffOn {U : Set E} (hU : IsOpen U) (m : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
    ContDiffOn ℝ m f U → ContDiffOn ℝ m (nem (X := X) U f) (Dom X U) := by
  induction m with
  | zero =>
    intro F _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero] at hf ⊢
    intro G hG
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨δ, hδ, K, hK, hKU, h⟩ := dom_nhds hU hG
    have hu := hK.uniformContinuousOn_of_continuous (hf.mono hKU)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
    refine ⟨min δ η, lt_min hδ hη, fun {H} hH => ?_⟩
    have hx : ∀ x, dist (H x) (G x) < min δ η := fun x => (dist_coe_le_dist x).trans_lt hH
    have hHd : H ∈ Dom X U := ⟨K, hK, hKU, fun x => h x (mem_closedBall.2 ((hx x).le.trans (min_le_left _ _)))⟩
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x => ?_) (half_lt_self hε)
    rw [nem_apply hU hf hHd, nem_apply hU hf hG]
    exact (hu _ (h x (mem_closedBall.2 ((hx x).le.trans (min_le_left _ _)))) _ (h x (mem_closedBall_self hδ.le)) ((hx x).trans_le (min_le_right _ _))).le
  | succ m ih =>
    intro F _ _ f hf
    have h1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := m) hU).1 (by exact_mod_cast hf)
    have := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := m) (f := nem (X := X) U f) (dom_open (X := X) hU)).2
      ⟨fun G hG => (nem_hasFDerivAt hU h1 hG).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    · exact_mod_cast this
    · refine ((app (X := X)).contDiff.comp_contDiffOn (ih h2.2.2)).congr fun G hG => ?_
      exact (nem_hasFDerivAt hU h1 hG).fderiv
end superposition

end QEG.PaperI.EH
