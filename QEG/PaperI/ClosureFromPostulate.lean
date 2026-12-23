module

public import QEG.PaperI.CongruenceFromPostulate
public import QEG.PaperI.RigidLevel
public import QEG.PaperI.Reconstruction

/-!
# Paper I: minimal closure and the quadratic comparison over the one world (l. 824-905, 1044-1097, 1212-1293)

* l. 824 (i): `no_coupling_of_postulate`, `rigid_level_of_postulate`. The candidates of a level share the stage data; besides them a realization is described by a discrete label (clause (f): no continuous datum is supplied), and
  what is read is the physical state, the orbit.
* l. 824 (ii): `primitive_of_postulate`, `first_closed_of_postulate`. The response coordinates of a realization are read with the values of the generated terms as their description. The
  text: added coordinates are «not terms of `𝔊_Φ(𝔇)`: no recorded or generated datum fixes them». By the postulate every coordinate is then a generated one, so the realization has no
  coordinate besides those of the generated class. This was the last clause of the definition `Graded.PrimitiveUnmarked`.
* l. 1044: `refinement_of_postulate`; l. 1212: `quadratic_of_postulate`; l. 1287: the same theorem, with no lower bound on the dimension.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol

section closure
variable {W : World} (hW : W.SingleSubstrate)
include hW

/-! ### (i) the rigid level -/
section level
variable {G : Type*} [Group G] {A : Type} [MulAction G A] [TopologicalSpace A] [LocallyConnectedSpace A]

/-- **Theorem «Minimal physical closure», (i)** (l. 824): the primitive unmarked realization `a` lies in a level that carries no coupling -/
theorem no_coupling_of_postulate (gr : A → ℕ) (a : A) (label : A → ℕ)
    (P : (candidateWorld W.B (fun x y => y ∈ MulAction.orbit G x) (gr ⁻¹' {gr a}) label).Part W) : ¬ CarriesCoupling G (gr ⁻¹' {gr a}) :=
  PrimitiveOperation.no_coupling (Bearer := W.B) ⟨gr, a, label, P.single hW⟩

/-- **(i), the rigid level**: if exactly one nontrivial level is rigid and every other one carries a coupling, `a` lies in the rigid level, and its orbit is fixed by its label -/
theorem rigid_level_of_postulate (gr : A → ℕ) (a : A) (label : A → ℕ)
    (P : (candidateWorld W.B (fun x y => y ∈ MulAction.orbit G x) (gr ⁻¹' {gr a}) label).Part W) (N : Set ℕ) (r : ℕ) (hr : Rigid G (gr ⁻¹' {r}))
    (hothers : ∀ k ∈ N, k ≠ r → CarriesCoupling G (gr ⁻¹' {k})) (haN : gr a ∈ N) :
    gr a = r ∧ (∃ s : Finset A, ∃ b ∈ s, a ∈ MulAction.orbit G b) ∧ ∀ b, gr b = r → label b = label a → a ∈ MulAction.orbit G b := by
  let Op : PrimitiveOperation W.B G A := ⟨gr, a, label, P.single hW⟩
  obtain ⟨h1, h2⟩ := Op.rigid_level_selected N r hr hothers haN
  have h1' : gr a = r := h1
  exact ⟨h1, h2, fun b hb hl => Op.same_label (hb.trans h1'.symm) rfl hl⟩
end level

omit hW in
/-- **The coordinates of a response, described by the generated terms.** `f t` is the coordinate that represents the generated term `t`; a presentation is a response, that is, the value of
every coordinate; its description is the value of the generated terms; what is read is each coordinate. -/
def coordinateWorld (Bearer : Type) {T C : Type} (f : T → C) : World where
  B := Bearer
  ι := C
  X _ := C → ℝ
  D _ := T → ℝ
  desc _ r := r ∘ f
  O c r := r c

/-- **No supplied coordinate**, from the postulate: every coordinate of the response is one of the generated terms -/
theorem coordinates_generated {T C : Type} {f : T → C} (P : (coordinateWorld W.B f).Part W) : Function.Surjective f := by
  classical
  intro c
  by_contra hc
  push Not at hc
  have h := World.no_uncaused_difference (P.single hW) c (x := fun _ => (0 : ℝ)) (y := fun d => if d = c then (1 : ℝ) else 0)
    (funext fun t => by simp [coordinateWorld, hc t])
  simp [coordinateWorld] at h

/-- **A realization whose complete data are those of the generated class is primitive unmarked**: `a` realizes the class (so it has room for its terms, `gen_le`), and its coordinates have
no description besides the generated terms -/
theorem primitive_of_postulate {A : Type*} (C : Graded A) (a : A) (hr : C.realizes a) (h0 : 0 < C.gr a)
    (P : (coordinateWorld W.B (Fin.castLE (C.gen_le a hr))).Part W) : C.PrimitiveUnmarked a := by
  refine ⟨hr, h0, le_antisymm ?_ (C.gen_le a hr)⟩
  simpa using Fintype.card_le_of_surjective _ (coordinates_generated hW P)

open Classical in
/-- **Theorem «Minimal physical closure», (ii)** (l. 824): for a grading with the factor property the primitive unmarked realization is at the first nontrivial closed level -/
theorem first_closed_of_postulate {A : Type*} (C : Graded A) (hne : ∃ j, 0 < j ∧ C.closed j) (a : A) (hr : C.realizes a) (h0 : 0 < C.gr a)
    (P : (coordinateWorld W.B (Fin.castLE (C.gen_le a hr))).Part W) : C.gr a = Nat.find (p := fun j => 0 < j ∧ C.closed j) hne :=
  first_closed_level C hne (primitive_of_postulate hW C a hr h0 P)

omit hW in
/-- **Simultaneously generated data are never discarded** (l. 824, last sentence). `has a t`: the realization `a` contains the generated term `t`; a faithful realization contains them all.
If the component `y`, a term of the class, requires grade `k`, then no lower grade is closed, and the first closed grade is at least `k`. -/
theorem simultaneous_of_term {A T : Type*} (C : Graded A) (has : A → T → Prop) (hfaith : ∀ a, C.realizes a → ∀ t, has a t) (y : T) (k : ℕ) (hy : ∀ a, has a y → k ≤ C.gr a) :
    (∀ j, C.closed j → k ≤ j) ∧ ∀ hne : ∃ j, 0 < j ∧ C.closed j, k ≤ @Nat.find (fun j => 0 < j ∧ C.closed j) (Classical.decPred _) hne := by
  have h : ∀ j, C.closed j → k ≤ j := fun j ⟨a, hj, ha⟩ => hj ▸ hy a (hfaith a ha y)
  exact ⟨h, fun hne => h _ (@Nat.find_spec _ (Classical.decPred _) hne).2⟩

end closure

/-- the postulate for the coordinates is that all of them are generated (and one bearer) -/
theorem coordinate_single_iff {B T C : Type} {f : T → C} :
    (coordinateWorld B f).SingleSubstrate ↔ (∃ b : B, ∀ a, a = b) ∧ Function.Surjective f := by
  refine ⟨fun h => ⟨(World.singleSubstrate_iff.1 h).1, coordinates_generated h ⟨Equiv.refl _, id, fun _ => id, fun _ _ _ => id, fun _ _ => rfl⟩⟩,
    fun ⟨hB, hf⟩ => World.singleSubstrate_iff.2 ⟨hB, fun c x y hd => ?_⟩⟩
  obtain ⟨t, rfl⟩ := hf c
  exact congrFun hd t

/-! ### the comparison of the carrier -/
variable {n : ℕ} {W : World}

/-- **Lemma «Reversal parity and the refinement character are derived»** (l. 1044), for the carrier of the world -/
theorem RawCarrier.refinement_of_postulate (K : RawCarrier W n) (hW : W.SingleSubstrate) :
    (∀ v, K.F (-v) = K.F v) ∧ ∃ χ : ℝ → ℝ, ContinuousOn χ (Set.Ioi 0) ∧ (∀ t, 0 < t → ∀ v, K.F (t • v) = χ t * K.F v) ∧
      (∀ s t, 0 < s → 0 < t → χ (s * t) = χ s * χ t) ∧ ∃ m : ℝ, 0 < m ∧ ∀ t, 0 < t → χ t = t ^ m := by
  obtain ⟨h1, m, hm, h2⟩ := comparison_character (K.part.single hW) (continuous_of_progressive (K.progRead.single hW)) K.F_null (Function.ne_iff.1 K.F_ne)
  exact ⟨h1, fun t => t ^ m, fun t ht => (Real.continuousAt_rpow_const t m (Or.inl (ne_of_gt ht))).continuousWithinAt, h2,
    fun s t hs ht => Real.mul_rpow hs.le ht.le, m, hm, fun _ _ => rfl⟩

/-- **Theorem «Quadratic comparison»** (l. 1212, and l. 1287 in dimension one), for the carrier of the world: the comparison is its second Fréchet germ, its refinement character is `t²`, and
the parallelogram identity holds. That `F` is the first reversible scalar grade is the definition of the primitive comparison (l. 1234). -/
theorem RawCarrier.quadratic_of_postulate (K : RawCarrier W n) (hW : W.SingleSubstrate) :
    (∀ t v, K.F (t • v) = t ^ 2 * K.F v) ∧ (∀ v, K.F v = 1 / 2 * fderiv ℝ (fderiv ℝ K.F) 0 v v) ∧
      (∀ u v, K.F (u + v) + K.F (u - v) - 2 * K.F u - 2 * K.F v = 0) ∧ ∃ B : K.V →ₗ[ℝ] K.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, K.F v = B v v := by
  obtain ⟨h1, h2, h3, -⟩ := (K.carrier hW).model.quadratic_comparison
  obtain ⟨B, -, hB, hd⟩ := (K.carrier hW).model.metric_half_hessian
  refine ⟨h2, fun v => ?_, h3, h1⟩
  have e1 : K.F v = B v v := hB v
  have e2 : fderiv ℝ (fderiv ℝ K.F) 0 v v = 2 * B v v := hd 0 v v
  rw [e1, e2]; ring

end QEG.PaperI
