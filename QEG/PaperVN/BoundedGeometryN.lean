module

public import Mathlib
public import QEG.PaperV.Quasilocality

/-!
# Finite range on a complex of bounded geometry (Paper V, Def. 14.10, Thm 14.11, Prop 14.13)

The physical support topology is the adjacency graph of a finite-resolution spatial complex (Def. 14.10): connected,
locally finite, with every cell adjacent to at most `d` cells (`d = 12` for the icosahedral tight-design incidence
class, Theorem 15.6), every face carrying at most `f` cells, every face of graph diameter at most `R_f`, and at most `p`
faces through each cell. The fixed-connectivity operator is a sum of terms on cells, edges and faces.

* `card_reach_le`, `mem_reach_of_walk`: the cells reached by walks of length `r` are at most `d^r`.
* `sum_exp_dist_le`: the graph is exponentially summable for `d e^{−μ} < 1`,
  `Σ_{y ∈ F} e^{−μ dist(x,y)} ≤ (1 − d e^{−μ})⁻¹`.
* `finiteRange_of_complex`: a cell/edge/face interaction has finite range
  `(max(1, R_f), max(2, f), 1 + d + p)`.
-/

@[expose] public section

open QEG.Cited Finset

namespace QEG.PaperVN.BoundedGeometry

variable {S : Type} [DecidableEq S] (G : SimpleGraph S) [G.LocallyFinite]

/-- Cells reached by walks of length `r` from `x`. -/
noncomputable def reach : ℕ → S → Finset S
  | 0, x => {x}
  | r + 1, x => (G.neighborFinset x).biUnion (reach r)

theorem card_reach_le {d : ℕ} (hd : ∀ x, G.degree x ≤ d) (r : ℕ) (x : S) : (reach G r x).card ≤ d ^ r := by
  induction r generalizing x with
  | zero => simp [reach]
  | succ r ih =>
    calc (reach G (r + 1) x).card ≤ ∑ y ∈ G.neighborFinset x, (reach G r y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ G.neighborFinset x, d ^ r := sum_le_sum fun y _ => ih y
      _ = G.degree x * d ^ r := by rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ d * d ^ r := Nat.mul_le_mul_right _ (hd x)
      _ = d ^ (r + 1) := by ring

theorem mem_reach_of_walk {x y : S} (w : G.Walk x y) : y ∈ reach G w.length x := by
  induction w with
  | nil => simp [reach]
  | cons h w ih =>
    simp only [SimpleGraph.Walk.length_cons, reach, mem_biUnion, SimpleGraph.mem_neighborFinset]
    exact ⟨_, h, ih⟩

/-- **Exponential summability of a connected graph of degree at most `d`** (the stability bound of Def. 14.10): for
`d e^{−μ} < 1`, `Σ_{y ∈ F} e^{−μ dist(x,y)} ≤ (1 − d e^{−μ})⁻¹`. -/
theorem sum_exp_dist_le (hG : G.Connected) {d : ℕ} (hd : ∀ x, G.degree x ≤ d) {μ : ℝ}
    (hμ : (d : ℝ) * Real.exp (-μ) < 1) (x : S) (F : Finset S) :
    ∑ y ∈ F, Real.exp (-μ * (G.dist x y : ℝ)) ≤ (1 - d * Real.exp (-μ))⁻¹ := by
  set q := (d : ℝ) * Real.exp (-μ)
  have hq0 : 0 ≤ q := by positivity
  set D := F.sup (G.dist x)
  have hmaps : ∀ y ∈ F, G.dist x y ∈ range (D + 1) := fun y hy =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := G.dist x) hy))
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ r ∈ range (D + 1), ∑ y ∈ F.filter (fun y => G.dist x y = r), Real.exp (-μ * (G.dist x y : ℝ))
      ≤ ∑ r ∈ range (D + 1), q ^ r := by
        refine sum_le_sum fun r _ => ?_
        have hsub : F.filter (fun y => G.dist x y = r) ⊆ reach G r x := by
          intro y hy
          obtain ⟨_, hr⟩ := mem_filter.mp hy
          obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist x y
          have := mem_reach_of_walk G w
          rwa [hw, hr] at this
        calc ∑ y ∈ F.filter (fun y => G.dist x y = r), Real.exp (-μ * (G.dist x y : ℝ))
            = ∑ y ∈ F.filter (fun y => G.dist x y = r), Real.exp (-μ) ^ r := by
              refine sum_congr rfl fun y hy => ?_
              rw [(mem_filter.mp hy).2, ← Real.exp_natCast_mul]; ring_nf
          _ = (F.filter (fun y => G.dist x y = r)).card * Real.exp (-μ) ^ r := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) ^ r * Real.exp (-μ) ^ r := by
              gcongr
              exact_mod_cast (card_le_card hsub).trans (card_reach_le G hd r x)
          _ = q ^ r := by rw [mul_pow]
    _ ≤ (1 - q)⁻¹ := by
        have hg := hasSum_geometric_of_lt_one hq0 hμ
        exact hg.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hq0 _) |>.trans hg.tsum_eq.le

/-! ## Finite range of a cell/edge/face interaction -/

variable {A : Type} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]
  [StarModule ℂ A] [CompleteSpace A]

/-- The supports of the fixed-connectivity operator: single cells, adjacent pairs and the faces of the complex. -/
def IsSupport (faces : Set (Finset S)) (X : Finset S) : Prop :=
  (∃ x, X = {x}) ∨ (∃ x y, G.Adj x y ∧ X = {x, y}) ∨ X ∈ faces

/-- **Finite range on a complex of bounded geometry** (Thm 14.11, Prop 14.13): if the nonzero terms sit on cells, edges
or faces, the distance is the graph distance, degrees are at most `d`, faces have at most `f ≥ 2` cells and graph
diameter at most `Rf ≥ 1`, at most `p` faces contain a cell, and the window bounds the terms by `M`, the interaction has
finite range `(Rf, M, f, 1 + d + p)`. -/
theorem finiteRange_of_complex (Q : QLS S A) (faces : Set (Finset S)) {d f p : ℕ} {Rf M : ℝ}
    (hR1 : 1 ≤ Rf) (hf2 : 2 ≤ f)
    (hdist : ∀ x y, Q.dist x y = G.dist x y) (hd : ∀ x, G.degree x ≤ d)
    (hsupp : ∀ X, Q.Φ X ≠ 0 → IsSupport G faces X)
    (hfcard : ∀ X ∈ faces, X.card ≤ f) (hfdiam : ∀ X ∈ faces, ∀ x ∈ X, ∀ y ∈ X, (G.dist x y : ℝ) ≤ Rf)
    (hfp : ∀ x (F : Finset (Finset S)), (∀ X ∈ F, x ∈ X ∧ X ∈ faces) → F.card ≤ p)
    (hM : ∀ X, ‖Q.Φ X‖ ≤ M) :
    QEG.PaperV.FiniteRange Q Rf M f (1 + d + p) := by
  classical
  have hR0 : 0 ≤ Rf := by linarith
  -- pair distances inside a support are at most `Rf`
  have hpair : ∀ X, IsSupport G faces X → ∀ x ∈ X, ∀ y ∈ X, (G.dist x y : ℝ) ≤ Rf := by
    rintro X (⟨z, rfl⟩ | ⟨a, b, hab, rfl⟩ | hX) x hx y hy
    · simp at hx hy; subst hx; subst hy; simp; linarith
    · simp at hx hy
      have h1 : (G.dist a b : ℝ) ≤ 1 := by exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr hab).le
      have h2 : (G.dist b a : ℝ) ≤ 1 := by exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr hab.symm).le
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp <;> linarith
    · exact hfdiam X hX x hx y hy
  refine ⟨fun X hX => ?_, fun X hX => ?_, hM, fun x F hF => ?_⟩
  · unfold QLS.diam
    have : ((X ×ˢ X).sup fun q => (Q.dist q.1 q.2).toNNReal) ≤ Rf.toNNReal := by
      refine Finset.sup_le fun q hq => Real.toNNReal_le_toNNReal ?_
      rw [Finset.mem_product] at hq
      rw [hdist]; exact hpair X (hsupp X hX) _ hq.1 _ hq.2
    calc (((X ×ˢ X).sup fun q => (Q.dist q.1 q.2).toNNReal : NNReal) : ℝ) ≤ (Rf.toNNReal : ℝ) := by
          exact_mod_cast this
      _ = Rf := Real.coe_toNNReal Rf hR0
  · rcases hsupp X hX with ⟨z, rfl⟩ | ⟨a, b, hab, rfl⟩ | hX'
    · simp; omega
    · exact (card_le_two).trans hf2
    · exact hfcard X hX'
  · -- split the terms through `x` into the cell, the edges and the faces
    have hsplit : F ⊆ F.filter (fun X => X = {x}) ∪
        (F.filter (fun X => ∃ y, G.Adj x y ∧ X = {x, y}) ∪ F.filter (fun X => X ∈ faces)) := by
      intro X hX
      obtain ⟨hxX, h0⟩ := hF X hX
      rcases hsupp X h0 with ⟨z, rfl⟩ | ⟨a, b, hab, rfl⟩ | hX'
      · simp at hxX; subst hxX; simp [hX]
      · simp at hxX
        rcases hxX with rfl | rfl
        · simp [hX]; right; left; exact ⟨b, hab, rfl⟩
        · simp [hX]; right; left; exact ⟨a, hab.symm, Finset.pair_comm _ _⟩
      · simp [hX, hX']
    have h1 : (F.filter (fun X => X = {x})).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
    have h2 : (F.filter (fun X => ∃ y, G.Adj x y ∧ X = {x, y})).card ≤ d := by
      have hch : ∀ X ∈ F.filter (fun X => ∃ y, G.Adj x y ∧ X = {x, y}),
          ∃ y, y ∈ G.neighborFinset x ∧ X = {x, y} := by
        intro X hX
        obtain ⟨y, hy, he⟩ := (mem_filter.mp hX).2
        exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy, he⟩
      haveI : Nonempty S := ⟨x⟩
      choose! g hg using hch
      calc _ ≤ (G.neighborFinset x).card := by
            refine card_le_card_of_injOn g (fun X hX => (hg X hX).1) ?_
            intro X hX X' hX' he
            rw [(hg X hX).2, (hg X' hX').2, he]
        _ = G.degree x := SimpleGraph.card_neighborFinset_eq_degree _ _
        _ ≤ d := hd x
    have h3 : (F.filter (fun X => X ∈ faces)).card ≤ p :=
      hfp x _ fun X hX => ⟨(hF X (mem_filter.mp hX).1).1, (mem_filter.mp hX).2⟩
    calc F.card ≤ _ := card_le_card hsplit
      _ ≤ _ := card_union_le _ _
      _ ≤ 1 + (d + p) := add_le_add h1 ((card_union_le _ _).trans (add_le_add h2 h3))
      _ = 1 + d + p := by ring

end QEG.PaperVN.BoundedGeometry
