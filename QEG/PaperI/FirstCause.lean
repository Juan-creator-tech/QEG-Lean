module

public import QEG.PaperI.Outputs

/-!
# Paper I: the postulate as a first cause

«There is exactly one substrate, prior to everything.»

* The things of a world are its bearers and the differences: two presentations to which some quantity of
  the world gives different values (`World.Thing`).
* «A change is what makes two descriptions distinct» (l. 424): a change issues from a bearer and produces
  the difference between two presentations whose descriptions are distinct (`World.Change`).
* The postulate is `World.SingleSubstrate`: exactly one thing is prior to every other.

**What it gives in every world.** The first thing is a bearer (`first_is_bearer`) and there is no second
bearer (`bearer_unique`). What no change produces is the first thing (`uncaused_eq`); a difference between
presentations with one description would be produced by no change, so there is none
(`no_uncaused_difference`): clause (a), recorded data only.

**The definitions it rests on.** Which quantities the world contains, and what the description of each
presentation is. Given them, the postulate is equivalent to «one bearer, and no difference without a
change of description» (`singleSubstrate_iff`).

`carrierWorld` is the world of a comparison `F` and a response `𝓔` at the unmarked stage. With its
descriptions the postulate gives parity (`comparison_even`), the ratio identity
(`comparison_dilation`), relabelling naturality (`response_natural`), the vanishing of closed
circulations (`circulation_zero`) and the absence of a scale in the accumulated response
(`accumulated_dilation`).
-/

@[expose] public section

namespace QEG.PaperI

open QEG Outputs

/-- A world: quantities read on presentations, and the description of each presentation. -/
structure World where
  /-- The candidate bearers. -/
  B : Type
  ι : Type
  X : ι → Type
  D : ι → Type
  desc : ∀ i, X i → D i
  O : ∀ i, X i → ℝ

namespace World

variable (W : World)

/-- A difference: two presentations that a quantity distinguishes. -/
def Difference : Type := Σ i, {p : W.X i × W.X i // W.O i p.1 ≠ W.O i p.2}

/-- Everything there is: the bearers and the differences. -/
abbrev Thing : Type := W.B ⊕ W.Difference

/-- A change issues from a bearer and makes two descriptions distinct. -/
def Change : W.Thing → W.Thing → Prop
  | .inl _, .inr d => W.desc d.1 d.2.1.1 ≠ W.desc d.1 d.2.1.2
  | _, _ => False

/-- Priority: reached by changes. -/
def Prior : W.Thing → W.Thing → Prop := Relation.TransGen W.Change

/-- **The postulate**: there is exactly one substrate, prior to everything. -/
def SingleSubstrate : Prop := ∃! s : W.Thing, ∀ x, x ≠ s → W.Prior s x

variable {W}

/-- Nothing is prior to itself. -/
theorem prior_irrefl (x : W.Thing) : ¬ W.Prior x x := by
  intro h
  obtain ⟨y, -, h1⟩ := Relation.TransGen.tail'_iff.mp h
  obtain ⟨z, h2, -⟩ := Relation.TransGen.head'_iff.mp h
  cases x <;> cases y <;> cases z <;> simp_all [Change]

/-- **What no change produces is the first.** -/
theorem uncaused_eq {s : W.Thing} (hs : ∀ x, x ≠ s → W.Prior s x) {x : W.Thing}
    (hx : ∀ y, ¬ W.Change y x) : x = s := by
  by_contra h
  obtain ⟨y, -, h1⟩ := Relation.TransGen.tail'_iff.mp (hs x h)
  exact hx y h1

/-- A bearer is produced by no change. -/
theorem bearer_uncaused (b : W.B) (y : W.Thing) : ¬ W.Change y (.inl b) := by
  cases y <;> exact id

/-- The first thing is a bearer: a difference and its converse are two things, and differences
produce nothing. -/
theorem first_is_bearer {s : W.Thing} (hs : ∀ x, x ≠ s → W.Prior s x) : ∃ b, s = .inl b := by
  rcases s with b | ⟨i, ⟨x, y⟩, hne⟩
  · exact ⟨b, rfl⟩
  · exfalso
    have hxy : (Sum.inr ⟨i, (y, x), Ne.symm hne⟩ : W.Thing) ≠ .inr ⟨i, (x, y), hne⟩ := by
      intro h
      have h1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
      exact hne (congrArg (W.O i) (congrArg Prod.snd h1))
    obtain ⟨z, h2, -⟩ := Relation.TransGen.head'_iff.mp (hs _ hxy)
    exact h2

/-- **One bearer**, from the postulate. -/
theorem bearer_unique (h : W.SingleSubstrate) (a b : W.B) : a = b := by
  obtain ⟨s, hs, -⟩ := h
  exact Sum.inl.inj ((uncaused_eq hs (bearer_uncaused a)).trans
    (uncaused_eq hs (bearer_uncaused b)).symm)

/-- **(a) Recorded data only, from the postulate.** No quantity distinguishes two presentations with one
description. -/
theorem no_uncaused_difference (h : W.SingleSubstrate) (i : W.ι) {x y : W.X i}
    (hd : W.desc i x = W.desc i y) : W.O i x = W.O i y := by
  obtain ⟨s, hs, -⟩ := h
  by_contra hne
  obtain ⟨b, rfl⟩ := first_is_bearer hs
  have h1 := uncaused_eq hs (x := .inr ⟨i, (x, y), hne⟩) fun z hc => by
    cases z
    · exact hc hd
    · exact hc
  exact Sum.inr_ne_inl h1

/-- What the postulate amounts to, given the quantities and the descriptions. -/
theorem singleSubstrate_iff : W.SingleSubstrate ↔ (∃ b : W.B, ∀ a, a = b) ∧
    ∀ (i : W.ι) (x y : W.X i), W.desc i x = W.desc i y → W.O i x = W.O i y := by
  constructor
  · intro h
    obtain ⟨s, hs, -⟩ := id h
    obtain ⟨b, -⟩ := first_is_bearer hs
    exact ⟨⟨b, fun a => bearer_unique h a b⟩, fun i x y => no_uncaused_difference h i⟩
  · rintro ⟨⟨b, hb⟩, h⟩
    refine ⟨.inl b, ?_, fun s hs => ?_⟩
    · rintro (a | ⟨i, ⟨x, y⟩, hne⟩) hx
      · exact absurd (congrArg Sum.inl (hb a)) hx
      · exact Relation.TransGen.single fun hd => hne (h i x y hd)
    · obtain ⟨a, rfl⟩ := first_is_bearer hs
      rw [hb a]

end World

/-! ## The world of the carrier -/

section Carrier

variable {V C G : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [Group G] [MulAction G C]

/-- The regular histories. -/
abbrev RegHist (Reg : Set C) : Type := {l : List C // PolySeg Reg l}

/-- Two pairs of histories have one description when they differ by a common dilation of all increments,
which multiplies every configuration by `t²`: before any mark no scale is recorded. -/
def scaleSetoid (C : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] : Setoid (List C × List C) where
  r a b := ∃ t : ℝ, 0 < t ∧ b = (a.1.map (t ^ 2 • ·), a.2.map (t ^ 2 • ·))
  iseqv := by
    refine ⟨fun a => ⟨1, one_pos, by simp⟩, ?_, ?_⟩
    · rintro a b ⟨t, ht, rfl⟩
      refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
      have h : t⁻¹ ^ 2 * t ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
      simp only [List.map_map, Function.comp_def, smul_smul, h, one_smul, List.map_id']
    · rintro a b c ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩
      exact ⟨u * t, mul_pos hu ht, by
        simp only [List.map_map, Function.comp_def, smul_smul, mul_pow]⟩

/-- The quantities of the carrier: the ratios of the comparison, the response to a variation, the
response accumulated along a history, and the ratios of accumulated responses. Descriptions, before any mark: a pair of increments up to
the sense of each and a common dilation; a state and a variation up to relabelling; a history by its ends
and the distinctions it traverses; a pair of histories up to a common dilation. -/
noncomputable def carrierWorld (B : Type) (G : Type) [Group G] [MulAction G C] (F : V → ℝ) (𝓔 : C → C →L[ℝ] ℝ)
    (Reg : Set C) : World where
  B := B
  ι := Fin 4
  X := ![V × V, C × C, RegHist Reg, RegHist Reg × RegHist Reg]
  D := ![Quotient (pairSetoid V), MulAction.orbitRel.Quotient G (C × C), HistDesc C,
    Quotient (scaleSetoid C)]
  desc := fun i => match i with
    | 0 => fun p : V × V => Quotient.mk (pairSetoid V) p
    | 1 => fun p : C × C => Quotient.mk (MulAction.orbitRel G (C × C)) p
    | 2 => fun l : RegHist Reg => describe l.1
    | 3 => fun p : RegHist Reg × RegHist Reg => Quotient.mk (scaleSetoid C) (p.1.1, p.2.1)
  O := fun i => match i with
    | 0 => fun p : V × V => F p.1 / F p.2
    | 1 => fun p : C × C => 𝓔 p.1 p.2
    | 2 => fun l : RegHist Reg => polyInt 𝓔 l.1
    | 3 => fun p : RegHist Reg × RegHist Reg => polyInt 𝓔 p.1.1 / polyInt 𝓔 p.2.1

variable {B : Type} {F : V → ℝ} {𝓔 : C → C →L[ℝ] ℝ} {Reg : Set C}

theorem comparison_ratio (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (e f : ℤˣ) (t : ℝ)
    (ht : 0 < t) (v w : V) :
    F ((((e : ℤ) : ℝ) * t) • v) / F ((((f : ℤ) : ℝ) * t) • w) = F v / F w :=
  ((World.singleSubstrate_iff.mp h).2 (0 : Fin 4) ((v, w) : V × V)
    (((((e : ℤ) : ℝ) * t) • v, (((f : ℤ) : ℝ) * t) • w) : V × V)
    (Quotient.sound (s := pairSetoid V) ⟨e, f, t, ht, rfl⟩)).symm

/-- **Reversal parity**, from the postulate. -/
theorem comparison_even (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (v : V) : F (-v) = F v := by
  have key : ∀ v, F v ≠ 0 → F (-v) = F v := fun v hv => by
    have := comparison_ratio h (-1) 1 1 one_pos v v
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_one, neg_smul,
      one_smul] at this
    rw [div_self hv, div_eq_one_iff_eq hv] at this
    exact this
  by_cases hv : F v = 0
  · by_contra hne
    have h1 : F (-v) ≠ 0 := fun h0 => hne (h0.trans hv.symm)
    have := key (-v) h1
    rw [neg_neg] at this
    exact hne this.symm
  · exact key v hv

/-- **The ratio identity** `F(tv) F(w) = F(tw) F(v)`, from the postulate. -/
theorem comparison_dilation (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (t : ℝ) (ht : 0 < t)
    (v w : V) : F (t • v) * F w = F (t • w) * F v := by
  have hr : ∀ v w, F (t • v) / F (t • w) = F v / F w := fun v w => by
    simpa using comparison_ratio h 1 1 t ht v w
  have h0 : ∀ v, F v ≠ 0 → F (t • v) ≠ 0 := fun v hv h1 => by
    have := hr v v
    rw [h1, div_zero, div_self hv] at this
    exact zero_ne_one this
  by_cases hw : F w = 0
  · by_cases hv : F v = 0
    · rw [hw, hv, mul_zero, mul_zero]
    · have := hr w v
      rw [hw, zero_div, div_eq_zero_iff] at this
      rw [hw, this.resolve_right (h0 v hv), mul_zero, zero_mul]
  · have := hr v w
    rw [div_eq_div_iff (h0 w hw) hw] at this
    linarith

/-- **Relabelling naturality**, from the postulate. -/
theorem response_natural (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (g : G) (x k : C) :
    𝓔 (g • x) (g • k) = 𝓔 x k :=
  (World.singleSubstrate_iff.mp h).2 (1 : Fin 4) ((g • x, g • k) : C × C) ((x, k) : C × C)
    (Quotient.sound (s := MulAction.orbitRel G (C × C)) (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))

/-- **Closed returns have no circulation**, from the postulate. -/
theorem circulation_zero (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (l : List C)
    (hl : l.head? = l.getLast?) (hs : PolySeg Reg l) : polyInt 𝓔 l = 0 := by
  have h1 : polyInt 𝓔 l.reverse = polyInt 𝓔 l :=
    (World.singleSubstrate_iff.mp h).2 (2 : Fin 4)
      (⟨l.reverse, (polySeg_reverse Reg l).mpr hs⟩ : RegHist Reg) (⟨l, hs⟩ : RegHist Reg)
      (describe_reverse_closed hl)
  rw [polyInt_reverse] at h1
  linarith

theorem polySeg_smul (hcone : ∀ t : ℝ, 0 < t → ∀ x ∈ Reg, t • x ∈ Reg) {c : ℝ} (hc : 0 < c) :
    ∀ {l : List C}, PolySeg Reg l → PolySeg Reg (l.map (c • ·))
  | [], _ => trivial
  | [_], _ => trivial
  | p :: q :: l, h => ⟨by
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      have : a • c • p + b • c • q = c • (a • p + b • q) := by
        rw [smul_add, smul_comm a, smul_comm b]
      change a • c • p + b • c • q ∈ Reg
      rw [this]
      exact hcone c hc _ (h.1 ⟨a, b, ha, hb, hab, rfl⟩), polySeg_smul hcone hc h.2⟩

/-- **No scale in the accumulated response**, from the postulate. -/
theorem accumulated_dilation (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate)
    (hcone : ∀ t : ℝ, 0 < t → ∀ x ∈ Reg, t • x ∈ Reg) (t : ℝ) (ht : 0 < t) {l m : List C}
    (hl : PolySeg Reg l) (hm : PolySeg Reg m) (hne : polyInt 𝓔 m ≠ 0) :
    polyInt 𝓔 (l.map (t ^ 2 • ·)) =
      polyInt 𝓔 (m.map (t ^ 2 • ·)) / polyInt 𝓔 m * polyInt 𝓔 l := by
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  have key : ∀ {l : List C}, PolySeg Reg l → polyInt 𝓔 l / polyInt 𝓔 m =
      polyInt 𝓔 (l.map (t ^ 2 • ·)) / polyInt 𝓔 (m.map (t ^ 2 • ·)) := fun {l} hl =>
    (World.singleSubstrate_iff.mp h).2 (3 : Fin 4) ((⟨l, hl⟩, ⟨m, hm⟩) : RegHist Reg × RegHist Reg)
      ((⟨_, polySeg_smul hcone ht2 hl⟩, ⟨_, polySeg_smul hcone ht2 hm⟩) :
        RegHist Reg × RegHist Reg) (Quotient.sound (s := scaleSetoid C) ⟨t, ht, rfl⟩)
  have h0 : polyInt 𝓔 (m.map (t ^ 2 • ·)) ≠ 0 := by
    intro h1
    have := key hm
    rw [h1, div_zero, div_self hne] at this
    exact one_ne_zero this
  have := key hl
  field_simp at this ⊢
  linarith

/-- **Lemma «Reversal parity and the refinement character are derived»**: with `R_reg` (continuity, `F 0 = 0`, `F ≠ 0`)
the refinement character is a positive power. -/
theorem comparison_character {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℝ}
    (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (hc : Continuous F) (h0 : F 0 = 0)
    (hne : ∃ w, F w ≠ 0) :
    (∀ v, F (-v) = F v) ∧ ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 < t → ∀ v, F (t • v) = t ^ m * F v :=
  ⟨comparison_even h, refinement_character F hc h0 hne fun t ht v w => comparison_dilation h t ht v w⟩

/-- **The rotation response violates the postulate**: its circulation is a difference that no change
produces. -/
theorem rot_not_single {G : Type} [Group G] [MulAction G (ℝ × ℝ)] (F : V → ℝ) :
    ¬ (carrierWorld B G F rot Set.univ).SingleSubstrate := fun h => by
  have := circulation_zero h [(0, 0), (1, 0), (0, 1), (0, 0)] rfl (by simp [PolySeg])
  rw [rot_circulation] at this
  exact one_ne_zero this

/-- The response `G ↦ G · h` on the plane. -/
noncomputable def planeResp (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem planeResp_continuous : Continuous planeResp := by unfold planeResp; fun_prop

theorem planeResp_segInt (p q : ℝ × ℝ) : segInt planeResp p q =
    (q.1 ^ 2 + q.2 ^ 2) / 2 - (p.1 ^ 2 + p.2 ^ 2) / 2 := by
  have h : ∀ t : ℝ, planeResp (p + t • (q - p)) (q - p) =
      (p.1 * (q.1 - p.1) + p.2 * (q.2 - p.2)) + t * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
    intro t; simp [planeResp]; ring
  unfold segInt
  simp only [h]
  rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const]
  simp; ring

/-- Half the squared length, `0` on no configuration. -/
noncomputable def half : Option (ℝ × ℝ) → ℝ
  | none => 0
  | some p => (p.1 ^ 2 + p.2 ^ 2) / 2

theorem planeResp_polyInt : ∀ l : List (ℝ × ℝ), polyInt planeResp l =
    half l.getLast? - half l.head?
  | [] => by simp [polyInt]
  | [p] => by simp [polyInt]
  | p :: q :: l => by
    rw [polyInt, planeResp_segInt, planeResp_polyInt (q :: l), List.getLast?_cons_cons]
    simp only [List.head?_cons, half]; ring

/-- **The postulate is satisfiable with nonzero data**: the comparison `v²` and the response `G · h` on
the plane, relabelled by `x ↦ ±x`. -/
theorem plane_single (H : Subgroup ℤˣ) (Reg : Set (ℝ × ℝ)) :
    (carrierWorld Unit H (fun v : ℝ => v ^ 2) planeResp Reg).SingleSubstrate := by
  have sq : ∀ e : ℤˣ, ((e : ℤ) : ℝ) ^ 2 = 1 := fun e => by
    rcases Int.units_eq_one_or e with h | h <;> simp [h]
  refine World.singleSubstrate_iff.mpr ⟨⟨(), fun _ => rfl⟩, fun i => ?_⟩
  change Fin 4 at i
  fin_cases i
  · rintro ⟨v, w⟩ y hd
    obtain ⟨e, f, t, ht, rfl⟩ := Quotient.exact (s := pairSetoid ℝ) hd
    change v ^ 2 / w ^ 2 = (((e : ℤ) : ℝ) * t * v) ^ 2 / (((f : ℤ) : ℝ) * t * w) ^ 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq, sq, one_mul, mul_div_mul_left _ _ (by positivity)]
  · intro x y hd
    change (ℝ × ℝ) × (ℝ × ℝ) at x y
    obtain ⟨a, b⟩ := y
    have hd' : Quotient.mk (MulAction.orbitRel H ((ℝ × ℝ) × (ℝ × ℝ))) x =
      Quotient.mk (MulAction.orbitRel H ((ℝ × ℝ) × (ℝ × ℝ))) (a, b) := hd
    obtain ⟨e, rfl⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hd')
    obtain ⟨e, he⟩ := e
    change planeResp (e • a) (e • b) = planeResp a b
    clear he hd hd'
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [planeResp]
  · rintro ⟨l, hl⟩ ⟨m, hm⟩ hd
    change polyInt planeResp l = polyInt planeResp m
    have h1 : l.head? = m.head? := congrArg Prod.fst hd
    have h2 : l.getLast? = m.getLast? := congrArg (fun z => z.2.1) hd
    rw [planeResp_polyInt, planeResp_polyInt, h1, h2]
  · rintro ⟨⟨l, hl⟩, ⟨m, hm⟩⟩ ⟨⟨l', hl'⟩, ⟨m', hm'⟩⟩ hd
    obtain ⟨t, ht, he⟩ := Quotient.exact (s := scaleSetoid (ℝ × ℝ)) hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    change polyInt planeResp l / polyInt planeResp m =
      polyInt planeResp (l.map _) / polyInt planeResp (m.map _)
    have hs : ∀ l : List (ℝ × ℝ), polyInt planeResp (l.map (t ^ 2 • ·)) =
        (t ^ 2) ^ 2 * polyInt planeResp l := by
      intro l
      rw [planeResp_polyInt, planeResp_polyInt, List.getLast?_map, List.head?_map]
      cases l.getLast? <;> cases l.head? <;> simp [half] <;> ring
    rw [hs, hs, mul_div_mul_left _ _ (by positivity)]

end Carrier

end QEG.PaperI
