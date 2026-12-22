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

**One rule of description** (`Kind.OneDescription`), the same for every kind of presentation: a description
omits the way of presenting the same recorded distinctions and a common scale; what is read of a
quantity are the ratios of its values. `carrierWorld` applies it to the comparison, the response and the
accumulated response at the unmarked stage. From the postulate: parity (`comparison_even`), the ratio
identity (`comparison_dilation`), the independence of the pair response from its base
(`pair_response_base`, clause (d)), relabelling naturality (`response_natural`), the vanishing of closed
circulations (`circulation_zero`) and Lemma «Refinement dilation» (`response_dilation`).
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

/-! ## What a description omits

One rule for every kind of presentation: a description omits what no change has recorded, namely the
presentation of the same recorded distinctions in another way (`same`) and a common scale (`scaled`). The
value line of a quantity carries no unit, so what is read of it are the ratios of its values. -/

/-- A kind of presentations with a value, the presentations that record the same distinctions, and
the dilation of a presentation. -/
structure Kind where
  P : Type
  val : P → ℝ
  same : P → P → Prop
  scaled : ℝ → P → P → Prop

namespace Kind

/-- Two pairs have one description when one member is replaced by a presentation of the same recorded
distinctions, or both are dilated by a common factor. -/
inductive OneDescription (K : Kind) : K.P × K.P → K.P × K.P → Prop
  | same {a b : K.P} (c : K.P) : K.same a b → OneDescription K (a, c) (b, c)
  | scale {s : ℝ} {a a' b b' : K.P} : 0 < s → K.scaled s a a' → K.scaled s b b' →
      OneDescription K (a, b) (a', b')

end Kind

/-- The world of a family of kinds: the ratios of their values. -/
noncomputable def ratioWorld (B : Type) {ι : Type} (K : ι → Kind) : World where
  B := B
  ι := ι
  X i := (K i).P × (K i).P
  D i := Quot (K i).OneDescription
  desc i := Quot.mk _
  O i p := (K i).val p.1 / (K i).val p.2

section Rule

variable {B ι : Type} {K : ι → Kind}

theorem ratio_eq (h : (ratioWorld B K).SingleSubstrate) (i : ι) {p q : (K i).P × (K i).P}
    (hpq : (K i).OneDescription p q) : (K i).val p.1 / (K i).val p.2 = (K i).val q.1 / (K i).val q.2 :=
  World.no_uncaused_difference h i (x := p) (y := q) (Quot.sound hpq)

/-- Presentations of the same recorded distinctions have the same value. -/
theorem val_same (h : (ratioWorld B K).SingleSubstrate) (i : ι) {a b : (K i).P}
    (hab : (K i).same a b) : (K i).val b = (K i).val a := by
  have h1 := ratio_eq h i (.same a hab)
  have h2 := ratio_eq h i (.same b hab)
  by_cases ha : (K i).val a = 0
  · by_contra hb
    rw [ha] at hb h2
    simp only [zero_div, div_self hb] at h2
    exact zero_ne_one h2
  · simp only [div_self ha] at h1
    exact ((div_eq_one_iff_eq ha).mp h1.symm)

/-- A common dilation preserves ratios. -/
theorem val_scaled (h : (ratioWorld B K).SingleSubstrate) (i : ι) {s : ℝ} (hs : 0 < s)
    {a a' b b' : (K i).P} (ha : (K i).scaled s a a') (hb : (K i).scaled s b b') :
    (K i).val a' * (K i).val b = (K i).val b' * (K i).val a := by
  have h0 : ∀ {c c' : (K i).P}, (K i).scaled s c c' → (K i).val c ≠ 0 → (K i).val c' ≠ 0 := by
    intro c c' hc hne h1
    have := ratio_eq h i (.scale hs hc hc)
    simp only [h1, div_zero, div_self hne] at this
    exact one_ne_zero this
  by_cases h1 : (K i).val b = 0
  · by_cases h2 : (K i).val a = 0
    · rw [h1, h2, mul_zero, mul_zero]
    · have := ratio_eq h i (.scale hs hb ha)
      simp only [h1, zero_div] at this
      rw [h1, (div_eq_zero_iff.mp this.symm).resolve_right (h0 ha h2), mul_zero, zero_mul]
  · have := ratio_eq h i (.scale hs ha hb)
    simp only at this
    rw [div_eq_div_iff h1 (h0 hb h1)] at this
    linarith

/-- The postulate holds when the values obey the rule. -/
theorem ratioWorld_single (hsame : ∀ i a b, (K i).same a b → (K i).val b = (K i).val a)
    (c : ι → ℝ → ℝ) (hc : ∀ i s, 0 < s → c i s ≠ 0)
    (hscale : ∀ i s a b, 0 < s → (K i).scaled s a b → (K i).val b = c i s * (K i).val a) :
    (ratioWorld Unit K).SingleSubstrate := by
  refine World.singleSubstrate_iff.mpr ⟨⟨(), fun _ => rfl⟩, fun i p q hd => ?_⟩
  refine congrArg (Quot.lift (fun p : (K i).P × (K i).P => (K i).val p.1 / (K i).val p.2) ?_) hd
  rintro _ _ (⟨d, hab⟩ | ⟨hs, ha, hb⟩)
  · simp only [hsame i _ _ hab]
  · simp only [hscale i _ _ _ hs ha, hscale i _ _ _ hs hb, mul_div_mul_left _ _ (hc i _ hs)]

end Rule

/-! ## The world of the carrier -/

section Carrier

variable {V C G : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [Group G] [MulAction G C]

/-- Increments with the comparison: the two senses of an increment record the same distinction. -/
def incrementKind (F : V → ℝ) : Kind where
  P := V
  val := F
  same v w := w = -v
  scaled t v w := w = t • v

/-- The response to a pair of changes `u`, `v` made on a base increment `z`. What is recorded are the two
changes; a variation with the base would be a third one (Prop. «Consequences», (d); proof of Theorem
«Quadratic comparison», first step). -/
def pairKind (F : V → ℝ) : Kind where
  P := V × V × V
  val p := F (p.1 + p.2.1 + p.2.2) - F (p.1 + p.2.1) - F (p.1 + p.2.2) + F p.1
  same p q := q.2 = p.2
  scaled t p q := q = (t • p.1, t • p.2.1, t • p.2.2)

/-- A state and a variation with the response: relabelled presentations record the same distinctions;
a dilation multiplies every comparison value, hence the configuration, by a common factor. -/
def responseKind (G : Type) [Group G] [MulAction G C] (𝓔 : C → C →L[ℝ] ℝ) : Kind where
  P := C × C
  val p := 𝓔 p.1 p.2
  same p q := ∃ g : G, q = (g • p.1, g • p.2)
  scaled s p q := q = (s • p.1, s • p.2)

/-- Regular histories with the accumulated response: histories with the same ends and the same
traversed distinctions record the same distinctions. -/
noncomputable def historyKind (𝓔 : C → C →L[ℝ] ℝ) (Reg : Set C) : Kind where
  P := {l : List C // PolySeg Reg l}
  val l := polyInt 𝓔 l.1
  same l m := describe l.1 = describe m.1
  scaled s l m := m.1 = l.1.map (s • ·)

/-- The kinds of the carrier: comparison, response, accumulated response, pair response. -/
noncomputable def carrierKind (G : Type) [Group G] [MulAction G C] (F : V → ℝ) (𝓔 : C → C →L[ℝ] ℝ)
    (Reg : Set C) : Fin 4 → Kind
  | 0 => incrementKind F
  | 1 => responseKind G 𝓔
  | 2 => historyKind 𝓔 Reg
  | 3 => pairKind F

/-- The world of the carrier at the unmarked stage. -/
noncomputable abbrev carrierWorld (B : Type) (G : Type) [Group G] [MulAction G C] (F : V → ℝ)
    (𝓔 : C → C →L[ℝ] ℝ) (Reg : Set C) : World := ratioWorld B (carrierKind G F 𝓔 Reg)

variable {B : Type} {F : V → ℝ} {𝓔 : C → C →L[ℝ] ℝ} {Reg : Set C}

/-- **Reversal parity**, from the postulate. -/
theorem comparison_even (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (v : V) : F (-v) = F v :=
  val_same h 0 (a := (v : V)) (b := (-v : V)) rfl

/-- **The ratio identity** `F(tv) F(w) = F(tw) F(v)`, from the postulate. -/
theorem comparison_dilation (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (t : ℝ) (ht : 0 < t)
    (v w : V) : F (t • v) * F w = F (t • w) * F v :=
  val_scaled h 0 ht (a := (v : V)) (a' := (t • v : V)) (b := (w : V)) (b' := (t • w : V)) rfl rfl

/-- **Clause (d)**, from the postulate: the pair response does not vary with its base. -/
theorem pair_response_base (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (z z' u v : V) :
    F (z' + u + v) - F (z' + u) - F (z' + v) + F z' = F (z + u + v) - F (z + u) - F (z + v) + F z :=
  val_same h 3 (a := ((z, u, v) : V × V × V)) (b := ((z', u, v) : V × V × V)) rfl

/-- **Relabelling naturality**, from the postulate. -/
theorem response_natural (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (g : G) (x k : C) :
    𝓔 (g • x) (g • k) = 𝓔 x k :=
  val_same h 1 (a := ((x, k) : C × C)) (b := ((g • x, g • k) : C × C)) ⟨g, rfl⟩

/-- **Closed returns have no circulation**, from the postulate. -/
theorem circulation_zero (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (l : List C)
    (hl : l.head? = l.getLast?) (hs : PolySeg Reg l) : polyInt 𝓔 l = 0 := by
  have h1 : polyInt 𝓔 l.reverse = polyInt 𝓔 l :=
    val_same h 2 (a := (⟨l, hs⟩ : {l : List C // PolySeg Reg l}))
      (b := (⟨l.reverse, (polySeg_reverse Reg l).mpr hs⟩ : {l : List C // PolySeg Reg l}))
      (describe_reverse_closed hl).symm
  rw [polyInt_reverse] at h1
  linarith

/-- **Lemma «Refinement dilation of carrier states»**, from the postulate: a common dilation multiplies
the response by one positive factor. -/
theorem response_dilation (h : (carrierWorld B G F 𝓔 Reg).SingleSubstrate) (s : ℝ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ x k : C, 𝓔 (s • x) (s • k) = c * 𝓔 x k := by
  by_cases h0 : ∃ x k, 𝓔 x k ≠ 0
  · obtain ⟨x₀, k₀, hne⟩ := h0
    set χ : ℝ → ℝ := fun t => 𝓔 (t • x₀) (t • k₀) / 𝓔 x₀ k₀ with hχ
    have key : ∀ t : ℝ, 0 < t → ∀ x k : C, 𝓔 (t • x) (t • k) = χ t * 𝓔 x k := by
      intro t ht x k
      have h1 : 𝓔 (t • x) (t • k) * 𝓔 x₀ k₀ = 𝓔 (t • x₀) (t • k₀) * 𝓔 x k :=
        val_scaled h 1 ht (a := ((x, k) : C × C)) (a' := ((t • x, t • k) : C × C))
          (b := ((x₀, k₀) : C × C)) (b' := ((t • x₀, t • k₀) : C × C)) rfl rfl
      rw [hχ]; field_simp; linarith
    have hinv : ∀ t : ℝ, 0 < t → χ t ≠ 0 := by
      intro t ht h1
      have h2 := key t ht (t⁻¹ • x₀) (t⁻¹ • k₀)
      rw [h1, zero_mul, smul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, one_smul] at h2
      exact hne h2
    refine ⟨χ s, ?_, key s hs⟩
    have hr := Real.sqrt_pos.mpr hs
    have h1 := key (√s) hr (√s • x₀) (√s • k₀)
    rw [key (√s) hr x₀ k₀, smul_smul, smul_smul, Real.mul_self_sqrt hs.le, key s hs x₀ k₀,
      ← mul_assoc] at h1
    rw [mul_right_cancel₀ hne h1]
    exact mul_self_pos.mpr (hinv _ hr)
  · push Not at h0
    exact ⟨1, one_pos, fun x k => by rw [h0, h0, mul_zero]⟩

/-- **Lemma «Reversal parity and the refinement character are derived»**: with `R_reg` (continuity,
`F 0 = 0`, `F ≠ 0`) the refinement character is a positive power. -/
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
  refine ratioWorld_single ?_ (fun _ s => s ^ 2) (fun _ s hs => pow_ne_zero 2 hs.ne') ?_
  · intro i
    fin_cases i
    · rintro (a : ℝ) (b : ℝ) (rfl : b = -a)
      exact neg_sq a
    · rintro (a : (ℝ × ℝ) × (ℝ × ℝ)) b ⟨⟨e, he⟩, rfl⟩
      change planeResp (e • a.1) (e • a.2) = planeResp a.1 a.2
      clear he
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp [planeResp]
    · rintro ⟨l, hl⟩ ⟨m, hm⟩ hd
      change polyInt planeResp m = polyInt planeResp l
      have hd' : describe l = describe m := hd
      have h1 : l.head? = m.head? := congrArg Prod.fst hd'
      have h2 : l.getLast? = m.getLast? := congrArg (fun z => z.2.1) hd'
      rw [planeResp_polyInt, planeResp_polyInt, h1, h2]
    · rintro ⟨z, u, v⟩ ⟨z', u', v'⟩ (h : (u', v') = (u, v))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      change (z' + u' + v') ^ 2 - (z' + u') ^ 2 - (z' + v') ^ 2 + z' ^ 2 =
        (z + u' + v') ^ 2 - (z + u') ^ 2 - (z + v') ^ 2 + z ^ 2
      ring
  · intro i s
    fin_cases i
    · rintro (a : ℝ) (b : ℝ) _ (rfl : b = s • a)
      exact mul_pow s a 2
    · rintro (a : (ℝ × ℝ) × (ℝ × ℝ)) b _ (rfl : b = (s • a.1, s • a.2))
      change planeResp (s • a.1) (s • a.2) = s ^ 2 * planeResp a.1 a.2
      simp [planeResp]; ring
    · rintro ⟨l, hl⟩ ⟨m, hm⟩ _ (rfl : m = l.map (s • ·))
      change polyInt planeResp (l.map (s • ·)) = s ^ 2 * polyInt planeResp l
      rw [planeResp_polyInt, planeResp_polyInt, List.getLast?_map, List.head?_map]
      cases l.getLast? <;> cases l.head? <;> simp [half] <;> ring
    · rintro ⟨z, u, v⟩ b _ (rfl : b = (s • z, s • u, s • v))
      change (s * z + s * u + s * v) ^ 2 - (s * z + s * u) ^ 2 - (s * z + s * v) ^ 2 + (s * z) ^ 2 =
        s ^ 2 * ((z + u + v) ^ 2 - (z + u) ^ 2 - (z + v) ^ 2 + z ^ 2)
      ring

end Carrier

end QEG.PaperI
