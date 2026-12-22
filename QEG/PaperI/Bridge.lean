module

public import QEG.PaperI.Quotient
public import QEG.PaperI.Persistence

/-!
# Paper I: the bridge from the principle to the later stages

General facts on physical scalars and on closed histories, for the model `Carrier` of `QEG.PaperI.Principle`:

* reversal and the common dilations are automorphisms of every stage of the symmetries
  (`reversal_mem`, `dilation_mem`);
* **no dimensional ruler**: a physical scalar on which the dilation `c` acts by `c^p`, `p ≠ 0`,
  vanishes (`ruler_free`);
* **a recorded scalar on a unit-free value line** is fixed by the automorphisms up to a positive
  change of unit (`UnitFree`); for the comparison of increments this gives the reversal parity and
  the ratio identity `F(tv) F(w) = F(tw) F(v)` for every real `t > 0`
  (`unitFree_even`, `unitFree_ratio_rat`, `unitFree_ratio`), hence the refinement character
  `F(tv) = t^m F(v)`, `m > 0` (`carrier_refinement_character`);
* **recorded data only** for closed histories: an output of a closed history that factors through
  its recorded distinctions is unchanged by reversal (`history_record_reversal`); for the
  circulation of the response, which reversal negates, this gives `Ω = 0`
  (`carrier_circulation_zero`), the hypothesis of the history action and of reciprocity.

`UnitFree` and the factorization `hrec` are hypotheses here. For the comparison and the response of a
`CarrierModel` the corresponding statements are proved from the postulate in `FirstCause.lean`.
-/

@[expose] public section

namespace QEG.PaperI

open QEG QEG.Readings

namespace Carrier

variable (Car : Carrier)

/-- The stage of the symmetries after `n` changes. -/
def symStage (n : ℕ) : Stage Car.Sym := stageOf Car.Sym (Car.symRecord n)

/-- **Reversal is an automorphism of every stage.** -/
theorem reversal_mem (n : ℕ) : Car.reversal ∈ (Car.symStage n).Aut :=
  MulAction.mem_stabilizer_iff.mpr (Car.reversal_fixes n)

/-- **Every common dilation is an automorphism of every stage.** -/
theorem dilation_mem (n : ℕ) (c : ℚˣ) : Car.dilation c ∈ (Car.symStage n).Aut :=
  MulAction.mem_stabilizer_iff.mpr (Car.dilation_fixes n c)

/-- **No dimensional ruler.** If the dilation by `c` acts on a line of physical scalars by
`c^p` with `p ≠ 0`, a physical scalar vanishes. -/
theorem ruler_free {X : Type*} [MulAction Car.Sym X] (n : ℕ) (val : X → ℝ) (p : ℤ) (hp : p ≠ 0)
    (hact : ∀ (c : ℚˣ) x, val (Car.dilation c • x) = ((c : ℚ) : ℝ) ^ p * val x)
    {x : X} (hx : Physical (Car.symStage n) x) : val x = 0 := by
  have h := hact (Units.mk0 (2 : ℚ) two_ne_zero) x
  rw [hx _ (Car.dilation_mem n _)] at h
  have h2 : ((((Units.mk0 (2 : ℚ) two_ne_zero) : ℚ) : ℝ)) = 2 := by simp
  rw [h2] at h
  have hne : (2 : ℝ) ^ p ≠ 1 := by
    intro h1
    have := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)) (h1.trans (zpow_zero 2).symm)
    exact hp this
  have : ((2 : ℝ) ^ p - 1) * val x = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- An action of the symmetries on increments: reversal acts by `−1`, the dilation by `c`. -/
class IncrementAction (V : Type*) [AddCommGroup V] [Module ℝ V] [MulAction Car.Sym V] : Prop where
  rev : ∀ v : V, Car.reversal • v = -v
  dil : ∀ (c : ℚˣ) (v : V), Car.dilation c • v = ((c : ℚ) : ℝ) • v

/-- **A recorded scalar on a unit-free value line.** Automorphisms of the complete data preserve
recorded data, and the value line carries no unit: an automorphism changes the values at most by
a common positive change of unit. -/
def UnitFree {X : Type*} [MulAction Car.Sym X] (n : ℕ) (F : X → ℝ) : Prop :=
  ∀ s ∈ (Car.symStage n).Aut, ∃ u : ℝ, 0 < u ∧ ∀ x, F (s • x) = u * F x

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction Car.Sym V]
  [Car.IncrementAction V]

/-- **Reversal parity.** -/
theorem unitFree_even {n : ℕ} {F : V → ℝ} (hF : Car.UnitFree n F) (v : V) : F (-v) = F v := by
  obtain ⟨u, hu, hFu⟩ := hF _ (Car.reversal_mem n)
  have h1 := hFu v
  have h2 := hFu (-v)
  rw [IncrementAction.rev] at h1 h2
  rw [neg_neg] at h2
  -- `F(-v) = u F v` and `F v = u F(-v)`, so `F v = u² F v`
  by_cases hv : F v = 0
  · rw [h1, hv, mul_zero]
  · have : u * u = 1 := by
      have : F v = u * u * F v := by rw [mul_assoc, ← h1, h2]
      exact (mul_eq_right₀ hv).mp this.symm
    have hu1 : u = 1 := by nlinarith
    rw [h1, hu1, one_mul]

/-- **The ratio identity at rational factors.** -/
theorem unitFree_ratio_rat {n : ℕ} {F : V → ℝ} (hF : Car.UnitFree n F) (q : ℚ) (hq : 0 < q)
    (v w : V) : F ((q : ℝ) • v) * F w = F ((q : ℝ) • w) * F v := by
  obtain ⟨u, -, hFu⟩ := hF _ (Car.dilation_mem n (Units.mk0 q hq.ne'))
  have hv := hFu v
  have hw := hFu w
  rw [IncrementAction.dil] at hv hw
  simp only [Units.val_mk0] at hv hw
  rw [hv, hw]; ring

/-- **The ratio identity at every real factor**: from rational factors by evenness and continuity
(the rationals are dense). -/
theorem unitFree_ratio {n : ℕ} {F : V → ℝ} (hF : Car.UnitFree n F) (hc : Continuous F)
    (h0 : F 0 = 0) (t : ℝ) (v w : V) : F (t • v) * F w = F (t • w) * F v := by
  set g : ℝ → ℝ := fun t => F (t • v) * F w - F (t • w) * F v
  have hg : Continuous g := by
    simp only [g]
    exact ((hc.comp (continuous_id.smul continuous_const)).mul continuous_const).sub
      ((hc.comp (continuous_id.smul continuous_const)).mul continuous_const)
  have hrat : ∀ q : ℚ, g q = 0 := by
    intro q
    simp only [g]
    rcases lt_trichotomy q 0 with hq | hq | hq
    · have hq' : 0 < -q := neg_pos.mpr hq
      have := Car.unitFree_ratio_rat hF (-q) hq' v w
      push_cast at this
      rw [neg_smul, neg_smul, Car.unitFree_even hF, Car.unitFree_even hF] at this
      linarith
    · subst hq; simp [h0]
    · have := Car.unitFree_ratio_rat hF q hq v w; linarith
  have hzero : g = fun _ => 0 :=
    Continuous.ext_on Rat.denseRange_cast hg continuous_const (by rintro _ ⟨q, rfl⟩; exact hrat q)
  have := congrFun hzero t
  simp only [g] at this
  linarith

/-- **Lemma «Reversal parity and the refinement character are derived», from the carrier.**
For a continuous comparison on increments which is a recorded scalar on a unit-free value line,
`F(−v) = F(v)` and `F(tv) = t^m F(v)` with `m > 0`. -/
theorem carrier_refinement_character {n : ℕ} {F : V → ℝ} (hF : Car.UnitFree n F)
    (hc : Continuous F) (h0 : F 0 = 0) (hne : ∃ w, F w ≠ 0) :
    (∀ v, F (-v) = F v) ∧ ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 < t → ∀ v, F (t • v) = t ^ m * F v :=
  ⟨Car.unitFree_even hF, refinement_character F hc h0 hne
    (fun t _ v w => Car.unitFree_ratio hF hc h0 t v w)⟩

end Carrier

/-! ## Closed histories -/

/-- **A closed history and its reversal record the same distinctions.** -/
theorem loop_record_reversal {P : Type*} (a b c : P) :
    (↑(Carrier.histDist [a, c, b, a]) : Multiset (Sym2 P)) = ↑(Carrier.histDist [a, b, c, a]) := by
  have := Carrier.history_reverse_distinctions [a, b, c, a]
  simpa using Multiset.coe_eq_coe.mpr this

/-- **Recorded data only, for closed histories.** An output of closed triangular histories that
factors through their recorded distinctions is unchanged by reversal. -/
theorem history_record_reversal {P Y : Type*} (O : P × P × P → Y)
    (hrec : ∃ f : Multiset (Sym2 P) → Y, ∀ a b c, O (a, b, c) = f ↑(Carrier.histDist [a, b, c, a]))
    (a b c : P) : O (a, c, b) = O (a, b, c) := by
  obtain ⟨f, hf⟩ := hrec
  rw [hf, hf, loop_record_reversal]

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **The circulation of a closed history vanishes.** The circulation of the response around a
closed triangular history is an output of the history; it depends only on the recorded
distinctions (recorded data only), which reversal does not change, while reversal negates it. -/
theorem carrier_circulation_zero (𝓔 : C → C →L[ℝ] ℝ)
    (hrec : ∃ f : Multiset (Sym2 C) → ℝ, ∀ a b c,
      triCirc 𝓔 (a, b, c) = f ↑(Carrier.histDist [a, b, c, a])) (a b c : C) :
    triCirc 𝓔 (a, b, c) = 0 := by
  have h1 := history_record_reversal (triCirc 𝓔) hrec a b c
  have h2 := triCirc_rev 𝓔 (a, b, c)
  simp only [triRev, Equiv.coe_fn_mk] at h2
  linarith

/-- **The circulation of a closed history in a region vanishes.** Local form of
`carrier_circulation_zero`: the circulation of every closed triangular history with vertices in
`S` is an output of the history (a function of its recorded distinctions), so it vanishes there. -/
theorem carrier_circulation_zero_on (𝓔 : C → C →L[ℝ] ℝ) (S : Set C)
    (hrec : ∃ f : Multiset (Sym2 C) → ℝ, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      triCirc 𝓔 (a, b, c) = f ↑(Carrier.histDist [a, b, c, a]))
    {a b c : C} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    triCirc 𝓔 (a, b, c) = 0 := by
  obtain ⟨f, hf⟩ := hrec
  have h1 : triCirc 𝓔 (a, c, b) = triCirc 𝓔 (a, b, c) := by
    rw [hf a ha c hc b hb, hf a ha b hb c hc, loop_record_reversal]
  have h2 := triCirc_rev 𝓔 (a, b, c)
  simp only [triRev, Equiv.coe_fn_mk] at h2
  linarith

/-! ## Polygonal histories -/

/-- The response accumulated along a polygonal history (the list of its successive
configurations). -/
noncomputable def polyInt (𝓔 : C → C →L[ℝ] ℝ) : List C → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: l => segInt 𝓔 p q + polyInt 𝓔 (q :: l)

/-- Every edge of a polygonal history lies in `S`. -/
def PolySeg (S : Set C) : List C → Prop
  | [] => True
  | [_] => True
  | p :: q :: l => segment ℝ p q ⊆ S ∧ PolySeg S (q :: l)

theorem polyInt_zero (l : List C) : polyInt (fun _ => (0 : C →L[ℝ] ℝ)) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [polyInt, ih, add_zero]; simp [segInt]

theorem polyInt_append_pair (𝓔 : C → C →L[ℝ] ℝ) (l : List C) (p q : C) :
    polyInt 𝓔 (l ++ [p, q]) = polyInt 𝓔 (l ++ [p]) + segInt 𝓔 p q := by
  induction l with
  | nil => simp [polyInt]
  | cons a l ih =>
    cases l with
    | nil => simp [polyInt]
    | cons b l => simp only [List.cons_append] at ih ⊢; simp only [polyInt, ih]; ring

theorem polySeg_append_pair (S : Set C) (l : List C) (p q : C) :
    PolySeg S (l ++ [p, q]) ↔ PolySeg S (l ++ [p]) ∧ segment ℝ p q ⊆ S := by
  induction l with
  | nil => simp [PolySeg]
  | cons a l ih =>
    cases l with
    | nil => simp [PolySeg]
    | cons b l => simp only [List.cons_append] at ih ⊢; simp only [PolySeg, ih, and_assoc]

theorem polyInt_reverse (𝓔 : C → C →L[ℝ] ℝ) (l : List C) :
    polyInt 𝓔 l.reverse = -polyInt 𝓔 l := by
  induction l with
  | nil => simp [polyInt]
  | cons a l ih =>
    cases l with
    | nil => simp [polyInt]
    | cons b rest =>
      rw [show (a :: b :: rest).reverse = rest.reverse ++ [b, a] by simp, polyInt_append_pair,
        show rest.reverse ++ [b] = (b :: rest).reverse by simp, ih, segInt_reverse]
      simp only [polyInt]; ring

theorem polySeg_reverse (S : Set C) (l : List C) : PolySeg S l.reverse ↔ PolySeg S l := by
  induction l with
  | nil => simp [PolySeg]
  | cons a l ih =>
    cases l with
    | nil => simp [PolySeg]
    | cons b rest =>
      rw [show (a :: b :: rest).reverse = rest.reverse ++ [b, a] by simp, polySeg_append_pair,
        show rest.reverse ++ [b] = (b :: rest).reverse by simp, ih, segment_symm]
      simp only [PolySeg]; tauto

theorem polyInt_triangle (𝓔 : C → C →L[ℝ] ℝ) (a b c : C) :
    polyInt 𝓔 [a, b, c, a] = triCirc 𝓔 (a, b, c) := by
  simp [polyInt, triCirc]; ring

/-- **The circulation of a regular closed polygonal history vanishes** (equation
`qegclosedreturncirculation`): the circulation is a function of the recorded distinctions, which
reversal leaves unchanged, and it is odd under reversal. -/
theorem poly_circulation_zero (𝓔 : C → C →L[ℝ] ℝ) (S : Set C)
    (hrec : ∃ f : Multiset (Sym2 C) → ℝ, ∀ l : List C, l.head? = l.getLast? → PolySeg S l →
      polyInt 𝓔 l = f ↑(Carrier.histDist l))
    {l : List C} (hcl : l.head? = l.getLast?) (hs : PolySeg S l) : polyInt 𝓔 l = 0 := by
  obtain ⟨f, hf⟩ := hrec
  have hcl' : l.reverse.head? = l.reverse.getLast? := by
    rw [List.head?_reverse, List.getLast?_reverse, hcl]
  have hrev := hf l.reverse hcl' ((polySeg_reverse S l).mpr hs)
  have h1 := hf l hcl hs
  rw [polyInt_reverse,
    show (↑(Carrier.histDist l.reverse) : Multiset (Sym2 C)) = ↑(Carrier.histDist l) from
      Multiset.coe_eq_coe.mpr (Carrier.history_reverse_distinctions l), ← h1] at hrev
  linarith

/-- The triangular form of the recorded circulation, from the polygonal one. -/
theorem triangle_recorded (𝓔 : C → C →L[ℝ] ℝ) (S : Set C)
    (hrec : ∃ f : Multiset (Sym2 C) → ℝ, ∀ l : List C, l.head? = l.getLast? → PolySeg S l →
      polyInt 𝓔 l = f ↑(Carrier.histDist l)) :
    ∃ f : Multiset (Sym2 C) → ℝ, ∀ a b c, segment ℝ a b ⊆ S → segment ℝ b c ⊆ S →
      segment ℝ c a ⊆ S → triCirc 𝓔 (a, b, c) = f ↑(Carrier.histDist [a, b, c, a]) := by
  obtain ⟨f, hf⟩ := hrec
  exact ⟨f, fun a b c h1 h2 h3 => by
    rw [← polyInt_triangle]; exact hf _ rfl ⟨h1, h2, h3, trivial⟩⟩

/-- **The circulation of a regular closed triangular history vanishes** (segments in `S`). -/
theorem carrier_circulation_zero_seg (𝓔 : C → C →L[ℝ] ℝ) (S : Set C)
    (hrec : ∃ f : Multiset (Sym2 C) → ℝ, ∀ a b c, segment ℝ a b ⊆ S → segment ℝ b c ⊆ S →
      segment ℝ c a ⊆ S → triCirc 𝓔 (a, b, c) = f ↑(Carrier.histDist [a, b, c, a]))
    {a b c : C} (h1 : segment ℝ a b ⊆ S) (h2 : segment ℝ b c ⊆ S) (h3 : segment ℝ c a ⊆ S) :
    triCirc 𝓔 (a, b, c) = 0 := by
  obtain ⟨f, hf⟩ := hrec
  have h1' : triCirc 𝓔 (a, c, b) = triCirc 𝓔 (a, b, c) := by
    rw [hf a c b (by rwa [segment_symm]) (by rwa [segment_symm]) (by rwa [segment_symm]),
      hf a b c h1 h2 h3, loop_record_reversal]
  have h2' := triCirc_rev 𝓔 (a, b, c)
  simp only [triRev, Equiv.coe_fn_mk] at h2'
  linarith

/-! ## Flatness, dilations of the action, the sign of the return -/

namespace Carrier

variable (Car : Carrier)

/-- **The unmarked stationary carrier has zero scalar curvature, from the carrier.** The scalar
curvature of the unmarked stationary state is generated from its complete data (physical); the
dilation by `c` acts on curvature scalars by `c⁻²`; no dimensional ruler. -/
theorem carrier_scalar_curvature_zero {X : Type*} [MulAction Car.Sym X] (n : ℕ) (R : X → ℝ)
    (hact : ∀ (c : ℚˣ) x, R (Car.dilation c • x) = ((c : ℚ) : ℝ) ^ (-2 : ℤ) * R x)
    {Gbar : X} (hG : Physical (Car.symStage n) Gbar) : R Gbar = 0 :=
  Car.ruler_free n R (-2) (by norm_num) hact hG

/-- A positive rational is dense in the positive reals: a continuous function on `(0, ∞)` vanishing
at the positive rationals vanishes. -/
theorem zero_of_rat_pos {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0))
    (hq : ∀ q : ℚ, 0 < q → g q = 0) (t : ℝ) (ht : 0 < t) : g t = 0 := by
  by_contra hne
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ∩ {x | g x ≠ 0}) := by
    have := hg.isOpen_inter_preimage isOpen_Ioi (isOpen_compl_singleton (x := (0 : ℝ)))
    simpa [Set.preimage, Set.inter_comm] using this
  obtain ⟨q, hqmem⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨t, ht, hne⟩
  exact hqmem.2 (hq q (by have h := hqmem.1; rw [Set.mem_Ioi] at h; exact_mod_cast h))

/-- **Lemma «Refinement dilation of carrier states», the action, from the carrier.** If the
dilation by a rational `c` acts on carrier states by `σ_c`, the action increment is a recorded
scalar on a unit-free value line, and `t ↦ ΔS(σ_t x)` is continuous on `(0, ∞)`, then
`ΔS(σ_t x) = t^p ΔS(x)`. -/
theorem carrier_action_power {X : Type*} [MulAction Car.Sym X] (n : ℕ) (σ : ℝ → X → X)
    (hσ : ∀ s t x, σ (s * t) x = σ s (σ t x)) (hσ1 : ∀ x, σ 1 x = x)
    (hdil : ∀ (c : ℚˣ) x, Car.dilation c • x = σ ((c : ℚ) : ℝ) x) (ΔS : X → ℝ)
    (hF : Car.UnitFree n ΔS) (hcont : ∀ x, ContinuousOn (fun t => ΔS (σ t x)) (Set.Ioi 0))
    {x₀ : X} (hx₀ : ΔS x₀ ≠ 0) :
    ∃ p : ℝ, ∀ t, 0 < t → ∀ x, ΔS (σ t x) = t ^ p * ΔS x := by
  -- the ratio identity at positive rationals, then at positive reals
  have hrat : ∀ q : ℚ, 0 < q → ∀ x, ΔS (σ q x) * ΔS x₀ = ΔS (σ q x₀) * ΔS x := by
    intro q hq x
    obtain ⟨u, -, hu⟩ := hF _ (Car.dilation_mem n (Units.mk0 q hq.ne'))
    have h1 := hu x
    have h2 := hu x₀
    rw [hdil] at h1 h2
    simp only [Units.val_mk0] at h1 h2
    rw [h1, h2]; ring
  have hreal : ∀ t, 0 < t → ∀ x, ΔS (σ t x) * ΔS x₀ = ΔS (σ t x₀) * ΔS x := by
    intro t ht x
    have := zero_of_rat_pos (g := fun t => ΔS (σ t x) * ΔS x₀ - ΔS (σ t x₀) * ΔS x)
      (((hcont x).mul continuousOn_const).sub ((hcont x₀).mul continuousOn_const))
      (fun q hq => by have := hrat q hq x; linarith) t ht
    linarith
  refine action_dilation_power σ hσ hσ1 ΔS (fun t => ΔS (σ t x₀) / ΔS x₀) (fun t ht x => ?_)
    ((hcont x₀).div_const _) hx₀
  field_simp
  linarith [hreal t ht x]

end Carrier

/-- **The sign of the return on a mode block, and its nontriviality, derived.** On the mode block
of a transverse covector `ξ` the normal form is `M = a`, `K = −c(ξ)`; the generator `q` of the
return lies in the real division algebra of the commutant (`ℍ`); every returned orbit solves the
pole equation, `a q² − c = 0`; the return preserves the recorded inertia. If `c(ξ) ≠ 0` then the
return is not trivial (a trivial return would give `c = 0`), and `c(ξ)/a = −‖q‖² < 0`. -/
theorem return_sign {W : Type*} [AddCommGroup W] [Module ℝ W] (M : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hM : M ≠ 0) (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (q : Quaternion ℝ)
    (hpole : (a : Quaternion ℝ) * (q * q) - (c : Quaternion ℝ) = 0)
    (hinv : ∀ s : ℝ, ∀ lam : ℝ, 0 < lam → NormedSpace.exp (s • q) = (lam : Quaternion ℝ) →
      ∀ v w, M (lam • v) (lam • w) = M v w) :
    q ≠ 0 ∧ c / a < 0 := by
  have hq : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, mul_zero, zero_sub, neg_eq_zero] at hpole
    exact hc (Quaternion.coe_injective (hpole.trans Quaternion.coe_zero.symm))
  obtain ⟨-, hpos, hsq⟩ := persistence_return M hM q hinv hq
  rw [hsq, ← Quaternion.coe_mul, ← Quaternion.coe_sub] at hpole
  have hre' : a * (-(‖q‖ ^ 2)) - c = 0 := Quaternion.coe_injective (hpole.trans Quaternion.coe_zero.symm)
  refine ⟨hq, ?_⟩
  have : c / a = -(‖q‖ ^ 2) := by
    rw [show c = a * (-(‖q‖ ^ 2)) by linarith]; field_simp
  rw [this]; linarith

/-- **The characteristic sign, from the return** (`hret` of `characteristic_sign` derived). -/
theorem characteristic_sign_from_return {V W : Type*} [AddCommGroup W] [Module ℝ W]
    (M : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hM : M ≠ 0) (c : V → ℝ) (a : ℝ) (ha : a ≠ 0)
    (gen : V → Quaternion ℝ)
    (hpole : ∀ ξ, (a : Quaternion ℝ) * (gen ξ * gen ξ) - (c ξ : Quaternion ℝ) = 0)
    (hinv : ∀ ξ, ∀ s : ℝ, ∀ lam : ℝ, 0 < lam → NormedSpace.exp (s • gen ξ) = (lam : Quaternion ℝ) →
      ∀ v w, M (lam • v) (lam • w) = M v w) (ξ : V) : a * c ξ ≤ 0 :=
  characteristic_sign c a (fun ξ hc => (return_sign M hM a (c ξ) ha hc (gen ξ) (hpole ξ) (hinv ξ)).2) ξ

/-! ## Naturality of constructed symbols and the history parity -/

section Naturality

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]

/-- **A constructed symbol is natural.** A symbol constructed from the stationary comparison `G`
by a label-free rule `Φ` (equivariant under all linear relabellings, which act on comparisons by
pullback and on symbols by precomposition) is invariant under every isometry of `G`: the
isometries are the automorphisms of the complete data of that stage. -/
theorem constructed_symbol_natural (Φ : LinearMap.BilinForm ℝ V → V → W)
    (hΦ : ∀ (g : V ≃ₗ[ℝ] V) (G' : LinearMap.BilinForm ℝ V) (k : V),
      Φ (G'.compl₁₂ (g : V →ₗ[ℝ] V) (g : V →ₗ[ℝ] V)) k = Φ G' (g k))
    (G : LinearMap.BilinForm ℝ V) (g : V ≃ₗ[ℝ] V)
    (hg : G.compl₁₂ (g : V →ₗ[ℝ] V) (g : V →ₗ[ℝ] V) = G) (k : V) : Φ G (g k) = Φ G k := by
  rw [← hΦ g G k, hg]

/-- The `G`-reflection along `ds`. -/
noncomputable def gRefl (G : LinearMap.BilinForm ℝ V) (a : ℝ) (ds : V) : V →ₗ[ℝ] V :=
  LinearMap.id - (2 / a) • (LinearMap.smulRight (G.flip ds) ds)

theorem gRefl_apply (G : LinearMap.BilinForm ℝ V) (a : ℝ) (ds k : V) :
    gRefl G a ds k = k - ((2 / a) * G k ds) • ds := by
  simp [gRefl, smul_smul]

theorem gRefl_invol (G : LinearMap.BilinForm ℝ V) {a : ℝ} (ha : a ≠ 0) (ds : V)
    (hds : G ds ds = a) (k : V) : gRefl G a ds (gRefl G a ds k) = k := by
  simp only [gRefl_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hds,
    smul_eq_mul]
  rw [show 2 / a * a = 2 by field_simp]
  module

/-- The reflection as a linear equivalence. -/
noncomputable def gReflEquiv (G : LinearMap.BilinForm ℝ V) {a : ℝ} (ha : a ≠ 0) (ds : V)
    (hds : G ds ds = a) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofInvolutive (gRefl G a ds) (by intro k; exact gRefl_invol G ha ds hds k)

/-- **The reflection along `ds` is an isometry of a symmetric `G`.** -/
theorem gRefl_isometry (G : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, G x y = G y x) {a : ℝ}
    (ha : a ≠ 0) (ds : V) (hds : G ds ds = a) :
    G.compl₁₂ (gReflEquiv G ha ds hds : V →ₗ[ℝ] V) (gReflEquiv G ha ds hds : V →ₗ[ℝ] V) = G := by
  ext x y
  simp only [LinearMap.compl₁₂_apply, gReflEquiv, LinearEquiv.coe_coe, LinearEquiv.coe_ofInvolutive,
    gRefl_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hds]
  rw [hsymm ds y]
  field_simp
  ring

/-- **Lemma «History parity», derived.** A symbol constructed from `G` by a label-free rule takes
the same value at `ω ds + ξ` and `−ω ds + ξ` for `ξ` `G`-orthogonal to `ds`: the reflection along
`ds` is an isometry exchanging them. -/
theorem history_parity (Φ : LinearMap.BilinForm ℝ V → V → W)
    (hΦ : ∀ (g : V ≃ₗ[ℝ] V) (G' : LinearMap.BilinForm ℝ V) (k : V),
      Φ (G'.compl₁₂ (g : V →ₗ[ℝ] V) (g : V →ₗ[ℝ] V)) k = Φ G' (g k))
    (G : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, G x y = G y x) {a : ℝ} (ha : a ≠ 0) (ds : V)
    (hds : G ds ds = a) (ω : ℝ) (ξ : V) (hξ : G ξ ds = 0) :
    Φ G ((-ω) • ds + ξ) = Φ G (ω • ds + ξ) := by
  have hr : (gReflEquiv G ha ds hds) (ω • ds + ξ) = (-ω) • ds + ξ := by
    simp only [gReflEquiv, LinearEquiv.coe_ofInvolutive, gRefl_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, hds, hξ, smul_eq_mul, mul_zero, add_zero]
    rw [show 2 / a * a = 2 by field_simp]
    module
  rw [← hr]
  exact constructed_symbol_natural Φ hΦ G _ (gRefl_isometry G hsymm ha ds hds) _

end Naturality

/-! ## Persistence: the equivalence (a) ⇔ (b) ⇔ (c) -/

/-- **Theorem «Persistence is the recurrence of the primitive return», the equivalence.** For
`ü + W u = 0` (`W = M⁻¹K`): (a) every history returns arbitrarily close to its Cauchy datum,
(b) every history is bounded, (c) `W` is real-diagonalizable with positive spectrum, are
equivalent. (c) ⇒ (b) and (c) ⇒ (a) are derived (energy of normal modes, compact torus);
(b) ⇒ (c) and (a) ⇒ (b) are the cited linear-ODE facts. -/
theorem persistence_equivalence (hBD : Cited.BoundedOrbitsDiagonal)
    (hRB : Cited.RecurrentLinearBounded) {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    let A : Prop := ∀ u u' : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt u' (-(W.mulVec (u t))) t) →
      ∀ V ∈ nhds (u 0, u' 0), ∀ T, ∃ t ≥ T, (u t, u' t) ∈ V
    let B : Prop := ∀ u u' : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt u' (-(W.mulVec (u t))) t) → ∃ b, ∀ t, ‖u t‖ ≤ b
    let Cc : Prop := ∃ (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), P.det ≠ 0 ∧
      (∀ i, 0 < d i) ∧ W = P⁻¹ * Matrix.diagonal d * P
    (Cc → B) ∧ (B → Cc) ∧ (Cc → A) ∧ (A → B) := by
  intro A B Cc
  have hCB : Cc → B := fun ⟨P, d, hP, hd, hW⟩ u u' hu hu' =>
    persistent_bounded hP hd hW hu hu'
  refine ⟨hCB, fun hb => ?_, fun ⟨P, d, hP, hd, hW⟩ u u' hu hu' V hV T =>
    (persistent_recurrent hP hd hW hu hu' hV T).1, fun ha => hRB n W ha⟩
  apply hBD n W
  intro u hu' hu
  have hd : deriv u = fun t => deriv u t := rfl
  exact hb u (deriv u) hu hu'

/-! ## Flatness of the unmarked stationary carrier, assembled -/

section Flat

open Matrix

variable {n : ℕ}


/-- **Proposition «Persistence supplies a positive variational representative», from
persistence.** If every history of `ü + W u = 0` is bounded (persistence), `W` is
real-diagonalizable with positive spectrum (`persistence_equivalence`), and the multiplier
`A = Pᵀ P` is symmetric positive definite with `A W` symmetric positive definite: the solution set
is the Euler–Lagrange system of `½ ∫ (⟨u̇, A u̇⟩ − ⟨u, A W u⟩)`. -/
theorem persistence_multiplier_of_bounded (hBD : Cited.BoundedOrbitsDiagonal)
    (hRB : Cited.RecurrentLinearBounded) {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hbdd : ∀ u u' : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt u' (-(W.mulVec (u t))) t) → ∃ b, ∀ t, ‖u t‖ ≤ b) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧ (A * W)ᵀ = A * W ∧ (A * W).PosDef := by
  obtain ⟨-, hBC, -, -⟩ := persistence_equivalence hBD hRB W
  obtain ⟨P, d, hP, hd, hW⟩ := hBC hbdd
  exact ⟨Pᵀ * P, persistence_multiplier W P d hP hd hW⟩
/-- **Proposition «Persistence supplies a positive variational representative», `M` and `K`.**
From persistence, `M = A` and `K = A W` are symmetric positive definite and the history equation
`ü + W u = 0` is the Euler–Lagrange equation `M ü + K u = 0` of `½ ∫ (⟨u̇, M u̇⟩ − ⟨u, K u⟩)`. -/
theorem persistence_variational_MK (hBD : Cited.BoundedOrbitsDiagonal)
    (hRB : Cited.RecurrentLinearBounded) {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hbdd : ∀ u u' : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt u' (-(W.mulVec (u t))) t) → ∃ b, ∀ t, ‖u t‖ ≤ b) :
    ∃ Mm Km : Matrix (Fin n) (Fin n) ℝ, Mm.PosDef ∧ Km.PosDef ∧ Kmᵀ = Km ∧
      ∀ a x : Fin n → ℝ, a + W *ᵥ x = 0 ↔ Mm *ᵥ a + Km *ᵥ x = 0 := by
  obtain ⟨A, hA, hAWs, hAW⟩ := persistence_multiplier_of_bounded hBD hRB W hbdd
  refine ⟨A, A * W, hA, hAW, hAWs, fun a x => ?_⟩
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  constructor
  · intro h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, h, Matrix.mulVec_zero]
  · intro h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add] at h
    have := congrArg (fun v => A⁻¹ *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu] using this

/-- The scalar curvature `G^{ac} G^{bd} R_{abcd}`. -/
noncomputable def scalarCurv (Ginv : Matrix (Fin n) (Fin n) ℝ)
    (Rm : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, Ginv a c * Ginv b d * Rm a b c d

/-- The pullback of a four-index tensor by a linear map. -/
def pull4 (A : Matrix (Fin n) (Fin n) ℝ) (Rm : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun a b c d => ∑ a', ∑ b', ∑ c', ∑ d', A a' a * A b' b * A c' c * A d' d * Rm a' b' c' d'

/-- **A curvature tensor constructed from the stationary comparison is `O(G)`-invariant**: a
label-free construction `Φ` is equivariant under relabellings (`Φ(AᵀGA) = A^*Φ(G)`), and the
isometries of `G` are the automorphisms of the complete data of that stage. -/
theorem constructed_tensor_natural
    (Φ : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → Fin n → Fin n → ℝ)
    (hΦ : ∀ A G', Φ (Aᵀ * G' * A) = pull4 A (Φ G')) (G A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ * G * A = G) : pull4 A (Φ G) = Φ G := by
  rw [← hΦ, hA]

theorem sum_index_trace (G Ginv : Matrix (Fin n) (Fin n) ℝ) (hGi : Ginvᵀ = Ginv)
    (hinv : Ginv * G = 1) (c d : Fin n) :
    ∑ a, Ginv a c * G a d = (1 : Matrix (Fin n) (Fin n) ℝ) c d := by
  rw [← hinv, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrFun (congrFun hGi c) a
  simp only [Matrix.transpose_apply] at this
  rw [this]

/-- The scalar curvature of `κ(G_{ac}G_{bd} − G_{ad}G_{bc})` is `κ n(n − 1)`. -/
theorem scalarCurv_constant (G Ginv : Matrix (Fin n) (Fin n) ℝ) (hGi : Ginvᵀ = Ginv)
    (hinv : Ginv * G = 1) (κ : ℝ) :
    scalarCurv Ginv (fun a b c d => κ * (G a c * G b d - G a d * G b c)) =
      κ * ((n : ℝ) * n - n) := by
  have hM := sum_index_trace G Ginv hGi hinv
  have htr : ∑ a, ∑ c, Ginv a c * G a c = n := by
    rw [Finset.sum_comm]
    simp only [hM, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, Ginv a c * Ginv b d * (G a c * G b d) = n * n := by
    rw [← htr]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun d _ => ?_
    ring
  have h2 : ∑ a, ∑ b, ∑ c, ∑ d, Ginv a c * Ginv b d * (G a d * G b c) = n := by
    have e : ∑ a, ∑ b, ∑ c, ∑ d, Ginv a c * Ginv b d * (G a d * G b c) =
        ∑ c, ∑ d, (∑ a, Ginv a c * G a d) * (∑ b, Ginv b d * G b c) := by
      simp only [Finset.sum_mul_sum]
      calc ∑ a, ∑ b, ∑ c, ∑ d, Ginv a c * Ginv b d * (G a d * G b c)
          = ∑ a, ∑ c, ∑ b, ∑ d, Ginv a c * Ginv b d * (G a d * G b c) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, ∑ d, Ginv a c * Ginv b d * (G a d * G b c) := Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ d, ∑ b, Ginv a c * Ginv b d * (G a d * G b c) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c, ∑ d, ∑ a, ∑ b, Ginv a c * Ginv b d * (G a d * G b c) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            ring
    rw [e]
    simp_rw [hM, Matrix.one_apply]
    simp [Finset.sum_ite_eq, eq_comm]
  have hsplit : ∀ a b c d, Ginv a c * Ginv b d * (κ * (G a c * G b d - G a d * G b c)) =
      κ * (Ginv a c * Ginv b d * (G a c * G b d)) - κ * (Ginv a c * Ginv b d * (G a d * G b c)) := by
    intros; ring
  simp only [scalarCurv, hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-- **Corollary «The unmarked stationary carrier is flat», assembled.** The curvature of the
unmarked stationary state is constructed from it (hence `O(G)`-invariant); by the first
fundamental theorem it is `κ(G_{ac}G_{bd} − G_{ad}G_{bc})`; its scalar curvature vanishes
(`carrier_scalar_curvature_zero`); hence `κ = 0` and the carrier is flat (`n ≥ 2`). -/
theorem carrier_flat (hFFT : Cited.FFTCurvature) (hn : 2 ≤ n) (G Ginv : Matrix (Fin n) (Fin n) ℝ)
    (hGs : Gᵀ = G) (hdet : G.det ≠ 0) (hGi : Ginvᵀ = Ginv) (hinv : Ginv * G = 1)
    (Φ : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → Fin n → Fin n → ℝ)
    (hΦ : ∀ A G', Φ (Aᵀ * G' * A) = pull4 A (Φ G'))
    (hsym1 : ∀ a b c d, Φ G a b c d = -Φ G b a c d) (hsym2 : ∀ a b c d, Φ G a b c d = Φ G c d a b)
    (hbianchi : ∀ a b c d, Φ G a b c d + Φ G a c d b + Φ G a d b c = 0)
    (hR : scalarCurv Ginv (Φ G) = 0) : ∀ a b c d, Φ G a b c d = 0 := by
  obtain ⟨κ, hκ⟩ := hFFT n G (Φ G) hGs hdet
    (fun A hA a b c d => congrFun (congrFun (congrFun (congrFun
      (constructed_tensor_natural Φ hΦ G A hA) a) b) c) d) hsym1 hsym2 hbianchi
  have hform : Φ G = fun a b c d => κ * (G a c * G b d - G a d * G b c) := by
    funext a b c d; exact hκ a b c d
  rw [hform, scalarCurv_constant G Ginv hGi hinv κ] at hR
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : κ = 0 := by
    rcases mul_eq_zero.mp hR with h | h
    · exact h
    · exfalso; nlinarith
  intro a b c d; rw [hκ, this, zero_mul]

/-- **Corollary «The unmarked stationary carrier is flat», composed**: the vanishing of the scalar
curvature is derived from clause (f) (a scalar of dilation weight `−2` of the physical unmarked state
is zero, `carrier_scalar_curvature_zero`), not assumed. `R` is the scalar curvature read on the
presentations of the carrier, and `hRG` binds it to the configuration `G`. -/
theorem carrier_flat_composed (Car : Carrier) {X : Type*} [MulAction Car.Sym X] (m : ℕ)
    (R : X → ℝ) (hact : ∀ (c : ℚˣ) x, R (Car.dilation c • x) = ((c : ℚ) : ℝ) ^ (-2 : ℤ) * R x)
    {Gbar : X} (hGbar : Physical (Car.symStage m) Gbar)
    (hFFT : Cited.FFTCurvature) (hn : 2 ≤ n) (G Ginv : Matrix (Fin n) (Fin n) ℝ)
    (hGs : Gᵀ = G) (hdet : G.det ≠ 0) (hGi : Ginvᵀ = Ginv) (hinv : Ginv * G = 1)
    (Φ : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → Fin n → Fin n → ℝ)
    (hΦ : ∀ A G', Φ (Aᵀ * G' * A) = pull4 A (Φ G'))
    (hsym1 : ∀ a b c d, Φ G a b c d = -Φ G b a c d) (hsym2 : ∀ a b c d, Φ G a b c d = Φ G c d a b)
    (hbianchi : ∀ a b c d, Φ G a b c d + Φ G a c d b + Φ G a d b c = 0)
    (hRG : R Gbar = scalarCurv Ginv (Φ G)) : ∀ a b c d, Φ G a b c d = 0 :=
  carrier_flat hFFT hn G Ginv hGs hdet hGi hinv Φ hΦ hsym1 hsym2 hbianchi
    (hRG ▸ Car.carrier_scalar_curvature_zero m R hact hGbar)

end Flat

end QEG.PaperI
