module

public import QEG.PaperI.OnePostulate
public import QEG.PaperI.Assembly

/-!
# Paper I: primitive internality from the postulate (l. 708-762, 950-985)

The text: «An output difference not induced by the carrier automorphism would itself be a new physical distinguisher absent from the complete input data, contrary to» the principle.

The operation `Φ` is read through every relabelling `g` of the carrier. The description of the reading is the record of the stage transported by `g`; what is read is whether the
transported operation gives the given output. An automorphism of the data fixes the record, so its reading has the description of the untransported one.

* `operation_natural`: hence `Φ(g x) = g Φ(x)` (this was a hypothesis of `internality`);
* l. 708: `internality_of_postulate`, `internality_tuple_of_postulate`, `internality_componentwise`,
  `componentwise_of_postulate`, `internality_permutation`;
* l. 729: `weight_of_postulate`, from l. 708; l. 743: `extension_of_postulate`; l. 950: `naturality_of_postulate`;
* l. 962: `phase_descends`, `character_integer`, `phase_faithful`, `character_of_postulate`.

**The premise.** «`Φ` has been constructed at the stage as an admissible operation» is the hypothesis `P : (operationWorld …).Part W`: the operation is a quantity of the one world. By
`operation_single_iff` the postulate for that quantity is its naturality; `P` alone, without the postulate of `W`, does not give it, and together with that
postulate it amounts to it. So `P` is the formal meaning of «admissible», not something weaker.
-/

@[expose] public section

namespace QEG.PaperI

open QEG QEG.Readings

namespace Carrier

variable (C : Carrier) (n : ℕ)

open Classical in
/-- an operation read through the relabellings of the carrier -/
noncomputable def operationWorld (Bearer : Type) {X Y : Type} [MulAction C.G X] [MulAction C.G Y] (Φ : X → Y) : World where
  B := Bearer
  ι := X
  X _ := C.G
  D _ := ℕ → Option C.Dist
  desc _ g := g • C.record n
  O x g := if g • Φ (g⁻¹ • x) = Φ x then 1 else 0

variable {C n}

theorem record_fixed {g : C.G} (hg : g ∈ (C.stage n).Aut) : g • C.record n = (1 : C.G) • C.record n := by
  rw [one_smul]; exact hg

/-- **A primitive operation is natural under the automorphisms of the stage**, from the postulate. -/
theorem operation_natural {B X Y : Type} [MulAction C.G X] [MulAction C.G Y] {Φ : X → Y} (h : (C.operationWorld n B Φ).SingleSubstrate) :
    ∀ g ∈ (C.stage n).Aut, ∀ x, Φ (g • x) = g • Φ x := by
  classical
  intro g hg x
  have h1 := World.no_uncaused_difference h (g • x) (x := g) (y := (1 : C.G)) (record_fixed hg)
  by_contra hne
  have h2 : ¬ g • Φ x = Φ (g • x) := fun e => hne e.symm
  simp [operationWorld, h2] at h1

/-- two relabellings with one record differ by an automorphism -/
theorem same_record {g h : C.G} (e : g • C.record n = h • C.record n) : h⁻¹ * g ∈ (C.stage n).Aut := by
  show (h⁻¹ * g) • C.record n = C.record n
  rw [mul_smul, e, inv_smul_smul]

/-- the postulate for an operation is its naturality (and one bearer) -/
theorem operation_single_iff {B X Y : Type} [MulAction C.G X] [MulAction C.G Y] {Φ : X → Y} :
    (C.operationWorld n B Φ).SingleSubstrate ↔ (∃ b : B, ∀ a, a = b) ∧ ∀ g ∈ (C.stage n).Aut, ∀ x, Φ (g • x) = g • Φ x := by
  refine ⟨fun h => ⟨(World.singleSubstrate_iff.1 h).1, operation_natural h⟩, fun ⟨hB, hn⟩ => World.singleSubstrate_iff.2 ⟨hB, fun x (g k : C.G) hd => ?_⟩⟩
  have ha := same_record (C := C) (n := n) hd
  change X at x
  have e : g • Φ (g⁻¹ • x) = k • Φ (k⁻¹ • x) := by
    have h1 := hn _ ha (g⁻¹ • x)
    rw [mul_smul, smul_inv_smul] at h1
    rw [h1, mul_smul, smul_inv_smul]
  classical
  simp only [operationWorld]
  rw [e]

section world
variable {W : World} (hW : W.SingleSubstrate)
include hW

/-- **Proposition «Primitive internality and congruence»** (l. 708) -/
theorem internality_of_postulate {X Y : Type} [MulAction C.G X] [MulAction C.G Y] (Φ : X → Y) (P : (C.operationWorld n W.B Φ).Part W) {x y : X}
    (hxy : Congruent (C.stage n) x y) : Congruent (C.stage n) (Φ x) (Φ y) :=
  C.internality Φ (operation_natural (P.single hW)) hxy

/-- the same for complete input tuples moved by one automorphism -/
theorem internality_tuple_of_postulate {ι X Y : Type} [MulAction C.G X] [MulAction C.G Y] (Φ : (ι → X) → Y) (P : (C.operationWorld n W.B Φ).Part W) {x y : ι → X}
    (hxy : ∃ g ∈ (C.stage n).Aut, ∀ i, g • x i = y i) : Congruent (C.stage n) (Φ x) (Φ y) :=
  C.internality_tuple Φ (operation_natural (P.single hW)) hxy

/-- **the componentwise case** `x_i ∼ y_i`: the automorphism `g` of all data acts on the `i`-th argument by its component `c g i` -/
theorem internality_componentwise {ι X Y H : Type} [Group H] [MulAction H X] [MulAction C.G Y] (c : C.G →* (ι → H)) (Φ : (ι → X) → Y)
    (P : (@operationWorld C n W.B (ι → X) Y (MulAction.compHom (ι → X) c) _ Φ).Part W) {x y : ι → X} {g : C.G} (hg : g ∈ (C.stage n).Aut) (hxy : ∀ i, c g i • x i = y i) :
    Congruent (C.stage n) (Φ x) (Φ y) := by
  letI : MulAction C.G (ι → X) := MulAction.compHom (ι → X) c
  exact C.internality Φ (operation_natural (P.single hW)) ⟨g, hg, funext hxy⟩

omit hW in
/-- the data of a tuple of independent arguments: each component carries the data of `C` -/
@[implicit_reducible] def tuple (C : Carrier) (ι : Type) : Carrier where
  G := ι → C.G
  Pres := ι → C.Pres
  Dist := ι → C.Dist
  chg := fun k _ => C.chg k

omit hW in
/-- a family of automorphisms is an automorphism of all the data of the tuple -/
theorem tuple_aut (C : Carrier) (ι : Type) (n : ℕ) (g : ι → C.G) (hg : ∀ i, g i ∈ C.Aut n) : (show (tuple C ι).G from g) ∈ (tuple C ι).Aut n :=
  ((tuple C ι).mem_Aut n _).2 fun k hk => funext fun i => (C.mem_Aut n (g i)).1 (hg i) k hk

/-- **the case `x_i ∼ y_i` for every `i`** (l. 716-722), each with its own automorphism, for the complete data of the tuple. (`one_automorphism_insufficient`: if the data are only
fixed by a common automorphism, the componentwise relation does not suffice.) -/
theorem componentwise_of_postulate {ι X Y : Type} [MulAction C.G X] [MulAction (tuple C ι).G Y] (Φ : (ι → X) → Y)
    (P : (@operationWorld (tuple C ι) n W.B (ι → X) Y (inferInstanceAs (MulAction (ι → C.G) (ι → X))) _ Φ).Part W) {x y : ι → X}
    (h : ∀ i, Congruent (C.stage n) (x i) (y i)) : Congruent ((tuple C ι).stage n) (Φ x) (Φ y) := by
  choose g hg hxy using h
  letI : MulAction (tuple C ι).G (ι → X) := inferInstanceAs (MulAction (ι → C.G) (ι → X))
  exact internality_of_postulate hW Φ P ⟨g, tuple_aut C ι n g hg, funext hxy⟩

omit hW in
/-- with one automorphism for all arguments the relation `x₀ = x₁` is natural, and it changes under separate automorphisms of the arguments -/
theorem one_automorphism_insufficient : ∃ (Φ : (Fin 2 → ℤˣ) → Bool) (x y : Fin 2 → ℤˣ),
    (∀ g : ℤˣ, ∀ x, Φ (g • x) = Φ x) ∧ (∀ i, ∃ g : ℤˣ, g • x i = y i) ∧ Φ x ≠ Φ y :=
  ⟨fun x => decide (x 0 = x 1), ![1, 1], ![1, -1], by decide, by decide, by decide⟩

omit hW in
/-- the action on tuples by permutation of the labels -/
@[implicit_reducible] def labelAction {ι X : Type} (p : C.G →* Equiv.Perm ι) : MulAction C.G (ι → X) where
  smul g x := fun i => x ((p g)⁻¹ i)
  one_smul x := funext fun i => by show x ((p 1)⁻¹ i) = x i; simp
  mul_smul g h x := funext fun i => by show x ((p (g * h))⁻¹ i) = x ((p h)⁻¹ ((p g)⁻¹ i)); simp

/-- **an unmarked permutation of the argument labels**: the automorphism `g` permutes the labels by `p g` -/
theorem internality_permutation {ι X Y : Type} [MulAction C.G Y] (p : C.G →* Equiv.Perm ι) (Φ : (ι → X) → Y)
    (P : (@operationWorld C n W.B (ι → X) Y (labelAction p) _ Φ).Part W) (x : ι → X) {g : C.G} (hg : g ∈ (C.stage n).Aut) :
    Congruent (C.stage n) (Φ x) (Φ fun i => x ((p g)⁻¹ i)) := by
  letI : MulAction C.G (ι → X) := labelAction p
  exact C.internality Φ (operation_natural (P.single hW)) ⟨g, hg, rfl⟩

omit hW in
/-- relabellings do not act on recorded values -/
@[implicit_reducible] def valueAction (C : Carrier) (Z : Type) : MulAction C.G Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **Corollary «Admissible primitive weights descend»** (l. 729): a recorded value is a primitive operation, so l. 708 applies -/
theorem weight_of_postulate {X Z : Type} [MulAction C.G X] (w : X → Z) (P : (@operationWorld C n W.B X Z _ (valueAction C Z) w).Part W) {x y : X}
    (hxy : Congruent (C.stage n) x y) : w x = w y := by
  letI := valueAction C Z
  obtain ⟨g, -, h⟩ := internality_of_postulate hW w P hxy
  exact h

/-- **Corollary «Every primitive extension is recorded carrier data»** (l. 743). A coordinate is generated from the record; or it can be moved with all the data fixed, and then no
primitive response of the one world changes with it, whatever the automorphism (it is redundant), so that a response that does change is not a quantity of that world (it is excluded). -/
theorem extension_of_postulate {X : Type} [MulAction C.G X] (x : X) :
    Generated C.G (C.record n) x ∨ (∃ g ∈ (C.stage n).Aut, g • x ≠ x) ∧
      (∀ (Z : Type) (R : X → Z), Nonempty ((@operationWorld C n W.B X Z _ (valueAction C Z) R).Part W) → ∀ g ∈ (C.stage n).Aut, R (g • x) = R x) ∧
      ∀ (Z : Type) (R : X → Z), (∃ g ∈ (C.stage n).Aut, R (g • x) ≠ R x) → IsEmpty ((@operationWorld C n W.B X Z _ (valueAction C Z) R).Part W) := by
  rcases C.extension_recorded (n := n) x with h | h
  · have key : ∀ (Z : Type) (R : X → Z), Nonempty ((@operationWorld C n W.B X Z _ (valueAction C Z) R).Part W) → ∀ g ∈ (C.stage n).Aut, R (g • x) = R x :=
      fun Z R ⟨P⟩ g hg => (weight_of_postulate hW R P ⟨g, hg, rfl⟩).symm
    exact Or.inr ⟨h, key, fun Z R ⟨g, hg, hne⟩ => not_nonempty_iff.1 fun hP => hne (key Z R hP g hg)⟩
  · exact Or.inl h

/-- **Corollary «Stage-wise naturality is derived»** (l. 950) -/
theorem naturality_of_postulate {X Y : Type} [MulAction C.G X] [MulAction C.G Y] (Φ : X → Y) (P : (C.operationWorld n W.B Φ).Part W) :
    ∀ g ∈ (C.stage n).Aut, (fun x => g • Φ (g⁻¹ • x)) = Φ :=
  (C.naturality Φ).2 (operation_natural (P.single hW))

/-! ### the derived circle (l. 962) -/

/-- **the phase descends to the circle**: `a` and `a + A_*` are the same return of the carrier, that is, `g` is an automorphism of the stage -/
theorem phase_descends [MulAction C.G ℝ] {Astar : ℝ} (χ : ℝ → ℂ) (P : (@operationWorld C n W.B ℝ ℂ _ (valueAction C ℂ) χ).Part W) (g : C.G) (hg : g ∈ (C.stage n).Aut)
    (hgA : ∀ a : ℝ, g • a = a + Astar) (a : ℝ) : χ (a + Astar) = χ a :=
  (weight_of_postulate hW χ P ⟨g, hg, hgA a⟩).symm

/-- **every continuous phase of the return is some `χ_n`** -/
theorem character_integer (hC : Cited.RealCharacters) [MulAction C.G ℝ] {Astar : ℝ} (hA : 0 < Astar) (χ : ℝ → ℂ) (hχc : Continuous χ)
    (hχm : ∀ a b, χ (a + b) = χ a * χ b) (hχu : ∀ a, ‖χ a‖ = 1) (P : (@operationWorld C n W.B ℝ ℂ _ (valueAction C ℂ) χ).Part W) (g : C.G) (hg : g ∈ (C.stage n).Aut)
    (hgA : ∀ a : ℝ, g • a = a + Astar) : ∃ m : ℤ, ∀ a, χ a = Complex.exp (2 * Real.pi * Complex.I * ((m * a / Astar : ℝ) : ℂ)) := by
  obtain ⟨lam, hlam⟩ := hC χ hχc hχm hχu
  have h0 := phase_descends hW χ P g hg hgA 0
  rw [zero_add, hlam, hlam] at h0
  have h1 : Complex.exp (Complex.I * ((lam * Astar : ℝ) : ℂ)) = 1 := by rw [h0]; simp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
  have h2 : lam * Astar = m * (2 * Real.pi) := by
    have h3 : ((lam * Astar : ℝ) : ℂ) = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hm]; push_cast; ring
    exact_mod_cast h3
  refine ⟨m, fun a => ?_⟩
  rw [hlam]
  congr 1
  have h4 : lam = m * (2 * Real.pi) / Astar := by rw [eq_div_iff hA.ne', h2]
  rw [h4]; push_cast; ring

open Classical in
omit hW in
/-- **The phase represents the circle itself**: a return is described by its phase, and what is read is the point of the circle, that is, whether two returns are the same one -/
noncomputable def representedWorld (Bearer : Type) (Astar : ℝ) (χ : ℝ → ℂ) : World where
  B := Bearer
  ι := ℝ
  X _ := ℝ
  D _ := ℂ
  desc _ a := χ a
  O b a := if ∃ m : ℤ, a = b + m * Astar then 1 else 0

/-- **hence it is faithful**: returns with one phase are one point of the circle -/
theorem phase_faithful {Astar : ℝ} {χ : ℝ → ℂ} (Q : (representedWorld W.B Astar χ).Part W) (hχ0 : χ 0 = 1) (a : ℝ) (ha : χ a = 1) : ∃ m : ℤ, a = m * Astar := by
  classical
  have h := World.no_uncaused_difference (Q.single hW) (0 : ℝ) (x := a) (y := (0 : ℝ)) (ha.trans hχ0.symm)
  by_contra hne
  have h1 : ¬ ∃ m : ℤ, a = 0 + m * Astar := fun ⟨m, hm⟩ => hne ⟨m, by rw [hm, zero_add]⟩
  have h2 : ∃ m : ℤ, (0 : ℝ) = 0 + m * Astar := ⟨0, by simp⟩
  have h3 : (representedWorld W.B Astar χ).O (0 : ℝ) a = 0 := if_neg h1
  have h4 : (representedWorld W.B Astar χ).O (0 : ℝ) (0 : ℝ) = 1 := if_pos h2
  rw [h3, h4] at h
  exact zero_ne_one h

/-- **Theorem «Primitive faithful character of a derived circle»** (l. 962), from the postulate: a continuous phase that represents the circle itself is `χ_{±1}`, and the orientation in
which the return is read makes it `χ_1`. -/
theorem character_of_postulate (hC : Cited.RealCharacters) [MulAction C.G ℝ] {Astar : ℝ} (hA : 0 < Astar) (χ : ℝ → ℂ) (hχc : Continuous χ)
    (hχm : ∀ a b, χ (a + b) = χ a * χ b) (hχu : ∀ a, ‖χ a‖ = 1) (P : (@operationWorld C n W.B ℝ ℂ _ (valueAction C ℂ) χ).Part W) (g : C.G) (hg : g ∈ (C.stage n).Aut)
    (hgA : ∀ a : ℝ, g • a = a + Astar) (Q : (representedWorld W.B Astar χ).Part W) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ a, χ (σ * a) = Complex.exp (2 * Real.pi * Complex.I * ((a / Astar : ℝ) : ℂ)) := by
  have hχ0 : χ 0 = 1 := by
    obtain ⟨lam, hlam⟩ := hC χ hχc hχm hχu
    rw [hlam]; simp
  exact faithful_character_oriented hC (C.stage n) hA χ hχc hχm hχu (fun h hh a => (weight_of_postulate hW χ P ⟨h, hh, rfl⟩).symm) g hg hgA (phase_faithful hW Q hχ0)

end world
end Carrier
end QEG.PaperI
