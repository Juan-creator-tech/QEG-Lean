module

public import QEG.PaperI.FirstCause
public import QEG.Unification.PhaseDescent
public import QEG.Unification.PhaseAdmissible

/-!
# The phase origins, the phase bundle and the off-shell connections, from the postulate

**Starting point**: the postulate `World.SingleSubstrate` of Paper I, in the form `World.no_uncaused_difference`: no quantity distinguishes two
presentations with one description.

* Lemma 4.1 (ii). The return circle acts on the unit frames of its character line and preserves the recorded data, so all the frames have one description
  (`originWorld`): no quantity distinguishes two of them (`origin_unread`), and none singles out an origin (`no_origin_recorded`).
* Lemma 4.1 (iii). A phase frame induced by a Lorentz frame is read up to the change of frame (`frameWorld`): the rule is equivariant
  (`frame_equivariant`), its frame dependence is a character of `SO⁺(1,3)`, hence trivial, and the bundle is a product (`bundle_trivial`).
* Proposition 4.2. Admissibility of a value of the comparison is read up to the changes of phase origin (`admWorld`): the admissible values at a point are
  all or none (`adm_all`), so with the comparison of the carrier itself every connection is admissible (`every_connection`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open QEG.PaperI QEG.PaperII

/-! ### the origins -/

/-- **The phase origins read in a world.** The presentations are the unit frames `o` of the character line; the description identifies the frames that differ
by an element of the circle, because the return preserves every recorded datum; the quantities `q` are arbitrary. -/
def originWorld (Bearer G : Type) {O κ : Type} [AddGroup G] [AddAction G O] (q : κ → O → ℝ) : World where
  B := Bearer
  ι := κ
  X _ := O
  D _ := Quot fun o o' : O => ∃ g : G, o' = g +ᵥ o
  desc _ := Quot.mk _
  O := q

/-- **No quantity distinguishes two phase origins**, from the postulate. -/
theorem origin_unread {Bearer G O κ : Type} [AddGroup G] [AddTorsor G O] {q : κ → O → ℝ} (h : (originWorld Bearer G q).SingleSubstrate) (k : κ)
    (o o' : O) : q k o = q k o' :=
  World.no_uncaused_difference h k (x := o) (y := o') (Quot.sound ⟨o' -ᵥ o, (vsub_vadd o' o).symm⟩)

/-- **No phase origin is recorded** (Lemma 4.1 (ii)): no quantity takes at one origin a value that it does not take at the others. -/
theorem no_origin_recorded {Bearer G O κ : Type} [AddGroup G] [Nontrivial G] [AddTorsor G O] {q : κ → O → ℝ}
    (h : (originWorld Bearer G q).SingleSubstrate) (k : κ) (o : O) : ¬ ∀ o', q k o' = q k o → o' = o := by
  intro hq
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  exact no_recorded_origin hg o (hq _ (origin_unread h k _ _))

/-! ### the induced frames -/

open Classical in
/-- **The rule that induces a phase frame from a Lorentz frame, read in a world.** A presentation is a Lorentz frame with a phase frame; the description
omits the change of Lorentz frame applied to both; what is read is whether the phase frame is the induced one. -/
noncomputable def frameWorld (Bearer : Type) {Fr O : Type} [MulAction Lorentz.LorH Fr] [MulAction Lorentz.LorH O] (φ : Fr → O) : World where
  B := Bearer
  ι := Unit
  X _ := Fr × O
  D _ := Quot fun p p' : Fr × O => ∃ Λ : Lorentz.LorH, p' = (Λ • p.1, Λ • p.2)
  desc _ := Quot.mk _
  O _ p := if p.2 = φ p.1 then 1 else 0

/-- **The induced frame is equivariant**, from the postulate. -/
theorem frame_equivariant {Bearer Fr O : Type} [MulAction Lorentz.LorH Fr] [MulAction Lorentz.LorH O] {φ : Fr → O}
    (h : (frameWorld Bearer φ).SingleSubstrate) (Λ : Lorentz.LorH) (e : Fr) : φ (Λ • e) = Λ • φ e := by
  classical
  have h1 := World.no_uncaused_difference h () (x := ((e, φ e) : Fr × O)) (y := (Λ • e, Λ • φ e)) (Quot.sound ⟨Λ, rfl⟩)
  by_contra hne
  simp only [frameWorld, ite_true] at h1
  rw [ite_eq_right (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- **The phase bundle is trivial** (Lemma 4.1 (iii)), with the frame dependence derived from the postulate. The Lorentz frames at a point form one orbit and
the changes of frame act on the phase frames by equivalences of the character line. -/
theorem bundle_trivial {Bearer ι B : Type} [TopologicalSpace B] {O Fr : B → Type} [∀ x, AddTorsor (AddCircle (2 * Real.pi)) (O x)]
    [∀ x, MulAction Lorentz.LorH (Fr x)] [∀ x, MulAction Lorentz.LorH (O x)] (htors : ∀ x (e e' : Fr x), ∃ Λ : Lorentz.LorH, Λ • e = e')
    (hcomm : ∀ x (Λ : Lorentz.LorH) (t : AddCircle (2 * Real.pi)) (o : O x), Λ • (t +ᵥ o) = t +ᵥ Λ • o) {φ : ∀ x, Fr x → O x}
    (h : ∀ x, (frameWorld Bearer (φ x)).SingleSubstrate) (F : RegionalFrames ι B (AddCircle (2 * Real.pi)) O) (E : ι → ∀ x, Fr x)
    (hσ : ∀ i x, F.σ i x = φ x (E i x)) :
    (∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0) ∧ Nonempty (B × AddCircle (2 * Real.pi) ≃ₜ F.cocycle.core.TotalSpace) :=
  phase_bundle_trivial_labelFree htors hcomm φ (fun x => frame_equivariant (h x)) F E hσ

/-! ### the admissible comparisons -/

open Classical in
/-- **Admissibility read in a world.** A presentation at the point `x` is a value of the comparison; the description omits the change of phase origin
`v ↦ v + dϑ(x)`; what is read is whether the value is admissible. -/
noncomputable def admWorld (Bearer : Type) (A : (Fin 4 → ℝ) → Set (Fin 4 → ℝ)) : World where
  B := Bearer
  ι := Fin 4 → ℝ
  X _ := Fin 4 → ℝ
  D x := Quot fun v v' : Fin 4 → ℝ => ∃ θ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ v' = fun l => v l + dd θ l x
  desc _ := Quot.mk _
  O x v := if v ∈ A x then 1 else 0

/-- **The admissible values at a point are all or none**, from the postulate. -/
theorem adm_all {Bearer : Type} {A : (Fin 4 → ℝ) → Set (Fin 4 → ℝ)} (h : (admWorld Bearer A).SingleSubstrate) (x : Fin 4 → ℝ) {v : Fin 4 → ℝ} (hv : v ∈ A x)
    (w : Fin 4 → ℝ) : w ∈ A x := by
  classical
  obtain ⟨θ, h1, h2, h3⟩ := exists_phase_change x fun l => w l - v l
  have h4 := World.no_uncaused_difference h x (x := v) (y := w) (Quot.sound ⟨θ, h1, h2, by funext l; rw [h3]; ring⟩)
  by_contra hw
  simp only [admWorld, ite_eq_left hv, ite_eq_right hw] at h4
  exact one_ne_zero h4

/-- **Proposition 4.2**: the comparison `a₀` of the carrier is admissible, hence every connection is. -/
theorem every_connection {Bearer : Type} {A : (Fin 4 → ℝ) → Set (Fin 4 → ℝ)} (h : (admWorld Bearer A).SingleSubstrate) {a₀ : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (h₀ : ∀ x, (fun l => a₀ l x) ∈ A x) (a : Fin 4 → (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : (fun l => a l x) ∈ A x := adm_all h x (h₀ x) _

end QEG.Unification.Chain
