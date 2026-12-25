module

public import QEG.PaperII.Quartic
public import QEG.PaperI.Locality
public import QEG.PaperI.OnePostulate

@[expose] public section

/-!
# Paper II, Section 9, from the postulate

The first nonlinear homogeneous extension of the carrier, transcribed from the proofs of
Proposition 9.2, Theorem 9.3, Lemma 9.4, Theorem 9.5 and Corollary 9.6.

* `SameDatumPort.static_return`: the bare preparation `Φ` of the retained scalar line returns the
  recorded datum, `D Φ = I_L` (Paper I, Proposition 3.3, `BarePort.static_return`).
* `SameDatumPort.prep_eq`: the preparation is the minimum-storage right inverse `B = D*(DD*)⁻¹`
  (Proposition 9.2). A component in `ker D` would be selected on otherwise identical carrier data:
  the presentations related by an isometry of the port that fixes the determination have one
  description, and the postulate gives the same preparation on both (`unmarked`); the reflection
  in that component then removes it (`Quartic.unmarked_section`).
* `SameDatumPort.storage`: `E_st(a) = ½‖Φ a‖² = c₄ a²`, `c₄ = 1/(2DD*) > 0` (Theorem 9.3).
* `PrimitiveExtension.no_bare_tail`: the bare increment is `c₄ Q²` (Lemma 9.4): it is the port
  energy of the same-datum preparation of the record plus a remainder that no change has produced,
  which the postulate makes constant, hence zero.
* `PrimitiveExtension.exact_quartic`: `V = V₀ + c₂ Q + c₄ Q²` and `W(tX) = t⁴ W(X)` (Theorem 9.5),
  and `PrimitiveExtension.handoff` (Corollary 9.6).
-/

namespace QEG.PaperII.SameDatum

open RealInnerProductSpace QEG.PaperII.Quartic QEG.PaperI

/-- **A reading of one real quantity on two presentations** (`true`, `false`): its part of the world
`𝒲` says that the two presentations carry one description. -/
def pairWorld (Bearer : Type) (q : Bool → ℝ) : World where
  B := Bearer
  ι := Unit
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O _ := q

/-- the postulate on such a reading: the quantity takes one value -/
theorem pair_eq {Bearer : Type} {q : Bool → ℝ} (h : (pairWorld Bearer q).SingleSubstrate) : q true = q false :=
  World.no_uncaused_difference h () (x := true) (y := false) rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The primitive static scalar port** (Paper II, Proposition 9.2): the retained homogeneous scalar
source line `L ≃ ℝ`, its bare port on the already generated linear storage port `H` (Paper I), the
carrier determination `D`, nonzero, which is the readout of that port, and the reading that the
presentations related by an isometry of `H` fixing `D` carry one description of the preparation (no
direction of `ker D` is selected on otherwise identical carrier data: Paper I, projector provenance
and selector clause). -/
structure SameDatumPort (𝒲 : World) (C : Carrier) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] where
  port : BarePort C ℝ H
  D : StrongDual ℝ H
  read : ∀ x, port.D x = D x
  nonzero : D ≠ 0
  unmarked : ∀ (a : ℝ) (R : H ≃ₗᵢ[ℝ] H), R (rieszVec D) = rieszVec D → ∀ u : H,
    (pairWorld 𝒲.B fun b => if b then ⟪port.Φ a, u⟫ else ⟪R (port.Φ a), u⟫).Part 𝒲

namespace SameDatumPort

variable {𝒲 : World} {C : Carrier}

/-- **Static same-datum return** (Proposition 9.2, first step): `D Φ = I_L`, Paper I's static
reflexive identity of the bare port. -/
theorem static_return (P : SameDatumPort 𝒲 C H) (a : ℝ) : P.D (P.port.Φ a) = a := by
  rw [← P.read]
  exact congrFun P.port.static_return a

/-- **The preparation is the minimum-storage right inverse** `B = D*(DD*)⁻¹` (Proposition 9.2). -/
theorem prep_eq (h𝒲 : 𝒲.SingleSubstrate) (P : SameDatumPort 𝒲 C H) (a : ℝ) : P.port.Φ a = B P.D a := by
  refine unmarked_section P.nonzero (P.static_return a) fun R hR => ?_
  apply ext_inner_right ℝ
  intro u
  have h := pair_eq ((P.unmarked a R hR u).single h𝒲)
  simpa using h.symm

/-- **It stores the least energy among the preparations of the datum** (Proposition 9.2). -/
theorem least_storage (h𝒲 : 𝒲.SingleSubstrate) (P : SameDatumPort 𝒲 C H) {a : ℝ} {v : H}
    (hv : P.D v = a) : ‖P.port.Φ a‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [P.prep_eq h𝒲]; exact (min_storage P.nonzero hv).1

/-- **Exact datum-covariant Riesz storage law** (Theorem 9.3): `Φ a = B a` and
`E_st(a) = ½‖Φ a‖² = c₄ a²`, with `c₄ = ½‖B 1‖² = 1/(2DD*) > 0`. -/
theorem storage (h𝒲 : 𝒲.SingleSubstrate) (P : SameDatumPort 𝒲 C H) (a : ℝ) :
    P.port.Φ a = B P.D a ∧ (1 / 2) * ‖P.port.Φ a‖ ^ 2 = c4 P.D * a ^ 2 ∧
      c4 P.D = (1 / 2) * ‖B P.D 1‖ ^ 2 ∧ c4 P.D = 1 / (2 * DDstar P.D) ∧ 0 < c4 P.D := by
  have hΦ := P.prep_eq h𝒲 a
  refine ⟨hΦ, ?_, (storage_law P.nonzero a).2, rfl, c4_pos P.nonzero⟩
  rw [hΦ]; exact (storage_law P.nonzero a).1

end SameDatumPort

/-- **The first primitive homogeneous nonlinear extension** (Paper II, Section 9). The potential
`V` on the unmarked homogeneous stable block, the already reconstructed quadratic coefficient `c₂`,
the quadratic comparison `Q X = h X X` (the record, Paper I, quadratic comparison) and the bare
increment `W = V − V₀ − c₂Q`, `V₀ = V(0)` the response-null constant. The increment at this stage is
built from the generated data alone, the record and the closed linear port: the remainder `T` of the
increment beyond the port energy of the same-datum preparation of the record is a functional that no
change has produced, so its presentations carry one description (Paper I, Proposition 3.2 (b), (c),
(f); Lemma 9.4). -/
structure PrimitiveExtension (𝒲 : World) (C : Carrier) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (V : Type*) [AddCommGroup V] [Module ℝ V] where
  port : SameDatumPort 𝒲 C H
  h : LinearMap.BilinForm ℝ V
  pot : V → ℝ
  c₂ : ℝ
  unproduced : ∀ X, (pairWorld 𝒲.B fun b => if b then
    (pot X - pot 0 - c₂ * h X X) - (1 / 2) * ‖port.port.Φ (h X X)‖ ^ 2 else
    (pot 0 - pot 0 - c₂ * h 0 0) - (1 / 2) * ‖port.port.Φ (h 0 0)‖ ^ 2).Part 𝒲

namespace PrimitiveExtension

variable {𝒲 : World} {C : Carrier} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- the bare nonlinear increment `W = V − V₀ − c₂ Q` -/
def W (E : PrimitiveExtension 𝒲 C H V) (X : V) : ℝ := E.pot X - E.pot 0 - E.c₂ * E.h X X

/-- the remainder of the increment beyond the port energy of the same-datum preparation of the record -/
noncomputable def T (E : PrimitiveExtension 𝒲 C H V) (X : V) : ℝ := E.W X - (1 / 2) * ‖E.port.port.Φ (E.h X X)‖ ^ 2

/-- **No bare tail** (Lemma 9.4): the remainder is constant by the postulate and vanishes at `0`, so
`W_prim = E_H(B q_*) = c₄ Q²`. -/
theorem no_bare_tail (h𝒲 : 𝒲.SingleSubstrate) (E : PrimitiveExtension 𝒲 C H V) (X : V) :
    E.T X = 0 ∧ E.W X = (1 / 2) * ‖B E.port.D (E.h X X)‖ ^ 2 ∧ E.W X = c4 E.port.D * (E.h X X) ^ 2 := by
  have hT0 : E.T 0 = 0 := by
    simp only [T, W, map_zero, LinearMap.zero_apply, mul_zero, sub_zero, sub_self, (E.port.storage h𝒲 0).2.1]
    ring
  have hT : E.T X = 0 := by
    have := pair_eq ((E.unproduced X).single h𝒲)
    simp only [if_true, Bool.false_eq_true, if_false] at this
    rw [← hT0]; exact this
  have hW : E.W X = (1 / 2) * ‖E.port.port.Φ (E.h X X)‖ ^ 2 := by
    have := hT; simp only [T] at this; linarith
  refine ⟨hT, ?_, ?_⟩
  · rw [hW, E.port.prep_eq h𝒲]
  · rw [hW]; exact (E.port.storage h𝒲 _).2.1

/-- **Exact quartic closure of the primitive single extension** (Theorem 9.5):
`V = V₀ + c₂ Q + c₄ Q²` with `c₄ = 1/(2DD*) > 0`, and `W(tX) = t⁴ W(X)`. -/
theorem exact_quartic (h𝒲 : 𝒲.SingleSubstrate) (E : PrimitiveExtension 𝒲 C H V) :
    (∀ X, E.pot X = E.pot 0 + E.c₂ * E.h X X + c4 E.port.D * (E.h X X) ^ 2) ∧
      c4 E.port.D = 1 / (2 * DDstar E.port.D) ∧ 0 < c4 E.port.D ∧
      ∀ (t : ℝ) X, E.W (t • X) = t ^ 4 * E.W X := by
  refine ⟨fun X => ?_, rfl, c4_pos E.port.nonzero, fun t X => ?_⟩
  · have := (E.no_bare_tail h𝒲 X).2.2
    rw [W] at this; linarith
  · rw [(E.no_bare_tail h𝒲 _).2.2, (E.no_bare_tail h𝒲 X).2.2, LinearMap.map_smul₂, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul]
    ring

/-- **Single nonlinear handoff** (Corollary 9.6): `W_prim = c₄ Q²`, `c₄ = (2DD*)⁻¹`, with the
preparation `B` fixed by the same carrier data. -/
theorem handoff (h𝒲 : 𝒲.SingleSubstrate) (E : PrimitiveExtension 𝒲 C H V) :
    (∀ a, E.port.port.Φ a = B E.port.D a) ∧ (∀ X, E.W X = c4 E.port.D * (E.h X X) ^ 2) ∧
      c4 E.port.D = (2 * DDstar E.port.D)⁻¹ :=
  ⟨E.port.prep_eq h𝒲, fun X => (E.no_bare_tail h𝒲 X).2.2, by rw [c4, one_div]⟩

end PrimitiveExtension

end QEG.PaperII.SameDatum
