module

public import QEG.Principle.GlobalSubstrate
public import QEG.HbarConcrete

/-!
# Economy (clause (c)) on the substrate: the primitive realization and `ħ ≠ 0`

Proposition 3.4 of Paper I (economy) and Proposition 8.1 (`ħ ≠ 0`), read on the stages of a
single substrate and then on `qegSubstrate`.

* `SingleSubstrate.history`: the objects physical at the stage after `n` changes form a history
  (they persist, `physical_persists`). An operation is available at stage `n` when all its inputs
  are physical there; `substrate_economy` gives the first such stage, and
  `substrate_economy_stable` its stability: a rule supported on the inputs realizes at every
  later stage what it realizes at the first.
* `curvatureForm`: the returns of a bilinear response `β` are measured by its antisymmetric part
  `Ω(h, k) = β h k - β k h`, biadditive and antisymmetric; it is nonzero exactly when `β` is not
  symmetric, i.e. when the response is not the gradient of an action.
* `Realization`: the realizations of the reduced Cauchy data `(Z, Ω)`. The bare record uses no
  operation and implements no return; a product realization is a Weyl system of parameter `ħ`
  and uses one operation; any composite realization uses at least two.
* `primitive_selected`: for a nonzero `Ω`, the kind of every primitive realization (it
  implements the returns with the fewest operations) is the noncommutative product with `ħ ≠ 0`,
  and no other kind is primitive. `primitive_structure` spells out what a primitive realization
  is: one operation, a Weyl product with `ħ ≠ 0`, not commutative.
* `qeg_economy`, `qeg_economy_stable`, `qeg_primitive`, `qeg_symbol_quadratic`, `qeg_U_constant`:
  the same on `qegSubstrate`; the homogeneity of the symbols comes from its scale sector.
-/

@[expose] public section

namespace QEG.Principle

open QEG.Std

/-! ## Economy on the stages of a substrate -/

section Economy

variable {G : Type*} [Group G] {R : Type*} [MulAction G R]

/-- The objects of type `D` physical at the stage after `n` changes. -/
def SingleSubstrate.history (U : SingleSubstrate G R) (D : Type*) [MulAction G D] :
    QEG.History D where
  recorded n := {d | Physical (U.stage n) d}
  mono := fun _ _ hmn _ hd => U.physical_persists hmn hd

theorem SingleSubstrate.mem_history (U : SingleSubstrate G R) {D : Type*} [MulAction G D]
    (n : ℕ) (d : D) : d ∈ (U.history D).recorded n ↔ Physical (U.stage n) d := Iff.rfl

variable {D A : Type*} [MulAction G D]

/-- **Economy on the substrate (Prop. 3.4).** An operation whose inputs are all physical at some
stage is available at a first stage, and at no earlier one. -/
theorem substrate_economy (U : SingleSubstrate G R) (Φ : QEG.Operation D A)
    (h : ∃ n, ∀ d ∈ Φ.inputs, Physical (U.stage n) d) :
    ∃ n₀, (∀ d ∈ Φ.inputs, Physical (U.stage n₀) d) ∧
      ∀ m, (∀ d ∈ Φ.inputs, Physical (U.stage m) d) → n₀ ≤ m :=
  QEG.economy (U.history D) Φ h

/-- **Economy, stability, on the substrate.** A rule of realization supported on the inputs
realizes at every later stage what it realizes at the first stage at which they are physical. -/
theorem substrate_economy_stable (U : SingleSubstrate G R) (real : Set D → A) {I : Set D}
    (hI : QEG.IsSupport real I) {n₀ : ℕ} (h₀ : ∀ d ∈ I, Physical (U.stage n₀) d) {m : ℕ}
    (hm : n₀ ≤ m) :
    real {d | Physical (U.stage m) d} = real {d | Physical (U.stage n₀) d} :=
  QEG.economy_stable (U.history D) real hI h₀ hm

end Economy

/-! ## The returns of a response -/

section Curvature

variable {Z : Type} [AddCommGroup Z]

/-- The returns of a bilinear response: its antisymmetric part. -/
def curvatureForm (β : Z →+ Z →+ ℝ) (h k : Z) : ℝ := β h k - β k h

theorem curvatureForm_addl (β : Z →+ Z →+ ℝ) (x y z : Z) :
    curvatureForm β (x + y) z = curvatureForm β x z + curvatureForm β y z := by
  simp only [curvatureForm, map_add, AddMonoidHom.add_apply]; ring

theorem curvatureForm_addr (β : Z →+ Z →+ ℝ) (x y z : Z) :
    curvatureForm β x (y + z) = curvatureForm β x y + curvatureForm β x z := by
  simp only [curvatureForm, map_add, AddMonoidHom.add_apply]; ring

theorem curvatureForm_anti (β : Z →+ Z →+ ℝ) (x y : Z) :
    curvatureForm β y x = -curvatureForm β x y := by
  simp only [curvatureForm]; ring

theorem curvatureForm_ne_zero_iff (β : Z →+ Z →+ ℝ) :
    (∃ h k, curvatureForm β h k ≠ 0) ↔ ∃ h k, β h k ≠ β k h := by
  simp only [curvatureForm, sub_ne_zero]

end Curvature

/-! ## The primitive realization -/

section Primitive

universe u

variable {Z : Type} [AddCommGroup Z] {Ω : Z → Z → ℝ}

/-- A realization of the Cauchy data by one product: a Weyl system of parameter `ħ`. -/
structure ProductRealization (Z : Type) [AddCommGroup Z] (Ω : Z → Z → ℝ) where
  /-- The parameter of the family. -/
  hbar : ℝ
  /-- The product. -/
  ws : WeylSystem Z Ω hbar

/-- The product of the realization implements a nontrivial return. -/
def ProductRealization.Implements (p : ProductRealization Z Ω) : Prop :=
  letI := p.ws.ring; letI := p.ws.alg; letI := p.ws.nontriv
  ProductImplements p.ws.W

/-- The product of the realization is commutative. -/
def ProductRealization.Commutative (p : ProductRealization Z Ω) : Prop :=
  letI := p.ws.ring
  ∀ a b : p.ws.A, a * b = b * a

/-- The realizations of the Cauchy data: the bare record (no operation), a product (one
operation), or a composite realization from `H` (at least two operations). -/
inductive Realization (Z : Type) [AddCommGroup Z] (Ω : Z → Z → ℝ) (H : Type u)
  | bare : Realization Z Ω H
  | product (p : ProductRealization Z Ω) : Realization Z Ω H
  | composite (h : H) : Realization Z Ω H

variable {H : Type u} (opsH : H → ℕ) (implH : H → Prop)

/-- The number of operations of a realization. -/
def Realization.ops : Realization Z Ω H → ℕ
  | .bare => 0
  | .product _ => 1
  | .composite h => opsH h

/-- A realization implements the returns: the bare record has no operation to implement them;
a product implements them by conjugation. -/
def Realization.Implements : Realization Z Ω H → Prop
  | .bare => False
  | .product p => p.Implements
  | .composite h => implH h

/-- A primitive realization implements the returns with the fewest operations. -/
def Realization.Primitive (r : Realization Z Ω H) : Prop :=
  r.Implements implH ∧ ∀ r' : Realization Z Ω H, r'.Implements implH → r.ops opsH ≤ r'.ops opsH

/-- The kinds of realization. -/
inductive RealizationKind
  | bare
  | classical
  | quantum
  | composite
  deriving DecidableEq

open Classical in
/-- The kind of a realization: a product is classical for `ħ = 0`, quantum otherwise. -/
noncomputable def Realization.kind : Realization Z Ω H → RealizationKind
  | .bare => .bare
  | .product p => if p.hbar = 0 then .classical else .quantum
  | .composite _ => .composite

variable (hΩl : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z)
  (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z) (hanti : ∀ x y, Ω y x = -Ω x y)
  (hnd : ∃ z z', Ω z z' ≠ 0)

include hΩl hΩr hanti hnd in
/-- A one-operation realization implementing the returns exists, with `ħ ≠ 0`. -/
theorem exists_quantum_product :
    ∃ p : ProductRealization Z Ω, p.hbar ≠ 0 ∧ p.Implements := by
  obtain ⟨-, ⟨ħ, hħ, ws, hws⟩, -⟩ := prop81 hΩl hΩr hanti hnd
  exact ⟨⟨ħ, ws⟩, hħ, hws⟩

include hΩl hΩr hanti hnd in
/-- **The structure of a primitive realization.** It uses one operation, it is a product, its
parameter is `ħ ≠ 0` and its product is not commutative. -/
theorem primitive_structure (hops : ∀ h, 2 ≤ opsH h) (r : Realization Z Ω H)
    (hr : r.Primitive opsH implH) :
    r.ops opsH = 1 ∧ ∃ p : ProductRealization Z Ω, r = .product p ∧ p.hbar ≠ 0 ∧
      p.Implements ∧ ¬ p.Commutative := by
  obtain ⟨q, -, hq⟩ := exists_quantum_product hΩl hΩr hanti hnd
  obtain ⟨hri, hmin⟩ := hr
  have hle : r.ops opsH ≤ 1 := hmin (.product q) hq
  cases r with
  | bare => exact absurd hri id
  | composite h => exact absurd hle (by simp only [Realization.ops]; have := hops h; omega)
  | product p =>
    refine ⟨rfl, p, rfl, ?_, hri, ?_⟩
    · exact hbar_ne_zero_of_implements p.ws hri
    · intro hc
      letI := p.ws.ring; letI := p.ws.alg; letI := p.ws.nontriv
      exact comm_not_implements p.ws.W hc hri

include hΩl hΩr hanti hnd in
/-- **Economy selects the quantum product (Prop. 8.1).** For a nonzero action form, the only
kind of primitive realization is the noncommutative product with `ħ ≠ 0`. -/
theorem primitive_selected (hops : ∀ h, 2 ≤ opsH h) :
    Selected (fun κ => ∃ r : Realization Z Ω H, r.kind = κ ∧ r.Primitive opsH implH)
      RealizationKind.quantum := by
  obtain ⟨q, hq0, hq⟩ := exists_quantum_product hΩl hΩr hanti hnd
  refine ⟨⟨.product q, by simp [Realization.kind, hq0], hq, fun r' hr' => ?_⟩, ?_⟩
  · cases r' with
    | bare => exact absurd hr' id
    | product _ => exact le_rfl
    | composite h => simp only [Realization.ops]; have := hops h; omega
  · rintro κ ⟨r, rfl, hr⟩
    obtain ⟨-, p, rfl, hp0, -⟩ := primitive_structure opsH implH hΩl hΩr hanti hnd hops r hr
    simp [Realization.kind, hp0]

/-- **From a non-gradient response.** The returns of a biadditive response that is not
symmetric select the quantum product. -/
theorem primitive_selected_of_response (β : Z →+ Z →+ ℝ) (hβ : ∃ h k, β h k ≠ β k h)
    (hops : ∀ h, 2 ≤ opsH h) :
    Selected (fun κ => ∃ r : Realization Z (curvatureForm β) H, r.kind = κ ∧
      r.Primitive opsH implH) RealizationKind.quantum :=
  primitive_selected opsH implH (curvatureForm_addl β) (curvatureForm_addr β)
    (curvatureForm_anti β) ((curvatureForm_ne_zero_iff β).mpr hβ) hops

end Primitive

/-! ## On the single substrate -/

section Global

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W] {k : ℝ}
  {ρ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E} {Γ : Type}
  {rev : Equiv.Perm Γ} {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

local notation "Q" => qegSubstrate ι W k ρ ψ rev Hp

/-- Every common dilation belongs to every stage of the scale sector. -/
theorem qeg_scale_mem (n : ℕ) (c : ℚˣ) :
    c ∈ (stageMap (sScale ι W k ρ ψ rev Hp).proj ((Q).stage n)).Aut := by
  rw [(sScale ι W k ρ ψ rev Hp).stage_eq, scale_stage_top]; exact Subgroup.mem_top c

/-- **Economy on the substrate of Papers I–III.** -/
theorem qeg_economy {D A : Type*} [MulAction (type_of% (Q).reversal) D] (Φ : QEG.Operation D A)
    (h : ∃ n, ∀ d ∈ Φ.inputs, Physical ((Q).stage n) d) :
    ∃ n₀, (∀ d ∈ Φ.inputs, Physical ((Q).stage n₀) d) ∧
      ∀ m, (∀ d ∈ Φ.inputs, Physical ((Q).stage m) d) → n₀ ≤ m :=
  substrate_economy (Q) Φ h

/-- **Economy, stability, on the substrate of Papers I–III.** -/
theorem qeg_economy_stable {D A : Type*} [MulAction (type_of% (Q).reversal) D] (real : Set D → A) {I : Set D}
    (hI : QEG.IsSupport real I) {n₀ : ℕ} (h₀ : ∀ d ∈ I, Physical ((Q).stage n₀) d) {m : ℕ}
    (hm : n₀ ≤ m) :
    real {d | Physical ((Q).stage m) d} = real {d | Physical ((Q).stage n₀) d} :=
  substrate_economy_stable (Q) real hI h₀ hm

/-- **`ħ ≠ 0` from the recorded increments.** A biadditive response on the recorded increments
that is not the gradient of an action has returns; economy then selects the noncommutative
product with `ħ ≠ 0`. -/
theorem qeg_primitive {H : Type} (opsH : H → ℕ) (implH : H → Prop) (hops : ∀ h, 2 ≤ opsH h)
    (β : W →+ W →+ ℝ) (hβ : ∃ h h', β h h' ≠ β h' h) :
    Selected (fun κ => ∃ r : Realization W (curvatureForm β) H, r.kind = κ ∧
      r.Primitive opsH implH) RealizationKind.quantum :=
  primitive_selected_of_response opsH implH β hβ hops

/-- **The tensor symbol is quadratic on the substrate.** Its homogeneity is the scale sector. -/
theorem qeg_symbol_quadratic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ)
    {f : V → ℝ}
    (hrel : InvariantFun (stageMap (sScale ι W k ρ ψ rev Hp).proj ((Q).stage n)) (projRel f))
    {Df : V → V →L[ℝ] ℝ} (hDf : ∀ x, HasFDerivAt f (Df x) x) {D2 : V →L[ℝ] V →L[ℝ] ℝ}
    (hD2 : HasFDerivAt Df D2 0) (hne : ∃ v, D2 v v ≠ 0) :
    ∃ r, r = 2 ∧ QEG.AnalyticU.HomogeneousOn f r ∧ ∀ x, f x = 1 / 2 * D2 x x :=
  symbol_quadratic_of_relation (qeg_scale_mem n) hrel hDf hD2 hne

/-- **`U` is constant on the substrate (Thm. 6.2).** -/
theorem qeg_U_constant (n : ℕ) (U : ℝ → ℝ) (hU : ContinuousAt U 0) (hU0 : U 0 ≠ 0)
    (hrel : InvariantFun (stageMap (sScale ι W k ρ ψ rev Hp).proj ((Q).stage n))
      (projRel (fun q : ℝ => q * U q))) : ∀ q, U q = U 0 :=
  U_constant_of_relation (qeg_scale_mem n) U hU hU0 hrel

end Global

end QEG.Principle
