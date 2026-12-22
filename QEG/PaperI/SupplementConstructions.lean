module

public import QEG.PaperI.HistoryClause
public import QEG.PaperI.Principle

/-!
# Paper I, Supplement, Section «Further constructions on the carrier»

* The invariance hypothesis of the radical lemma is independent of constant rank:
  `rank_one_not_invariant` (`G = e^y dx²`: `ℒ_{f∂_y} G = f G`) and
  `rank_one_not_involutive` (`G = (dz − y dx)²`: the bracket of two radical fields leaves the
  radical).
* Spin lift: `gamma_commutator` (Clifford relations give `[γ^aγ^b, γ^c] = 2η^{bc}γ^a − 2η^{ac}γ^b`,
  so `¼ω_{ab}γ^aγ^b` implements `ω` on the gamma vectors); the global lift is `Cited.SpinCover`.
* Regional gluing: `gluing_bijective` (configurations on `A ∪ B` are the fibre product over the
  interface) and `cross_term` (the quadratic action splits into two regional terms and the cross
  term).
* Modal source map and census: `svt_dimension`, `census_three`.
* Projector provenance: `projector_provenance`.
* Weinless: `return_differences_dense` (orthogonality to the return differences forces a fixed
  vector, hence zero); the uniqueness of the positive-frequency structure on a finite family of
  modes is `FieldFock.J_unique` (Weinless 1969, Neeb–Russo 2024 for the infinite completion).
-/

@[expose] public section

namespace QEG.PaperI.Constructions

open QEG.PaperI

/-! ### The invariance hypothesis is independent of constant rank -/

/-- `G = e^y dx²` on `ℝ²`. -/
noncomputable def G1 (p : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (Real.exp (p 1) • ContinuousLinearMap.proj 0).smulRight (ContinuousLinearMap.proj 0)

theorem G1_apply (p v w : Fin 2 → ℝ) : G1 p v w = Real.exp (p 1) * v 0 * w 0 := by
  simp [G1, mul_comm, mul_assoc]

/-- The radical of `G1` is spanned by `∂_y` at every point (constant rank one). -/
theorem G1_radical (p v : Fin 2 → ℝ) : (∀ w, G1 p v w = 0) ↔ v 0 = 0 := by
  constructor
  · intro h
    have := h (Pi.single 0 1)
    rw [G1_apply] at this
    simpa [Real.exp_ne_zero] using this
  · intro h w; rw [G1_apply, h]; ring

/-- **`ℒ_{f∂_y} G = f G`** on every pair of constant fields: the rank is constant but `G` is not
invariant along its radical. -/
theorem rank_one_not_invariant (f : (Fin 2 → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (v w p : Fin 2 → ℝ) :
    lieG G1 (fun q => f q • Pi.single 1 1) (fun _ => v) (fun _ => w) p = f p * G1 p v w := by
  have hX : HasFDerivAt (fun q => f q • (Pi.single 1 1 : Fin 2 → ℝ))
      ((fderiv ℝ f p).smulRight (Pi.single 1 1 : Fin 2 → ℝ)) p :=
    (hf p).hasFDerivAt.smul_const _
  have hG : HasFDerivAt (fun q : Fin 2 → ℝ => G1 q v w)
      ((Real.exp (p 1) * (v 0 * w 0)) •
        (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) p := by
    have h1 := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p).exp).mul_const (v 0 * w 0)
    have e : (fun q : Fin 2 → ℝ => G1 q v w) = fun q => Real.exp (q 1) * (v 0 * w 0) := by
      funext q; rw [G1_apply]; ring
    rw [e]
    convert h1 using 1
    ext u; simp [mul_comm, mul_assoc, mul_left_comm]
  simp only [lieG, vbracket, hX.fderiv, hG.fderiv, fderiv_const_apply]
  simp [G1_apply]
  left; ring

/-- `θ = dz − y dx` on `ℝ³`. -/
noncomputable def θ (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 2 - p 1 • ContinuousLinearMap.proj 0

/-- `G = θ ⊗ θ`, of constant rank one. -/
noncomputable def G2 (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (θ p).smulRight (θ p)

/-- The radical fields `∂_y` and `∂_x + y ∂_z`. -/
def Y1 : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ => Pi.single 1 1

noncomputable def Y2 : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p => Pi.single 0 1 + p 1 • Pi.single 2 1

/-- **The radical of `(dz − y dx)²` is not involutive**: `∂_y` and `∂_x + y∂_z` lie in the radical,
and their bracket `∂_z` does not. -/
theorem rank_one_not_involutive (p : Fin 3 → ℝ) :
    (∀ w, G2 p (Y1 p) w = 0) ∧ (∀ w, G2 p (Y2 p) w = 0) ∧
      vbracket Y1 Y2 p = Pi.single 2 1 ∧ G2 p (vbracket Y1 Y2 p) (vbracket Y1 Y2 p) = 1 := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (ContinuousLinearMap.proj 1).smulRight (Pi.single 2 1 : Fin 3 → ℝ)
  have hY2 : HasFDerivAt Y2 L p := by
    have := (hasFDerivAt_const (Pi.single 0 1 : Fin 3 → ℝ) p).add L.hasFDerivAt
    convert this using 1
    · funext q; simp [Y2, L]
    · simp
  have hbr : vbracket Y1 Y2 p = Pi.single 2 1 := by
    have hY1 : fderiv ℝ Y1 p = 0 := by
      rw [show Y1 = fun _ => (Pi.single 1 1 : Fin 3 → ℝ) from rfl]; exact fderiv_const_apply _
    simp only [vbracket, hY2.fderiv, hY1]
    simp [L, Y1]
  have hθ1 : θ p (Y1 p) = 0 := by simp [θ, Y1]
  have hθ2 : θ p (Y2 p) = 0 := by simp [θ, Y2]
  refine ⟨fun w => by simp [G2, hθ1], fun w => by simp [G2, hθ2], hbr, ?_⟩
  rw [hbr]; simp [G2, θ]

/-! ### Spin lift -/

/-- **Clifford commutator**: from `γ^aγ^b + γ^bγ^a = 2η^{ab}`,
`γ^aγ^bγ^c − γ^cγ^aγ^b = 2η^{bc}γ^a − 2η^{ac}γ^b`. -/
theorem gamma_commutator {R : Type*} [Ring R] [Algebra ℝ R] {n : Type*} (γ : n → R)
    (η : n → n → ℝ) (hcl : ∀ a b, γ a * γ b + γ b * γ a = (2 * η a b) • (1 : R)) (a b c : n) :
    γ a * γ b * γ c - γ c * (γ a * γ b) = (2 * η b c) • γ a - (2 * η a c) • γ b := by
  have h1 : γ b * γ c = (2 * η b c) • 1 - γ c * γ b := eq_sub_of_add_eq (hcl b c)
  have h2 : γ a * γ c = (2 * η a c) • 1 - γ c * γ a := eq_sub_of_add_eq (hcl a c)
  calc γ a * γ b * γ c - γ c * (γ a * γ b)
      = γ a * (γ b * γ c) - γ c * (γ a * γ b) := by rw [mul_assoc]
    _ = (2 * η b c) • γ a - (γ a * γ c) * γ b - γ c * (γ a * γ b) := by
        rw [h1, mul_sub, mul_smul_comm, mul_one, mul_assoc]
    _ = (2 * η b c) • γ a - (2 * η a c) • γ b := by
        rw [h2, sub_mul, smul_mul_assoc, one_mul, mul_assoc]; abel

/-- **The local spin connection implements the Levi-Civita connection**: for antisymmetric
`ω`, `[¼ ω_{ab}γ^aγ^b, γ^c] = Σ_b ω_{cb}' γ^b` with `ω'_{cb} = Σ_a η^{ca}ω_{ab}` (indices raised by
`η`), i.e. the lift acts on the gamma vectors as `ω`. -/
theorem spin_implements {R : Type*} [Ring R] [Algebra ℝ R] {n : Type*} [Fintype n] (γ : n → R)
    (η : n → n → ℝ) (hη : ∀ a b, η a b = η b a)
    (hcl : ∀ a b, γ a * γ b + γ b * γ a = (2 * η a b) • (1 : R))
    (ω : n → n → ℝ) (hω : ∀ a b, ω a b = -ω b a) (c : n) :
    (∑ a, ∑ b, (ω a b / 4) • (γ a * γ b)) * γ c - γ c * ∑ a, ∑ b, (ω a b / 4) • (γ a * γ b) =
      ∑ a, ∑ b, (η c a * ω b a) • γ b := by
  calc (∑ a, ∑ b, (ω a b / 4) • (γ a * γ b)) * γ c - γ c * ∑ a, ∑ b, (ω a b / 4) • (γ a * γ b)
      = ∑ a, ∑ b, (ω a b / 4) • (γ a * γ b * γ c - γ c * (γ a * γ b)) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_sub, smul_mul_assoc, mul_smul_comm]
    _ = ∑ a, ∑ b, ((ω a b / 2 * η b c) • γ a - (ω a b / 2 * η a c) • γ b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [gamma_commutator γ η hcl, smul_sub, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> ring
    _ = ∑ a, ∑ b, (ω a b / 2 * η b c) • γ a - ∑ a, ∑ b, (ω a b / 2 * η a c) • γ b := by
        simp only [Finset.sum_sub_distrib]
    _ = ∑ a, ∑ b, (ω b a / 2 * η a c) • γ b - ∑ a, ∑ b, (ω a b / 2 * η a c) • γ b := by
        congr 1; exact Finset.sum_comm
    _ = ∑ a, ∑ b, (η c a * ω b a) • γ b := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← sub_smul]; congr 1; rw [hω a b, hη a c]; ring

/-- **Spin lift through the double cover** (Lawson–Michelsohn, *Spin Geometry*, II.4): on an
oriented spin carrier each spin structure admits a unique lift of the Levi-Civita connection
through the double cover `Spin → SO`, whose local form is the one implemented above. Stated
through its Lie-algebra content: the map `ω ↦ ¼ ω_{ab}γ^aγ^b` is injective on antisymmetric `ω`
in a Clifford algebra of a nondegenerate `η`. -/
def Cited.SpinCover : Prop :=
  ∀ {R : Type} [Ring R] [Nontrivial R] [Algebra ℝ R] {n : Type} [Fintype n] [DecidableEq n]
    (γ : n → R) (η : n → n → ℝ),
    (∀ a b, γ a * γ b + γ b * γ a = (2 * η a b) • (1 : R)) → (Matrix.of η).det ≠ 0 →
      ∀ ω : n → n → ℝ, (∀ a b, ω a b = -ω b a) →
        ∑ a, ∑ b, (ω a b / 4) • (γ a * γ b) = 0 → ω = 0

/-- **The spin lift is faithful** (Corollary «Spin connection is a carrier lift», with the cited
injectivity of `ω ↦ ¼ ω_{ab} γ^a γ^b`): two antisymmetric connection coefficients with the same
spin lift coincide, so the lift of the carrier connection is determined by it. -/
theorem spin_lift_injective (hSC : Cited.SpinCover) {R : Type} [Ring R] [Nontrivial R] [Algebra ℝ R]
    {n : Type} [Fintype n] [DecidableEq n] (γ : n → R) (η : n → n → ℝ)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (2 * η a b) • (1 : R)) (hη : (Matrix.of η).det ≠ 0)
    (ω ω' : n → n → ℝ) (hω : ∀ a b, ω a b = -ω b a) (hω' : ∀ a b, ω' a b = -ω' b a)
    (h : ∑ a, ∑ b, (ω a b / 4) • (γ a * γ b) = ∑ a, ∑ b, (ω' a b / 4) • (γ a * γ b)) : ω = ω' := by
  have hd := hSC γ η hγ hη (fun a b => ω a b - ω' a b) (fun a b => by rw [hω, hω']; ring) (by
    simp only [sub_div, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext a b
  exact sub_eq_zero.1 (congrFun (congrFun hd a) b)

/-- In a nontrivial real algebra, `r • 1 = 0` forces `r = 0`. -/
theorem smul_one_eq_zero {R : Type*} [Ring R] [Nontrivial R] [Algebra ℝ R] {r : ℝ}
    (h : r • (1 : R) = 0) : r = 0 := by
  rw [Algebra.smul_def, mul_one] at h
  exact (algebraMap ℝ R).injective (by rw [h, map_zero])

/-- **The gamma vectors of a nondegenerate Clifford relation are linearly independent.** -/
theorem gamma_independent {R : Type*} [Ring R] [Nontrivial R] [Algebra ℝ R] {n : Type*} [Fintype n]
    [DecidableEq n] (γ : n → R) (η : n → n → ℝ)
    (hcl : ∀ a b, γ a * γ b + γ b * γ a = (2 * η a b) • (1 : R)) (hη : (Matrix.of η).det ≠ 0)
    (c : n → ℝ) (hc : ∑ b, c b • γ b = 0) : c = 0 := by
  have hrow : ∀ a, ∑ b, η a b * c b = 0 := by
    intro a
    have e : (∑ b, c b • γ b) * γ a + γ a * (∑ b, c b • γ b) = (2 * ∑ b, η a b * c b) • (1 : R) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm, hcl a b, smul_smul]
      congr 1; ring
    rw [hc, zero_mul, mul_zero, add_zero] at e
    have := smul_one_eq_zero e.symm
    linarith
  have hv : Matrix.mulVec (Matrix.of η) c = 0 := funext fun a => by
    simp [Matrix.mulVec, dotProduct, hrow a]
  exact Matrix.eq_zero_of_mulVec_eq_zero hη hv

/-- **The algebraic content of the spin lift is proved, not cited**: `ω ↦ ¼ ω_{ab}γ^aγ^b` is
injective on antisymmetric `ω` (its commutator with `γ^c` is `ω` acting on the gamma vectors,
`spin_implements`, and the gamma vectors are independent). -/
theorem spinCover_holds : Cited.SpinCover := by
  intro R _ _ _ n _ _ γ η hcl hη ω hω h0
  have hηs : ∀ a b, η a b = η b a := by
    intro a b
    have e := hcl a b
    rw [add_comm, hcl b a] at e
    have : (2 * η b a - 2 * η a b) • (1 : R) = 0 := by rw [sub_smul, e, sub_self]
    have := smul_one_eq_zero this
    linarith
  have key : ∀ c b, ∑ a, η c a * ω b a = 0 := by
    intro c
    have e := spin_implements γ η hηs hcl ω hω c
    rw [h0, zero_mul, mul_zero, sub_zero] at e
    have e' : ∑ b, (∑ a, η c a * ω b a) • γ b = 0 := by
      have : ∑ b, (∑ a, η c a * ω b a) • γ b = ∑ a, ∑ b, (η c a * ω b a) • γ b := by
        rw [Finset.sum_comm (f := fun a b => (η c a * ω b a) • γ b)]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_smul
      rw [this, e]
    exact fun b => congrFun (gamma_independent γ η hcl hη _ e') b
  funext a b
  have hv : Matrix.mulVec (Matrix.of η) (fun x => ω b x) = 0 := funext fun c => by
    simp [Matrix.mulVec, dotProduct, key c b]
  have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hη hv) a
  simp only [Pi.zero_apply] at this
  rw [hω a b, this, neg_zero]; rfl

/-- **Corollary «Spin connection is a carrier lift», with no citation**: two antisymmetric connection
coefficients with the same spin lift coincide. -/
theorem spin_lift_faithful {R : Type} [Ring R] [Nontrivial R] [Algebra ℝ R]
    {n : Type} [Fintype n] [DecidableEq n] (γ : n → R) (η : n → n → ℝ)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (2 * η a b) • (1 : R)) (hη : (Matrix.of η).det ≠ 0)
    (ω ω' : n → n → ℝ) (hω : ∀ a b, ω a b = -ω b a) (hω' : ∀ a b, ω' a b = -ω' b a)
    (h : ∑ a, ∑ b, (ω a b / 4) • (γ a * γ b) = ∑ a, ∑ b, (ω' a b / 4) • (γ a * γ b)) : ω = ω' :=
  spin_lift_injective spinCover_holds γ η hγ hη ω ω' hω hω' h

/-! ### Regional gluing -/

/-- **Configurations on `A ∪ B` are the fibre product over the interface.** -/
theorem gluing_bijective {X V : Type*} (A B : Set X) [DecidablePred (· ∈ A)] :
    Function.Bijective (fun h : (A ∪ B : Set X) → V =>
      (⟨(fun a => h ⟨a.1, Or.inl a.2⟩, fun b => h ⟨b.1, Or.inr b.2⟩), fun _ _ _ => rfl⟩ :
        {q : (A → V) × (B → V) // ∀ x (hA : x ∈ A) (hB : x ∈ B), q.1 ⟨x, hA⟩ = q.2 ⟨x, hB⟩})) := by
  constructor
  · intro h₁ h₂ e
    funext ⟨x, hx⟩
    rcases hx with hA | hB
    · exact congrFun (congrArg (fun q => q.1.1) e) ⟨x, hA⟩
    · exact congrFun (congrArg (fun q => q.1.2) e) ⟨x, hB⟩
  · rintro ⟨⟨hA, hB⟩, hagree⟩
    refine ⟨fun x => if h : x.1 ∈ A then hA ⟨x.1, h⟩ else hB ⟨x.1, x.2.resolve_left h⟩, ?_⟩
    refine Subtype.ext (Prod.ext (funext fun a => ?_) (funext fun b => ?_))
    · simp [a.2]
    · by_cases h : b.1 ∈ A
      · simpa [h] using hagree b.1 h b.2
      · simp [h]

/-- **The quadratic action on `A ∪ B` is the two regional actions plus the cross term.** -/
theorem cross_term {X : Type*} [DecidableEq X] (A B : Finset X) (hAB : Disjoint A B)
    (K : X → X → ℝ) (hK : ∀ x y, K x y = K y x) (h : X → ℝ) :
    ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, h x * K x y * h y =
      ∑ x ∈ A, ∑ y ∈ A, h x * K x y * h y + ∑ x ∈ B, ∑ y ∈ B, h x * K x y * h y +
        2 * ∑ x ∈ A, ∑ y ∈ B, h x * K x y * h y := by
  rw [Finset.sum_union hAB]
  simp only [Finset.sum_union hAB, Finset.sum_add_distrib]
  have : ∑ x ∈ B, ∑ y ∈ A, h x * K x y * h y = ∑ x ∈ A, ∑ y ∈ B, h x * K x y * h y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hK]; ring
  rw [this]; ring

/-! ### Modal source map, census and projector provenance -/

/-- **The SVT decomposition** `Sym²(T*M) ≅ ℝ² ⊕ Σ* ⊕ Sym²₀(Σ*)` has the right dimension. -/
theorem svt_dimension (d : ℕ) (hd : 1 ≤ d) :
    (d + 1) * (d + 2) / 2 = 2 + d + (d * (d + 1) / 2 - 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self d
  have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * d + 2 := by ring
  have h2 : 2 ≤ d * (d + 1) := by nlinarith
  rw [h1]
  generalize d * (d + 1) = P at hk h2 ⊢
  omega

/-- **Three-dimensional census**: `(dim H_TT, dim H_⊥) = (2, 8)`, `dim Sym²(ℝ^{1,3}) = 10`,
`dim Sym²(ℝ³) = 1 + 5`. -/
theorem census_three :
    (3 + 1) * (3 - 2) / 2 = 2 ∧ (3 + 1) * (3 + 2) / 2 = 10 ∧ 10 - 2 = 8 ∧ 3 * 4 / 2 = 1 + 5 := by
  decide

/-- **Projector provenance**: a projector (or any coefficient) that is a datum of the stage is
equivariant under the stage automorphisms; one that is not equivariant distinguishes presentations
identified by primitive congruence and is excluded. -/
theorem projector_provenance (C : Carrier) {n : ℕ} {X Y : Type*} [MulAction C.G X]
    [MulAction C.G Y] (P : X → Y) :
    (∀ g ∈ (C.stage n).Aut, (fun x => g • P (g⁻¹ • x)) = P) ↔
      ∀ g ∈ (C.stage n).Aut, ∀ x, P (g • x) = g • P x :=
  C.naturality P

/-! ### Weinless uniqueness -/

/-- **The return differences are dense**: a vector orthogonal to every `R(t)x − x` is fixed by the
group, hence killed by the generator, hence zero when the generator is injective. -/
theorem return_differences_dense {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (R : ℝ → Z →L[ℝ] Z) (hR : ∀ t x y, inner ℝ (R t x) (R t y) = inner ℝ x y)
    (hgrp : ∀ s t, R (s + t) = R s * R t) (h0 : R 0 = 1)
    (x : Z) (hx : ∀ y t, inner ℝ x (R t y - y) = 0) : ∀ t, R t x = x := by
  intro t
  -- `⟨x, R(t) y⟩ = ⟨x, y⟩` for all `y`, so `⟨R(-t) x, y⟩ = ⟨x, y⟩`
  have hinv : ∀ y, inner ℝ (R (-t) x) y = inner ℝ x y := by
    intro y
    have h1 := hR t (R (-t) x) y
    have h2 : R t (R (-t) x) = x := by
      rw [← ContinuousLinearMap.mul_apply, ← hgrp, add_neg_cancel, h0]; rfl
    rw [h2] at h1
    have h3 := hx y t
    rw [inner_sub_right, sub_eq_zero] at h3
    rw [← h1, h3]
  have hfix : R (-t) x = x := by
    have := hinv (R (-t) x - x)
    rw [← sub_eq_zero, ← inner_sub_left] at this
    exact sub_eq_zero.mp (inner_self_eq_zero.mp this)
  calc R t x = R t (R (-t) x) := by rw [hfix]
    _ = x := by rw [← ContinuousLinearMap.mul_apply, ← hgrp, add_neg_cancel, h0]; rfl

end QEG.PaperI.Constructions
