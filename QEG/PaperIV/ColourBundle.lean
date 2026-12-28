module

public import Mathlib

/-!
# Paper IV, Supplemental Theorem S7.5: the colour bundle as an extension of structure group

Algebra of `𝒫_c = 𝒫_sp ×_ι SU(3)`, with `(pr, g) ∼ (p, ι(r)g)`, for a right action `act` of a group
`H` (spatial frames, `SO(3)`) on `P` and a homomorphism `ι : H →* G` (`G = SU(3)`):

* `frame_change`: `(pr, ι(r)⁻¹g) ∼ (p, g)`;
* `right_action_respects`: `R_k(p,g) = (p, gk)` descends;
* `gauge_respects`, `gauge_consistency`: `Ψ_h(p,g) = (p, h(p)g)` descends iff
  `h(pr) = ι(r)⁻¹h(p)ι(r)`;
* `lift_respects`, `lift_commutes`: an equivariant `F_sp` lifts and commutes with every `R_k`;
* `transport_gauge`: `φ̃Ψ_hφ̃⁻¹ = Ψ_{h∘φ⁻¹}`;
* `kronecker_commute`: generators on separate tensor factors commute;
* `real_special_unitary`: a real matrix is in `SU(3)` iff it is in `SO(3)` (the fixed points of
  complex conjugation, the type-AI inclusion).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.ColourBundle

variable {P H G : Type*} [Group H] [Group G] (act : P → H → P) (ι : H →* G)

/-- The extension relation: `(pr, g) ∼ (p, ι(r)g)`. -/
def Rel (x y : P × G) : Prop := ∃ r : H, x.1 = act y.1 r ∧ y.2 = ι r * x.2

theorem frame_change (p : P) (r : H) (g : G) : Rel act ι (act p r, (ι r)⁻¹ * g) (p, g) :=
  ⟨r, rfl, by simp⟩

theorem right_action_respects {x y : P × G} (h : Rel act ι x y) (k : G) :
    Rel act ι (x.1, x.2 * k) (y.1, y.2 * k) := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, h1, by simp [h2, mul_assoc]⟩

/-- A frame-equivariant `h` gives a gauge map that respects the relation. -/
theorem gauge_respects (hg : P → G) (heq : ∀ p r, hg (act p r) = (ι r)⁻¹ * hg p * ι r)
    {x y : P × G} (h : Rel act ι x y) : Rel act ι (x.1, hg x.1 * x.2) (y.1, hg y.1 * y.2) := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨r, h1, ?_⟩
  simp only [h1, heq, h2]; group

/-- Conversely, consistency on `[pr, 1] = [p, ι(r)]` forces the equivariance of `h`. -/
theorem gauge_consistency (hg : P → G) (p : P) (r : H)
    (hc : hg p * ι r = ι r * hg (act p r)) : hg (act p r) = (ι r)⁻¹ * hg p * ι r := by
  rw [mul_assoc, hc]; group

/-- An equivariant map of frames lifts. -/
theorem lift_respects {P' : Type*} (act' : P' → H → P') (F : P → P')
    (hF : ∀ p r, F (act p r) = act' (F p) r) {x y : P × G} (h : Rel act ι x y) :
    Rel act' ι (F x.1, x.2) (F y.1, y.2) := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, by rw [h1, hF], h2⟩

/-- The lift acts on the first factor and `R_k` on the second: they commute. -/
theorem lift_commutes {P' : Type*} (F : P → P') (x : P × G) (k : G) :
    (F x.1, x.2 * k) = (fun z : P' × G => (z.1, z.2 * k)) (F x.1, x.2) := rfl

/-- Transport of a gauge map by a lifted relabelling: `φ̃Ψ_hφ̃⁻¹ = Ψ_{h∘φ⁻¹}`. -/
theorem transport_gauge {P' : Type*} (φ : P ≃ P') (hg : P → G) (z : P' × G) :
    (φ (φ.symm z.1), hg (φ.symm z.1) * z.2) = (z.1, (hg ∘ φ.symm) z.1 * z.2) := by
  simp

/-- Generators on separate tensor factors commute. -/
theorem kronecker_commute {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    kroneckerMap (· * ·) A (1 : Matrix n n ℂ) * kroneckerMap (· * ·) (1 : Matrix m m ℂ) B =
      kroneckerMap (· * ·) (1 : Matrix m m ℂ) B * kroneckerMap (· * ·) A (1 : Matrix n n ℂ) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp

/-- The type-AI inclusion: a real matrix lies in `SU(3)` iff it lies in `SO(3)`. -/
theorem real_special_unitary (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (R.map Complex.ofReal ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) ↔
      (R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_specialOrthogonalGroup_iff,
    Matrix.mem_unitaryGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have hdet : (R.map Complex.ofReal).det = (R.det : ℂ) := by
    have := RingHom.map_det Complex.ofRealHom R
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm
  have hstar : star (R.map Complex.ofReal) = Rᵀ.map Complex.ofReal := by
    ext i j; simp [Matrix.star_apply]
  have hmul : R.map Complex.ofReal * Rᵀ.map Complex.ofReal = (R * Rᵀ).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [hdet, hstar, hmul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by exact_mod_cast h2⟩
    ext i j
    have := congrFun₂ h1 i j
    simp [Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;> exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; simp, by exact_mod_cast h2⟩

/-- An isometry `F*G' = G` with `F u = u'` maps `u^⊥` into `u'^⊥` and preserves the induced metric. -/
theorem perp_preserved {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (G : LinearMap.BilinForm ℝ V) (G' : LinearMap.BilinForm ℝ W) (F : V →ₗ[ℝ] W) (u : V)
    (hF : ∀ x y, G' (F x) (F y) = G x y) (x : V) (hx : G x u = 0) :
    G' (F x) (F u) = 0 ∧ ∀ y, G' (F x) (F y) = G x y := ⟨by rw [hF, hx], fun y => hF x y⟩

/-- A linear frame map is equivariant for the right action by matrices: `F(pr) = F(p)r`. -/
theorem frame_map_equivariant {n : Type*} [Fintype n] (A p r : Matrix n n ℝ) :
    A * (p * r) = (A * p) * r := (Matrix.mul_assoc A p r).symm

/-- For a right action (`act p 1 = p`, `act (act p r) s = act p (r * s)`), `Rel` is an equivalence
relation, so the quotient `𝒫_c` of the text is well formed. -/
theorem rel_equivalence (h1 : ∀ p, act p 1 = p) (hm : ∀ p r s, act (act p r) s = act p (r * s)) :
    Equivalence (Rel act ι) := by
  refine ⟨fun x => ⟨1, (h1 x.1).symm, by simp⟩, ?_, ?_⟩
  · rintro x y ⟨r, h₁, h₂⟩
    refine ⟨r⁻¹, ?_, ?_⟩
    · rw [h₁, hm, mul_inv_cancel, h1]
    · rw [h₂, map_inv]; group
  · rintro x y z ⟨r, h₁, h₂⟩ ⟨s, h₃, h₄⟩
    refine ⟨s * r, ?_, ?_⟩
    · rw [h₁, h₃, hm]
    · rw [h₄, h₂, map_mul]; group

end QEG.PaperIV.ColourBundle
