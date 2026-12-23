module

public import QEG.PaperI.QuadraticCharacterizations
public import QEG.PaperI.SupplementConstructions
public import QEG.PaperI.NewtonHooke

/-!
# Paper I and Supplement: sentences completed

* `isotropy_quadratic_unique`: Supplement, Proposition «Quadratic comparison from unmarked isotropy»: `F = Q^{m/2}` for a unique positive form `Q`;
* `factorization_iff`, `interface_iff`: Supplement, Proposition «Regional gluing and effective factorization»: exact factorization only when the
  interface datum and the cross-response decouple (the action on a finite set of points, for every state);
* `planeWave_*`: Lemma «Translations rotate the orbital quadrature factor» (l. 2947): `S_k ≃ Q_k ⊗ W_k` and `T(a) = R(k·a) ⊗ 1`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.PaperI.QuadChar QEG.PaperI.Constructions
open scoped TensorProduct

/-! ### uniqueness of the quadratic readout -/

/-- two nonnegative functions with the same power `m/2`, `m > 0`, are equal -/
theorem readout_unique {V : Type*} {m : ℝ} (hm : 0 < m) {Q Q' : V → ℝ} (h0 : ∀ v, 0 ≤ Q v) (h0' : ∀ v, 0 ≤ Q' v)
    (h : ∀ v, Q v ^ (m / 2) = Q' v ^ (m / 2)) : Q = Q' :=
  funext fun v => Real.rpow_left_injOn (by positivity : m / 2 ≠ 0) (h0 v) (h0' v) (h v)

/-- **`F = Q^{m/2}` for a unique positive-definite quadratic form.** -/
theorem isotropy_quadratic_unique (hII : Cited.InvariantInnerProduct) {n : ℕ} (hn : 0 < n)
    (F : (Fin n → ℝ) → ℝ) (m : ℝ) (hc : Continuous F) (hpos : ∀ v, v ≠ 0 → 0 < F v) (hm : 0 < m)
    (hhom : ∀ c : ℝ, 0 < c → ∀ v, F (c • v) = c ^ m * F v)
    (htrans : ∀ u v, F u = 1 → F v = 1 →
      ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det ∧ (∀ w, F (A *ᵥ w) = F w) ∧ A *ᵥ u = v) :
    ∃! Q : QuadraticForm ℝ (Fin n → ℝ), Q.PosDef ∧ ∀ v, F v = Q v ^ (m / 2) := by
  obtain ⟨T, hT, r, hr, h⟩ := isotropy_quadratic hII hn F m hc hpos hm hhom htrans
  let Q : QuadraticForm ℝ (Fin n → ℝ) := LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' ℝ (r⁻¹ • Tᵀ * T))
  have hQ : ∀ v, Q v = ((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) / r := fun v => by
    have : Q v = v ⬝ᵥ ((r⁻¹ • Tᵀ * T) *ᵥ v) :=
      (LinearMap.BilinMap.toQuadraticMap_apply _ _).trans (Matrix.toLinearMap₂'_apply' _ _ _)
    rw [this, Matrix.smul_mul, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
    ring
  refine ⟨Q, ⟨fun v hv => ?_, fun v => by rw [hQ]; exact h v⟩, fun Q' hQ' => ?_⟩
  · rw [hQ]
    refine div_pos (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => hv ?_) hr
    have h1 : T *ᵥ v = 0 := dotProduct_self_eq_zero.1 h0.symm
    have := congrArg (fun y => T⁻¹ *ᵥ y) h1
    simpa [mulVec_mulVec, nonsing_inv_mul T hT] using this
  · have := readout_unique hm (Q := Q') (Q' := Q) (fun v => hQ'.1.nonneg v)
      (fun v => by rw [hQ]; exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hr.le)
      (fun v => by rw [← hQ'.2 v, hQ]; exact h v)
    exact DFunLike.coe_injective this

/-- **Factorization for any pair of regions** (Supplement, «Gluing and factorization»): for a symmetric quadratic
response on the configurations, the action factorizes on every pair of configurations supported in the two regions
exactly when the cross-response between them vanishes. Regions, kernels and index sets are arbitrary; `factorization_iff`
is the instance of finitely many points. -/
theorem factorization_iff_form {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (VA VB : Submodule ℝ V) :
    (∀ a ∈ VA, ∀ b ∈ VB, B (a + b) (a + b) = B a a + B b b) ↔ ∀ a ∈ VA, ∀ b ∈ VB, B a b = 0 := by
  have e : ∀ a b, B (a + b) (a + b) = B a a + B b b + 2 * B a b := fun a b => by
    simp only [map_add, LinearMap.add_apply, hB b a]; ring
  constructor
  · intro h a ha b hb
    have := h a ha b hb
    rw [e] at this; linarith
  · intro h a ha b hb
    rw [e, h a ha b hb]; ring

/-! ### exact factorization -/

/-- **The quadratic action factorizes for every state exactly when the cross-response vanishes.** -/
theorem factorization_iff {X : Type*} [DecidableEq X] (A B : Finset X) (hAB : Disjoint A B) (K : X → X → ℝ) (hK : ∀ x y, K x y = K y x) :
    (∀ h : X → ℝ, ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, h x * K x y * h y =
      ∑ x ∈ A, ∑ y ∈ A, h x * K x y * h y + ∑ x ∈ B, ∑ y ∈ B, h x * K x y * h y) ↔ ∀ x ∈ A, ∀ y ∈ B, K x y = 0 := by
  have hc := cross_term A B hAB K hK
  constructor
  · intro H a ha b hb
    have h1 : ∀ h : X → ℝ, ∑ x ∈ A, ∑ y ∈ B, h x * K x y * h y = 0 := fun h => by have := hc h; rw [H h] at this; linarith
    have hab : a ≠ b := fun h => Finset.disjoint_left.1 hAB ha (h ▸ hb)
    have h2 := h1 fun x => if x = a ∨ x = b then 1 else 0
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b] at h2
    · simpa using h2
    · intro y hy hyb
      have : y ≠ a := fun h => Finset.disjoint_left.1 hAB ha (h ▸ hy)
      simp [this, hyb]
    · exact fun h => absurd hb h
    · intro x hx hxa
      have : x ≠ b := fun h => Finset.disjoint_left.1 hAB hx (h ▸ hb)
      simp [this, hxa]
    · exact fun h => absurd ha h
  · intro H h
    have h0 : ∑ x ∈ A, ∑ y ∈ B, h x * K x y * h y = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by rw [H x hx y hy]; ring
    rw [hc h, h0]; ring

/-- **The regional states are independent exactly when there is no shared interface.** -/
theorem interface_iff {X V : Type*} [Nontrivial V] (A B : Set X) :
    (∀ (p : A → V) (q : B → V), ∀ x (hA : x ∈ A) (hB : x ∈ B), p ⟨x, hA⟩ = q ⟨x, hB⟩) ↔ A ∩ B = ∅ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  constructor
  · intro H
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hab ?_
    exact H (fun _ => a) (fun _ => b) x hx.1 hx.2
  · intro H p q x hA hB
    exact absurd (show x ∈ A ∩ B from ⟨hA, hB⟩) (by rw [H]; exact Set.notMem_empty x)

/-! ### the plane-wave sector -/
section planeWave
variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- the field `(q₀ cos(k·x) + q₁ sin(k·x)) w` of `q ⊗ w` -/
noncomputable def planeWave (k : E →ₗ[ℝ] ℝ) : (Fin 2 → ℝ) ⊗[ℝ] W →ₗ[ℝ] (E → W) :=
  TensorProduct.lift
    { toFun := fun q =>
        { toFun := fun w x => (q 0 * Real.cos (k x) + q 1 * Real.sin (k x)) • w
          map_add' := fun a b => by funext x; simp [smul_add]
          map_smul' := fun c a => by funext x; simp [smul_smul, mul_comm] }
      map_add' := fun a b => by ext w x; simp [← add_smul]; congr 1; ring
      map_smul' := fun c a => by ext w x; simp [smul_smul]; congr 1; ring }

theorem planeWave_tmul (k : E →ₗ[ℝ] ℝ) (q : Fin 2 → ℝ) (w : W) (x : E) :
    planeWave k (q ⊗ₜ w) x = (q 0 * Real.cos (k x) + q 1 * Real.sin (k x)) • w := rfl

/-- **`S_k ≃ Q_k ⊗ W_k`**, with `S_k` the range of `planeWave k`: the map is injective for `k ≠ 0`. -/
theorem planeWave_injective (k : E →ₗ[ℝ] ℝ) (hk : k ≠ 0) : Function.Injective (planeWave (W := W) k) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, k x ≠ 0 := by
    by_contra h; push Not at h; exact hk (LinearMap.ext h)
  have hpt : ∀ θ : ℝ, ∃ x, k x = θ := fun θ => ⟨(θ / k x₀) • x₀, by simp [hx₀]⟩
  -- every tensor is `e₀ ⊗ a + e₁ ⊗ b`
  have hrep : ∀ t : (Fin 2 → ℝ) ⊗[ℝ] W, ∃ a b : W, t = Pi.single 0 1 ⊗ₜ a + Pi.single 1 1 ⊗ₜ b := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul q w =>
      refine ⟨q 0 • w, q 1 • w, ?_⟩
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1; funext i; fin_cases i <;> simp
    | add s t hs ht =>
      obtain ⟨a, b, rfl⟩ := hs
      obtain ⟨c, d, rfl⟩ := ht
      exact ⟨a + c, b + d, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨a, b, rfl⟩ := hrep t
  have h1 : ∀ x, Real.cos (k x) • a + Real.sin (k x) • b = 0 := fun x => by
    have := congrFun ht x
    simpa [planeWave_tmul] using this
  obtain ⟨x, hx⟩ := hpt 0
  obtain ⟨y, hy⟩ := hpt (Real.pi / 2)
  have ha := h1 x
  have hb := h1 y
  rw [hx] at ha
  rw [hy] at hb
  simp at ha hb
  rw [ha, hb]; simp

/-- the rotation of the coordinates of `Q_k` induced on the basis `cos, sin` -/
noncomputable def quadMap (θ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (quadRot θ)ᵀ.mulVecLin

/-- **`T(a) = R(k·a) ⊗ 1`**: the translation by `a` acts on `Q_k` by the rotation of angle `k·a` of the basis `cos(k·x), sin(k·x)`
(`cos ↦ cos θ cos − sin θ sin`, `sin ↦ sin θ cos + cos θ sin`), and not on `W_k`. -/
theorem planeWave_translation (k : E →ₗ[ℝ] ℝ) (a : E) (t : (Fin 2 → ℝ) ⊗[ℝ] W) (x : E) :
    planeWave k t (x + a) = planeWave k (TensorProduct.map (quadMap (k a)) LinearMap.id t) x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul q w =>
    rw [TensorProduct.map_tmul, planeWave_tmul, planeWave_tmul, map_add, (translation_rotation _ _).1, (translation_rotation _ _).2]
    congr 1
    simp [quadMap, quadRot, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
end planeWave

end QEG.PaperI
