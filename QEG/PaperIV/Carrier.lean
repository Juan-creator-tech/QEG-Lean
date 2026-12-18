module

public import Mathlib

/-!
# Paper IV, Section 3: nonlinear extension of the single carrier

* Congruence invariants of a single positive form are constant: `posDef_factor`,
  `congruence_invariant_const`.
* Complete isotropic invariants (scaling and reversal): `inv1`, `inv2`, `inv3`, `tracefree`,
  `invariants_scaling`.
* Stored quartic of the generated record at finite strain: `strain_record_homogeneous`.
* The `(9,6,1)` source quartic and its Hessian: `source_ray`, `source_quartic_hessian`,
  `source_quartic_posdef`.
* Chain rule, Schur complement and mixed vertices (ii), (iii): `schur_completed_square`,
  `polarization_vertex`.
-/

@[expose] public section

open Real Matrix

namespace QEG.PaperIV

section Congruence
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every positive definite form is a Gram form `Bᵀ B` with `B` invertible. -/
lemma posDef_factor {G : Matrix n n ℝ} (hG : G.PosDef) :
    ∃ B : Matrix n n ℝ, IsUnit B.det ∧ G = Bᵀ * B := by
  set e := hG.1.eigenvalues
  set U : Matrix n n ℝ := (hG.1.eigenvectorUnitary : Matrix n n ℝ)
  have hspec := hG.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hUu : star U * U = 1 := Unitary.coe_star_mul_self hG.1.eigenvectorUnitary
  refine ⟨diagonal (fun i => √(e i)) * star U, ?_, ?_⟩
  · rw [det_mul, IsUnit.mul_iff]
    constructor
    · rw [det_diagonal]
      exact (Finset.prod_pos fun i _ => sqrt_pos.mpr (hG.eigenvalues_pos i)).ne'.isUnit
    · have h1 : (star U).det * U.det = 1 := by rw [← det_mul, hUu, det_one]
      exact IsUnit.of_mul_eq_one _ h1
  · have hst : (star U)ᵀ = U := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    rw [transpose_mul, hst, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    have : (fun i => √(e i) * √(e i)) = (RCLike.ofReal ∘ e : n → ℝ) := by
      funext i; simp only [Function.comp, RCLike.ofReal_real_eq_id, id]; exact mul_self_sqrt (hG.eigenvalues_pos i).le
    rw [this, ← Matrix.mul_assoc]
    exact hspec

/-- **Congruence invariants of a single positive form are constant.** -/
theorem congruence_invariant_const (F : Matrix n n ℝ → ℝ)
    (hF : ∀ (L G : Matrix n n ℝ), IsUnit L.det → F (Lᵀ * G * L) = F G)
    {G₁ G₂ : Matrix n n ℝ} (h₁ : G₁.PosDef) (h₂ : G₂.PosDef) : F G₁ = F G₂ := by
  obtain ⟨B₁, hB₁, rfl⟩ := posDef_factor h₁
  obtain ⟨B₂, hB₂, rfl⟩ := posDef_factor h₂
  have key : (B₁⁻¹ * B₂)ᵀ * (B₁ᵀ * B₁) * (B₁⁻¹ * B₂) = B₂ᵀ * B₂ := by
    rw [transpose_mul, transpose_nonsing_inv]
    have hi : B₁ * B₁⁻¹ = 1 := mul_nonsing_inv B₁ hB₁
    have hit : B₁ᵀ⁻¹ * B₁ᵀ = 1 := nonsing_inv_mul _ (by rw [det_transpose]; exact hB₁)
    calc B₂ᵀ * B₁ᵀ⁻¹ * (B₁ᵀ * B₁) * (B₁⁻¹ * B₂)
        = B₂ᵀ * (B₁ᵀ⁻¹ * B₁ᵀ) * (B₁ * B₁⁻¹) * B₂ := by simp only [Matrix.mul_assoc]
      _ = B₂ᵀ * B₂ := by rw [hi, hit, Matrix.mul_one, Matrix.mul_one]
  have hL : IsUnit (B₁⁻¹ * B₂).det := by
    rw [det_mul, IsUnit.mul_iff]; exact ⟨(isUnit_nonsing_inv_det B₁ hB₁), hB₂⟩
  rw [← key, hF _ _ hL]

end Congruence

section Quartic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The `(9,6,1)` source quartic and its Hessian**: for `W(z) = c₄‖z‖⁴` the second derivative
along `h` at `z` is `4c₄‖z‖²‖h‖² + 8c₄⟨z,h⟩²`. -/
theorem source_quartic_hessian (c : ℝ) (z h : E) :
    HasDerivAt (fun t : ℝ => c * (‖z + t • h‖ ^ 2) ^ 2)
      (2 * c * (‖z‖ ^ 2 + 2 * 0 * inner ℝ z h + 0 ^ 2 * ‖h‖ ^ 2) * (2 * inner ℝ z h + 2 * 0 * ‖h‖ ^ 2)) 0 ∧
    (∀ t : ℝ, c * (‖z + t • h‖ ^ 2) ^ 2 = c * (‖z‖ ^ 2 + 2 * t * inner ℝ z h + t ^ 2 * ‖h‖ ^ 2) ^ 2) ∧
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * c * (‖z‖ ^ 2 + 2 * t * inner ℝ z h + t ^ 2 * ‖h‖ ^ 2)
        * (2 * inner ℝ z h + 2 * t * ‖h‖ ^ 2))
      (2 * c * ((2 * inner ℝ z h + 2 * t * ‖h‖ ^ 2) ^ 2
        + (‖z‖ ^ 2 + 2 * t * inner ℝ z h + t ^ 2 * ‖h‖ ^ 2) * (2 * ‖h‖ ^ 2))) t) ∧
    2 * c * ((2 * inner ℝ z h + 2 * 0 * ‖h‖ ^ 2) ^ 2 + (‖z‖ ^ 2 + 0 + 0) * (2 * ‖h‖ ^ 2))
      = 4 * c * ‖z‖ ^ 2 * ‖h‖ ^ 2 + 8 * c * inner ℝ z h ^ 2 := by
  have hexp : ∀ t : ℝ, ‖z + t • h‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * inner ℝ z h + t ^ 2 * ‖h‖ ^ 2 := by
    intro t
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hpoly : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * t * inner ℝ z h + t ^ 2 * ‖h‖ ^ 2)
      (2 * inner ℝ z h + 2 * t * ‖h‖ ^ 2) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (2 * inner ℝ z h)).add ((hasDerivAt_pow 2 t).mul_const (‖h‖ ^ 2))
    have := this.const_add (‖z‖ ^ 2)
    convert this using 1 <;> first | ring1 | (funext s; simp only [Pi.add_apply, Pi.mul_apply, id]; ring1) | (funext s; simp only [Pi.add_apply, Pi.mul_apply, id]) | (simp; ring1) | simp | ring1
  refine ⟨?_, fun t => by rw [hexp], fun t => ?_, by ring⟩
  · have hfun : (fun t : ℝ => c * (‖z + t • h‖ ^ 2) ^ 2)
        = fun t => c * (‖z‖ ^ 2 + 2 * t * inner ℝ z h + t ^ 2 * ‖h‖ ^ 2) ^ 2 := by
      funext t; rw [hexp]
    rw [hfun]
    have := ((hpoly 0).pow 2).const_mul c
    convert this using 1; simp; ring
  · have hlin : HasDerivAt (fun t : ℝ => 2 * inner ℝ z h + 2 * t * ‖h‖ ^ 2) (2 * ‖h‖ ^ 2) t := by
      have := ((hasDerivAt_id t).const_mul (2 * ‖h‖ ^ 2)).const_add (2 * inner ℝ z h)
      convert this using 1 <;> first | ring1 | (funext s; simp only [Pi.add_apply, Pi.mul_apply, id]; ring1) | (funext s; simp only [Pi.add_apply, Pi.mul_apply, id]) | (simp; ring1) | simp | ring1
    have := ((hpoly t).mul hlin).const_mul (2 * c)
    convert this using 1 <;> first | ring1 | (funext s; simp only [Pi.add_apply, Pi.mul_apply, id]; ring1) | (funext s; simp only [Pi.add_apply, Pi.mul_apply, id]) | (simp; ring1) | simp | ring1

/-- The source-quartic Hessian is positive definite away from the origin. -/
theorem source_quartic_posdef {c : ℝ} (hc : 0 < c) {z : E} (hz : z ≠ 0) {h : E} (hh : h ≠ 0) :
    0 < 4 * c * ‖z‖ ^ 2 * ‖h‖ ^ 2 + 8 * c * inner ℝ z h ^ 2 := by
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have := sq_nonneg (inner ℝ z h)
  positivity

end Quartic

/-- The `(9,6,1)` source ray with `I₁ = √3 τ`. -/
theorem source_ray (c τ s : ℝ) :
    c * ((√3 * τ) ^ 2 + s) ^ 2 = c * (9 * τ ^ 4 + 6 * τ ^ 2 * s + s ^ 2) := by
  have : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [mul_pow, this]; ring

/-- Strain invariants of a `3 × 3` matrix. -/
noncomputable def inv1 (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := E.trace
noncomputable def tracefree (E : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  E - (E.trace / 3) • 1
noncomputable def inv2 (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (tracefree E * tracefree E).trace
noncomputable def inv3 (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (tracefree E * tracefree E * tracefree E).trace

/-- Homogeneity of the strain invariants. -/
theorem invariants_scaling (t : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    inv1 (t • E) = t * inv1 E ∧ inv2 (t • E) = t ^ 2 * inv2 E ∧ inv3 (t • E) = t ^ 3 * inv3 E := by
  have htf : tracefree (t • E) = t • tracefree E := by
    simp only [tracefree, trace_smul, smul_eq_mul, smul_sub, smul_smul]; congr 1; ring_nf
  refine ⟨by simp [inv1], ?_, ?_⟩
  · simp only [inv2, htf, smul_mul_smul_comm, trace_smul, smul_eq_mul]; ring
  · simp only [inv3, htf, smul_mul_smul_comm, Matrix.smul_mul, trace_smul, smul_eq_mul]; ring

/-- **Stored quartic at finite strain**: `Q_src = I₁² + I₂` and `W = c₄ Q_src²` are homogeneous of
degrees two and four, and reversal acts by `(I₁, I₂, I₃) ↦ (−I₁, I₂, −I₃)`. -/
theorem strain_record_homogeneous (c t : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    inv1 (t • E) ^ 2 + inv2 (t • E) = t ^ 2 * (inv1 E ^ 2 + inv2 E) ∧
    c * (inv1 (t • E) ^ 2 + inv2 (t • E)) ^ 2 = t ^ 4 * (c * (inv1 E ^ 2 + inv2 E) ^ 2) ∧
    (inv1 (-E) = -inv1 E ∧ inv2 (-E) = inv2 E ∧ inv3 (-E) = -inv3 E) := by
  obtain ⟨h1, h2, _⟩ := invariants_scaling t E
  obtain ⟨g1, g2, g3⟩ := invariants_scaling (-1) E
  rw [neg_one_smul] at g1 g2 g3
  refine ⟨by rw [h1, h2]; ring, by rw [h1, h2]; ring, by rw [g1]; ring, by rw [g2]; ring,
    by rw [g3]; ring⟩

/-- **Schur complement** of a block quadratic form (`D` symmetric invertible). -/
theorem schur_completed_square {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m m ℝ) (C : Matrix k m ℝ) (D : Matrix k k ℝ) (hD : IsUnit D.det) (hDs : Dᵀ = D)
    (x : m → ℝ) (y : k → ℝ) :
    x ⬝ᵥ (A *ᵥ x) + 2 * (y ⬝ᵥ (C *ᵥ x)) + y ⬝ᵥ (D *ᵥ y)
      = x ⬝ᵥ ((A - Cᵀ * D⁻¹ * C) *ᵥ x)
        + (y + D⁻¹ *ᵥ (C *ᵥ x)) ⬝ᵥ (D *ᵥ (y + D⁻¹ *ᵥ (C *ᵥ x))) := by
  have hDi : D * D⁻¹ = 1 := mul_nonsing_inv D hD
  set w := C *ᵥ x
  have e1 : D *ᵥ (D⁻¹ *ᵥ w) = w := by rw [mulVec_mulVec, hDi, one_mulVec]
  have e2 : x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x) = w ⬝ᵥ (D⁻¹ *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have e3 : y ⬝ᵥ (D *ᵥ (D⁻¹ *ᵥ w)) = y ⬝ᵥ w := by rw [e1]
  have e4 : (D⁻¹ *ᵥ w) ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hDs, e1, dotProduct_comm]
  have e5 : (D⁻¹ *ᵥ w) ⬝ᵥ (D *ᵥ (D⁻¹ *ᵥ w)) = w ⬝ᵥ (D⁻¹ *ᵥ w) := by rw [e1, dotProduct_comm]
  rw [sub_mulVec, dotProduct_sub, e2, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    e3, e4, e5]
  ring

/-- **Polarization**: reduced diagonal forms and mixed vertices of one symmetric form. -/
theorem polarization_vertex {V U W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U]
    [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ V) (hB : ∀ v w, B v w = B w v) (P : U →ₗ[ℝ] V) (Q : W →ₗ[ℝ] V)
    (u : U) (w : W) :
    (1 / 2 : ℝ) * (B (P u + Q w) (P u + Q w) - B (P u) (P u) - B (Q w) (Q w)) = B (P u) (Q w) := by
  simp only [map_add, LinearMap.add_apply, hB (Q w) (P u)]; ring

end QEG.PaperIV
