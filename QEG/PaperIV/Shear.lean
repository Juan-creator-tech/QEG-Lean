module

public import Mathlib
public import QEG.PaperIV.ChargedPlane

/-!
# Paper IV, Section 7: tensorial shear modes and internal multiplets

* Exact reconstruction of the shear tensor, its norm and the little-group weights `0, 1, 2`:
  `recon`, `shear_reconstruction`, `shear_coordinates`, `shear_weights`, `shear_axis_flip`.
* Neutral completion at fixed source record and the shell-locked Hessian:
  `neutral_completion`, `shell_locked_hessian`, `shell_locked_kernel`.
* The generated source quartic in the marked splitting: `trace_shear_norm`, `triplet_quartic_split`.
* Little-group multiplicities and the mass pencil: `triplet_equivariant`, `triplet_invariant`,
  `triplet_pencil_det`, `triplet_spectrum`, `triplet_stability`, `triplet_degeneracy`.
* Equivariant elimination (Schur determinant and kernel): `schur_elimination`.
-/

@[expose] public section

open Matrix Real

namespace QEG.PaperIV

/-- The shear tensor reconstructed from `(s, ξ, S_Π)` with axis `t = e₃`. -/
noncomputable def recon (s ξ₁ ξ₂ x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (3 / 2 * s) • (vecMulVec ![0, 0, 1] ![0, 0, 1] - (1 / 3 : ℝ) • 1) +
    vecMulVec ![0, 0, 1] ![ξ₁, ξ₂, 0] + vecMulVec ![ξ₁, ξ₂, 0] ![0, 0, 1] + wS x y

lemma recon_eq (s ξ₁ ξ₂ x y : ℝ) :
    recon s ξ₁ ξ₂ x y = !![-s / 2 + x / 2, y / 2, ξ₁; y / 2, -s / 2 - x / 2, ξ₂; ξ₁, ξ₂, s] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [recon, wS, vecMulVec_apply, Matrix.one_apply] <;> ring

theorem shear_reconstruction (s ξ₁ ξ₂ x y : ℝ) :
    (recon s ξ₁ ξ₂ x y).trace = 0 ∧ (recon s ξ₁ ξ₂ x y)ᵀ = recon s ξ₁ ξ₂ x y ∧
    (recon s ξ₁ ξ₂ x y * recon s ξ₁ ξ₂ x y).trace
      = 3 / 2 * s ^ 2 + 2 * (ξ₁ ^ 2 + ξ₂ ^ 2) + (wS x y * wS x y).trace := by
  rw [recon_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, wS]; ring

/-- Every symmetric traceless tensor is reconstructed from its coordinates (dimension `1+2+2`). -/
theorem shear_coordinates (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) (htr : S.trace = 0) :
    S = recon (S 2 2) (S 0 2) (S 1 2) (S 0 0 - S 1 1) (2 * S 0 1) := by
  rw [recon_eq]
  have h10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS 0) 1
  have h20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS 0) 2
  have h21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS 1) 2
  simp [Matrix.trace, Fin.sum_univ_three] at htr
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h20, h21] <;> linarith

/-- Little-group weights `0, 1, 2` on `(s, ξ, S_Π)`. -/
theorem shear_weights (s ξ₁ ξ₂ x y φ : ℝ) :
    rotZ φ * recon s ξ₁ ξ₂ x y * (rotZ φ)ᵀ =
      recon s (cos φ * ξ₁ - sin φ * ξ₂) (sin φ * ξ₁ + cos φ * ξ₂)
        (cos (2 * φ) * x - sin (2 * φ) * y) (sin (2 * φ) * x + cos (2 * φ) * y) := by
  rw [recon_eq, recon_eq, cos_two_mul, sin_two_mul]
  have hs : sin φ ^ 2 = 1 - cos φ ^ 2 := by rw [← sin_sq_add_cos_sq φ]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp only [hs] <;> ring

/-- Reversing the axis: `(s, ξ, S_Π) ↦ (s, -ξ, S_Π)` reconstructs the same tensor. -/
theorem shear_axis_flip (t ξ : Fin 3 → ℝ) (s : ℝ) (SP : Matrix (Fin 3) (Fin 3) ℝ) :
    (3 / 2 * s) • (vecMulVec (-t) (-t) - (1 / 3 : ℝ) • 1) + vecMulVec (-t) (-ξ) + vecMulVec (-ξ) (-t) + SP
      = (3 / 2 * s) • (vecMulVec t t - (1 / 3 : ℝ) • 1) + vecMulVec t ξ + vecMulVec ξ t + SP := by
  ext i j; simp [vecMulVec_apply]

/-- Neutral completion at fixed source record. -/
theorem neutral_completion {v x y c₄ : ℝ} (hv : 0 < v) (hY : x ^ 2 + y ^ 2 < 2 * v ^ 2) :
    let σ₃ := √(v ^ 2 - (x ^ 2 + y ^ 2) / 2)
    0 < σ₃ ∧ σ₃ ^ 2 + (x ^ 2 + y ^ 2) / 2 = v ^ 2 ∧
    3 / 2 * (√(2 / 3) * σ₃) ^ 2 = σ₃ ^ 2 ∧
    c₄ * (σ₃ ^ 2 + (x ^ 2 + y ^ 2) / 2 - v ^ 2) ^ 2 = 0 ∧
    c₄ * (σ₃ ^ 2 + (x ^ 2 + y ^ 2) / 2) ^ 2 = c₄ * v ^ 4 := by
  intro σ₃
  have hpos : 0 < v ^ 2 - (x ^ 2 + y ^ 2) / 2 := by linarith
  have hsq : σ₃ ^ 2 = v ^ 2 - (x ^ 2 + y ^ 2) / 2 := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.mpr hpos, by rw [hsq]; ring, ?_, by rw [hsq]; ring, by rw [hsq]; ring⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Second derivative at `0` of `c (α t + β t²)²`. -/
lemma second_deriv_sq (c α β : ℝ) :
    deriv (deriv (fun t : ℝ => c * (α * t + β * t ^ 2) ^ 2)) 0 = 2 * c * α ^ 2 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * (α * t + β * t ^ 2) ^ 2)
      (c * (2 * (α * t + β * t ^ 2) * (α + 2 * β * t))) t := by
    intro t
    have hp : HasDerivAt (fun t : ℝ => α * t + β * t ^ 2) (α + 2 * β * t) t := by
      have := ((hasDerivAt_id' t).const_mul α).add ((hasDerivAt_pow 2 t).const_mul β)
      convert this using 1; push_cast; ring
    convert (hp.pow 2).const_mul c using 1; ring
  have hd : deriv (fun t : ℝ => c * (α * t + β * t ^ 2) ^ 2)
      = fun t => c * (2 * (α * t + β * t ^ 2) * (α + 2 * β * t)) := funext fun t => (h1 t).deriv
  rw [hd]
  have h2 : HasDerivAt (fun t : ℝ => c * (2 * (α * t + β * t ^ 2) * (α + 2 * β * t)))
      (c * (2 * ((α + 2 * β * 0) * (α + 2 * β * 0) + (α * 0 + β * 0 ^ 2) * (2 * β)))) 0 := by
    have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => α * t + β * t ^ 2) (α + 2 * β * t) t := by
      intro t
      have := ((hasDerivAt_id' t).const_mul α).add ((hasDerivAt_pow 2 t).const_mul β)
      convert this using 1; push_cast; ring
    have hq : HasDerivAt (fun t : ℝ => α + 2 * β * t) (2 * β) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (2 * β)).const_add α
    have := ((hp 0).const_mul 2).mul hq
    convert this.const_mul c using 1
    ring
  rw [h2.deriv]; ring

/-- Shell-locked Hessian at the neutral exterior: `8 c₄ v² δσ₃²`, kernel the charged plane. -/
theorem shell_locked_hessian (c₄ v dσ p q : ℝ) :
    deriv (deriv (fun t : ℝ =>
      c₄ * ((v + t * dσ) ^ 2 + ((t * p) ^ 2 + (t * q) ^ 2) / 2 - v ^ 2) ^ 2)) 0
      = 8 * c₄ * v ^ 2 * dσ ^ 2 := by
  have : (fun t : ℝ => c₄ * ((v + t * dσ) ^ 2 + ((t * p) ^ 2 + (t * q) ^ 2) / 2 - v ^ 2) ^ 2)
      = fun t => c₄ * ((2 * v * dσ) * t + (dσ ^ 2 + (p ^ 2 + q ^ 2) / 2) * t ^ 2) ^ 2 := by
    funext t; ring
  rw [this, second_deriv_sq]; ring

theorem shell_locked_kernel {c₄ v : ℝ} (hc : 0 < c₄) (hv : 0 < v) (dσ : ℝ) :
    8 * c₄ * v ^ 2 * dσ ^ 2 = 0 ↔ dσ = 0 := by
  constructor
  · intro h; have : dσ ^ 2 = 0 := by
      have h8 : 8 * c₄ * v ^ 2 ≠ 0 := by positivity
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' h8
      · exact h'
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  · rintro rfl; ring

/-- Trace–shear norm of `τ 1 + S`. -/
theorem trace_shear_norm (τ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (htr : S.trace = 0) :
    ((τ • 1 + S) * (τ • 1 + S)).trace = 3 * τ ^ 2 + (S * S).trace := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
    trace_add, trace_smul, trace_one, htr]
  simp; ring

/-- The source quartic in the marked splitting and its vanishing Hessian at the origin. -/
theorem triplet_quartic_split (c₄ τ s ξ₁ ξ₂ x y : ℝ) :
    c₄ * (3 * τ ^ 2 + 3 / 2 * s ^ 2 + 2 * (ξ₁ ^ 2 + ξ₂ ^ 2) + (x ^ 2 + y ^ 2) / 2) ^ 2 =
      c₄ * (3 * τ ^ 2 + ((√2 * ξ₁) ^ 2 + (√2 * ξ₂) ^ 2 + (√(3 / 2) * s) ^ 2) + (x ^ 2 + y ^ 2) / 2) ^ 2 ∧
    deriv (deriv (fun t : ℝ => c₄ * (3 * (t * τ) ^ 2 + 3 / 2 * (t * s) ^ 2 +
      2 * ((t * ξ₁) ^ 2 + (t * ξ₂) ^ 2) + ((t * x) ^ 2 + (t * y) ^ 2) / 2) ^ 2)) 0 = 0 := by
  constructor
  · simp only [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0:ℝ) ≤ 3 / 2 by norm_num)]; ring
  · have : (fun t : ℝ => c₄ * (3 * (t * τ) ^ 2 + 3 / 2 * (t * s) ^ 2 +
        2 * ((t * ξ₁) ^ 2 + (t * ξ₂) ^ 2) + ((t * x) ^ 2 + (t * y) ^ 2) / 2) ^ 2)
        = fun t => c₄ * (0 * t + (3 * τ ^ 2 + 3 / 2 * s ^ 2 + 2 * (ξ₁ ^ 2 + ξ₂ ^ 2)
          + (x ^ 2 + y ^ 2) / 2) * t ^ 2) ^ 2 := by funext t; ring
    rw [this, second_deriv_sq]; ring

def reflY : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- A symmetric form on `E₃` commuting with the quarter turn about the axis is `h₁ P₁ + h₀ P₀`. -/
theorem triplet_equivariant (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : Hᵀ = H)
    (hR : rotZ (π / 2) * H = H * rotZ (π / 2)) :
    H = diagonal ![H 0 0, H 0 0, H 2 2] := by
  have e00 := congrFun (congrFun hR 0) 0
  have e01 := congrFun (congrFun hR 0) 1
  have e02 := congrFun (congrFun hR 0) 2
  have e10 := congrFun (congrFun hR 1) 0
  have e11 := congrFun (congrFun hR 1) 1
  have e12 := congrFun (congrFun hR 1) 2
  have e20 := congrFun (congrFun hR 2) 0
  have e21 := congrFun (congrFun hR 2) 1
  have e22 := congrFun (congrFun hR 2) 2
  have s01 := congrFun (congrFun hH 0) 1
  have s02 := congrFun (congrFun hH 0) 2
  have s12 := congrFun (congrFun hH 1) 2
  simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21 e22 s01 s02 s12
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal] <;> linarith

/-- Conversely `h₁ P₁ + h₀ P₀` commutes with the whole axis stabilizer `O(2)`. -/
theorem triplet_invariant (h₀ h₁ φ : ℝ) :
    rotZ φ * diagonal ![h₁, h₁, h₀] = diagonal ![h₁, h₁, h₀] * rotZ φ ∧
    reflY * diagonal ![h₁, h₁, h₀] = diagonal ![h₁, h₁, h₀] * reflY := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotZ, reflY, Matrix.mul_apply, Fin.sum_univ_three, diagonal] <;> ring

/-- The mass pencil: `det (H - ζK) = (h₀ - ζk₀)(h₁ - ζk₁)²`. -/
theorem triplet_pencil_det (h₀ h₁ k₀ k₁ ζ : ℝ) :
    (diagonal ![h₁, h₁, h₀] - ζ • diagonal ![k₁, k₁, k₀]).det = (h₀ - ζ * k₀) * (h₁ - ζ * k₁) ^ 2 := by
  rw [show diagonal ![h₁, h₁, h₀] - ζ • diagonal ![k₁, k₁, k₀]
      = diagonal ![h₁ - ζ * k₁, h₁ - ζ * k₁, h₀ - ζ * k₀] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal]]
  rw [det_diagonal, Fin.prod_univ_three]; simp; ring

theorem triplet_spectrum {h₀ h₁ k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (ζ : ℝ) :
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (diagonal ![h₁, h₁, h₀] - ζ • diagonal ![k₁, k₁, k₀]) *ᵥ v = 0) ↔
      ζ = h₀ / k₀ ∨ ζ = h₁ / k₁ := by
  rw [Matrix.exists_mulVec_eq_zero_iff, triplet_pencil_det]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · left; field_simp; linarith
    · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; field_simp; linarith
  · rintro (rfl | rfl)
    · field_simp; ring
    · field_simp; ring

theorem triplet_stability (h₀ h₁ : ℝ) :
    (diagonal ![h₁, h₁, h₀]).PosSemidef ↔ 0 ≤ h₀ ∧ 0 ≤ h₁ := by
  rw [posSemidef_diagonal_iff]
  constructor
  · intro h; exact ⟨by simpa using h 2, by simpa using h 0⟩
  · rintro ⟨h0, h1⟩ i; fin_cases i <;> simp [h0, h1]

theorem triplet_degeneracy {h₀ h₁ k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) :
    (∃ ζ : ℝ, diagonal ![h₁, h₁, h₀] = ζ • diagonal ![k₁, k₁, k₀]) ↔ h₀ / k₀ = h₁ / k₁ := by
  constructor
  · rintro ⟨ζ, hζ⟩
    have a := congrFun (congrFun hζ 0) 0
    have b := congrFun (congrFun hζ 2) 2
    simp [diagonal] at a b
    rw [a, b]; field_simp
  · intro h
    refine ⟨h₀ / k₀, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal]
    · rw [h]; field_simp
    · rw [h]; field_simp
    · field_simp

/-- Equivariant elimination: Schur determinant and the kernel isomorphism. -/
theorem schur_elimination {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {R : Type*} [Field R] (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R)
    (hD : IsUnit D.det) (x : m → R) (y : k → R) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det ∧
    (fromBlocks A B C D *ᵥ Sum.elim x y = 0 ↔ y = -(D⁻¹ *ᵥ (C *ᵥ x)) ∧ (A - B * D⁻¹ * C) *ᵥ x = 0) := by
  have := D.invertibleOfIsUnitDet hD
  refine ⟨?_, ?_⟩
  · rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  · have hsplit : ∀ u : m → R, ∀ w : k → R, Sum.elim u w = 0 ↔ u = 0 ∧ w = 0 := by
      intro u w; constructor
      · intro h; exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
      · rintro ⟨rfl, rfl⟩; ext (i | i) <;> rfl
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hsplit]
    have key : ∀ y' : k → R, C *ᵥ x + D *ᵥ y' = 0 ↔ y' = -(D⁻¹ *ᵥ (C *ᵥ x)) := by
      intro y'; constructor
      · intro h2
        have h3 : D *ᵥ y' = -(C *ᵥ x) := eq_neg_of_add_eq_zero_right h2
        have h4 := congrArg (D⁻¹ *ᵥ ·) h3
        simpa only [mulVec_mulVec, nonsing_inv_mul _ hD, one_mulVec, mulVec_neg] using h4
      · rintro rfl
        rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hD, one_mulVec, add_neg_cancel]
    constructor
    · rintro ⟨h1, h2⟩
      have hy := (key y).mp h2
      refine ⟨hy, ?_⟩
      rw [hy, mulVec_neg, mulVec_mulVec] at h1
      rw [sub_mulVec, sub_eq_add_neg, ← mulVec_mulVec]; exact h1
    · rintro ⟨hy, hx⟩
      refine ⟨?_, (key y).mpr hy⟩
      rw [hy, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← sub_eq_add_neg, ← sub_mulVec]; exact hx

end QEG.PaperIV
