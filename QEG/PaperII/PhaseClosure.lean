module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 5: the minimal phase response

The phase curvature at a point is an antisymmetric `4 × 4` array `f`; a Lorentz
transformation `Λ` acts by `f ↦ Λ f Λᵀ`.

* `rot_sum`: the three spatial half-turns `Λ₁, Λ₂, Λ₃` satisfy `Σ Λₖ f Λₖᵀ = -f` for every
  antisymmetric `f` (each component of `f` is reversed by exactly two of them).
* `rot_lorentz`: each half-turn preserves the carrier cone `η = diag(1,-1,-1,-1)`, has
  determinant one and fixes the time direction.
* `no_linear_invariant`: a linear scalar of the curvature invariant under the spatial
  half-turns vanishes. So the first bulk response is at least quadratic in `f`.
* `maxwell_null_iff`: on a nonzero null covector the momentum-space field equation
  `kᵘ f_{μν} = 0` is the transversality `η(k, a) = 0`.
* `radiative_modes_two`: transverse potentials modulo the gauge direction `k` form a
  two-dimensional space: exactly two radiative modes.
* `phase_quadratic_invariants`: a quadratic response of the curvature invariant under two
  spatial quarter turns and a rational boost (`cosh = 5/4`, `sinh = 3/4`), all preserving
  the carrier cone (`gens_lorentz`), is `α(|B|² - |E|²) + 2γ E·B`, i.e. a combination of
  `f_{μν}f^{μν}` and `f_{μν}(*f)^{μν}` only.
-/

namespace QEG.PaperII

open Matrix

/-- The carrier cone in a Lorentz frame. -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]

/-- The three spatial half-turns. -/
def rot1 : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, 1]
def rot2 : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, -1, -1]
def rot3 : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, -1]

theorem rot_lorentz (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R = rot1 ∨ R = rot2 ∨ R = rot3) :
    Rᵀ * eta * R = eta ∧ R.det = 1 ∧ R 0 0 = 1 := by
  rcases hR with rfl | rfl | rfl <;>
  refine ⟨?_, ?_, ?_⟩ <;>
  first
  | (simp only [rot1, rot2, rot3, eta, diagonal_transpose, diagonal_mul_diagonal]
     congr 1; funext i; fin_cases i <;> simp)
  | simp [rot1, rot2, rot3, det_diagonal, Fin.prod_univ_four]

/-- **Each component of the curvature is reversed by exactly two of the half-turns.** -/
theorem rot_sum (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    rot1 * f * rot1ᵀ + rot2 * f * rot2ᵀ + rot3 * f * rot3ᵀ = -f := by
  have hd : ∀ i, f i i = 0 := by
    intro i
    have := congrFun (congrFun hf i) i
    simp at this; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot1, rot2, rot3, diagonal, Matrix.mul_apply, Fin.sum_univ_four, hd] <;> ring

/-- **No bulk response is linear in the phase curvature.** -/
theorem no_linear_invariant (L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ)
    (hinv : ∀ R, (R = rot1 ∨ R = rot2 ∨ R = rot3) →
      ∀ f : Matrix (Fin 4) (Fin 4) ℝ, fᵀ = -f → L (R * f * Rᵀ) = L f)
    (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) : L f = 0 := by
  have h := congrArg L (rot_sum f hf)
  rw [map_add, map_add, hinv rot1 (Or.inl rfl) f hf, hinv rot2 (Or.inr (Or.inl rfl)) f hf,
    hinv rot3 (Or.inr (Or.inr rfl)) f hf, map_neg] at h
  linarith

end QEG.PaperII

namespace QEG.PaperII

open Module

/-- The carrier pairing `η(k, a) = k₀a₀ - k₁a₁ - k₂a₂ - k₃a₃`. -/
def etaPair (k : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun a := k 0 * a 0 - k 1 * a 1 - k 2 * a 2 - k 3 * a 3
  map_add' a b := by simp; ring
  map_smul' c a := by simp; ring

/-- The Maxwell operator in momentum space: `kᵘ f_{μν}` with `f = k ∧ a`. -/
def maxwellOp (k a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun ν => etaPair k k * a ν - k ν * etaPair k a

/-- On a nonzero null covector the field equation is the transversality `η(k, a) = 0`. -/
theorem maxwell_null_iff (k a : Fin 4 → ℝ) (hk : k ≠ 0) (hnull : etaPair k k = 0) :
    maxwellOp k a = 0 ↔ etaPair k a = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h; push_neg at h; exact hk (funext h)
  constructor
  · intro h
    have := congrFun h i
    simp only [maxwellOp, hnull, zero_mul, zero_sub, Pi.zero_apply, neg_eq_zero,
      mul_eq_zero] at this
    exact this.resolve_left hi
  · intro h; funext ν; simp [maxwellOp, hnull, h]

theorem etaPair_surj (k : Fin 4 → ℝ) (hk : k ≠ 0) :
    LinearMap.range (etaPair k) = ⊤ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h; push_neg at h; exact hk (funext h)
  rw [LinearMap.range_eq_top]
  intro c
  have hs : ∃ s : ℝ, s ≠ 0 ∧ etaPair k (Pi.single i 1) = s * k i := by
    fin_cases i <;> simp [etaPair] <;>
      first | exact ⟨1, one_ne_zero, (one_mul _).symm⟩
            | exact ⟨-1, by norm_num, (neg_one_mul _).symm⟩
  obtain ⟨s, hs0, hsv⟩ := hs
  refine ⟨(c / (s * k i)) • Pi.single i 1, ?_⟩
  rw [map_smul, hsv, smul_eq_mul]; field_simp

/-- The radiative space: transverse potentials modulo the gauge direction. -/
theorem radiative_modes_two (k : Fin 4 → ℝ) (hk : k ≠ 0) (hnull : etaPair k k = 0) :
    finrank ℝ (LinearMap.ker (etaPair k) ⧸
      (Submodule.span ℝ {k}).comap (LinearMap.ker (etaPair k)).subtype) = 2 := by
  set S := LinearMap.ker (etaPair k)
  have hS : finrank ℝ S = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker (etaPair k)
    rw [etaPair_surj k hk] at h
    simp only [finrank_top, finrank_self, finrank_fin_fun] at h
    change 1 + finrank ℝ S = 4 at h
    omega
  have hkS : k ∈ S := hnull
  have hG : finrank ℝ ((Submodule.span ℝ {k}).comap S.subtype) = 1 := by
    have hle : Submodule.span ℝ {k} ≤ S := (Submodule.span_singleton_le_iff_mem k S).mpr hkS
    rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_span_singleton hk]
  have := Submodule.finrank_quotient_add_finrank ((Submodule.span ℝ {k}).comap S.subtype)
  omega

end QEG.PaperII

namespace QEG.PaperII

open Matrix

/-- Coordinates `(E₁,E₂,E₃,B₁,B₂,B₃) = (f₀₁,f₀₂,f₀₃,f₂₃,f₃₁,f₁₂)` of an antisymmetric
curvature. -/
def coords (f : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![f 0 1, f 0 2, f 0 3, f 2 3, f 3 1, f 1 2]

/-- A quarter turn about the third spatial axis, a quarter turn about the first, and a
boost along the first axis with `cosh = 5/4`, `sinh = 3/4`. -/
def lz : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
def lx : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
noncomputable def lb : Matrix (Fin 4) (Fin 4) ℝ := !![5/4, 3/4, 0, 0; 3/4, 5/4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem gens_lorentz :
    lzᵀ * eta * lz = eta ∧ lxᵀ * eta * lx = eta ∧ lbᵀ * eta * lb = eta := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [lz, lx, lb, eta, Matrix.mul_apply, Fin.sum_univ_four, diagonal] <;> norm_num)

def Mz (v : Fin 6 → ℝ) : Fin 6 → ℝ := ![-v 1, v 0, v 2, -v 4, v 3, v 5]

def Mx (v : Fin 6 → ℝ) : Fin 6 → ℝ := ![v 0, -v 2, v 1, v 3, -v 5, v 4]

noncomputable def Mb (v : Fin 6 → ℝ) : Fin 6 → ℝ := ![v 0, 5/4 * v 1 + 3/4 * v 5, 5/4 * v 2 - 3/4 * v 4, v 3, -(3/4) * v 2 + 5/4 * v 4, 3/4 * v 1 + 5/4 * v 5]

theorem coords_lz (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    coords (lz * f * lzᵀ) = Mz (coords f) := by
  have h : ∀ i j, f j i = -f i j := fun i j => by
    have := congrFun (congrFun hf i) j; simpa using this
  have hd : ∀ i, f i i = 0 := fun i => by have := h i i; linarith
  funext a
  fin_cases a <;>
    simp [coords, Matrix.vecMul, dotProduct, Mz, lz, Matrix.mul_apply, Fin.sum_univ_four, hd, h 1 0, h 2 0, h 3 0,
      h 2 1, h 3 2, h 1 3] <;> ring

theorem coords_lx (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    coords (lx * f * lxᵀ) = Mx (coords f) := by
  have h : ∀ i j, f j i = -f i j := fun i j => by
    have := congrFun (congrFun hf i) j; simpa using this
  have hd : ∀ i, f i i = 0 := fun i => by have := h i i; linarith
  funext a
  fin_cases a <;>
    simp [coords, Matrix.vecMul, dotProduct, Mx, lx, Matrix.mul_apply, Fin.sum_univ_four, hd, h 1 0, h 2 0, h 3 0,
      h 2 1, h 3 2, h 1 3] <;> ring

theorem coords_lb (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    coords (lb * f * lbᵀ) = Mb (coords f) := by
  have h : ∀ i j, f j i = -f i j := fun i j => by
    have := congrFun (congrFun hf i) j; simpa using this
  have hd : ∀ i, f i i = 0 := fun i => by have := h i i; linarith
  funext a
  fin_cases a <;>
    simp [coords, Matrix.vecMul, dotProduct, Mb, lb, Matrix.mul_apply, Fin.sum_univ_four, hd, h 1 0, h 2 0, h 3 0,
      h 2 1, h 3 2, h 1 3] <;> ring

/-- The quadratic form with symmetric coefficient array `q`. -/
def quad (q : Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → ℝ) : ℝ := ∑ a, ∑ b, q a b * v a * v b

set_option maxHeartbeats 4000000 in
/-- **Invariant quadratic forms of the curvature.** A quadratic form in `(E, B)` invariant
under the two quarter turns and the boost is `α(|B|² - |E|²) + 2γ E·B`. -/
theorem quad_invariant (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hMz : ∀ v, quad q (Mz v) = quad q v) (hMx : ∀ v, quad q (Mx v) = quad q v)
    (hMb : ∀ v, quad q (Mb v) = quad q v) :
    ∀ v, quad q v = q 3 3 * (v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 - v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2)
      + 2 * q 0 3 * (v 0 * v 3 + v 1 * v 4 + v 2 * v 5) := by
  have e1 := hMz ![1, 0, 0, 0, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e1
  have e2 := hMz ![1, 1, 0, 0, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e2
  have e3 := hMz ![1, 0, 1, 0, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e3
  have e4 := hMz ![1, 0, 0, 1, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e4
  have e5 := hMz ![1, 0, 0, 0, 1, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e5
  have e6 := hMz ![1, 0, 0, 0, 0, 1]
  simp [quad, Mz, Fin.sum_univ_succ] at e6
  have e7 := hMz ![0, 1, 0, 0, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e7
  have e8 := hMz ![0, 1, 1, 0, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e8
  have e9 := hMz ![0, 1, 0, 1, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e9
  have e10 := hMz ![0, 1, 0, 0, 1, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e10
  have e11 := hMz ![0, 1, 0, 0, 0, 1]
  simp [quad, Mz, Fin.sum_univ_succ] at e11
  have e12 := hMz ![0, 0, 1, 0, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e12
  have e13 := hMz ![0, 0, 1, 1, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e13
  have e14 := hMz ![0, 0, 1, 0, 1, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e14
  have e15 := hMz ![0, 0, 1, 0, 0, 1]
  simp [quad, Mz, Fin.sum_univ_succ] at e15
  have e16 := hMz ![0, 0, 0, 1, 0, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e16
  have e17 := hMz ![0, 0, 0, 1, 1, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e17
  have e18 := hMz ![0, 0, 0, 1, 0, 1]
  simp [quad, Mz, Fin.sum_univ_succ] at e18
  have e19 := hMz ![0, 0, 0, 0, 1, 0]
  simp [quad, Mz, Fin.sum_univ_succ] at e19
  have e20 := hMz ![0, 0, 0, 0, 1, 1]
  simp [quad, Mz, Fin.sum_univ_succ] at e20
  have e21 := hMz ![0, 0, 0, 0, 0, 1]
  simp [quad, Mz, Fin.sum_univ_succ] at e21
  have e22 := hMx ![1, 0, 0, 0, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e22
  have e23 := hMx ![1, 1, 0, 0, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e23
  have e24 := hMx ![1, 0, 1, 0, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e24
  have e25 := hMx ![1, 0, 0, 1, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e25
  have e26 := hMx ![1, 0, 0, 0, 1, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e26
  have e27 := hMx ![1, 0, 0, 0, 0, 1]
  simp [quad, Mx, Fin.sum_univ_succ] at e27
  have e28 := hMx ![0, 1, 0, 0, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e28
  have e29 := hMx ![0, 1, 1, 0, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e29
  have e30 := hMx ![0, 1, 0, 1, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e30
  have e31 := hMx ![0, 1, 0, 0, 1, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e31
  have e32 := hMx ![0, 1, 0, 0, 0, 1]
  simp [quad, Mx, Fin.sum_univ_succ] at e32
  have e33 := hMx ![0, 0, 1, 0, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e33
  have e34 := hMx ![0, 0, 1, 1, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e34
  have e35 := hMx ![0, 0, 1, 0, 1, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e35
  have e36 := hMx ![0, 0, 1, 0, 0, 1]
  simp [quad, Mx, Fin.sum_univ_succ] at e36
  have e37 := hMx ![0, 0, 0, 1, 0, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e37
  have e38 := hMx ![0, 0, 0, 1, 1, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e38
  have e39 := hMx ![0, 0, 0, 1, 0, 1]
  simp [quad, Mx, Fin.sum_univ_succ] at e39
  have e40 := hMx ![0, 0, 0, 0, 1, 0]
  simp [quad, Mx, Fin.sum_univ_succ] at e40
  have e41 := hMx ![0, 0, 0, 0, 1, 1]
  simp [quad, Mx, Fin.sum_univ_succ] at e41
  have e42 := hMx ![0, 0, 0, 0, 0, 1]
  simp [quad, Mx, Fin.sum_univ_succ] at e42
  have e43 := hMb ![1, 0, 0, 0, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e43
  have e44 := hMb ![1, 1, 0, 0, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e44
  have e45 := hMb ![1, 0, 1, 0, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e45
  have e46 := hMb ![1, 0, 0, 1, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e46
  have e47 := hMb ![1, 0, 0, 0, 1, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e47
  have e48 := hMb ![1, 0, 0, 0, 0, 1]
  simp [quad, Mb, Fin.sum_univ_succ] at e48
  have e49 := hMb ![0, 1, 0, 0, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e49
  have e50 := hMb ![0, 1, 1, 0, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e50
  have e51 := hMb ![0, 1, 0, 1, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e51
  have e52 := hMb ![0, 1, 0, 0, 1, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e52
  have e53 := hMb ![0, 1, 0, 0, 0, 1]
  simp [quad, Mb, Fin.sum_univ_succ] at e53
  have e54 := hMb ![0, 0, 1, 0, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e54
  have e55 := hMb ![0, 0, 1, 1, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e55
  have e56 := hMb ![0, 0, 1, 0, 1, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e56
  have e57 := hMb ![0, 0, 1, 0, 0, 1]
  simp [quad, Mb, Fin.sum_univ_succ] at e57
  have e58 := hMb ![0, 0, 0, 1, 0, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e58
  have e59 := hMb ![0, 0, 0, 1, 1, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e59
  have e60 := hMb ![0, 0, 0, 1, 0, 1]
  simp [quad, Mb, Fin.sum_univ_succ] at e60
  have e61 := hMb ![0, 0, 0, 0, 1, 0]
  simp [quad, Mb, Fin.sum_univ_succ] at e61
  have e62 := hMb ![0, 0, 0, 0, 1, 1]
  simp [quad, Mb, Fin.sum_univ_succ] at e62
  have e63 := hMb ![0, 0, 0, 0, 0, 1]
  simp [quad, Mb, Fin.sum_univ_succ] at e63
  have c10 : q 1 0 = q 0 1 := hs 1 0
  have c20 : q 2 0 = q 0 2 := hs 2 0
  have c30 : q 3 0 = q 0 3 := hs 3 0
  have c40 : q 4 0 = q 0 4 := hs 4 0
  have c50 : q 5 0 = q 0 5 := hs 5 0
  have c21 : q 2 1 = q 1 2 := hs 2 1
  have c31 : q 3 1 = q 1 3 := hs 3 1
  have c41 : q 4 1 = q 1 4 := hs 4 1
  have c51 : q 5 1 = q 1 5 := hs 5 1
  have c32 : q 3 2 = q 2 3 := hs 3 2
  have c42 : q 4 2 = q 2 4 := hs 4 2
  have c52 : q 5 2 = q 2 5 := hs 5 2
  have c43 : q 4 3 = q 3 4 := hs 4 3
  have c53 : q 5 3 = q 3 5 := hs 5 3
  have c54 : q 5 4 = q 4 5 := hs 5 4
  simp only [c10, c20, c30, c40, c50, c21, c31, c41, c51, c32, c42, c52, c43, c53, c54] at *
  have f1 : q 0 0 = -q 3 3 := by linarith
  have f2 : q 1 1 = -q 3 3 := by linarith
  have f3 : q 2 2 = -q 3 3 := by linarith
  have f4 : q 4 4 = q 3 3 := by linarith
  have f5 : q 5 5 = q 3 3 := by linarith
  have f6 : q 1 4 = q 0 3 := by linarith
  have f7 : q 2 5 = q 0 3 := by linarith
  have f8 : q 0 1 = 0 := by linarith
  have f9 : q 0 2 = 0 := by linarith
  have f10 : q 0 4 = 0 := by linarith
  have f11 : q 0 5 = 0 := by linarith
  have f12 : q 1 2 = 0 := by linarith
  have f13 : q 1 3 = 0 := by linarith
  have f14 : q 1 5 = 0 := by linarith
  have f15 : q 2 3 = 0 := by linarith
  have f16 : q 2 4 = 0 := by linarith
  have f17 : q 3 4 = 0 := by linarith
  have f18 : q 3 5 = 0 := by linarith
  have f19 : q 4 5 = 0 := by linarith
  intro v
  simp only [quad, Fin.sum_univ_six]
  rw [hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 5 0, hs 2 1, hs 3 1, hs 4 1, hs 5 1, hs 3 2, hs 4 2, hs 5 2, hs 4 3, hs 5 3, hs 5 4]
  simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19]
  ring


/-- The antisymmetric curvature with given coordinates. -/
def ofCoords (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, v 0, v 1, v 2; -v 0, 0, v 5, -v 4; -v 1, -v 5, 0, v 3; -v 2, v 4, -v 3, 0]

theorem ofCoords_antisymm (v : Fin 6 → ℝ) : (ofCoords v)ᵀ = -ofCoords v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofCoords]

theorem coords_ofCoords (v : Fin 6 → ℝ) : coords (ofCoords v) = v := by
  funext a; fin_cases a <;> simp [coords, ofCoords]

/-- **The first bulk phase response.** A quadratic response of the phase curvature,
`Q(f) = Σ q_{ab} c_a(f) c_b(f)` in the coordinates `c = (E, B)`, invariant under the
quarter turns and the boost, is `Q = α(|B|² - |E|²) + 2γ E·B`: a combination of
`f_{μν}f^{μν}` and `f_{μν}(*f)^{μν}` only. -/
theorem phase_quadratic_invariants (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : ∀ Λ, (Λ = lz ∨ Λ = lx ∨ Λ = lb) → ∀ f : Matrix (Fin 4) (Fin 4) ℝ, fᵀ = -f →
      quad q (coords (Λ * f * Λᵀ)) = quad q (coords f))
    (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    quad q (coords f) = q 3 3 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2
      - f 0 3 ^ 2) + 2 * q 0 3 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2) := by
  have key : ∀ (Λ : Matrix (Fin 4) (Fin 4) ℝ) (M : (Fin 6 → ℝ) → Fin 6 → ℝ),
      (Λ = lz ∨ Λ = lx ∨ Λ = lb) →
      (∀ g : Matrix (Fin 4) (Fin 4) ℝ, gᵀ = -g → coords (Λ * g * Λᵀ) = M (coords g)) →
      ∀ v, quad q (M v) = quad q v := by
    intro Λ M hΛ hM v
    have := hinv Λ hΛ (ofCoords v) (ofCoords_antisymm v)
    rwa [hM _ (ofCoords_antisymm v), coords_ofCoords] at this
  have h := quad_invariant q hs (key lz Mz (Or.inl rfl) coords_lz)
    (key lx Mx (Or.inr (Or.inl rfl)) coords_lx) (key lb Mb (Or.inr (Or.inr rfl)) coords_lb)
    (coords f)
  rw [h]; simp [coords]

end QEG.PaperII
