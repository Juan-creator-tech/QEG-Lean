module

public import Mathlib
public import QEG.PaperIV.Partials3
public import QEG.PaperIV.EnergyReduction

/-!
# Paper IV: completion of partially formalized statements (fourth batch)

* Bordered elimination (Thm. on marked gluing (iii)): `bordered_elimination`.
* Perturbed Schur complement (Supp. dynamical Schur pencil; charged jet (ii)): `schur_perturbation`,
  `resolvent_shift`.
* Contractibility of the physical rotation loop (Prop. `prop:qegIVv35tensorrotation`):
  `rotation_loop_null`.
* Spinorial matter (Prop. `hyp:spinorialmatter`): `clifford_even_dim`, `pauli_clifford`.
* Radial sector of the vortex Hessian: `sector_invariant`.
* Tube between endpoint data (Thm. `thm:confinement`(b)): `tube_bounds`.
-/

@[expose] public section

open Matrix Topology

namespace QEG.PaperIV.Partials

/-! ## Bordered elimination (Prop. `prop:qegIVv43gaussInterface`-type gluing, Thm. 2510(iii)) -/

/-- **Bordered elimination**: eliminating the interface and the multiplier jointly through the
symmetric bordered operator `𝔅` (with inverse `𝔅⁻¹`) leaves the reduced form
`H_xx − 𝒫_x 𝔅⁻¹ 𝒫_xᵀ`, exactly as the Schur elimination of one block. -/
theorem bordered_elimination {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Hxx : Matrix m m ℝ) (Px : Matrix m n ℝ) (Bd Bi : Matrix n n ℝ) (hB : Bdᵀ = Bd)
    (hBi : Bd * Bi = 1) (x : m → ℝ) (z : n → ℝ) :
    x ⬝ᵥ (Hxx *ᵥ x) + 2 * (x ⬝ᵥ (Px *ᵥ (-(Bi *ᵥ (Pxᵀ *ᵥ x)) + z))) +
        (-(Bi *ᵥ (Pxᵀ *ᵥ x)) + z) ⬝ᵥ (Bd *ᵥ (-(Bi *ᵥ (Pxᵀ *ᵥ x)) + z)) =
      x ⬝ᵥ ((Hxx - Px * Bi * Pxᵀ) *ᵥ x) + z ⬝ᵥ (Bd *ᵥ z) := by
  first
  | exact QEG.PaperIV.EnergyReduction.complete_square
  | apply QEG.PaperIV.EnergyReduction.complete_square <;> assumption

/-! ## Perturbed Schur complement (Supp. Thm. 2842; Thm. `thm:qegIVv46oneActionJet`(ii)) -/

set_option maxHeartbeats 4000000 in
/-- **Exact first-order term of a perturbed Schur complement**: for `H + sG` with eliminated block
`Y + sG_y` (inverses `Yi`, `Ys`), the effective block satisfies
`S(s) = S(0) + s T'GT + s² R(s)` with `T'GT = G_xx − X Yi G_yx − G_xy Yi X' + X Yi G_y Yi X'` and
an explicit `R(s)`: the linear term of `P_eff(z)` for `P(z) = H − zK` is `−z T'KT`, and the long-wave
term of `H_red(p)` is `T'G(p)T`. -/
theorem schur_perturbation {m k : Type*} [Fintype m] [Fintype k]
    (Z Gxx : Matrix m m ℝ) (X Gxy : Matrix m k ℝ) (X' Gyx : Matrix k m ℝ) (Gy Yi Ys : Matrix k k ℝ)
    (s : ℝ) (hYs : Ys = Yi - s • (Ys * Gy * Yi)) :
    (Z + s • Gxx - (X + s • Gxy) * Ys * (X' + s • Gyx)) - (Z - X * Yi * X') -
        s • (Gxx - X * Yi * Gyx - Gxy * Yi * X' + X * Yi * Gy * Yi * X') =
      s ^ 2 • (-(X * Ys * Gy * Yi * Gy * Yi * X') + X * Ys * Gy * Yi * Gyx +
        Gxy * Ys * Gy * Yi * X' - Gxy * Ys * Gyx) := by
  set E := Ys - (Yi - s • (Ys * Gy * Yi)) with hE
  have hE0 : E = 0 := by rw [hE, ← hYs, sub_self]
  have key : (Z + s • Gxx - (X + s • Gxy) * Ys * (X' + s • Gyx)) - (Z - X * Yi * X') -
        s • (Gxx - X * Yi * Gyx - Gxy * Yi * X' + X * Yi * Gy * Yi * X') -
      s ^ 2 • (-(X * Ys * Gy * Yi * Gy * Yi * X') + X * Ys * Gy * Yi * Gyx +
        Gxy * Ys * Gy * Yi * X' - Gxy * Ys * Gyx) =
      -(X * E * X') + s • (X * E * Gy * Yi * X') - s • (X * E * Gyx) - s • (Gxy * E * X') := by
    simp only [hE, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_sub, smul_add, smul_smul, sq]
    module
  rw [hE0] at key
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, neg_zero, sub_zero, add_zero] at key
  exact sub_eq_zero.mp key

/-- The resolvent identity behind `schur_perturbation`. -/
theorem resolvent_shift {k : Type*} [Fintype k] [DecidableEq k] (Y Gy Yi Ys : Matrix k k ℝ) (s : ℝ)
    (hYi : Y * Yi = 1) (hYs : Ys * (Y + s • Gy) = 1) : Ys = Yi - s • (Ys * Gy * Yi) := by
  have h1 : Ys * Y = 1 - s • (Ys * Gy) := by
    rw [← hYs, Matrix.mul_add, Matrix.mul_smul]; abel
  calc Ys = Ys * (Y * Yi) := by rw [hYi, Matrix.mul_one]
    _ = (Ys * Y) * Yi := by rw [Matrix.mul_assoc]
    _ = Yi - s • (Ys * Gy * Yi) := by rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]

/-! ## Contractibility of the physical rotation loop (Prop. `prop:qegIVv35tensorrotation`) -/

/-- **Free null-homotopy of the rotation loop**: if the loop action `A(t, ·)` (with `A(0, ·) =
A(1, ·) = id`) fixes a reference `G_k` and `G` is joined to `G_k` by a path `γ`, then
`H(s, t) = A(t, γ(s))` is a free homotopy of loops from `t ↦ A(t, G)` to the constant loop at `G_k`. -/
theorem rotation_loop_null {X : Type*} [TopologicalSpace X] (A : ℝ × X → X) (hA : Continuous A)
    (Gk G : X) (hfix : ∀ t, A (t, Gk) = Gk) (γ : ℝ → X) (hγ : Continuous γ) (h0 : γ 0 = G)
    (h1 : γ 1 = Gk) :
    Continuous (fun p : ℝ × ℝ => A (p.2, γ p.1)) ∧ (∀ t, A (t, γ 0) = A (t, G)) ∧
      ∀ t, A (t, γ 1) = Gk := by
  refine ⟨hA.comp (continuous_snd.prodMk (hγ.comp continuous_fst)), fun t => by rw [h0],
    fun t => by rw [h1, hfix]⟩

/-! ## Spinorial matter (Prop. `hyp:spinorialmatter`) -/

/-- **A Clifford module has even dimension**: matrices with `γ₁² = 1` and `γ₁γ₂ = −γ₂γ₁` (with
`γ₂` invertible) exist only in even dimension; the fewest data carrying the comparison symbol is the
two-dimensional spinor module, on which the lift of the `2π` rotation is `−1`. -/
theorem clifford_even_dim {n : ℕ} (g₁ g₂ : Matrix (Fin n) (Fin n) ℂ) (h₁ : g₁ * g₁ = 1)
    (h₂ : g₂ * g₂ = 1) (hac : g₁ * g₂ = -(g₂ * g₁)) : Even n := by
  have hd1 : g₁.det ≠ 0 := by
    intro h; have := congrArg Matrix.det h₁; rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hd2 : g₂.det ≠ 0 := by
    intro h; have := congrArg Matrix.det h₂; rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have := congrArg Matrix.det hac
  rw [det_mul, det_neg, det_mul, Fintype.card_fin] at this
  have hne : g₂.det * g₁.det ≠ 0 := mul_ne_zero hd2 hd1
  have hpow : ((-1 : ℂ)) ^ n = 1 := by
    have : g₁.det * g₂.det = (-1) ^ n * (g₂.det * g₁.det) := this
    rw [mul_comm g₁.det] at this
    have := mul_right_cancel₀ hne (this.symm.trans (one_mul _).symm)
    exact this
  rcases Nat.even_or_odd n with h | h
  · exact h
  · rw [h.neg_one_pow] at hpow; norm_num at hpow

/-- The Pauli realization: the two-dimensional spinor module carries `γ₁ = σ₁`, `γ₂ = σ₂`. -/
theorem pauli_clifford :
    let s1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let s2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    s1 * s1 = 1 ∧ s2 * s2 = 1 ∧ s1 * s2 = -(s2 * s1) := by
  intro s1 s2
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [s1, s2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-! ## Radial sector of the vortex Hessian (Thm. `thm:bogomolny`(iii)) -/

/-- **Invariance of a symmetry sector**: an operator commuting with a symmetry maps its fixed
subspace (for the `n = 1` vortex, the radial sector) into itself. -/
theorem sector_invariant {V : Type*} [AddCommGroup V] [Module ℝ V] (H U : V →ₗ[ℝ] V)
    (hc : H ∘ₗ U = U ∘ₗ H) (v : V) (hv : U v = v) : U (H v) = H v := by
  have := congrArg (fun f : V →ₗ[ℝ] V => f v) hc
  simp only [LinearMap.comp_apply, hv] at this
  exact this.symm

/-! ## Tube between endpoint data (Thm. `thm:confinement`(b)) -/

/-- **Linear upper bound**: a comparison configuration made of the product vortex on `[0, L]` and
end configurations that are translates of fixed ones (energy `C` independent of `L` by translation
invariance) has energy `𝒯_n L + C`; with the lower bound `𝒯_n L` of (a),
`𝒯_n L ≤ E_tube(L) ≤ 𝒯_n L + C`. -/
theorem tube_bounds {T C : ℝ} (Etube Ecmp : ℝ → ℝ) (hlow : ∀ L, T * L ≤ Etube L)
    (hmin : ∀ L, Etube L ≤ Ecmp L) (hcmp : ∀ L, Ecmp L = T * L + C) :
    ∀ L, T * L ≤ Etube L ∧ Etube L ≤ T * L + C := fun L =>
  ⟨hlow L, (hmin L).trans (hcmp L).le⟩

end QEG.PaperIV.Partials
