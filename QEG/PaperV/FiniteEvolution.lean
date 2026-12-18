module

public import Mathlib

/-!
# Paper V: the finite-resolution evolution in a finite-dimensional realization

The algebraic core of the self-adjoint fixed-connectivity dynamics and of the exact Lorentzian
finite-resolution evolution, on a finite-dimensional sector space `ℂⁿ`:

* `direct_sum_hermitian`: the direct sum of the sector Hamiltonians is self-adjoint;
* `moves_hermitian`: a finite move alphabet with `J_{m⁻¹} = J_m†` gives a self-adjoint `J` and
  `H_UV = H₀ + J`;
* `evo_add`, `evo_zero`, `evo_unitary`, `evo_neg`: `U(T) = exp(-i T H/ħ)` is a unitary group with
  exact composition and orientation reversal `U(-T) = U(T)†`;
* `duhamel`: `U(T) = U₀(T) + ∫₀ᵀ U₀(T - t)(-iJ/ħ) U(t) dt`, whose iteration is the Dyson
  expansion relative to `H₀`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperV

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The generator `A = -(i/ħ) H`. -/
noncomputable def gen (ħ : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ := (-(Complex.I / ħ)) • H

/-- The finite-resolution evolution `U(T) = exp(T A) = exp(-i T H/ħ)`. -/
noncomputable def evo (ħ : ℝ) (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (t • gen ħ H)

lemma evo_add (ħ : ℝ) (H : Matrix n n ℂ) (s t : ℝ) :
    evo ħ H (s + t) = evo ħ H s * evo ħ H t := by
  unfold evo
  rw [← Matrix.exp_add_of_commute, add_smul]
  exact ((Commute.refl _).smul_left _).smul_right _

lemma evo_zero (ħ : ℝ) (H : Matrix n n ℂ) : evo ħ H 0 = 1 := by simp [evo]

lemma gen_conjTranspose (ħ : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gen ħ H)ᴴ = -gen ħ H := by
  unfold gen
  rw [conjTranspose_smul, hH.eq, ← neg_smul]
  congr 1
  simp [Complex.ext_iff, neg_div]

/-- Orientation reversal: `U(-T) = U(T)†` for Hermitian `H`. -/
lemma evo_neg (ħ : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    evo ħ H (-t) = (evo ħ H t)ᴴ := by
  unfold evo
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, gen_conjTranspose ħ hH]
  simp

/-- Unitarity of the evolution. -/
theorem evo_unitary (ħ : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (evo ħ H t)ᴴ * evo ħ H t = 1 ∧ evo ħ H t * (evo ħ H t)ᴴ = 1 := by
  rw [← evo_neg ħ hH, ← evo_add, ← evo_add]
  simp [evo_zero]

omit [DecidableEq n] in
/-- A finite sum of moves with `J_{m⁻¹} = J_m†` is Hermitian, and so is `H₀ + J`. -/
theorem moves_hermitian {ι : Type*} [Fintype ι] (inv : ι → ι) (Jm : ι → Matrix n n ℂ)
    (hinv : Function.Involutive inv) (hJ : ∀ m, Jm (inv m) = (Jm m)ᴴ) {H₀ : Matrix n n ℂ}
    (hH : H₀.IsHermitian) : (∑ m, Jm m).IsHermitian ∧ (H₀ + ∑ m, Jm m).IsHermitian := by
  have hJs : (∑ m, Jm m).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    calc ∑ m, (Jm m)ᴴ = ∑ m, Jm (inv m) := by simp [hJ]
      _ = ∑ m, Jm m := Equiv.sum_comp (Function.Involutive.toPerm inv hinv) (fun m => Jm m)
  exact ⟨hJs, hH.add hJs⟩

section Duhamel
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **Duhamel formula** (first term of the Dyson expansion relative to `H₀`):
`U(T) = U₀(T) + ∫₀ᵀ U₀(T - t) (-(i/ħ) J) U(t) dt`. -/
theorem duhamel (ħ : ℝ) (H₀ J : Matrix n n ℂ) (T : ℝ) :
    evo ħ (H₀ + J) T = evo ħ H₀ T +
      ∫ t in (0:ℝ)..T, evo ħ H₀ (T - t) * gen ħ J * evo ħ (H₀ + J) t := by
  set A₀ := gen ħ H₀
  set A := gen ħ (H₀ + J)
  have hA : A = A₀ + gen ħ J := by simp only [A, A₀, gen, smul_add]
  set V : ℝ → Matrix n n ℂ := fun t => evo ħ H₀ (T - t) * evo ħ (H₀ + J) t
  have hV : ∀ t, HasDerivAt V (evo ħ H₀ (T - t) * gen ħ J * evo ħ (H₀ + J) t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => evo ħ H₀ (T - t)) (-(evo ħ H₀ (T - t) * A₀)) t := by
      have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A₀ (T - t)).scomp t
        ((hasDerivAt_id' t).const_sub T)
      rw [neg_one_smul] at this
      exact this
    have h2 : HasDerivAt (fun t : ℝ => evo ħ (H₀ + J) t) (A * evo ħ (H₀ + J) t) t := by
      exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
    have := h1.mul h2
    refine this.congr_deriv ?_
    rw [hA]
    simp only [neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous (fun t => evo ħ H₀ (T - t) * gen ħ J * evo ħ (H₀ + J) t) := by
    have c1 : Continuous (fun t : ℝ => evo ħ H₀ (T - t)) :=
      NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
    have c2 : Continuous (fun t : ℝ => evo ħ (H₀ + J) t) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (c1.mul continuous_const).mul c2
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hV t)
    (hcont.intervalIntegrable 0 T)
  rw [this]
  simp only [V, sub_self, evo_zero, Matrix.one_mul, Matrix.mul_one, sub_zero]
  abel

end Duhamel

omit [DecidableEq n] in
/-- The direct sum over finitely many boundary sectors of Hermitian blocks is Hermitian. -/
theorem direct_sum_hermitian {σ : Type*} [Fintype σ] [DecidableEq σ] {p : σ → Type*}
    [∀ s, Fintype (p s)] {H : ∀ s, Matrix (p s) (p s) ℂ} (hH : ∀ s, (H s).IsHermitian) :
    (blockDiagonal' H).IsHermitian :=
  isHermitian_blockDiagonal'_iff.mpr hH

end QEG.PaperV
