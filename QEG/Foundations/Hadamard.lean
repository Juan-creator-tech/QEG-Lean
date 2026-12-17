module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Hadamard expansion of a conjugation

In a complete normed algebra over `ℝ` or `ℂ`, conjugation by `exp A` is the exponential of the
derivation `ad A = [A, ·]`, and therefore the commutator series:
`exp (t A) X exp (-t A) = Σ tⁿ/n! adₐⁿ X`.
-/

@[expose] public section

open NormedSpace
open scoped Nat

namespace QEG.Foundations

variable {𝕜 : Type*} [RCLike 𝕜] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]

/-- The inner derivation `ad A = [A, ·]`. -/
noncomputable def ad (A : 𝔸) : 𝔸 →L[𝕜] 𝔸 :=
  ContinuousLinearMap.mul 𝕜 𝔸 A - (ContinuousLinearMap.mul 𝕜 𝔸).flip A

omit [CompleteSpace 𝔸] in
/-- Every element lies in the disc of convergence of the exponential series. -/
theorem mem_exp_ball {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B] (x : B) :
    x ∈ Metric.eball (0 : B) (expSeries 𝕜 B).radius :=
  (expSeries_radius_eq_top 𝕜 B).symm ▸ edist_lt_top _ _

/-- Left multiplication as a ring homomorphism into the operators. -/
noncomputable def lmulHom : 𝔸 →+* (𝔸 →L[𝕜] 𝔸) where
  toFun a := ContinuousLinearMap.mul 𝕜 𝔸 a
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- Right multiplication as a ring homomorphism from the opposite algebra. -/
noncomputable def rmulHom : 𝔸ᵐᵒᵖ →+* (𝔸 →L[𝕜] 𝔸) where
  toFun a := (ContinuousLinearMap.mul 𝕜 𝔸).flip a.unop
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

omit [CompleteSpace 𝔸] in
theorem ad_apply (A X : 𝔸) : ad (𝕜 := 𝕜) A X = A * X - X * A := by
  simp [ad]

/-- Conjugation by `exp A` is the exponential of `ad A`. -/
theorem conj_exp_eq_exp_ad (A X : 𝔸) :
    exp A * X * exp (-A) = exp (ad (𝕜 := 𝕜) A) X := by
  have hL : exp (lmulHom (𝕜 := 𝕜) A) = lmulHom (𝕜 := 𝕜) (exp A) :=
    have hcont : Continuous (lmulHom (𝕜 := 𝕜) (𝔸 := 𝔸)) := by
      change Continuous (fun a : 𝔸 => ContinuousLinearMap.mul 𝕜 𝔸 a)
      exact (ContinuousLinearMap.mul 𝕜 𝔸).continuous
    (map_exp_of_mem_ball (𝕂 := 𝕜) _ hcont A (mem_exp_ball A)).symm
  have hR : exp (rmulHom (𝕜 := 𝕜) (MulOpposite.op (-A))) =
      rmulHom (𝕜 := 𝕜) (MulOpposite.op (exp (-A))) := by
    rw [← exp_op]
    have hcont : Continuous (rmulHom (𝕜 := 𝕜) (𝔸 := 𝔸)) := by
      change Continuous (fun a : 𝔸ᵐᵒᵖ => (ContinuousLinearMap.mul 𝕜 𝔸).flip a.unop)
      exact (ContinuousLinearMap.mul 𝕜 𝔸).flip.continuous.comp MulOpposite.continuous_unop
    exact (map_exp_of_mem_ball (𝕂 := 𝕜) _ hcont _ (mem_exp_ball _)).symm
  have hc : Commute (lmulHom (𝕜 := 𝕜) A) (rmulHom (𝕜 := 𝕜) (MulOpposite.op (-A))) := by
    ext x; simp [lmulHom, rmulHom, mul_assoc]
  have had : ad (𝕜 := 𝕜) A =
      lmulHom (𝕜 := 𝕜) A + rmulHom (𝕜 := 𝕜) (MulOpposite.op (-A)) := by
    ext x; simp [ad, lmulHom, rmulHom, sub_eq_add_neg]
  rw [had, exp_add_of_commute_of_mem_ball (𝕂 := 𝕜) hc (mem_exp_ball _) (mem_exp_ball _), hL, hR]
  simp [lmulHom, rmulHom, mul_assoc]

/-- Hadamard expansion: the conjugation is the commutator series. -/
theorem hadamard (A X : 𝔸) :
    exp A * X * exp (-A) = ∑' n : ℕ, (n !⁻¹ : 𝕜) • ((ad (𝕜 := 𝕜) A) ^ n) X := by
  rw [conj_exp_eq_exp_ad (𝕜 := 𝕜), exp_eq_tsum 𝕜]
  exact (ContinuousLinearMap.apply 𝕜 𝔸 X).map_tsum (expSeries_summable' (𝕂 := 𝕜) _)

omit [CompleteSpace 𝔸] in
theorem smul_pow_apply (t : 𝕜) (T : 𝔸 →L[𝕜] 𝔸) (n : ℕ) (X : 𝔸) :
    ((t • T) ^ n) X = t ^ n • (T ^ n) X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' T]
    change (t • T) (((t • T) ^ n) X) = t ^ (n + 1) • T ((T ^ n) X)
    rw [ih]
    change t • T (t ^ n • (T ^ n) X) = t ^ (n + 1) • T ((T ^ n) X)
    rw [map_smul, smul_smul, ← pow_succ']

/-- Hadamard expansion with a parameter: `exp (tA) X exp (-tA) = Σ tⁿ/n! adₐⁿ X`. -/
theorem hadamard_param (t : 𝕜) (A X : 𝔸) :
    exp (t • A) * X * exp (-(t • A)) =
      ∑' n : ℕ, (t ^ n * (n ! : 𝕜)⁻¹) • ((ad (𝕜 := 𝕜) A) ^ n) X := by
  rw [hadamard (𝕜 := 𝕜)]
  have h : ad (𝕜 := 𝕜) (t • A) = t • ad (𝕜 := 𝕜) A := by
    ext x; simp [ad, smul_sub]
  congr 1; ext n
  rw [h, smul_pow_apply, smul_smul, mul_comm]

omit [CompleteSpace 𝔸] in
/-- The commutator series starts with `X` and `[A, X]`. -/
theorem hadamard_first (A X : 𝔸) :
    ((ad (𝕜 := 𝕜) A) ^ 0) X = X ∧ ((ad (𝕜 := 𝕜) A) ^ 1) X = A * X - X * A := by
  exact ⟨by simp, by simp [ad_apply]⟩

end QEG.Foundations
