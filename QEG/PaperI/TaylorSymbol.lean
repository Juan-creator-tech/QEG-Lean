module

public import QEG.PaperI.Symbol
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Paper I, Lemma «Relabelling-invariant analytic tensor symbol», Taylor form

The Taylor expansion `𝕂 = Σₙ 𝕂ₙ` of the symbol at `k = 0` has homogeneous terms of degree `n`.
Each property of `𝕂` that is linear in the symbol and compatible with the scaling `k ↦ t k`
passes to every homogeneous term, because a polynomial in `t` vanishing for all `t ≠ 0` has zero
coefficients (`coeff_zero_of_poly`). Hence (`taylor_terms`): the odd terms vanish (evenness of
`𝕂`), every term kills the relabelling directions `k ⊙ ξ` (relabelling annihilation), every term is
equivariant under the isometries, and the constant term `𝕂₀` kills every relabelling direction.
-/

@[expose] public section

open Matrix

namespace QEG.PaperI.Taylor

variable {m : ℕ}

/-- **A polynomial in `t` with matrix coefficients vanishing for all `t ≠ 0` has zero
coefficients.** -/
theorem coeff_zero_of_poly (N : ℕ) (X : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ t : ℝ, t ≠ 0 → ∑ j ∈ Finset.range (N + 1), ((t ^ j : ℝ) : ℂ) • X j = 0) :
    ∀ j ≤ N, X j = 0 := by
  intro j hj
  ext p q
  -- real and imaginary parts of the entry are coefficients of real polynomials with infinitely
  -- many roots
  have key : ∀ f : ℂ → ℝ, (∀ a b : ℂ, f (a + b) = f a + f b) → (∀ (r : ℝ) (a : ℂ), f (r * a) = r * f a) →
      f (X j p q) = 0 := by
    intro f hadd hsmul
    have hf0 : f 0 = 0 := by have := hadd 0 0; simp at this; linarith
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (N + 1), Polynomial.C (f (X i p q)) * Polynomial.X ^ i
    have hroot : ∀ t : ℝ, t ≠ 0 → P.IsRoot t := by
      intro t ht
      have e := congrFun (congrFun (h t ht) p) q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
      have hsum : ∀ s : Finset ℕ, f (∑ i ∈ s, ((t ^ i : ℝ) : ℂ) * X i p q) =
          ∑ i ∈ s, t ^ i * f (X i p q) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hf0]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih, hsmul]
      have := hsum (Finset.range (N + 1))
      rw [e, hf0] at this
      show Polynomial.eval t P = 0
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [this]
      apply Finset.sum_congr rfl; intro i _; ring
    have hP : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.Infinite.mono (s := {t : ℝ | t ≠ 0})
      · intro t ht; exact hroot t ht
      · exact (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))).mono (by
          intro t ht; simpa using ht.2)
    have hc := (Polynomial.ext_iff.mp hP) j
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_ite_eq] at hc
    simpa [Finset.mem_range, Nat.lt_succ_of_le hj] using hc
  have hre := key Complex.re (fun a b => by simp) (fun r a => by simp)
  have him := key Complex.im (fun a b => by simp) (fun r a => by simp)
  exact Complex.ext hre him

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Lemma «Relabelling-invariant analytic tensor symbol», Taylor form.** Let
`𝕂 = Σ_{n ≤ N} 𝕂ₙ` with `𝕂ₙ` homogeneous of degree `n`. If `𝕂` is even, kills the relabelling
directions `g(k, ξ)` (linear in `k`), and is equivariant under a linear map `A` with conjugation
`P`, then every odd term vanishes, every term kills the relabelling directions and is
equivariant, and the constant term kills every relabelling direction. -/
theorem taylor_terms (N : ℕ) (Kn : ℕ → V → Matrix (Fin m) (Fin m) ℂ)
    (hhom : ∀ j t y, Kn j (t • y) = ((t ^ j : ℝ) : ℂ) • Kn j y)
    (K : V → Matrix (Fin m) (Fin m) ℂ) (hK : ∀ y, K y = ∑ j ∈ Finset.range (N + 1), Kn j y)
    (heven : ∀ y, K (-y) = K y)
    (g : V → V → Fin m → ℂ) (hg : ∀ (t : ℝ) k ξ, g (t • k) ξ = ((t : ℝ) : ℂ) • g k ξ)
    (hkill : ∀ k ξ, K k *ᵥ g k ξ = 0)
    (A : V →ₗ[ℝ] V) (P : Matrix (Fin m) (Fin m) ℂ) (hequiv : ∀ y, K (A y) = Pᴴ * K y * P) :
    (∀ j ≤ N, Odd j → Kn j = 0) ∧ (∀ j ≤ N, ∀ k ξ, Kn j k *ᵥ g k ξ = 0) ∧
      (∀ j ≤ N, ∀ y, Kn j (A y) = Pᴴ * Kn j y * P) := by
  refine ⟨fun j hj hodd => ?_, fun j hj k ξ => ?_, fun j hj y => ?_⟩
  · funext y
    have := coeff_zero_of_poly N (fun i => Kn i (-y) - Kn i y) (fun t ht => by
      have e := heven (t • y)
      rw [hK, hK, ← smul_neg] at e
      simp only [hhom] at e
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
      simpa [smul_sub] using e) j hj
    have hneg : Kn j (-y) = -Kn j y := by
      rw [show -y = (-1 : ℝ) • y by simp, hhom, Odd.neg_one_pow hodd]; simp
    rw [sub_eq_zero, hneg] at this
    have h2 : (2 : ℂ) • Kn j y = 0 := by rw [two_smul]; nth_rw 1 [← this]; simp
    simpa using h2
  · -- each term: `Σ tʲ⁺¹ 𝕂ⱼ(k) g(k, ξ) = 0`, read in matrices with one column
    have := coeff_zero_of_poly N (fun i => Matrix.of fun p (_ : Fin m) => (Kn i k *ᵥ g k ξ) p)
      (fun t ht => by
        have e := hkill (t • k) ξ
        rw [hK, hg, Matrix.mulVec_smul] at e
        simp only [hhom, Matrix.sum_mulVec, Matrix.smul_mulVec] at e
        ext p q
        have ep := congrFun e p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ep
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Matrix.zero_apply]
        have ht' : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht
        have : ((t : ℝ) : ℂ) * ∑ x ∈ Finset.range (N + 1), ((t ^ x : ℝ) : ℂ) * (Kn x k *ᵥ g k ξ) p = 0 :=
          ep
        exact (mul_eq_zero.mp this).resolve_left ht') j hj
    funext p
    have := congrFun (congrFun this p) p
    simpa using this
  · have := coeff_zero_of_poly N (fun i => Kn i (A y) - Pᴴ * Kn i y * P) (fun t ht => by
      have e := hequiv (t • y)
      rw [map_smul, hK, hK] at e
      simp only [hhom, Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul] at e
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
      simpa [smul_sub] using e) j hj
    exact sub_eq_zero.mp this

end QEG.PaperI.Taylor
