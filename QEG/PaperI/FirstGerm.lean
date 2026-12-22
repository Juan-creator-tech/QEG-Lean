module

public import QEG.PaperI.FinitePolynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Paper I, Lemma «Finite comparison data are polynomial» (l. 1101): the germ

`finite_comparison_germ`: for a nonzero homogeneous `F` with finite comparison data, the degree `m` is an integer `k`, `F(v) = (1/k!) D^kF(0)[v, …, v]`, with the Fréchet derivative, and the
lower germs vanish, so this is the first nonzero one.
-/

@[expose] public section

namespace QEG.PaperI.FinPoly

section
open Polynomial
/-- interpolation in the coordinates of `S`, one coordinate at a time -/
theorem lagrange_step {n N : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : ∀ p ∈ box n, ∀ i, ∃ q ∈ degreeLT ℝ N, ∀ s, f (p + s • Pi.single i 1) = q.eval s) (S : Finset (Fin n)) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → Fin n → ℝ) (Q : κ → MvPolynomial (Fin n) ℝ), (∀ k, a k ∈ box n) ∧
      ∀ p ∈ box n, f p = ∑ k, MvPolynomial.eval p (Q k) * f (fun i => if i ∈ S then a k i else p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ _ => 3 / 2, fun _ => 1, fun _ i => by constructor <;> norm_num, fun p _ => by simp⟩
  | insert i₀ S hi ih =>
    obtain ⟨κ, _, a, Q, ha, h⟩ := ih
    let node : Fin N → ℝ := fun l => 1 + (l + 1 : ℝ) / (N + 1)
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hnode : ∀ l, node l ∈ Set.Ioo (1 : ℝ) 2 := fun l => by
      have : ((l : ℕ) + 1 : ℝ) < N + 1 := by exact_mod_cast Nat.add_lt_add_right l.2 1
      refine ⟨by simp only [node]; have : (0 : ℝ) < ((l : ℕ) + 1) / (N + 1) := by positivity
                 linarith, by simp only [node]; have := (div_lt_one hN).2 this; linarith⟩
    have hinj : Set.InjOn node (Finset.univ : Finset (Fin N)) := fun l _ l' _ e => by
      simp only [node, add_right_inj, div_left_inj' hN.ne'] at e
      exact Fin.ext (by exact_mod_cast (add_right_cancel e))
    let L : Fin N → ℝ[X] := fun l => Lagrange.basis Finset.univ node l
    refine ⟨κ × Fin N, inferInstance, fun k => Function.update (a k.1) i₀ (node k.2), fun k => Q k.1 * Polynomial.aeval (MvPolynomial.X i₀) (L k.2), fun k i => ?_, fun p hp => ?_⟩
    · by_cases e : i = i₀
      · subst e; simpa using hnode k.2
      · simpa [Function.update_of_ne e] using ha k.1 i
    rw [h p hp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    set x : Fin n → ℝ := fun i => if i ∈ S then a k i else p i
    have hx : x ∈ box n := fun i => by by_cases e : i ∈ S <;> simp only [x, e, if_true, if_false]; exacts [ha k i, hp i]
    obtain ⟨q, hq, hqe⟩ := hf x hx i₀
    have hx0 : x i₀ = p i₀ := by simp [x, hi]
    let q' : ℝ[X] := q.comp (X - C (x i₀))
    have hq' : q'.degree < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      by_cases h0 : q = 0
      · simp [q', h0, WithBot.bot_lt_coe]
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        rw [natDegree_comp, natDegree_X_sub_C, mul_one, ← degree_eq_natDegree h0]
        exact mem_degreeLT.1 hq
    have hup : ∀ t, f (Function.update x i₀ t) = q'.eval t := fun t => by
      have : Function.update x i₀ t = x + (t - x i₀) • Pi.single i₀ 1 := by
        funext i; by_cases e : i = i₀
        · subst e; simp
        · simp [Function.update_of_ne e, Pi.single_eq_of_ne e]
      rw [this, hqe]; simp [q']
    have hL := Lagrange.eq_interpolate hinj hq'
    have hval : f x = ∑ l, q'.eval (node l) * (L l).eval (p i₀) := by
      have h1 : f x = q'.eval (p i₀) := by rw [← hup, ← hx0, Function.update_eq_self]
      rw [h1]; conv_lhs => rw [hL]
      simp [Lagrange.interpolate_apply, eval_finsetSum, L]
    rw [hval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : (fun i => if i ∈ insert i₀ S then Function.update (a k) i₀ (node l) i else p i) = Function.update x i₀ (node l) := by
      funext i; by_cases e : i = i₀
      · subst e; simp
      · simp [x, Function.update_of_ne e, e]
    have h3 : MvPolynomial.eval p (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin n) ℝ) (L l)) = (L l).eval (p i₀) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X]
      have : (MvPolynomial.eval p).comp (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ := RingHom.ext fun c => by simp [MvPolynomial.algebraMap_eq]
      rw [this]; rfl
    show _ = MvPolynomial.eval p (Q k * _) * f (fun i => if i ∈ insert i₀ S then Function.update (a k) i₀ (node l) i else p i)
    rw [h2, hup, map_mul, h3]; ring

/-- **Lagrange interpolation in a box, one coordinate at a time** (l. 1141-1144). The statement `Cited.TensorLagrange` is a theorem: nothing is cited. -/
theorem tensorLagrange : Cited.TensorLagrange := by
  intro n N f hf
  obtain ⟨κ, _, a, Q, -, h⟩ := lagrange_step f hf Finset.univ
  exact ⟨∑ k, Q k * MvPolynomial.C (f (a k)), fun p hp => by rw [h p hp]; simp⟩
end

variable {n : ℕ}

theorem iteratedDeriv_line {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (v : Fin n → ℝ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => F (t • v)) 0 = iteratedFDeriv ℝ j F 0 fun _ => v := by
  have h := (ContinuousLinearMap.toSpanSingleton ℝ v).iteratedFDeriv_comp_right (f := F) hF 0 (i := j) (by exact_mod_cast le_top)
  have e : (fun t : ℝ => F (t • v)) = F ∘ ContinuousLinearMap.toSpanSingleton ℝ v := by funext t; simp
  rw [iteratedDeriv_eq_iteratedFDeriv, e, h]
  simp

theorem iteratedDeriv_monomial (c : ℝ) (k j : ℕ) (hj : j < k) : iteratedDeriv j (fun t : ℝ => t ^ k * c) 0 = 0 := by
  rw [iteratedDeriv_mul_const_field]
  simp [iteratedDeriv_eq_iterate, Nat.sub_ne_zero_of_lt hj]

/-- **Lemma «Finite comparison data are polynomial»** (l. 1101), with its germ -/
theorem finite_comparison_germ (hOP : Cited.OneParameterGroup) (hn : 2 ≤ n) {F : (Fin n → ℝ) → ℝ} (hF : Continuous F)
    [FiniteDimensional ℝ (WF F)] :
    (∃ P : MvPolynomial (Fin n) ℝ, ∀ v, F v = MvPolynomial.eval v P) ∧
    ∀ m : ℝ, 0 < m → F ≠ 0 → (∀ t : ℝ, 0 < t → ∀ v, F (t • v) = t ^ m * F v) →
      ∃ k : ℕ, (k : ℝ) = m ∧ (∃ Q : MvPolynomial (Fin n) ℝ, Q.IsHomogeneous k ∧ ∀ v, F v = MvPolynomial.eval v Q) ∧
        (∀ v, F v = 1 / k.factorial * iteratedFDeriv ℝ k F 0 fun _ => v) ∧ (∀ j < k, ∀ v, (iteratedFDeriv ℝ j F 0 fun _ => v) = 0) := by
  obtain ⟨⟨P, hP⟩, h⟩ := finite_comparison_data_polynomial hOP tensorLagrange hn hF
  refine ⟨⟨P, hP⟩, fun m hm h0 hh => ?_⟩
  obtain ⟨k, hk, Q, hQ, hQe, hd⟩ := h m hm h0 hh
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
    have e : F = fun v => MvPolynomial.eval v P := funext hP
    rw [e]
    simp only [MvPolynomial.eval_eq]
    exact ContDiff.sum fun d _ => contDiff_const.mul (contDiff_prod fun i _ => ContDiff.pow (by fun_prop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin n → ℝ => x i) _)
  refine ⟨k, hk, ⟨Q, hQ, hQe⟩, fun v => ?_, fun j hj v => ?_⟩
  · rw [← iteratedDeriv_line hsm, hd]
    field_simp
  · rw [← iteratedDeriv_line hsm]
    have e : (fun t : ℝ => F (t • v)) = fun t => t ^ k * F v := by
      funext t; rw [hQe, hQe v, hQ.eval_smul]
    rw [e, iteratedDeriv_monomial _ _ _ hj]

end QEG.PaperI.FinPoly
