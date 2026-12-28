module

public import QEG.N.Gravity.QuantumTensor
public import QEG.N.Gravity.CausalLocality

@[expose] public section

/-!
# Quantum gravity, tanda 5: derivation of the remaining hypotheses

* `real_symmetric_hermitian`, `real_evolution_unitary`: the finite-resolution Hamiltonian is
  the complexification of the real symmetric Hessian of the carrier action, hence Hermitian;
  its evolution is unitary without further assumption.
* `weylTransport`, `weyl_transport_W`: a classical linear flow that preserves the carrier
  boundary form transports a Weyl realization to a Weyl realization with the same `ħ`. The
  quantum evolution of the tensor sector is the classical symplectic flow acting on the
  labels of the Weyl operators: quanta and classical waves follow one dynamics, with no
  separate quantization rule.
* `local_of_sum`: if the Hamiltonian is a sum of terms each supported on one adjacency
  cell, observables multiply within the union of their supports and commute when their
  supports are disjoint, then `ad_H` enlarges every support by one adjacency step. This is
  the locality hypothesis of `causal_locality`, now derived from the form of the
  finite-resolution Hamiltonian.
-/

namespace QEG.N.Gravity

open Matrix

/-! ## Hermiticity of the finite-resolution Hamiltonian -/

section Herm

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem real_symmetric_hermitian (K : Matrix n n ℝ) (hK : Kᵀ = K) :
    (K.map (fun r : ℝ => (r : ℂ))).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, map_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [← transpose_apply K j i, hK]

theorem real_evolution_unitary (K : Matrix n n ℝ) (hK : Kᵀ = K) (t : ℝ) :
    (evol (K.map (fun r : ℝ => (r : ℂ))) t)ᴴ * evol (K.map (fun r : ℝ => (r : ℂ))) t = 1 ∧
    evol (K.map (fun r : ℝ => (r : ℂ))) t * (evol (K.map (fun r : ℝ => (r : ℂ))) t)ᴴ = 1 :=
  finite_evolution_unitary _ (real_symmetric_hermitian K hK) t

end Herm

/-! ## Weyl covariance of symplectic flows -/

section Transport

open _root_.QEG.Std

variable {Z : Type} [AddCommGroup Z] {Ω : Z → Z → ℝ} {ħ : ℝ}

/-- Transport of a Weyl realization along a symplectic additive map. -/
noncomputable def weylTransport (ws : WeylSystem Z Ω ħ) (S : Z →+ Z)
    (hS : ∀ z z', Ω (S z) (S z') = Ω z z') : WeylSystem Z Ω ħ where
  A := ws.A
  ring := ws.ring
  alg := ws.alg
  nontriv := ws.nontriv
  W := fun z => ws.W (S z)
  rel := fun z z' => by
    let _ := ws.ring; let _ := ws.alg
    have := ws.rel (S z) (S z')
    rw [hS, ← map_add] at this
    exact this

/-- **The quantum dynamics is the classical symplectic flow on the labels**, with the
same action unit: the transported realization is a Weyl system for the same `ħ` whose
operators are the original ones at the flowed labels. -/
theorem weyl_transport_W (ws : WeylSystem Z Ω ħ) (S : Z →+ Z)
    (hS : ∀ z z', Ω (S z) (S z') = Ω z z') (z : Z) :
    (weylTransport ws S hS).W z = ws.W (S z) := rfl

end Transport

/-! ## Locality from the form of the Hamiltonian -/

section Locality

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {V : Type*}

/-- **The locality hypothesis is derived.** -/
theorem local_of_sum (ls : LocalStructure A V) {E : Type*} (cells : Finset E)
    (sup : E → Set V) (h : E → A) (hh : ∀ e, h e ∈ ls.L (sup e))
    (mono : ∀ S T, S ⊆ T → ls.L S ≤ ls.L T)
    (mulc : ∀ S T x y, x ∈ ls.L S → y ∈ ls.L T → x * y ∈ ls.L (S ∪ T))
    (hN : ∀ S e, e ∈ cells → ¬ Disjoint (sup e) S → sup e ∪ S ⊆ ls.N S)
    (S : Set V) (x : A) (hx : x ∈ ls.L S) :
    adH (∑ e ∈ cells, h e) x ∈ ls.L (ls.N S) := by
  unfold adH
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  by_cases hd : Disjoint (sup e) S
  · rw [ls.comm _ _ _ _ hd (hh e) hx, sub_self]
    exact Submodule.zero_mem _
  · have hsub := hN S e he hd
    have h1 : h e * x ∈ ls.L (ls.N S) := mono _ _ hsub (mulc _ _ _ _ (hh e) hx)
    have h2 : x * h e ∈ ls.L (ls.N S) := by
      have := mulc _ _ _ _ hx (hh e)
      rw [Set.union_comm] at this
      exact mono _ _ hsub this
    exact Submodule.sub_mem _ h1 h2

end Locality

end QEG.N.Gravity
