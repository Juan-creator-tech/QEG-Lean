module

public import QEG.Generation

@[expose] public section

/-!
# Paper I, Proposition 3.3: the static reflexive return `DΦ = I_L` is derived

A recorded datum `v ∈ L` is prepared by a bare preparation `Φ` and read back by a bare port
`D`. The two operations act on the one bearer, so `DΦ : L → L` is a return of the recorded
datum.

* Recorded data are physical: every automorphism of the complete data fixes them
  (`hrec`).
* Bareness: a composite of two bare operations generates no new observable, so every
  invariant observable takes the same value on `DΦ v` and on `v` (`hbare`).

`static_return`: these two clauses force `DΦ = id`. The deviation `δ(v) = DΦ v - v` either
changes an observable (excluded by bareness) or changes none, and then, the identity of `L`
being itself an invariant observable, the two readings are equal.
-/

namespace QEG

variable {G : Type*} [Group G] {L : Type*} [MulAction G L]

/-- On recorded data the identity is an invariant observable. -/
theorem id_invariant_of_recorded (S : Stage G) (hrec : ∀ v : L, Physical S v) :
    InvariantFun S (id : L → L) :=
  fun g hg v => hrec v g hg

/-- **Static reflexive return.** -/
theorem static_return (S : Stage G) (DΦ : L → L) (hrec : ∀ v : L, Physical S v)
    (hbare : ∀ v (O : L → L), InvariantFun S O → O (DΦ v) = O v) : DΦ = id :=
  funext fun v => hbare v id (id_invariant_of_recorded S hrec)

/-- **Static reflexive return, congruence form.** If, before the return, nothing in the
complete data distinguishes the reading `DΦ v` from `v`, then `DΦ v = v`. -/
theorem static_return_congruent (S : Stage G) (DΦ : L → L) (hrec : ∀ v : L, Physical S v)
    (hbare : ∀ v, Congruent S (DΦ v) v) : DΦ = id :=
  funext fun v => invariant_congruent S (id_invariant_of_recorded S hrec) (hbare v)

/-- **Linear form:** `D ∘ Φ = I_L` on a recorded scalar port. -/
theorem static_return_linear {H : Type*} [AddCommGroup H] [Module ℝ H] {L' : Type*}
    [AddCommGroup L'] [Module ℝ L'] [MulAction G L'] (S : Stage G)
    (D : H →ₗ[ℝ] L') (Φ : L' →ₗ[ℝ] H) (hrec : ∀ v : L', Physical S v)
    (hbare : ∀ v, Congruent S (D (Φ v)) v) : D ∘ₗ Φ = LinearMap.id :=
  LinearMap.ext fun v => congrFun (static_return_congruent S (fun w => D (Φ w)) hrec hbare) v

end QEG
