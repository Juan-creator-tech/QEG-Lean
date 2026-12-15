module

public import Mathlib

@[expose] public section

/-!
# Gravity and electromagnetism: the global phase bundle

From regional choices of phase origin over an open cover, with continuous transitions
satisfying the cocycle identities, the phase frames glue into a topological fiber bundle
over spacetime with fiber the phase group, and the group acts on it fibrewise and
compatibly with every gluing map: a principal bundle.

* `PhaseCocycle`: open cover, a chosen region at each point, continuous transitions
  `g i j` on overlaps with `g i i = 0` and `g j k + g i j = g i k`.
* `PhaseCocycle.core`: the fiber bundle core with gluing `v ↦ g i j x + v`.
* `PhaseCocycle.fiberBundle`: the resulting fiber bundle (Mathlib's `FiberBundle`).
* `PhaseCocycle.coordChange_equivariant`: the gluing maps commute with the fibrewise action
  `v ↦ v + h` of the phase group.
The algebraic identities for transitions of regional origins are
`transition_self` and `transition_cocycle` (module `PhaseBundle`).
-/

namespace QEG.Unification

open Set

/-- Transition data of the phase frame over a cover of `B` with values in the phase
group `G`. -/
structure PhaseCocycle (ι B G : Type*) [TopologicalSpace B] [AddCommGroup G]
    [TopologicalSpace G] where
  baseSet : ι → Set B
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : B → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  g : ι → ι → B → G
  g_self : ∀ i, ∀ x ∈ baseSet i, g i i x = 0
  continuousOn_g : ∀ i j, ContinuousOn (g i j) (baseSet i ∩ baseSet j)
  g_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k, g j k x + g i j x = g i k x

namespace PhaseCocycle

variable {ι B G : Type*} [TopologicalSpace B] [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] (P : PhaseCocycle ι B G)

/-- The fiber bundle core of the phase frame. -/
def core : FiberBundleCore ι B G where
  baseSet := P.baseSet
  isOpen_baseSet := P.isOpen_baseSet
  indexAt := P.indexAt
  mem_baseSet_at := P.mem_baseSet_at
  coordChange i j x v := P.g i j x + v
  coordChange_self i x hx v := by simp [P.g_self i x hx]
  continuousOn_coordChange i j := by
    apply ContinuousOn.add
    · exact (P.continuousOn_g i j).comp continuousOn_fst (fun p hp => (mem_prod.mp hp).1)
    · exact continuousOn_snd
  coordChange_comp i j k x hx v := by
    rw [← add_assoc, P.g_comp i j k x hx]

/-- The phase frames glue into a fiber bundle with fiber `G`. -/
instance fiberBundle : FiberBundle G P.core.Fiber := P.core.fiberBundle

/-- The gluing maps commute with the action of the phase group on the fibre. -/
theorem coordChange_equivariant (i j : ι) (x : B) (v h : G) :
    P.core.coordChange i j x (v + h) = P.core.coordChange i j x v + h := by
  show P.g i j x + (v + h) = P.g i j x + v + h
  rw [add_assoc]

end PhaseCocycle

end QEG.Unification
