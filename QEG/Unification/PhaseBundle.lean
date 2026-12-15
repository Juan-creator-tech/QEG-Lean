module

public import Mathlib

@[expose] public section

/-!
# Gravity and electromagnetism: the phase frame is a torsor, its transitions a cocycle

* `no_recorded_origin`: on a torsor of a nontrivial group no origin is fixed by every
  relabelling; an origin of the phase is a selector that no record fixes.
* `transition_self`, `transition_symm`, `transition_cocycle`: the differences of regional
  choices of origin form a Čech cocycle, the transition data of a principal bundle.
-/

namespace QEG.Unification

/-- No point of a torsor is fixed by a nonzero element of the group. -/
theorem no_recorded_origin {G P : Type*} [AddGroup G] [AddTorsor G P]
    {g : G} (hg : g ≠ 0) (o : P) : g +ᵥ o ≠ o := by
  intro h
  apply hg
  have := vadd_vsub g o
  rw [h, vsub_self] at this
  exact this.symm

/-- Transition of regional origins: `σ j x - σ i x`. -/
def transition {X ι G P : Type*} [AddGroup G] [AddTorsor G P] (σ : ι → X → P)
    (i j : ι) (x : X) : G := σ j x -ᵥ σ i x

theorem transition_self {X ι G P : Type*} [AddGroup G] [AddTorsor G P] (σ : ι → X → P)
    (i : ι) (x : X) : transition (G := G) σ i i x = 0 := by
  simp [transition]

theorem transition_cocycle {X ι G P : Type*} [AddGroup G] [AddTorsor G P] (σ : ι → X → P)
    (i j k : ι) (x : X) :
    transition (G := G) σ j k x + transition σ i j x = transition σ i k x := by
  simp [transition, vsub_add_vsub_cancel]

theorem transition_symm {X ι G P : Type*} [AddGroup G] [AddTorsor G P] (σ : ι → X → P)
    (i j : ι) (x : X) : transition (G := G) σ j i x = -transition σ i j x := by
  simp [transition, neg_vsub_eq_vsub_rev]

end QEG.Unification
