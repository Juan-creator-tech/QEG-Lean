module

public import QEG.PaperI.Model

/-!
# Paper I, Lemma «Configuration space, relabelling action and response type», (ii)

`relabelling_congruent`: a relabelling of an unmarked region is an isomorphism of the complete
data of the two presentations, so `φ*G ∼_prim G`; at the unmarked stage every relabelling is one
(`unmarked_relabelling_congruent`). In the model the relabellings act on configurations by the
continuous linear pullbacks `relab` (`model_relabelling_congruent`). The coordinate form of the
generated variation, `ℒ_ξ G = 2∇_{(μ}ξ_{ν)}`, is `lie_derivative_metric` (Geometry).
-/

@[expose] public section

namespace QEG.PaperI

open QEG

/-- **`φ*G ∼_prim G`** for every relabelling fixing the complete data of the stage. -/
theorem relabelling_congruent (C : Carrier) {n : ℕ} (g : C.G) (hg : g ∈ C.Aut n) (G : C.Pres) :
    Congruent (C.stage n) G (g • G) :=
  ⟨g, hg, rfl⟩

/-- **At the unmarked stage every relabelling is a primitive congruence** (clause (a): nothing is
recorded, so every relabelling fixes the complete data). -/
theorem unmarked_relabelling_congruent (C : Carrier) (g : C.G) (G : C.Pres) :
    Congruent (C.stage 0) G (g • G) :=
  relabelling_congruent C g (by rw [C.aut_zero]; trivial) G

/-- In the model the relabellings act on configurations by the pullbacks `relab`. -/
theorem model_relabelling_congruent (M : CarrierModel) (g : M.G) (G : M.Pres) :
    Congruent (M.stage 0) G (M.relab g G) := by
  rw [← M.relab_smul]
  exact unmarked_relabelling_congruent M.toCarrier g G

end QEG.PaperI
