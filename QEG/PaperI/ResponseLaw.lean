module

public import QEG.PaperI.Model

/-!
# Paper I, Lemma «Configuration space, relabelling action and response type», (iii): the unforced law

A first-order scalar response law at `G` equates the response covector `𝓔_G` with a covector `−J_G`. A part
of `J_G` determined by `G` belongs to the response and is contained in `𝓔_G`; a part not determined by `G`
is a datum that the configuration does not record, a source mark. On the unforced regime none is
recorded, so `J = 0` and the law is `𝓔 = 0` (`ResponseLaw.unforced`).
-/

@[expose] public section

namespace QEG.PaperI

/-- The two presentations of the regime without a recorded source: the law with the covector `J`, and the
law that the configuration alone determines. The recorded data are the configuration in both, so they
have one description; the quantities are the values of the source covector on the variations. -/
noncomputable def sourceWorld (Bearer : Type) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (J : C →L[ℝ] ℝ) : World where
  B := Bearer
  ι := C
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O h source := if source then J h else 0

/-- **The response law of the unforced regime** at the configuration `G`. -/
structure ResponseLaw (M : CarrierModel) (G : M.Cfg) where
  /-- The part of the source covector not determined by `G`. -/
  J : M.Cfg →L[ℝ] ℝ
  /-- A first-order scalar response law equates `𝓔_G` with `−J_G`. -/
  law : M.resp G = -J
  /-- The postulate for the source covector: no source mark is recorded. -/
  single : (sourceWorld M.Bearer J).SingleSubstrate

/-- **The unforced response law is `𝓔 = 0`.** A nonzero `J` would be a difference that no recorded datum
contains. -/
theorem ResponseLaw.unforced {M : CarrierModel} {G : M.Cfg} (L : ResponseLaw M G) : M.resp G = 0 := by
  have hJ : L.J = 0 := by
    ext h
    simpa [sourceWorld] using World.no_uncaused_difference L.single h (x := true) (y := false) rfl
  rw [L.law, hJ, neg_zero]

end QEG.PaperI
