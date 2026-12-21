import QEG.PaperI.PrimitiveBlock
open QEG.PaperI Polynomial

/-- `PrimitiveUnmarked` for `genGrading` is literally `natDegree = 1`. -/
theorem primUnmarked_iff (hODE : Cited.ConstantCoefficientDimension) (Φ : PoleContent.Sym) :
    (PoleContent.genGrading hODE).PrimitiveUnmarked Φ ↔ Φ.1.natDegree = 1 := by
  constructor
  · intro h; exact (PoleContent.minimal_spectral_closure_general hODE h).1
  · intro h
    refine ⟨(PoleContent.gen_closed_iff hODE _).2 (by simp [PoleContent.genGrading, h]), ?_, ?_⟩
    · show 0 < Φ.1.natDegree; omega
    · intro j hj hj2; exfalso; change j < Φ.1.natDegree at hj2; omega

#print axioms PrimitiveRealization.degree_two
#print axioms FlatRealization.tensor_pole_model'
#print axioms FlatRealization.tensor_pole_density
#print axioms AnalyticRealization.tensor_pole_analytic
#print axioms ScaledRealization.D_scale
#print axioms universal_green_tail_EL
#print axioms primUnmarked_iff
