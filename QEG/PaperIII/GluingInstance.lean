module

public import Mathlib
public import QEG.PaperIII.GluingMap
public import QEG.PaperIII.ResidueChain

/-!
# Paper III: the gluing on the complex line, instantiated

`gluingMap_complex_line` (Cor. 6.5): the generic `gluing_complex_line` with its two hypotheses
discharged by the constructed gluing `gluingMap` (`gluingMap_quarter`).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII.Phase

/-- **The gluing on the complex line, instantiated**: the constructed gluing `gluingMap` gives `I/4`
on the two real lines `ξ` and `iξ` of a unit vector, hence `I/2` on the complex line
(`gluing_complex_line` with its hypotheses discharged by `gluingMap_quarter`). -/
theorem gluingMap_complex_line (ξ : W) (hξ : star ξ ⬝ᵥ ξ = 1) :
    gluingMap (proj ξ + proj (Complex.I • ξ)) = (1 / 2 : ℝ) • LinearMap.id := by
  have hi : star (Complex.I • ξ) ⬝ᵥ (Complex.I • ξ) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hξ]
    simp [Complex.ext_iff]
  exact QEG.PaperIII.gluing_complex_line gluingMap (proj ξ) (proj (Complex.I • ξ)) LinearMap.id
    (gluingMap_quarter ξ hξ) (gluingMap_quarter _ hi)

end QEG.PaperIII.Phase
