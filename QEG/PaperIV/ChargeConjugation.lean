module

public import QEG.Cited.AbelianHiggs

/-!
# Paper IV, Corollary 4.29: charge conjugation

`classes_exchanged`: `C : (Φ, a) ↦ (Φ̄, −a)` is an involution preserving the energy density, smoothness
and finite energy, sends flux `2πn` to `−2πn` and Bogomolny (`+`) solutions to (`−`) solutions; for
`n ≠ 0` the two flux classes are distinct.
-/

@[expose] public section

namespace QEG.PaperIV.ChargeConjugation

open QEG.Cited

/-- **Charge conjugation** (Cor 4.29). -/
theorem classes_exchanged (F : AHField) (lam : ℝ) (n : ℤ) :
    F.conj.conj = F ∧ (∀ x, F.conj.density lam x = F.density lam x) ∧
      F.conj.energy lam = F.energy lam ∧ (F.conj.FiniteEnergy ↔ F.FiniteEnergy) ∧
      F.conj.flux = -F.flux ∧ (F.FluxQuantized n → F.conj.FluxQuantized (-n)) ∧
      (F.conj.BogomolnyPlus ↔ F.BogomolnyMinus) ∧ (n ≠ 0 → n ≠ -n) :=
  ⟨F.conj_conj, F.conj_density lam, F.conj_energy lam, F.conj_finiteEnergy, F.conj_flux,
    F.conj_fluxQuantized, F.conj_bogomolny, fun h h' => h (by omega)⟩

/-- `C` maps the flux-`n` class onto the flux-`(−n)` class (surjectivity through `C² = id`). -/
theorem onto_class (G : AHField) {n : ℤ} (hG : G.FluxQuantized (-n)) :
    ∃ F : AHField, F.FluxQuantized n ∧ F.conj = G := by
  refine ⟨G.conj, ?_, G.conj_conj⟩
  have := G.conj_fluxQuantized hG; simpa using this

end QEG.PaperIV.ChargeConjugation
