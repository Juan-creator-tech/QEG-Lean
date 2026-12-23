module

public import QEG.PaperI.FieldClauseWitness
public import QEG.PaperI.PaperIChain
public import QEG.PaperI.ChangeWitness

/-!
# Paper I: a chain from its propagating block

`chain_of_pole`: in `D = 4`, an unmarked section with the symbol of its Hessian and a primitive block, whose
comparison has inertia `(1, 3)`, extends to a complete `ChainData`: the return of the field block and the data of all
its transverse blocks exist. The carrier whose response has a propagating block, which completes the
example, is in `EHChain`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.TT Symbol FieldBlock FieldBlock.RetWitness

variable {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen}
  {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow}

/-- **The return part of the chain can always be fulfilled** on a propagating block of inertia `(1, 3)`. -/
theorem chain_of_pole {K : ChartCarrier 2} [Unique K.Bearer] (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) (S : ChartSection K)
    (hcmp : ∀ y, ∃ L : (Idx 2 → ℝ) ≃ₗ[ℝ] K.V, ∀ v, K.F (L v) = v ⬝ᵥ (S.Gf y *ᵥ v))
    (an : AnalyticData (S.toUnmarked.toFlatRealization hI hCN hGF hCF)) (pole : PoleData hODE an)
    (F Finv : Matrix (Idx 2) (Idx 2) ℝ) (hF : Finv * F = 1) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hfr : Fᵀ * pole.real.G * F = diagonal (sg s)) :
    ∃ C : ChainData hODE hI hCN hGF hCF K, C.S = S ∧ HEq C.an an ∧ HEq C.pole pole := by
  let ds : Idx 2 → ℝ := Finvᵀ *ᵥ Pi.single (.inl 0) 1
  let ξ₀ : Idx 2 → ℝ := Finvᵀ *ᵥ Pi.single (.inl 1) 1
  have hT : ∀ x, Fᵀ *ᵥ (Finvᵀ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, ← transpose_mul, hF, transpose_one, one_mulVec]
  let f : Fr pole.real.G ds :=
    { F := F, Finv := Finv, inv := hF, s := s, hs := hs, frame := hfr, d0 := 1, d0_ne := one_ne_zero
      hds := by rw [hT, one_smul] }
  haveI : Unique K.model.Bearer := inferInstanceAs (Unique K.Bearer)
  have e : ∀ x y, pole.real.Gb x y = x ⬝ᵥ (pole.real.G⁻¹ *ᵥ y) := pole.real.Gb_apply
  have hx : f.s ≠ 0 := f.s_ne
  have hx' : s ≠ 0 := hx
  have hperp : pole.real.Gb ds ξ₀ = 0 := by
    rw [e, f.dot]
    show (Fᵀ *ᵥ ds) ⬝ᵥ (diagonal (sg s) *ᵥ (Fᵀ *ᵥ ξ₀)) = 0
    rw [hT, hT]; simp [mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Pi.single_apply]
  have hnc : pole.real.Gb ξ₀ ξ₀ ≠ 0 := by
    rw [e, f.dot]
    show (Fᵀ *ᵥ ξ₀) ⬝ᵥ (diagonal (sg s) *ᵥ (Fᵀ *ᵥ ξ₀)) ≠ 0
    rw [hT]; simp [mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Pi.single_apply, sg, hx']
  have htr : Transverse pole.real.G ds ξ₀ := ⟨(e _ _).symm.trans hperp, fun h => hnc ((e _ _).trans h)⟩
  refine ⟨{ S := S, comparison := hcmp, an := an, pole := pole, ds := ds
            ds_nc := by rw [e]; exact f.hq
            field := f.ret K.Bearer
            changes := f.ret_changes K.Bearer htr
            clause := f.clause pole.real hFFT hU
            unmarked := fun _ ξ _ g A B _ => f.unmarked hODE g A B
            ξ₀ := ξ₀
            ξ₀_perp := hperp
            ξ₀_nc := hnc }, rfl, HEq.rfl, HEq.rfl⟩

end QEG.PaperI
