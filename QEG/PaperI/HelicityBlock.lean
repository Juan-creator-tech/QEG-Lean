module

public import QEG.PaperI.PaperIMaster
public import QEG.PaperI.DilationCovariance
public import QEG.PaperI.CensusSpaces

/-!
# Paper I: the field block of the joint realization and its vacuum

With two transverse directions (master theorem 6), the TT block is the plane spanned by
`e₁ = diag(1, −1)` and `e₂ = offdiag(1, 1)`. A generator that commutes with `SO(2)` and squares to
`−ω²` is `e₁ ↦ β e₂`, `e₂ ↦ −β e₁` with `β² = ω²` (`helicity_generator`): in the trace-orthonormal
frame of the block its matrix is `!![0, −β; β, 0]`, skew and invertible. The represented state of
this field block is the Fock vacuum (`JointRealization.field_block_vacuum`).
-/

@[expose] public section

open scoped FourierTransform RealInnerProductSpace
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral

namespace QEG.PaperI

/-- The rotation with `cos θ = 3/5`, `sin θ = 4/5`. -/
noncomputable def rot34 : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]

theorem rot34_mem : rot34 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot34, Matrix.mul_apply, Fin.sum_univ_two, ] <;> norm_num
  · simp [rot34, Matrix.det_fin_two]; norm_num

theorem tt2_coords (h : Matrix (Fin 2) (Fin 2) ℝ) (hs : hᵀ = h) (ht : h.trace = 0) :
    h = h 0 0 • !![(1 : ℝ), 0; 0, -1] + h 0 1 • !![(0 : ℝ), 1; 1, 0] := by
  have h10 : h 1 0 = h 0 1 := by
    have := congrFun (congrFun hs 0) 1; simpa [transpose_apply] using this
  have h11 : h 1 1 = -h 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two] at ht; linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]

/-- **The helicity generator.** A linear map of the TT block of two transverse directions that
commutes with `SO(2)` and squares to `−ω²` (`ω ≠ 0`) rotates the block: `e₁ ↦ β e₂`,
`e₂ ↦ −β e₁`, `β² = ω²`. -/
theorem helicity_generator (T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hpres : ∀ h : Matrix (Fin 2) (Fin 2) ℝ, hᵀ = h → h.trace = 0 → (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ h : Matrix (Fin 2) (Fin 2) ℝ,
      hᵀ = h → h.trace = 0 → T (Q * h * Qᵀ) = Q * T h * Qᵀ)
    (ω : ℝ) (hω : ω ≠ 0)
    (hsq : ∀ h : Matrix (Fin 2) (Fin 2) ℝ, hᵀ = h → h.trace = 0 → T (T h) = -(ω ^ 2) • h) :
    ∃ β : ℝ, β ^ 2 = ω ^ 2 ∧ T !![1, 0; 0, -1] = β • !![0, 1; 1, 0] ∧
      T !![0, 1; 1, 0] = (-β) • !![1, 0; 0, -1] := by
  set e1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  set e2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have he1s : e1ᵀ = e1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e1]
  have he1t : e1.trace = 0 := by simp [e1, Matrix.trace, Fin.sum_univ_two]
  have he2s : e2ᵀ = e2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e2]
  have he2t : e2.trace = 0 := by simp [e2, Matrix.trace, Fin.sum_univ_two]
  obtain ⟨hs1, ht1⟩ := hpres e1 he1s he1t
  obtain ⟨hs2, ht2⟩ := hpres e2 he2s he2t
  set α := T e1 0 0
  set β := T e1 0 1
  set γ := T e2 0 0
  set δ := T e2 0 1
  have c1 : T e1 = α • e1 + β • e2 := tt2_coords _ hs1 ht1
  have c2 : T e2 = γ • e1 + δ • e2 := tt2_coords _ hs2 ht2
  -- conjugation by `rot34` acts on the block by the double angle
  have r1 : rot34 * e1 * rot34ᵀ = (-(7 / 25) : ℝ) • e1 + (24 / 25 : ℝ) • e2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot34, e1, e2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have r2 : rot34 * e2 * rot34ᵀ = (-(24 / 25) : ℝ) • e1 + (-(7 / 25) : ℝ) • e2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot34, e1, e2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have k := hcomm rot34 rot34_mem e1 he1s he1t
  rw [r1, map_add, map_smul, map_smul, c1, c2] at k
  rw [show rot34 * (α • e1 + β • e2) * rot34ᵀ = α • (rot34 * e1 * rot34ᵀ) + β • (rot34 * e2 * rot34ᵀ)
    by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul], r1, r2] at k
  have k00 := congrFun (congrFun k 0) 0
  have k01 := congrFun (congrFun k 0) 1
  simp [e1, e2] at k00 k01
  have hγ : γ = -β := by linarith
  have hδ : δ = α := by linarith
  have s := hsq e1 he1s he1t
  rw [c1, map_add, map_smul, map_smul, c1, c2, hγ, hδ] at s
  have s00 := congrFun (congrFun s 0) 0
  have s01 := congrFun (congrFun s 0) 1
  simp [e1, e2] at s00 s01
  have hα : α = 0 := by
    rcases mul_eq_zero.mp (show α * β = 0 by linarith) with h | h
    · exact h
    · exfalso; rw [h] at s00
      nlinarith [sq_nonneg α, sq_pos_of_ne_zero hω]
  refine ⟨β, by rw [hα] at s00; nlinarith, ?_, ?_⟩
  · rw [c1, hα, zero_smul, zero_add]
  · rw [c2, hγ, hδ, hα, zero_smul, add_zero]

namespace JointRealization

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- **The field block of the joint realization is a helicity plane, and its represented state is
the Fock vacuum.** With `D = 4`, the return generator of the TT block has, in the
trace-orthonormal frame `(e₁, e₂)`, the matrix `B = !![0, −β; β, 0]` with `β² = ω² = −c/a`
(skew and invertible), and every represented state of the block (`FieldFock.FieldState B ħ`) is
the Fock vacuum. -/
theorem field_block_vacuum (R : JointRealization hODE M n) (hSF : Cited.SchurFrobenius)
    (hSO : Cited.SOConnected) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (hQF : FieldFock.Cited.QuasiFreeCriterion) :
    ∃ β : ℝ, β ^ 2 = -(R.toPrimitiveRealization.Gb R.ξ₀ R.ξ₀ /
        R.toPrimitiveRealization.Gb R.ds R.ds) ∧ β ≠ 0 ∧
      ∀ ħ : ℝ, 0 < ħ → ∀ ω : FieldFock.FieldState M (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ) ħ,
        ω.ℓ = 0 ∧ ω.T = 1 := by
  obtain ⟨hn, -⟩ := R.dimension_four hSF hSO hFFT hU
  obtain ⟨w, hw0, hw2, hsq⟩ := R.tt_gen_sq hSF hSO hFFT hU
  subst hn
  obtain ⟨β, hβ, -, -⟩ := helicity_generator (R.tt.Ag : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] _)
    (fun h hs ht => let t := R.tt.Apres h ⟨hs, ht⟩; ⟨t.1, t.2⟩) (R.tt_gen_comm hSO) w hw0 hsq
  have hβ0 : β ≠ 0 := by
    intro h0; rw [h0] at hβ; exact hw0 (by nlinarith [sq_nonneg w])
  refine ⟨β, hβ.trans hw2, hβ0, fun ħ hħ ω => ?_⟩
  have hB : (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, -β; β, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hu : IsUnit (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simpa using (mul_self_ne_zero.2 hβ0).isUnit
  obtain ⟨hl, -, hT⟩ := ω.is_vacuum hQF hB hu hħ
  exact ⟨hl, hT⟩

end JointRealization

/-- **Paper I, master theorem, with the field block.** The conclusions of `paperI_master`, the
exchange of the two sheets by history reversal, and the Fock vacuum of the represented state of
the TT field block, whose generator has `β² = −c(ξ₀)/a`. -/
theorem paperI_master_full {n : ℕ} (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (R : JointRealization hODE M n) (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (hQF : FieldFock.Cited.QuasiFreeCriterion) :
    n + 2 = 4 ∧
    (∀ ξ, R.toPrimitiveRealization.Gb R.ds ξ = 0 → ξ ≠ 0 →
      ∃ ω₀ : ℝ, 0 < ω₀ ∧
        (∀ ω : ℝ, R.toPrimitiveRealization.Gb (ω • R.ds + ξ) (ω • R.ds + ξ) = 0 ↔
          ω = ω₀ ∨ ω = -ω₀)) ∧
    ∃ β : ℝ, β ^ 2 = -(R.toPrimitiveRealization.Gb R.ξ₀ R.ξ₀ /
        R.toPrimitiveRealization.Gb R.ds R.ds) ∧ β ≠ 0 ∧
      ∀ ħ : ℝ, 0 < ħ → ∀ ω : FieldFock.FieldState M (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ) ħ,
        ω.ℓ = 0 ∧ ω.T = 1 := by
  refine ⟨(paperI_master hODE M R hSF hSO hFFT hU).2.2.2.2, fun ξ hξ hξ0 => ?_, ?_⟩
  · obtain ⟨ω₀, h0, h1, -⟩ := R.toHistoryRealization.sheets_exchanged hSF hFFT hU ξ hξ hξ0
    exact ⟨ω₀, h0, h1⟩
  · exact R.field_block_vacuum hSF hSO hFFT hU hQF

/-- **Supplement, Corollary «Three-dimensional carrier census», on the joint realization.** The
TT block of the joint realization (traceless symmetric tensors of its transverse directions) has
dimension `2`, the carrier tensors `Sym²` of the `D = n + 2 = 4` directions dimension `10`, and the
complement of the pole block in them dimension `8`. -/
theorem JointRealization.census {n : ℕ} {hODE : Cited.ConstantCoefficientDimension}
    {M : CarrierModel} (R : JointRealization hODE M n) (hSF : Cited.SchurFrobenius)
    (hSO : Cited.SOConnected) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    Module.finrank ℝ (Census.symM0 n) = 2 ∧ Module.finrank ℝ (Census.symM (n + 2)) = 10 ∧
      Module.finrank ℝ (Census.symM (n + 2)) - Module.finrank ℝ (Census.symM0 n) = 8 := by
  obtain ⟨hn, -⟩ := R.dimension_four hSF hSO hFFT hU
  subst hn
  obtain ⟨h1, h2⟩ := Census.census_TT
  exact ⟨h1, Census.census_three_finrank.1, h2⟩

/-- **Theorem «Newton–Hooke normal form», positive ratio on the realization.** The one-pole law of
the TT block, `m q̈ + k q = 0`, has `k/m = ω² = −c/a > 0`. -/
theorem JointRealization.stiffness_ratio_pos {n : ℕ} {hODE : Cited.ConstantCoefficientDimension}
    {M : CarrierModel} (R : JointRealization hODE M n) (hSF : Cited.SchurFrobenius)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    0 < -(R.toPrimitiveRealization.Gb R.ξ₀ R.ξ₀ / R.toPrimitiveRealization.Gb R.ds R.ds) := by
  refine neg_pos.mpr ((R.toHistoryRealization.lorentzian hSF hFFT hU).1 R.ξ₀ R.ξ₀_perp fun h0 => ?_)
  apply R.ξ₀_nc; rw [h0]; simp

end QEG.PaperI
