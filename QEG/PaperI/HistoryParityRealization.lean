module

public import QEG.PaperI.PrimitiveBlock

/-!
# Paper I, Lemma «History parity and the one-pole normal form», on the realization

`history_parity` (Bridge) derives the parity of a label-free construction from the reflection
along `ds`. Here the same reflection is applied to the symbol of the realization:

* `dsRefl`: the reflection along the covector `ds`, `B = 1 − (2/a)(G⁻¹ds) dsᵀ`, `a = G⁻¹(ds, ds)`;
  `dsRefl_iso`: it is a `G`-isometry and an involution; `dsRefl_covector`: `Bᵀ(ω ds + ξ) = −ω ds + ξ`
  for `ξ ⊥_G ds`.
* `AnalyticRealization.history_parity_symbol`: the symbol at `ω ds + ξ` is conjugate, by the tensor
  action `P` of the reflection (`P² = 1`), to the symbol at `−ω ds + ξ` (stage-wise naturality,
  `D_iso_invariant`); hence the reduced scalar symbol `det K` is even in the history frequency.
-/

@[expose] public section

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann

namespace QEG.PaperI

variable {n : ℕ}

local notation "W" n => EuclideanSpace ℝ (Idx n)

theorem refl_expand {m : Type*} [Fintype m] [DecidableEq m] (G N Nt : Matrix m m ℝ) (c : ℝ) :
    (1 - c • Nt) * G * (1 - c • N) = G - c • (Nt * G) - c • (G * N) + (c * c) • (Nt * G * N) ∧
    (1 - c • N) * (1 - c • N) = 1 - (2 * c) • N + (c * c) • (N * N) := by
  constructor
  · simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.mul_assoc]
    module
  · simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
    module

/-- The reflection along the covector `ds` for the comparison `G`. -/
noncomputable def dsRefl (G : Matrix (Idx n) (Idx n) ℝ) (ds : Idx n → ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  1 - (2 / (ds ⬝ᵥ (G⁻¹ *ᵥ ds))) • vecMulVec (G⁻¹ *ᵥ ds) ds

/-- **The reflection along `ds` is a `G`-isometry and an involution.** -/
theorem dsRefl_iso (G : Matrix (Idx n) (Idx n) ℝ) (hGs : Gᵀ = G) (hGu : IsUnit G.det)
    (ds : Idx n → ℝ) (ha : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) :
    (dsRefl G ds)ᵀ * G * dsRefl G ds = G ∧ dsRefl G ds * dsRefl G ds = 1 := by
  set a := ds ⬝ᵥ (G⁻¹ *ᵥ ds)
  have hGG : G * G⁻¹ = 1 := mul_nonsing_inv _ hGu
  set v := G⁻¹ *ᵥ ds with hv
  have hGv : G *ᵥ v = ds := by rw [hv, mulVec_mulVec, hGG, one_mulVec]
  have hvG : v ᵥ* G = ds := by rw [← mulVec_transpose, hGs, hGv]
  have hdv : ds ⬝ᵥ v = a := rfl
  set N := vecMulVec v ds
  have hNt : Nᵀ = vecMulVec ds v := transpose_vecMulVec _ _
  have hGN : G * N = vecMulVec ds ds := by rw [mul_vecMulVec, hGv]
  have hNG : Nᵀ * G = vecMulVec ds ds := by rw [hNt, vecMulVec_mul, hvG]
  have hsm : ∀ (x y : Idx n → ℝ) (c : ℝ), vecMulVec x (c • y) = c • vecMulVec x y := by
    intro x y c; ext i j; simp [vecMulVec_apply]; ring
  have hNGN : Nᵀ * G * N = a • vecMulVec ds ds := by
    rw [hNG, vecMulVec_mul_vecMulVec, hdv, hsm]
  have hNN : N * N = a • N := by rw [vecMulVec_mul_vecMulVec, hdv, hsm]
  have hc : (2 / a) * (2 / a) * a = 2 * (2 / a) := by field_simp
  have hB : dsRefl G ds = 1 - (2 / a) • N := rfl
  have hBt : (dsRefl G ds)ᵀ = 1 - (2 / a) • Nᵀ := by
    rw [hB, transpose_sub, transpose_one, transpose_smul]
  obtain ⟨e1, e2⟩ := refl_expand G N Nᵀ (2 / a)
  constructor
  · rw [hBt, hB, e1, hNGN, hNG, hGN, smul_smul, hc]; module
  · rw [hB, e2, hNN, smul_smul, hc]; module

/-- **The reflection reverses the history frequency**: `Bᵀ(ω ds + ξ) = −ω ds + ξ` for
`G⁻¹(ξ, ds) = 0`. -/
theorem dsRefl_covector (G : Matrix (Idx n) (Idx n) ℝ) (ds ξ : Idx n → ℝ)
    (ha : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hξ : ξ ⬝ᵥ (G⁻¹ *ᵥ ds) = 0) (ω : ℝ) :
    (dsRefl G ds)ᵀ *ᵥ (ω • ds + ξ) = (-ω) • ds + ξ := by
  have hy : (G⁻¹ *ᵥ ds) ⬝ᵥ (ω • ds + ξ) = ω * (ds ⬝ᵥ (G⁻¹ *ᵥ ds)) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_comm _ ds, dotProduct_comm _ ξ, hξ, smul_eq_mul,
      add_zero]
  simp only [dsRefl, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec, sub_mulVec,
    one_mulVec, smul_mulVec, vecMulVec_mulVec, hy]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  field_simp
  ring

namespace AnalyticRealization

variable {M : CarrierModel} (R : AnalyticRealization M n)

/-- **Lemma «History parity», on the symbol of the realization.** -/
theorem history_parity_symbol (hU : Cited.SymbolUnique (W n)) (ds ξ : Idx n → ℝ)
    (ha : ds ⬝ᵥ (R.G⁻¹ *ᵥ ds) ≠ 0) (hξ : ξ ⬝ᵥ (R.G⁻¹ *ᵥ ds) = 0) (ω : ℝ) :
    let P := Pt (dsRefl R.G ds)
    P * P = 1 ∧
      R.K (WithLp.toLp 2 (ω • ds + ξ)) = Pᴴ * R.K (WithLp.toLp 2 ((-ω) • ds + ξ)) * P ∧
      (R.K (WithLp.toLp 2 (ω • ds + ξ))).det = (R.K (WithLp.toLp 2 ((-ω) • ds + ξ))).det := by
  intro P
  set B := dsRefl R.G ds
  obtain ⟨hiso, hinvol⟩ := dsRefl_iso R.G R.G_symm R.G_unit ds ha
  have hPP : P * P = 1 := by rw [← Block.Pt_mul, hinvol, Block.Pt_one]
  have hdet : |B.det| = 1 := by
    have h := congrArg Matrix.det hinvol
    rw [det_mul, det_one] at h
    have : B.det = 1 ∨ B.det = -1 := mul_self_eq_one_iff.mp h
    rcases this with h1 | h1 <;> simp [h1]
  have hinv := fun h (hh : h ∈ Test (W n) _) g (hg : g ∈ Test (W n) _) =>
    cplx_pull_invariant R.D (Pt B) (Pt_real _) B
      (fun h' hh' g' hg' => R.D_iso_invariant B hiso h' g' hh' hg') hh hg
  have e := symbol_linear hU (cplx R.D) R.K R.K_symbol R.K_cont R.K_bound (Pt B) B B hinvol hdet
    hinv (WithLp.toLp 2 (ω • ds + ξ))
  have hl : lin Bᵀ (WithLp.toLp 2 (ω • ds + ξ)) = WithLp.toLp 2 ((-ω) • ds + ξ) := by
    have := lin_toLp Bᵀ (ω • ds + ξ)
    rw [dsRefl_covector R.G ds ξ ha hξ ω] at this
    ext i
    simpa using congrFun this i
  rw [hl] at e
  refine ⟨hPP, e, ?_⟩
  rw [e, det_mul, det_mul, det_conjTranspose]
  have hd : P.det * P.det = 1 := by rw [← det_mul, hPP, det_one]
  rcases mul_self_eq_one_iff.mp hd with h1 | h1 <;> rw [h1] <;> simp

end AnalyticRealization

end QEG.PaperI
