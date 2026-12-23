module

public import QEG.PaperI.FlatRealization

/-!
# Paper I: the symbol of a reciprocal Hessian is Hermitian

The sesquilinear extension of a symmetric real form satisfies `conj (D g h) = D h g`, so its
symbol satisfies `𝕂ᴴ = 𝕂` (uniqueness of the symbol); a real symbol is then symmetric. Applied to
the Hessian of a flat realization (symmetric by the reciprocity of the response) this removes the
symmetry input of the tensor pole (`tensor_pole_model'`).
-/

@[expose] public section
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral
namespace QEG.PaperI
variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

theorem pair_conj {m : ℕ} (a b : Fin m → ℂ) : conj (pair a b) = pair b a := by
  unfold pair; simp only [map_sum, map_mul, Complex.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem formOf_conj {m : ℕ} (K : (W n) → Matrix (Fin m) (Fin m) ℂ) (h g : (W n) → Fin m → ℂ) :
    conj (formOf K g h) = formOf (fun k => (K k)ᴴ) h g := by
  unfold formOf
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only
  rw [pair_conj, pair_mulVec]

theorem cplx_conj_of_symm {m : ℕ} (D : ((W n) → Fin m → ℂ) → ((W n) → Fin m → ℂ) → ℝ)
    (hD : ∀ h g, D h g = D g h) (h g : (W n) → Fin m → ℂ) : conj (cplx D g h) = cplx D h g := by
  unfold cplx
  rw [hD (Rf g) (Rf h), hD (If g) (If h), hD (Rf g) (If h), hD (If g) (Rf h)]
  apply Complex.ext <;> simp <;> ring

/-- The form of `k ↦ 𝕂(k)ᴴ` converges when that of `𝕂` does: its integrand is the conjugate of that of
`𝕂` with the fields exchanged. -/
theorem integrable_starRing {f : (W n) → ℂ} (hf : Integrable f) : Integrable (fun k => (starRingEnd ℂ) (f k)) :=
  (Complex.conjCLE.toContinuousLinearMap).integrable_comp hf

theorem tame_conjTranspose {m : ℕ} {K : (W n) → Matrix (Fin m) (Fin m) ℂ} (hK : Tame K) :
    Tame fun k => (K k)ᴴ := by
  intro h hh g hg
  have e : (fun k => pair (𝓕 h k) ((K k)ᴴ *ᵥ 𝓕 g k)) = fun k => conj (pair (𝓕 g k) (K k *ᵥ 𝓕 h k)) := by
    funext k; rw [pair_conj, pair_mulVec]
  rw [e]; exact integrable_starRing (hK g hg h hh)

/-- **A symmetric real form has a Hermitian symbol.** -/
theorem symbol_hermitian (hU : Cited.SymbolUnique (W n)) {m : ℕ}
    (D : ((W n) → Fin m → ℂ) → ((W n) → Fin m → ℂ) → ℝ) (hD : ∀ h g, D h g = D g h)
    (K : (W n) → Matrix (Fin m) (Fin m) ℂ) (hK : HasSymbol (cplx D) K) (hKc : Continuous K)
    (hKb : Tame K) (k : W n) : (K k)ᴴ = K k := by
  have e : (fun k => (K k)ᴴ) = K := by
    refine hU m m _ K (hKc.matrix_conjTranspose) hKc (tame_conjTranspose hKb) hKb
      fun h hh g hg => ?_
    rw [← formOf_conj, ← hK g hg h hh, cplx_conj_of_symm D hD, hK h hh g hg]
  exact congrFun e k

theorem K_symm_of_hermitian (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hH : ∀ y, (Kc K y)ᴴ = Kc K y) (k : Idx n → ℝ) : (K k)ᵀ = K k := by
  ext p q
  have e := congrFun (congrFun (hH (WithLp.toLp 2 k)) (eP p)) (eP q)
  simp only [Kc, Matrix.conjTranspose_apply, Equiv.symm_apply_apply, Complex.star_def,
    Complex.conj_ofReal] at e
  simp only [Matrix.transpose_apply]
  exact_mod_cast e

namespace FlatRealization

variable {M : CarrierModel} (R : FlatRealization M n)

/-- The Hessian form of the realization is symmetric (reciprocity of the response). -/
theorem D_symm (h g : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) : R.D h g = R.D g h :=
  M.reciprocal_response.2.2 R.Gbar R.Gbar_reg R.E' R.resp_diff _ _

/-- **Theorem «Carrier-determined primitive tensor pole», from the model, with the symmetry of the
symbol derived.** -/
theorem tensor_pole_model' (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n))
    (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (hK : HasSymbol (cplx R.D) (Kc K)) (hKc : Continuous (Kc K)) (hKb : Tame (Kc K)) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H :=
  R.tensor_pole_model hFFT hU c K hQ
    (K_symm_of_hermitian K fun y => symbol_hermitian hU R.D R.D_symm (Kc K) hK hKc hKb y) hK hKc hKb

end FlatRealization

end QEG.PaperI
