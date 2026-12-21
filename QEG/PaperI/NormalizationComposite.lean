module

public import QEG.PaperI.Normalization
public import QEG.PaperI.SpectralRealizations
public import QEG.PaperI.Locality

/-!
# Paper I, Lemma «Single-carrier kinetic and source normalization», composed

* `bare_source_scalar_irreducible`: the bare source of a retained block is a recorded endomorphism
  symmetric for the block comparison and commuting with the automorphisms of the block; on an
  irreducible block it is a scalar (Schur, `SpecReal.symmetric_commutant_scalar`). This replaces the
  decomposition hypothesis of `bare_source_scalar`.
* `self_calibration_from_bareness`: the prepared state of a datum read on its own block is
  `ĥ⁻¹(c g) v`; the static reflexive identity, derived from bareness
  (`static_return_from_bareness`), gives `ĥ⁻¹(c g) = 1`, hence `ĥ = c g`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

/-- **The bare source of an irreducible block is scalar.** -/
theorem bare_source_scalar_irreducible {n : ℕ} [NeZero n] {G : Type*}
    (ρ : G → Matrix (Fin n) (Fin n) ℝ)
    (hirr : ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ g, ∀ w ∈ U, (ρ g).toEuclideanLin w ∈ U) → U = ⊥ ∨ U = ⊤)
    (T : Matrix (Fin n) (Fin n) ℝ) (hsym : Tᵀ = T) (hcomm : ∀ g, ρ g * T = T * ρ g) :
    ∃ c : ℝ, T = c • 1 := by
  have hT : T.toEuclideanLin.IsSymmetric := by
    rw [isSymmetric_toEuclideanLin_iff, IsHermitian, conjTranspose_eq_transpose_of_trivial, hsym]
  have hc : ∀ g, (ρ g).toEuclideanLin ∘ₗ T.toEuclideanLin =
      T.toEuclideanLin ∘ₗ (ρ g).toEuclideanLin := by
    intro g
    rw [← toLpLin_mul_same, ← toLpLin_mul_same, hcomm g]
  obtain ⟨c, hcT⟩ := SpecReal.symmetric_commutant_scalar (fun g => (ρ g).toEuclideanLin) hirr
    T.toEuclideanLin hT hc
  refine ⟨c, toEuclideanLin.injective ?_⟩
  rw [hcT, map_smul, toLpLin_one]

/-- **Self-calibration from bareness**: the static reflexive identity, derived from bareness of
preparation and reading, applied to the prepared state `ĥ⁻¹(c g) v` of the block. -/
theorem self_calibration_from_bareness {n : ℕ} {Dst : Type*} (R : Set Dst)
    (ρ : (Fin n → ℝ) → Dst) (hρ : Function.Injective ρ) (hfresh : ∀ w, ρ w ∉ R)
    (hh g : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hhu : IsUnit hh.det)
    (hpair : ∀ v, insert (ρ ((hh⁻¹ * (c • g)) *ᵥ v)) (insert (ρ v) R) = insert (ρ v) R) :
    hh = c • g := by
  have hDΦ := static_return_from_bareness R ρ hρ hfresh (fun v => (hh⁻¹ * (c • g)) *ᵥ v) hpair
  have hread : hh⁻¹ * (c • g) = 1 := by
    ext i j
    have := congrFun hDΦ (Pi.single j 1)
    have := congrFun this i
    simp only [mulVec_single, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, MulOpposite.op_one,
      id] at this
    rw [Matrix.one_apply]
    simpa [Pi.single_apply, eq_comm] using this
  exact self_calibration hh g c hhu hread

end QEG.PaperI
