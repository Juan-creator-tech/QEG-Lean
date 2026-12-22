module

public import Mathlib

/-!
# Paper I, Supplement Proposition «Matrix closure on an isotypic block» (real Schur algebra)

Let `V` be an irreducible representation whose commutant is `ℝ` (real Schur algebra `𝔻 = ℝ`),
occurring with multiplicity `r`: the block is `V^r = Fin r → V`.

* `isotypic_commutant`: an equivariant linear map of the block is `I_V ⊗ H` for a matrix
  `H ∈ M_r(ℝ)`: `(T v)_j = Σ_k H_{jk} v_k` (Schur on each component `π_j T ι_k`).
* `isotypic_kernel_iff`: `I_V ⊗ H` has a nonzero kernel exactly when `det H = 0` (for `V ≠ 0`): the
  physical poles of `𝕂_V(z) = I_V ⊗ H(z)` are the zeros of `det H(z)`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

variable {G V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : G → V →ₗ[ℝ] V) {r : ℕ}

/-- The action on the block `V^r`. -/
def blockAct (g : G) : (Fin r → V) →ₗ[ℝ] (Fin r → V) := LinearMap.pi fun j => ρ g ∘ₗ LinearMap.proj j

/-- `I_V ⊗ H`. -/
def tensorId (H : Matrix (Fin r) (Fin r) ℝ) : (Fin r → V) →ₗ[ℝ] (Fin r → V) :=
  LinearMap.pi fun j => ∑ k, H j k • LinearMap.proj k

/-- **The commutant of an isotypic block is `I_V ⊗ M_r(ℝ)`.** -/
theorem isotypic_commutant (hschur : ∀ S : V →ₗ[ℝ] V, (∀ g, ρ g ∘ₗ S = S ∘ₗ ρ g) →
      ∃ c : ℝ, S = c • LinearMap.id)
    (T : (Fin r → V) →ₗ[ℝ] (Fin r → V)) (hT : ∀ g, blockAct ρ g ∘ₗ T = T ∘ₗ blockAct ρ g) :
    ∃ H : Matrix (Fin r) (Fin r) ℝ, T = tensorId H := by
  classical
  -- the components `π_j ∘ T ∘ ι_k`
  have hcomp : ∀ j k, ∃ c : ℝ, (LinearMap.proj j ∘ₗ T ∘ₗ LinearMap.single ℝ (fun _ => V) k) =
      c • LinearMap.id := by
    intro j k
    refine hschur _ fun g => ?_
    refine LinearMap.ext fun v => ?_
    have h := congrArg (fun F => F (Pi.single k v) j) (hT g)
    simp only [LinearMap.comp_apply, blockAct, LinearMap.pi_apply, LinearMap.proj_apply] at h
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    rw [h]
    have e : (LinearMap.pi fun j => ρ g ∘ₗ LinearMap.proj j) (Pi.single k v) =
        Pi.single k (ρ g v) := by
      funext i
      simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [Pi.single_apply, hik]
    rw [e]
  choose H hH using hcomp
  refine ⟨Matrix.of H, ?_⟩
  refine LinearMap.ext fun w => funext fun j => ?_
  -- decompose `w` into its components
  have hw : w = ∑ k, Pi.single k (w k) := (Finset.univ_sum_single w).symm
  conv_lhs => rw [hw]
  simp only [map_sum, Finset.sum_apply, tensorId, LinearMap.pi_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congrArg (fun F => F (w k)) (hH j k)
  simpa [LinearMap.comp_apply] using this

/-- **The poles are the zeros of `det H`.** -/
theorem isotypic_kernel_iff [Nontrivial V] (H : Matrix (Fin r) (Fin r) ℝ) :
    (∃ w : Fin r → V, w ≠ 0 ∧ tensorId (V := V) H w = 0) ↔ H.det = 0 := by
  classical
  constructor
  · rintro ⟨w, hw0, hw⟩
    by_contra hdet
    -- invert `H`
    have hu : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hu)
    apply hw0
    funext i
    have key : ∀ j, ∑ k, H j k • w k = 0 := fun j => by
      have := congrFun hw j
      simpa [tensorId] using this
    calc w i = ∑ k, (H⁻¹ * H) i k • w k := by
          simp [hinv, Matrix.one_apply, Finset.sum_ite_eq]
      _ = ∑ j, H⁻¹ i j • ∑ k, H j k • w k := by
          simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
      _ = 0 := by simp [key]
  · intro hdet
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨fun k => c k • v, fun h => hc0 ?_, ?_⟩
    · funext k
      have := congrFun h k
      simp only [Pi.zero_apply] at this
      exact (smul_eq_zero.mp this).resolve_right hv
    · funext j
      have := congrFun hc j
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [tensorId, LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_smul, Pi.zero_apply]
      rw [← Finset.sum_smul, this, zero_smul]

/-- **Schur reduction of a self-adjoint equivariant operator, for every Schur type.** On an
irreducible real orthogonal representation (whatever its commutant, `ℝ`, `ℂ` or `ℍ`), a
self-adjoint operator commuting with the representation is a real scalar: its eigenspace for any
eigenvalue (which exists, by self-adjointness) is a nonzero invariant subspace, hence everything.
This is the step «non-real generators of a complex or quaternionic commutant are skew-adjoint, so
the self-adjoint `𝕂_E(k)` is a real scalar» of Proposition «The analytic one-pole tangent is
quadratic». -/
theorem selfAdjoint_schur {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (σ : H → E →ₗ[ℝ] E)
    (hirr : ∀ W : Submodule ℝ E, (∀ g, ∀ w ∈ W, σ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (hc : ∀ g, σ g ∘ₗ A = A ∘ₗ σ g) :
    ∃ c : ℝ, A = c • LinearMap.id := by
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, Module.End.HasEigenvalue A c :=
    ⟨_, hA.hasEigenvalue_iSup_of_finiteDimensional⟩
  set W := Module.End.eigenspace A c
  have hinv : ∀ g, ∀ w ∈ W, σ g w ∈ W := by
    intro g w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have := congrArg (fun F => F w) (hc g)
    simp only [LinearMap.comp_apply] at this
    rw [← this, hw, map_smul]
  rcases hirr W hinv with h | h
  · exact absurd h hc'
  · refine ⟨c, LinearMap.ext fun v => ?_⟩
    have hv : v ∈ W := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    simp [hv]

/-- **Schur's lemma, real form: the Schur algebra is a division algebra.** On an irreducible
representation (no invariant subspace but `⊥` and `⊤`), every nonzero equivariant endomorphism is
bijective. Hence the commutant `𝔻` is a real division algebra (`ℝ`, `ℂ` or `ℍ` by Frobenius). -/
theorem schur_division (hirr : ∀ W : Submodule ℝ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (S : V →ₗ[ℝ] V) (hS : ∀ g, ρ g ∘ₗ S = S ∘ₗ ρ g) (h0 : S ≠ 0) : Function.Bijective S := by
  have hk : LinearMap.ker S = ⊥ := by
    rcases hirr (LinearMap.ker S) (fun g w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      have := congrArg (fun F => F w) (hS g)
      simp only [LinearMap.comp_apply] at this
      rw [← this, hw, map_zero]) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) h0
  have hr : LinearMap.range S = ⊤ := by
    rcases hirr (LinearMap.range S) (fun g w hw => by
      obtain ⟨u, rfl⟩ := hw
      have := congrArg (fun F => F u) (hS g)
      simp only [LinearMap.comp_apply] at this
      exact ⟨ρ g u, this.symm⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) h0
    · exact h
  exact ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩

/-- **The commutant of an isotypic block is `M_r(𝔻)`** for the Schur algebra `𝔻` of `V`, whatever
its type: an equivariant map of `V^r` has components `π_j T ι_k` in the commutant of `V`. -/
theorem isotypic_components_commute
    (T : (Fin r → V) →ₗ[ℝ] (Fin r → V)) (hT : ∀ g, blockAct ρ g ∘ₗ T = T ∘ₗ blockAct ρ g)
    (j k : Fin r) (g : G) :
    ρ g ∘ₗ (LinearMap.proj j ∘ₗ T ∘ₗ LinearMap.single ℝ (fun _ => V) k) =
      (LinearMap.proj j ∘ₗ T ∘ₗ LinearMap.single ℝ (fun _ => V) k) ∘ₗ ρ g := by
  classical
  refine LinearMap.ext fun v => ?_
  have h := congrArg (fun F => F (Pi.single k v) j) (hT g)
  simp only [LinearMap.comp_apply, blockAct, LinearMap.pi_apply, LinearMap.proj_apply] at h
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
  rw [h]
  have e : (LinearMap.pi fun j => ρ g ∘ₗ LinearMap.proj j) (Pi.single k v) =
      Pi.single k (ρ g v) := by
    funext i
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    by_cases hik : i = k
    · subst hik; simp
    · simp [Pi.single_apply, hik]
  rw [e]

/-- **The inverse of an invertible equivariant block map is equivariant**: the poles of `𝕂_V(z)`
are exactly the `z` at which `H(z)` fails to be invertible in `M_r(𝔻)`. -/
theorem equivariant_inverse {W : Type*} [AddCommGroup W] [Module ℝ W] (σ : G → W →ₗ[ℝ] W)
    (T : W ≃ₗ[ℝ] W) (hT : ∀ g, σ g ∘ₗ (T : W →ₗ[ℝ] W) = (T : W →ₗ[ℝ] W) ∘ₗ σ g) (g : G) :
    σ g ∘ₗ (T.symm : W →ₗ[ℝ] W) = (T.symm : W →ₗ[ℝ] W) ∘ₗ σ g := by
  refine LinearMap.ext fun w => ?_
  apply T.injective
  have := congrArg (fun F => F (T.symm w)) (hT g)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
  rw [← this]

/-- **An invertible matrix factor changes neither the kernel nor the pole multiplicity**:
`ker (Z H) = ker H` for invertible `Z`. -/
theorem ker_invertible_factor {W : Type*} [AddCommGroup W] [Module ℝ W] (Z : W ≃ₗ[ℝ] W)
    (H : W →ₗ[ℝ] W) : LinearMap.ker ((Z : W →ₗ[ℝ] W) ∘ₗ H) = LinearMap.ker H := by
  ext w; simp [LinearMap.mem_ker]

end QEG.PaperI
