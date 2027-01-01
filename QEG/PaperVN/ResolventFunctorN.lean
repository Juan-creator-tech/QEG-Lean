module

public import Mathlib

/-!
# Common resolvent for scale-dependent scalar gravity (Paper V, Supplement, Thm S5.4)

With a fixed constitutive pair `(A_g, B_g)`, a source restriction `𝓘_X`, a readout `𝔉_X` and a history depth `λ_X`,
`𝒢_{eff,X} = 𝔉_X R(λ_X, A_g) 𝓘_X B_g J / 𝔑_X[J]`, `R(λ, A) = (λ − A)⁻¹` (`Geff`).

* `Geff_linear`: the numerator is the composition of linear maps, one scalar response operator evaluated on `J`;
* `Geff_rescale`: a normalization homogeneous of degree one removes a common rescaling of the source;
* `resolvent_poles`: for every probe the resolvent exists exactly off the spectrum of `A_g` (`det(λ − A_g) ≠ 0`),
  where `(λ − A_g)R = R(λ − A_g) = 1`; so the poles are those of `A_g` for every `X`, and any scale dependence lies in
  `(𝓘_X, 𝔉_X, λ_X)` (`Geff_depends`).
-/

@[expose] public section

namespace QEG.PaperVN.ResolventFunctor

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The resolvent `(λ − A)⁻¹`. -/
noncomputable def R (lam : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ := (lam • (1 : Matrix n n ℝ) - A)⁻¹

/-- The effective coefficient of a probe `X = (𝓘, 𝔉, λ)`. -/
noncomputable def Geff (F : n → ℝ) (lam : ℝ) (A : Matrix n n ℝ) (I : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : (m → ℝ) → ℝ) (J : m → ℝ) : ℝ :=
  F ⬝ᵥ ((R lam A * I * B) *ᵥ J) / N J

theorem Geff_linear (F : n → ℝ) (lam : ℝ) (A I : Matrix n n ℝ) (B : Matrix n m ℝ) (J₁ J₂ : m → ℝ) (c : ℝ) :
    F ⬝ᵥ ((R lam A * I * B) *ᵥ (J₁ + c • J₂)) =
      F ⬝ᵥ ((R lam A * I * B) *ᵥ J₁) + c * F ⬝ᵥ ((R lam A * I * B) *ᵥ J₂) := by
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem Geff_rescale (F : n → ℝ) (lam : ℝ) (A I : Matrix n n ℝ) (B : Matrix n m ℝ) (N : (m → ℝ) → ℝ)
    (hN : ∀ (c : ℝ) J, N (c • J) = c * N J) {c : ℝ} (hc : c ≠ 0) (J : m → ℝ) (hJ : N J ≠ 0) :
    Geff F lam A I B N (c • J) = Geff F lam A I B N J := by
  unfold Geff
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, hN]; field_simp

theorem resolvent_poles (lam : ℝ) (A : Matrix n n ℝ) (h : (lam • (1 : Matrix n n ℝ) - A).det ≠ 0) :
    (lam • (1 : Matrix n n ℝ) - A) * R lam A = 1 ∧ R lam A * (lam • (1 : Matrix n n ℝ) - A) = 1 := by
  have hu : IsUnit (lam • (1 : Matrix n n ℝ) - A).det := isUnit_iff_ne_zero.2 h
  exact ⟨mul_nonsing_inv _ hu, nonsing_inv_mul _ hu⟩

/-- Two probes with the same `(𝓘, 𝔉, λ)` and normalization give the same coefficient: the scale dependence lies
only in the probe. -/
theorem Geff_depends (F F' : n → ℝ) (lam lam' : ℝ) (A I I' : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N N' : (m → ℝ) → ℝ) (J : m → ℝ) (hF : F = F') (hl : lam = lam') (hI : I = I') (hN : N = N') :
    Geff F lam A I B N J = Geff F' lam' A I' B N' J := by subst hF hl hI hN; rfl

end QEG.PaperVN.ResolventFunctor
