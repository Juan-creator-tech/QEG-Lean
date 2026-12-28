module

public import Mathlib

/-!
# Paper IV: conserved charged sectors on the cube

Theorem `thm:qegIVR0CubeGauss` (nonempty conserved charged sectors on the cube):

* `incidence`, `gauss`: the oriented vertex–edge incidence `d₀` of the cube and the Gauss operator
  `Ĝ = d₀ᵀ n̂` on electric integers;
* `boundary_boundary`: `d₁ d₀ = 0` with the face–edge incidence of `QEG.PaperV.CubeBlock`;
* `gauss_sum_zero`, `treeFlow`, `gauss_treeFlow`, `sector_nonempty_iff`: (i) the sector
  `ker(Ĝ - N)` is nonempty exactly when `N ∈ ℤ⁸` and `Σ_v N_v = 0` (a spanning-tree flow realizes
  every neutral integral charge);
* `path_norm`, `path_energy`: (iii) a unit source and sink joined by a simple path of length `ℓ`
  has trial cost `½E_*e²ℓ = 2παE_*ℓ`;
* `real_flux_zero`, `electric_shift`, `charged_bound`: (iii) a real state has zero mean flux, the
  translated neutral ground state gains exactly the electric energy `c‖m‖²`, and the variational
  principle on the charged sector gives `E_N - E₀ ≤ ½E_*e²‖m‖²`;
* `sector_gap`: (ii) with a simple ground state in `ℋ₀` (Perron–Frobenius, cited in
  `QEG.Cited.PerronFrobeniusGround`), no charged state has the vacuum energy, so `E_N > E₀`.
-/

@[expose] public section

namespace QEG.PaperIV.CubeGaussN

open Matrix

/-- Face–edge incidence `d₁` (neutral copy of the matrix of `QEG.PaperV.CubeBlock.boundary`). -/
def faceBoundary : Matrix (Fin 6) (Fin 12) ℚ :=
  !![1, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1;
     -1, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, -1;
     0, 1, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0;
     0, 0, 0, -1, 1, 0, 0, -1, 0, 0, 1, 0]


/-- Oriented vertex–edge incidence of the cube: vertex `v ∈ Fin 8` is the binary point
`(v₂, v₁, v₀)`, the twelve edges are ordered as in `faceBoundary` and oriented from
the smaller to the larger endpoint (`-1` at the tail, `+1` at the head). -/
def incidence : Matrix (Fin 12) (Fin 8) ℤ :=
  !![-1, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 1, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 1, 0, 0;
     0, 0, -1, 1, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0, 1, 0;
     0, 0, 0, -1, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, -1, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 1;
     0, 0, 0, 0, 0, 0, -1, 1]

/-- The Gauss operator on electric integers: `Ĝ = d₀ᵀ n̂`, the net electric flux into each vertex. -/
def gauss (m : Fin 12 → ℤ) : Fin 8 → ℤ := incidenceᵀ *ᵥ m

/-- **The boundary of a boundary vanishes**: `d₁ d₀ = 0` for the face–edge incidence of
`CubeBlock` and the edge–vertex incidence above. -/
theorem boundary_boundary :
    faceBoundary * incidence.map (Int.cast : ℤ → ℚ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [faceBoundary, incidence, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The total charge of any electric configuration vanishes. -/
theorem gauss_sum_zero (m : Fin 12 → ℤ) : ∑ v, gauss m v = 0 := by
  simp [gauss, incidence, mulVec, dotProduct, Fin.sum_univ_succ]; ring

/-- A spanning-tree flow realizing the charges `N`. -/
def treeFlow (N : Fin 8 → ℤ) : Fin 12 → ℤ :=
  ![N 1 + N 3 + N 7 + N 5, N 2 + N 6, N 4, N 3 + N 7, N 5, 0, N 6, N 7, 0, 0, 0, 0]

theorem gauss_treeFlow (N : Fin 8 → ℤ) (hN : ∑ v, N v = 0) : gauss (treeFlow N) = N := by
  rw [Fin.sum_univ_eight] at hN
  ext v; fin_cases v <;>
    simp [gauss, treeFlow, incidence, mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith

/-- **Nonempty charged sectors** (Thm. `thm:qegIVR0CubeGauss`(i)): the joint eigenvalues of the
link electric operators are the integer configurations `m ∈ ℤ¹²` (Fourier basis of `L²(𝕋¹²)`), so
`ker(Ĝ - N) ≠ 0` exactly when `N = d₀ᵀ m` for some `m`; and this happens if and only if `N` is
integral with `Σ_v N_v = 0`. -/
theorem sector_nonempty_iff (N : Fin 8 → ℝ) :
    (∃ m : Fin 12 → ℤ, (fun v => (gauss m v : ℝ)) = N) ↔
      ∃ k : Fin 8 → ℤ, (fun v => (k v : ℝ)) = N ∧ ∑ v, k v = 0 := by
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨gauss m, rfl, gauss_sum_zero m⟩
  · rintro ⟨k, rfl, hk⟩; exact ⟨treeFlow k, by rw [gauss_treeFlow k hk]⟩

/-- A unit source and sink joined by a simple edge path of length `ℓ`: a flow with entries in
`{-1, 0, 1}` supported on `ℓ` edges has `‖m‖² = ℓ`, so the trial bound `½E_*e²‖m‖²` of
Thm. `thm:qegIVR0CubeGauss`(iii) is `½E_*e²ℓ`, that is `2παE_*ℓ` at `e² = 4πα`. -/
theorem path_norm (m : Fin 12 → ℤ) (S : Finset (Fin 12)) (hS : ∀ e ∈ S, m e = 1 ∨ m e = -1)
    (hout : ∀ e ∉ S, m e = 0) : ∑ e, (m e : ℝ) ^ 2 = S.card := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ he => by simp [hout e he])]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases hS e he with h | h <;> simp [h]

theorem path_energy (E α ℓ : ℝ) : 1 / 2 * E * (4 * Real.pi * α) * ℓ = 2 * Real.pi * α * E * ℓ := by
  ring

end QEG.PaperIV.CubeGaussN

namespace QEG.PaperIV.CubeGaussN
open scoped InnerProductSpace ComplexConjugate

section Variational
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- A real state has zero mean electric flux (Thm. `thm:qegIVR0CubeGauss`, proof of (iii)): if the
antiunitary conjugation `J` fixes `ψ` and reverses the self-adjoint flux operator `n`, then
`⟨ψ, n ψ⟩ = 0`. -/
theorem real_flux_zero (n : 𝓗 →ₗ[ℂ] 𝓗) (J : 𝓗 → 𝓗)
    (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = conj ⟪x, y⟫_ℂ) (hnJ : ∀ x, n (J x) = -J (n x))
    (hsa : ∀ x y, ⟪n x, y⟫_ℂ = ⟪x, n y⟫_ℂ) {ψ : 𝓗} (hψ : J ψ = ψ) : ⟪ψ, n ψ⟫_ℂ = 0 := by
  have h1 : ⟪ψ, n ψ⟫_ℂ = -conj ⟪ψ, n ψ⟫_ℂ := by
    have := hJ ψ (n ψ)
    rw [hψ, ← neg_neg (J (n ψ)), ← hnJ, hψ, inner_neg_right] at this
    rw [← this]; ring
  have h2 : ⟪ψ, n ψ⟫_ℂ = conj ⟪ψ, n ψ⟫_ℂ := by
    rw [inner_conj_symm, hsa]
  have : (2 : ℂ) * ⟪ψ, n ψ⟫_ℂ = 0 := by
    calc (2 : ℂ) * ⟪ψ, n ψ⟫_ℂ = ⟪ψ, n ψ⟫_ℂ + ⟪ψ, n ψ⟫_ℂ := by ring
      _ = conj ⟪ψ, n ψ⟫_ℂ + -conj ⟪ψ, n ψ⟫_ℂ := by nth_rewrite 1 [h2]; nth_rewrite 2 [h1]; rfl
      _ = 0 := by ring
  simpa using this

/-- **Electric shift of a translated state** (Thm. `thm:qegIVR0CubeGauss`(iii)): if the isometry
`U` shifts the self-adjoint fluxes by the integer flow `m`, `n_e U = U(n_e + m_e)`, and the state has
zero mean flux, the electric energy increases by exactly `‖m‖²‖ψ‖²`. -/
theorem electric_shift {ι : Type*} [Fintype ι] (n : ι → 𝓗 →ₗ[ℂ] 𝓗) (U : 𝓗 →ₗ[ℂ] 𝓗)
    (m : ι → ℤ) (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hn : ∀ e x, n e (U x) = U (n e x + (m e : ℂ) • x))
    (hsa : ∀ e x y, ⟪n e x, y⟫_ℂ = ⟪x, n e y⟫_ℂ) (ψ : 𝓗) (h0 : ∀ e, ⟪ψ, n e ψ⟫_ℂ = 0) :
    ∑ e, ‖n e (U ψ)‖ ^ 2 = ∑ e, ‖n e ψ‖ ^ 2 + (∑ e, ((m e : ℝ)) ^ 2) * ‖ψ‖ ^ 2 := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hnorm : ∀ x, ‖U x‖ = ‖x‖ := fun x => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hU]
  rw [hn, hnorm, @norm_add_sq ℂ, inner_smul_right, hsa, h0 e, mul_zero, norm_smul]
  simp only [map_zero, mul_zero, add_zero, Complex.norm_intCast]
  rw [mul_pow, sq_abs]

/-- **Variational bound on a charged sector** (Thm. `thm:qegIVR0CubeGauss`(iii)): for
`H = c Σ n_e² + P` with a plaquette part `P` commuting with `U`, the translated neutral ground state
has energy `E₀ + c‖m‖²`; if `E_N` is a lower bound of the energy on unit states of the sector that
contains `Uψ₀`, then `E_N - E₀ ≤ c‖m‖²`. -/
theorem charged_bound {ι : Type*} [Fintype ι] (n : ι → 𝓗 →ₗ[ℂ] 𝓗) (P U : 𝓗 →ₗ[ℂ] 𝓗)
    (m : ι → ℤ) (c E₀ EN : ℝ) (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hn : ∀ e x, n e (U x) = U (n e x + (m e : ℂ) • x))
    (hsa : ∀ e x y, ⟪n e x, y⟫_ℂ = ⟪x, n e y⟫_ℂ) (hP : ∀ x, P (U x) = U (P x))
    (ψ : 𝓗) (hψ : ‖ψ‖ = 1) (h0 : ∀ e, ⟪ψ, n e ψ⟫_ℂ = 0)
    (hE₀ : E₀ = c * ∑ e, ‖n e ψ‖ ^ 2 + (⟪ψ, P ψ⟫_ℂ).re)
    (hvar : EN ≤ c * ∑ e, ‖n e (U ψ)‖ ^ 2 + (⟪U ψ, P (U ψ)⟫_ℂ).re) :
    EN - E₀ ≤ c * ∑ e, ((m e : ℝ)) ^ 2 := by
  rw [electric_shift n U m hU hn hsa ψ h0, hP, hU, hψ] at hvar
  rw [hE₀]; nlinarith

/-- **A charged sector lies strictly above the vacuum** (Thm. `thm:qegIVR0CubeGauss`(ii)): if the
ground eigenspace is spanned by `ψ₀ ∈ ℋ₀` and `N ≠ 0`, no nonzero state of `ℋ_N` has energy `E₀`. -/
theorem sector_gap {ι : Type*} (G : ι → 𝓗 →ₗ[ℂ] 𝓗) (H : 𝓗 →ₗ[ℂ] 𝓗) (E₀ : ℂ) (ψ₀ : 𝓗)
    (hψ₀ : ∀ v, G v ψ₀ = 0) (hsimple : ∀ φ, H φ = E₀ • φ → ∃ a : ℂ, φ = a • ψ₀)
    (N : ι → ℤ) (hN : N ≠ 0) (φ : 𝓗) (hφ : ∀ v, G v φ = (N v : ℂ) • φ) (hE : H φ = E₀ • φ) :
    φ = 0 := by
  obtain ⟨a, rfl⟩ := hsimple φ hE
  obtain ⟨v, hv⟩ : ∃ v, N v ≠ 0 := by
    by_contra h; push Not at h; exact hN (funext h)
  have := hφ v
  rw [map_smul, hψ₀, smul_zero] at this
  have hz : (N v : ℂ) ≠ 0 := by exact_mod_cast hv
  exact (smul_eq_zero.mp this.symm).resolve_left hz
end Variational
end QEG.PaperIV.CubeGaussN
