module

public import Mathlib
public import QEG.PaperIV.LiteralVacuum
public import QEG.PaperIV.LiteralPotential
public import QEG.PaperV.PrincipalHamiltonian

/-!
# Paper V, Supplement Thm S1.62 (v76): the fixed principal Hamiltonian, new layer

The on-site quadratic term is read off the literal vacuum potential of Paper IV Prop 3.6
(`VlitVac`, `hessian_origin_vac`, `c₂ = ρ_vac/8`), and its uniqueness is Paper IV Cor 3.7
(`algebraic_volumetric`): every `SO(3)`-invariant algebraic quadratic form of the literal carrier
that vanishes on a traceless shear is a multiple of `I₁²`. No identification of the old layer
(`LiteralCarrier.onsite_weight_forced`) is used.

* `onsite_term_vac`: the second derivative at the origin of `VlitVac` along any strain is
  `2·(ρ_vac/8)·I₁²`, i.e. the on-site term is `ρ_vac·⅛I₁²`;
* `onsite_unique`: any admissible algebraic quadratic term is `q·I₁²`;
* `homogeneous_potential_vac`: `c₂I₁² + c₄Q² = ρ_vac[I₁²/8 + λ_QEG Q²/4]` for `c₂ = ρ_vac/8`,
  `c₄ = ρ_vacλ_QEG/4`.
The incidence coefficient, kernel composition and no-signalling are the pure lemmas
`incidence_coefficient`, `transfer_semigroup`, `kernel_gluing`, `no_signalling`.
-/

@[expose] public section
namespace QEG.PaperVN.PrincipalHamiltonian
open QEG.PaperIV Matrix

/-- **On-site term of the literal vacuum potential** (Supp. Thm S1.62, from Paper IV Prop 3.6):
along every strain `h` the Hessian at the origin is `2c₂I₁(h)²` with `c₂ = ρ_vac/8`, so the on-site
quadratic term is `ρ_vac·⅛I₁²`. -/
theorem onsite_term_vac (V₀ ρ c₄ : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => LiteralVacuum.VlitVac V₀ ρ c₄ (s • h)) t)
      (2 * (ρ / 8) * inv1 h ^ 2) 0 ∧
      (1 / 2) * (2 * (ρ / 8) * inv1 h ^ 2) = ρ * (1 / 8 * inv1 h ^ 2) :=
  ⟨LiteralVacuum.hessian_origin_vac V₀ ρ c₄ h, by ring⟩

/-- **Uniqueness of the on-site term** (Paper IV Cor 3.7): an algebraic quadratic form on the
literal carrier that is symmetric, `SO(3)`-invariant and vanishes on the traceless shear
(Prop `shearmassobstruction`) is a multiple of `I₁²`. -/
theorem onsite_unique (B : LinearMap.BilinForm ℝ Volumetric.M3) (hB : ∀ E F, B E F = B F E)
    (hinv : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ E : Volumetric.M3, Eᵀ = E →
      B (R * E * Rᵀ) (R * E * Rᵀ) = B E E)
    (hTT : Volumetric.fd B 1 (-1) 0 = 0) :
    ∃ q : ℝ, ∀ E : Volumetric.M3, E.IsHermitian → B E E = q * inv1 E ^ 2 :=
  LiteralPotential.algebraic_volumetric B hB hinv hTT

/-- **The normalized homogeneous potential** (eq. `qeguvminimalderivedjet`, v76). -/
theorem homogeneous_potential_vac (ρ lq I₁ Q : ℝ) :
    ρ / 8 * I₁ ^ 2 + ρ * lq / 4 * Q ^ 2 = ρ * (1 / 8 * I₁ ^ 2 + lq / 4 * Q ^ 2) := by ring

/-- **Principal Hamiltonian (Supp. Thm S1.62), assembled**: on-site term `ρ_vac·⅛I₁²`, the
incidence coefficient `1/4` fixed by the cell frequency, and the normalized homogeneous
potential. -/
theorem principal_hamiltonian (V₀ ρ c₄ lq : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => LiteralVacuum.VlitVac V₀ ρ c₄ (s • h)) t)
      (2 * (ρ / 8) * inv1 h ^ 2) 0 ∧
      (∀ κ : ℝ, Real.sqrt (4 * κ * 1) = 1 ↔ κ = 1 / 4) ∧
      (∀ I₁ Q : ℝ, ρ / 8 * I₁ ^ 2 + ρ * lq / 4 * Q ^ 2 = ρ * (1 / 8 * I₁ ^ 2 + lq / 4 * Q ^ 2)) :=
  ⟨(onsite_term_vac V₀ ρ c₄ h).1, fun _ => QEG.PaperV.PrincipalHamiltonian.incidence_coefficient,
    homogeneous_potential_vac ρ lq⟩

end QEG.PaperVN.PrincipalHamiltonian
