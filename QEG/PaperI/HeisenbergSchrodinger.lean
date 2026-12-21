module

public import QEG.PaperI.InternalReturn

/-!
# Paper I, Theorem «Carrier Heisenberg extension», (ii)–(iii): the Schrödinger representation

The Schrödinger representation of the Weyl relations of a finite-dimensional symplectic space at
`ħ > 0` (multiplication and translation operators on `L²` of a Lagrangian half, with the Haar
measure) is the standard construction; its existence, irreducibility and strong continuity are
cited (`Cited.SchroedingerRepresentation`: Weyl 1928; Folland, *Harmonic Analysis in Phase Space*,
Ch. 1). With the Stone–von Neumann theorem (`Cited.StoneVonNeumann`) every irreducible strongly
continuous representation with the character `χ_ħ` is unitarily equivalent to it
(`weyl_system_unique`).
-/

@[expose] public section

namespace QEG.PaperI.Heisenberg

/-- **The Schrödinger representation** (cited: Weyl 1928; Folland 1989, Ch. 1): a nondegenerate
finite-dimensional symplectic space has, for every `ħ > 0`, an irreducible strongly continuous
unitary representation of its Heisenberg group, faithful on the Cauchy data, with central
character `A ↦ exp(iA/ħ)`. -/
def Cited.SchroedingerRepresentation : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ), (∀ x y, Ω y x = -Ω x y) → (∀ x, (∀ y, Ω x y = 0) → x = 0) →
    ∀ ħ : ℝ, 0 < ħ →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (ρ : Rep Ω H), ρ.Irreducible ∧ (∀ v, Continuous fun x : Z => ρ.π x 0 v) ∧
          ∀ A : ℝ, ρ.χ A = Complex.exp (Complex.I * A / ħ)

/-- **Theorem «Carrier Heisenberg extension», (ii)–(iii).** For every positive action element the
Heisenberg group of the Cauchy space has the Schrödinger representation with character `χ_ħ`, and
every irreducible strongly continuous representation with that character is unitarily equivalent
to it. -/
theorem weyl_system_unique (hSch : Cited.SchroedingerRepresentation) (Z : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (hanti : ∀ x y, Ω y x = -Ω x y) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0) (ħ : ℝ) (hħ : 0 < ħ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : Rep Ω H), ρ.Irreducible ∧ (∀ v, Continuous fun x : Z => ρ.π x 0 v) ∧
        (∀ A : ℝ, ρ.χ A = Complex.exp (Complex.I * A / ħ)) ∧
        (Cited.StoneVonNeumann Z Ω H → ∀ ρ' : Rep Ω H, ρ'.Irreducible →
          (∀ v, Continuous fun x : Z => ρ'.π x 0 v) →
          (∀ A : ℝ, ρ'.χ A = Complex.exp (Complex.I * A / ħ)) →
          ∃ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) ∧ ∀ x A, U * ρ.π x A = ρ'.π x A * U) := by
  obtain ⟨H, i1, i2, i3, ρ, hirr, hc, hχ⟩ := hSch Z Ω hanti hnd ħ hħ
  refine ⟨H, i1, i2, i3, ρ, hirr, hc, hχ, fun hSvN ρ' hirr' hc' hχ' => ?_⟩
  have hne : ∃ A, ρ.χ A ≠ 1 := by
    refine ⟨Real.pi * ħ, ?_⟩
    rw [hχ]
    have : Complex.I * ((Real.pi * ħ : ℝ) : ℂ) / ħ = Real.pi * Complex.I := by
      have : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]; norm_num
  exact hSvN ρ ρ' hirr hirr' hc hc' (funext fun A => by rw [hχ, hχ']) hne

end QEG.PaperI.Heisenberg
