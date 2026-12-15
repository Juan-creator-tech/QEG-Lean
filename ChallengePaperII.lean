module

public import Mathlib

@[expose] public section

/-!
# Advertised statements: Paper II of Quantum-Elastic Geometry

Paper II reconstructs the fields of the carrier of Paper I: the regional phase and Maxwell
theory, the tensor mode and Einstein gravity, the quantum action unit, the scalar channel and
the first nonlinear extension. Its only postulate is that of Paper I: one premetric substrate
whose objects are generated from its records. The carrier metric has signature `(+,-,-,-)`.

1. `cosmological_zero_of_unitfree`: a cosmological coefficient generated from unit-free
   records vanishes, `Λ = 0`;
2. `phase_quadratic_invariants`: the Lorentz-invariant quadratic forms of a phase curvature
   are `B² - E²` and `E·B`, the Maxwell density and the topological density;
3. `radiative_modes_two`: a null phase wave carries exactly two radiative modes;
4. `current_conservation`: Maxwell's equations conserve their source;
5. `single_action_character`: a connected carrier carries one central action unit `ħ`;
6. `common_lorentz_factor_pos`: temporal and spatial scale factors coincide;
7. `centre_dil`, `energy_degree`: position and energy both have dilation weight one, so
   mass, length and time collapse to one intrinsic dimension;
8. `unmarked_section`, `exact_quartic_closure`: the same-datum preparation of the scalar
   port is the Riesz section, and the first nonlinear extension of the carrier is exactly
   `V₀ + c₂ Q + c₄ Q²`, with `c₄ = 1/(2DD*)`;
9. `static_return`: the static reflexive return `DΦ = I` used by the scalar port follows
   from the clauses of the principle;
10. `scalar_principal_tensor`, `scalar_stable_of_return`: a scalar channel has the carrier
    cone and a stable vacuum;
11. `regular_locus_of_family`: the regular locus of the carrier is open and dense.

Each statement is proved in `SolutionPaperII.lean` from the full development, with no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace QEG.Readings

section Physical

variable {G : Type*} [Group G] {R X : Type*} [MulAction G R] [MulAction G X]

def LabelFree (Φ : R → Option X) : Prop := ∀ (g : G) (r : R), Φ (g • r) = g • Φ r

def Generated (G : Type*) [Group G] [MulAction G R] [MulAction G X] (r : R) (x : X) : Prop :=
  ∃ Φ : R → Option X, LabelFree (G := G) Φ ∧ Φ r = some x

end Physical

end QEG.Readings

namespace QEG

structure Stage (G : Type*) [Group G] where
  Aut : Subgroup G

variable {G : Type*} [Group G]

def Physical {X : Type*} [MulAction G X] (S : Stage G) (x : X) : Prop :=
  ∀ g ∈ S.Aut, g • x = x

section Congruence

variable {X Y : Type*} [MulAction G X]

def InvariantFun (S : Stage G) (h : X → Y) : Prop := ∀ g ∈ S.Aut, ∀ a, h (g • a) = h a

end Congruence

variable {L : Type*} [MulAction G L]

theorem static_return (S : Stage G) (DΦ : L → L) (hrec : ∀ v : L, Physical S v)
    (hbare : ∀ v (O : L → L), InvariantFun S O → O (DΦ v) = O v) : DΦ = id := by
  sorry

end QEG

/-! ## Cosmological coefficient -/

namespace QEG.PaperII

open QEG.Readings

structure Cosmo where
  lam : ℝ

noncomputable instance instCosmoAction : MulAction ℝˣ Cosmo where
  smul c s := ⟨((c : ℝ))⁻¹ * s.lam⟩
  one_smul s := by
    obtain ⟨l⟩ := s
    show (⟨((1 : ℝˣ) : ℝ)⁻¹ * l⟩ : Cosmo) = ⟨l⟩
    simp
  mul_smul c d s := by
    obtain ⟨l⟩ := s
    show (⟨(((c * d : ℝˣ) : ℝ))⁻¹ * l⟩ : Cosmo) = ⟨(c : ℝ)⁻¹ * ((d : ℝ)⁻¹ * l)⟩
    rw [Units.val_mul, mul_inv, mul_assoc]

theorem cosmological_zero_of_unitfree {R : Type*} [MulAction ℝˣ R] {r : R}
    (hr : ∀ k ∈ Units.posSubgroup ℝ, k • r = r) (Λ : ℝ) (hgen : Generated ℝˣ r (⟨Λ⟩ : Cosmo)) :
    Λ = 0 := by
  sorry

end QEG.PaperII

/-! ## Phase sector: Maxwell -/

namespace QEG.PaperII

open Module

def etaPair (k : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun a := k 0 * a 0 - k 1 * a 1 - k 2 * a 2 - k 3 * a 3
  map_add' a b := by simp; ring
  map_smul' c a := by simp; ring

theorem radiative_modes_two (k : Fin 4 → ℝ) (hk : k ≠ 0) (hnull : etaPair k k = 0) :
    finrank ℝ (LinearMap.ker (etaPair k) ⧸
      (Submodule.span ℝ {k}).comap (LinearMap.ker (etaPair k)).subtype) = 2 := by
  sorry

end QEG.PaperII

namespace QEG.PaperII

open Matrix

def coords (f : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![f 0 1, f 0 2, f 0 3, f 2 3, f 3 1, f 1 2]

def lz : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
def lx : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
noncomputable def lb : Matrix (Fin 4) (Fin 4) ℝ := !![5/4, 3/4, 0, 0; 3/4, 5/4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def quad (q : Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → ℝ) : ℝ := ∑ a, ∑ b, q a b * v a * v b

theorem phase_quadratic_invariants (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : ∀ Λ, (Λ = lz ∨ Λ = lx ∨ Λ = lb) → ∀ f : Matrix (Fin 4) (Fin 4) ℝ, fᵀ = -f →
      quad q (coords (Λ * f * Λᵀ)) = quad q (coords f))
    (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    quad q (coords f) = q 3 3 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2
      - f 0 3 ^ 2) + 2 * q 0 3 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2) := by
  sorry

def gmat : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]

theorem scalar_principal_tensor (A : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ i j, A i j = A j i)
    (hz : lz * A * lzᵀ = A) (hx : lx * A * lxᵀ = A) (hb : lb * A * lbᵀ = A) :
    A = A 0 0 • gmat := by
  sorry

theorem scalar_stable_of_return {Z H : ℝ} (hZ : 0 < Z)
    (hret : ∀ q : ℝ → ℝ, (∀ t, HasDerivAt q (deriv q t) t) →
      (∀ t, HasDerivAt (deriv q) (-(H / Z) * q t) t) → ∃ T ≠ 0, Function.Periodic q T) :
    0 ≤ H := by
  sorry

section Rank

open Module Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

theorem regular_locus_of_family {X : Type*} [TopologicalSpace X] (v : X → ι → E)
    (hv : Continuous v) :
    IsOpen {x | ∀ᶠ y in nhds x, finrank ℝ (span ℝ (Set.range (v y))) =
        finrank ℝ (span ℝ (Set.range (v x)))} ∧
      Dense {x | ∀ᶠ y in nhds x, finrank ℝ (span ℝ (Set.range (v y))) =
        finrank ℝ (span ℝ (Set.range (v x)))} := by
  sorry

end Rank

noncomputable def dd (F : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single μ 1)

theorem current_conservation (F : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hF : ∀ μ ν, ContDiff ℝ 2 (F μ ν)) (hanti : ∀ μ ν y, F μ ν y = -F ν μ y)
    (k : ℝ) (j : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hj : ∀ ν y, j ν y = k * ∑ μ, dd (F μ ν) μ y) (x : Fin 4 → ℝ) :
    ∑ ν, dd (j ν) ν x = 0 := by
  sorry

end QEG.PaperII

/-! ## The action unit and the rank-one scale -/

namespace QEG.PaperII.Scaling

open Complex

theorem single_action_character {ħA ħB : ℝ} (hA : ħA ≠ 0) (hB : ħB ≠ 0)
    (h : ∀ᶠ s : ℝ in nhds (0 : ℝ),
      Complex.exp ((I / ħA) * (s : ℂ)) = Complex.exp ((I / ħB) * (s : ℂ))) : ħA = ħB := by
  sorry

theorem common_lorentz_factor_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x : Fin 4 → ℝ, (a * x 0) ^ 2 - (b * x 1) ^ 2 - (b * x 2) ^ 2 - (b * x 3) ^ 2 =
      s * (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2)) : a = b := by
  sorry

section Action

variable {D : ℕ}

noncomputable def pdD (h : (Fin D → ℝ) → ℝ) (μ : Fin D) (x : Fin D → ℝ) : ℝ :=
  fderiv ℝ h x (Pi.single μ 1)

noncomputable def dens (Q : Matrix (Fin D) (Fin D) ℝ) (h : (Fin D → ℝ) → ℝ)
    (x : Fin D → ℝ) : ℝ :=
  ∑ μ, ∑ ν, Q μ ν * pdD h μ x * pdD h ν x

noncomputable def S2 (Q : Matrix (Fin D) (Fin D) ℝ) (h : (Fin D → ℝ) → ℝ) : ℝ :=
  ∫ x, dens Q h x

noncomputable def dil (lam : ℝ) (h : (Fin D → ℝ) → ℝ) : (Fin D → ℝ) → ℝ := fun x => h (lam⁻¹ • x)

end Action

section Centre

variable {n : ℕ}

noncomputable def mass0 (ρ : (Fin n → ℝ) → ℝ) : ℝ := ∫ x, ρ x

noncomputable def moment1 (ρ : (Fin n → ℝ) → ℝ) : Fin n → ℝ := ∫ x, ρ x • x

noncomputable def centre (ρ : (Fin n → ℝ) → ℝ) : Fin n → ℝ := (mass0 ρ)⁻¹ • moment1 ρ

theorem centre_dil (ρ : (Fin n → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) (hm : mass0 ρ ≠ 0) :
    centre (fun x => ρ (lam⁻¹ • x)) = lam • centre ρ := by
  sorry

end Centre

theorem energy_degree (Q : Matrix (Fin 3) (Fin 3) ℝ) {h : (Fin 3 → ℝ) → ℝ}
    (hh : Differentiable ℝ h) {lam : ℝ} (hlam : 0 < lam) :
    S2 Q (dil lam h) = lam * S2 Q h := by
  sorry

end QEG.PaperII.Scaling

/-! ## The first nonlinear extension -/

namespace QEG.PaperII.Quartic

open RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def rieszVec (D : StrongDual ℝ H) : H := (InnerProductSpace.toDual ℝ H).symm D

noncomputable def DDstar (D : StrongDual ℝ H) : ℝ := ‖rieszVec D‖ ^ 2

noncomputable def B (D : StrongDual ℝ H) (a : ℝ) : H := (a / DDstar D) • rieszVec D

noncomputable def c4 (D : StrongDual ℝ H) : ℝ := 1 / (2 * DDstar D)

theorem unmarked_section {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} {v : H} (hv : D v = a)
    (hinv : ∀ R : H ≃ₗᵢ[ℝ] H, R (rieszVec D) = rieszVec D → R v = v) : v = B D a := by
  sorry

section Closure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def Wprim (D : StrongDual ℝ H) (h : LinearMap.BilinForm ℝ V) (X : V) : ℝ :=
  (1 / 2) * ‖B D (h X X)‖ ^ 2

theorem exact_quartic_closure {D : StrongDual ℝ H} (hD : D ≠ 0)
    (h : LinearMap.BilinForm ℝ V) (V₀ c₂ : ℝ) :
    (∀ X, V₀ + c₂ * h X X + Wprim D h X = V₀ + c₂ * h X X + c4 D * (h X X) ^ 2) ∧
    (∀ (t : ℝ) X, Wprim D h (t • X) = t ^ 4 * Wprim D h X) := by
  sorry

end Closure

end QEG.PaperII.Quartic
