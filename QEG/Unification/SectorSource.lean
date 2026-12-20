module

public import Mathlib
public import QEG.PaperII.Currents
public import QEG.PaperII.Heisenberg
public import QEG.Unification.RadiativeContent
public import QEG.Unification.RelativeCoupling
public import QEG.Unification.SymplecticSplit

/-!
# One source and one quantum (Theorem 6.1 (i) and (iv))

(i) With the Hilbert source of each sector defined by its first variation, the linear coupling of
the total action along `Ḡ + κ_g h` is `-(κ_g/2c) ⟨h, Σ T_i⟩` (`one_source`).

(iv) A rotation-invariant pairing of the tensor and connection blocks vanishes, the blocks having
weights two and one (`mixed_pairing_zero`), so a rotation-invariant form on the radiative content is
the sum of its restrictions to the two blocks (`radiative_symplectic_split`). The representation of
a sector is the restriction of the carrier representation to the Heisenberg group of its
symplectic subspace (`restrictRep_mul`), its central character is the restriction of the carrier
character (`sector_central_character`), and its action unit is `ħ` (`sector_hbar`).
-/

@[expose] public section

namespace QEG.Unification

open QEG.PaperII Module

/-! ### Theorem 6.1 (i): one source -/

/-- **One source** (Theorem 6.1 (i)). Let the Hilbert source `T i` of each sector be defined by its
first variation, `δS_i[δG] = -(1/2c) ⟨δG, T_i⟩`, where the pairing `⟨h, T⟩ = ∫ h_{μν} T^{μν} μ_Ḡ`
is linear in `T` and continuous linear in `h`. Along `G = Ḡ + κ_g h` the linear coupling of the
total action is `-(κ_g/2c) ⟨h, Σ_i T_i⟩`: one coefficient for all sectors, and the total source is
the sum of the sector sources. -/
theorem one_source {ι C V : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [AddCommGroup V]
    [Module ℝ V] (s : Finset ι) (S : ι → C → ℝ) (T : ι → V) (P : V →ₗ[ℝ] (C →L[ℝ] ℝ))
    (Gb h : C) (κg c : ℝ)
    (hT : ∀ i ∈ s, HasFDerivAt (S i) (-(1 / (2 * c)) • P (T i)) Gb) :
    HasDerivAt (fun ε : ℝ => ∑ i ∈ s, S i (Gb + ε • (κg • h)))
      (-(κg / (2 * c)) * P (∑ i ∈ s, T i) h) 0 := by
  have := universal_coupling s S (fun i => -(1 / (2 * c)) • P (T i)) Gb (κg • h) hT
  convert this using 1
  simp only [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, map_sum,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Theorem 6.1 (iv): one symplectic form -/

/-- **No mixed pairing between the two radiative blocks.** A bilinear pairing of the tensor block
with the connection block invariant under the rotations about the null momentum vanishes: the
blocks have weights two and one. -/
theorem mixed_pairing_zero (X : sym0 →ₗ[ℝ] Hph →ₗ[ℝ] ℝ)
    (hX : ∀ θ s x, X (rotS θ s) (rotPh θ x) = X s x) : X = 0 := by
  let e₂ := sym0Equiv
  let e₁ : Hph ≃ₗ[ℝ] ℂ := polEquiv.symm.trans vecEquiv
  let X' : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
    (X.compl₂ e₁.symm.toLinearMap).comp e₂.symm.toLinearMap
  have hrot₂ : ∀ θ z, e₂.symm (rot 2 θ z) = rotS θ (e₂.symm z) := by
    intro θ z
    apply e₂.injective
    rw [LinearEquiv.apply_symm_apply, strain_weight_two, LinearEquiv.apply_symm_apply]
  have hrot₁ : ∀ θ z, e₁.symm (rot 1 θ z) = rotPh θ (e₁.symm z) := by
    intro θ z
    apply e₁.injective
    rw [LinearEquiv.apply_symm_apply]
    show rot 1 θ z = vecEquiv (polEquiv.symm (rotPh θ (e₁.symm z)))
    rw [phase_weight_one]
    congr 1
    show z = vecEquiv (polEquiv.symm (polEquiv (vecEquiv.symm z)))
    simp
  have hX' : ∀ θ z w, X' (rot 2 θ z) (rot 1 θ w) = X' z w := by
    intro θ z w
    simp only [X', LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap,
      hrot₂, hrot₁, hX]
  have h0 := cross_invariant_zero X' hX'
  refine LinearMap.ext fun s => LinearMap.ext fun x => ?_
  have := congrArg (fun B => B (e₂ s) (e₁ x)) h0
  simpa [X'] using this

/-- **The two sectors carry the restriction of one symplectic form** (Theorem 6.1 (iv)). A
rotation-invariant form `ω` on the radiative content has no pairing between the tensor and the
connection blocks, so it splits as the sum of its restrictions to the two blocks. -/
theorem radiative_symplectic_split (ω : LinearMap.BilinForm ℝ Hrad)
    (hω : ∀ θ (p q : Hrad), ω (rotS θ p.1, rotPh θ p.2) (rotS θ q.1, rotPh θ q.2) = ω p q)
    (p q : Hrad) :
    ω p q = ω.compl₁₂ (LinearMap.inl ℝ sym0 Hph) (LinearMap.inl ℝ sym0 Hph) p.1 q.1 +
      ω.compl₁₂ (LinearMap.inr ℝ sym0 Hph) (LinearMap.inr ℝ sym0 Hph) p.2 q.2 := by
  let ι₂ := LinearMap.inl ℝ sym0 Hph
  let ι₁ := LinearMap.inr ℝ sym0 Hph
  have h12 : ∀ s x, ω (ι₂ s) (ι₁ x) = 0 := by
    have := mixed_pairing_zero (ω.compl₁₂ ι₂ ι₁) (fun θ s x => by
      have := hω θ (s, 0) (0, x)
      simpa [ι₂, ι₁] using this)
    intro s x; exact LinearMap.congr_fun₂ this s x
  have h21 : ∀ s x, ω (ι₁ x) (ι₂ s) = 0 := by
    have := mixed_pairing_zero (ω.flip.compl₁₂ ι₂ ι₁) (fun θ s x => by
      have := hω θ (0, x) (s, 0)
      simpa [ι₂, ι₁] using this)
    intro s x; exact LinearMap.congr_fun₂ this s x
  have := symplectic_split ω ι₂ ι₁ h12 (fun s x => h21 s x) p.1 q.1 p.2 q.2
  simpa [ι₂, ι₁] using this

/-! ### Theorem 6.1 (iv): one action unit -/

section Heis

variable {Z W M : Type*} [AddCommGroup Z] [AddCommGroup W] [Monoid M]

/-- The pullback of the carrier symplectic form to a sector. -/
def pullForm (Ω : Z →+ Z →+ ℝ) (ι : W →+ Z) : W →+ W →+ ℝ where
  toFun x := (Ω (ι x)).comp ι
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- The representation of a sector: the restriction of the carrier representation to the
Heisenberg group of its symplectic subspace. -/
def restrictRep (π : Z × ℝ → M) (ι : W →+ Z) : W × ℝ → M := fun p => π (ι p.1, p.2)

/-- The restriction of a representation of the carrier Heisenberg group is a representation of
the Heisenberg group of the sector with the pulled-back form. -/
theorem restrictRep_mul (Ω : Z →+ Z →+ ℝ) (π : Z × ℝ → M)
    (hπ : ∀ p q, π (heisMul Ω p q) = π p * π q) (ι : W →+ Z) (p q : W × ℝ) :
    restrictRep π ι (heisMul (pullForm Ω ι) p q) = restrictRep π ι p * restrictRep π ι q := by
  unfold restrictRep
  rw [← hπ]
  simp [heisMul, pullForm]

omit [Monoid M] in
/-- **The central character of a sector is the restriction of the carrier character**: the
central element `(0, A)` of the sector acts as the central element `(0, A)` of the carrier. -/
theorem sector_central_character (π : Z × ℝ → M) (ι : W →+ Z) (A : ℝ) :
    restrictRep π ι (0, A) = π (0, A) := by
  simp [restrictRep]

end Heis

/-- **One action unit** (Theorem 6.1 (iv)). If the carrier central character is
`exp(iA/ħ)` and the sector's is `exp(iA/ħ_s)`, then `ħ_s = ħ`: the sector representation is the
restriction of the carrier representation. -/
theorem sector_hbar {Z W : Type*} [AddCommGroup Z] [AddCommGroup W] (π : Z × ℝ → ℂ) (ι : W →+ Z)
    (ħ ħs : ℝ) (hħ : 0 < ħ) (hħs : 0 < ħs)
    (hc : ∀ A : ℝ, π (0, A) = Complex.exp (Complex.I * ((A / ħ : ℝ) : ℂ)))
    (hs : ∀ A : ℝ, restrictRep π ι (0, A) = Complex.exp (Complex.I * ((A / ħs : ℝ) : ℂ))) :
    ħs = ħ :=
  hbar_unique ħs ħ hħs hħ fun A => by rw [← hs, sector_central_character, hc]

end QEG.Unification
