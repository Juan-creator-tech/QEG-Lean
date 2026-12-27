module

public import QEG.Unification.Chain.QGCell
public import QEG.PaperIII.TorsionalChain

@[expose] public section

/-!
# Paper III, Cor. 6.21: the primitive return clock on the torsional port

The action cell of the primitive response orbit is built from the self-calibrated torsional port: the
transverse fibre is the plane `ℂ ≅ ℝ²` with the quarter turn `I₊ = i` (an isometry, `I₊² = −1`), the
modulus is `κ_tor` of the port, and the orbit speed is the common cone slope by the declared exclusion
`oneCone` of `ActionCell`. Then `ℓ_ap = κ_tor⁻¹` is the port aperture, `ω_* = c/ℓ_ap`, and the unit of
carrier time `τ_u = ω_*⁻¹ = ℓ_ap/c` has comparison length `cτ_u = ℓ_ap`.
-/

namespace QEG.PaperIII

open QEG.Unification.Chain QEG.PaperI ComplexConjugate

/-- the quarter turn of the transverse plane, multiplication by `i` -/
noncomputable def quarterC : ℂ →ₗ[ℝ] ℂ :=
  { toFun := fun z => Complex.I * z
    map_add' := fun x y => by ring
    map_smul' := fun r x => by simp [Complex.real_smul]; ring }

theorem quarterC_iso (x y : ℂ) : inner ℝ (quarterC x) (quarterC y) = inner ℝ x y := by
  simp only [quarterC, LinearMap.coe_mk, AddHom.coe_mk, Complex.inner, map_mul, Complex.conj_I]
  congr 1; rw [show Complex.I * y * (-Complex.I * conj x) = (-(Complex.I * Complex.I)) * (y * conj x) by ring,
    Complex.I_mul_I, neg_neg, one_mul]

theorem quarterC_sq (z : ℂ) : quarterC (quarterC z) = -z := by
  simp only [quarterC, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- **The action cell of the torsional port**: the primitive response orbit of the self-calibrated
torsional block, with the orbit speed read on the common cone (`oneCone`). -/
noncomputable def TorsionalPort.cell {𝒲 : World} (T : TorsionalPort) (c : ℝ) (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲) : ActionCell 𝒲 where
  E := ℂ
  I := quarterC
  iso := quarterC_iso
  κ := T.κ
  hκ := T.κpos
  e₀ := 1
  he₀ := by simp
  c := c
  hc := hc
  speed := speed
  oneCone := oneCone

/-- **Cor. 6.21, primitive return clock**: on the action cell of the torsional port, the aperture is the
port aperture `κ_tor⁻¹`, the one-orbit frequency is `ω_* = c/ℓ_ap`, and the unit of carrier time
`τ_u = ω_*⁻¹ = ℓ_ap/c` satisfies `cτ_u = ℓ_ap`. -/
theorem primitive_return_clock {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (c : ℝ)
    (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲) :
    let A := T.cell c hc speed oneCone
    A.ell = T.ell ∧ A.omega = c / T.ell ∧ A.omega⁻¹ = T.ell / c ∧ c * (A.omega⁻¹) = T.ell := by
  intro A
  have hl : A.ell = T.ell := by rw [A.ell_eq]; rfl
  have hω : A.omega = c / T.ell := by rw [(A.cell_relations h𝒲).2.2.1, hl]; rfl
  have hT : 0 < T.ell := inv_pos.2 T.κpos
  refine ⟨hl, hω, ?_, ?_⟩
  · rw [hω, inv_div]
  · rw [hω, inv_div]; field_simp

/-- **Lemma 10.41 and Prop. 10.40 on the torsional port**: the cell segment of the port's action cell
has endpoint stiffness `κ_tor` (Dirichlet minimum of `½∫c²u′²`, `ActionCell.cell_segment`),
`L_cell = c²ℓ_ap`, `L_cell²/ħ = c⁴ = (τ_*/τ_u)²` with `τ_* = L_cell/c`, `τ_u = ℓ_ap/c`; a length
`λc²ℓ_ap` has stiffness `κ_tor/λ` and cell ratio `λ²c⁴`, both forcing `λ = 1`. -/
theorem port_cell_length {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (c : ℝ)
    (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲) :
    let A := T.cell c hc speed oneCone
    c ^ 2 / A.Lcell = T.κ ∧ A.Lcell = c ^ 2 * T.ell ∧ A.Lcell ^ 2 / A.hbar = c ^ 4 ∧
      ((A.Lcell / c) / (T.ell / c)) ^ 2 = c ^ 4 ∧
      ∀ l : ℝ, 0 < l → ((c ^ 2 / (l * c ^ 2 * T.ell) = 1 / T.ell ↔ l = 1) ∧
        ((l * c ^ 2 * T.ell) ^ 2 / T.ell ^ 2 = c ^ 4 ↔ l = 1)) := by
  intro A
  have hT : 0 < T.ell := inv_pos.2 T.κpos
  have hr := A.cell_relations h𝒲
  have hl : A.ell = T.ell := (primitive_return_clock h𝒲 T c hc speed oneCone).1
  have hL : A.Lcell = c ^ 2 * T.ell := by rw [hr.2.1, hl]; rfl
  have hħ : A.hbar = T.ell ^ 2 := by rw [hr.1, hl]
  refine ⟨A.cell_stiffness, hL, ?_, ?_, fun l hlp => (cell_length_ratio c T.ell l hc hT hlp).2⟩
  · rw [hL, hħ]; field_simp
  · rw [hL]; field_simp
end QEG.PaperIII
