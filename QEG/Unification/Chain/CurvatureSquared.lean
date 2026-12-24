module

public import QEG.PaperI.PrimitiveBlock

/-!
# The quadratic symbol excludes the curvature-squared densities (Section 5, the spectral confirmation)

**Starting points**: the degree of the carrier symbol (Paper I, `PrimitiveRealization.degree_two`: the symbol of the
primitive Hessian is `u · Lgen`, a multiple of the Fierz–Pauli symbol); the quartic symbol of the curvature-squared
densities about the flat carrier (cited, Stelle 1977).

* `Lgen_smul`: the Fierz–Pauli symbol is homogeneous of degree two in the momentum, so the carrier symbol is
  (`carrier_symbol_scaling`).
* `quartic_part_zero`: a symbol `A t² + B t⁴` that scales as `t²` along every ray has `B = 0`.
* `gauss_bonnet_iff`: the quartic symbol of `αR² + βR_{μν}R^{μν} + γR_{μνρσ}R^{μνρσ}` vanishes on the spin-2 and spin-0
  modes exactly for the Gauss–Bonnet combination `(α, β, γ) = γ (1, −4, 1)`.
* `curvature_squared_excluded`, `curvature_squared_of_carrier`: if the Hessian symbol of the action with a
  curvature-squared density is the carrier symbol, which scales as `t²` by `degree_two`, the density is Gauss–Bonnet.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density

/-- the Fierz–Pauli symbol is homogeneous of degree two in the momentum -/
theorem Lgen_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (a : Fin 4 → ℝ) (t : ℝ) (k : ι → ℝ)
    (H : Matrix ι ι ℝ) : Lgen (M := M) a (t • k) H = t ^ 2 * Lgen (M := M) a k H := by
  simp only [Lgen, I1, I2, I3, I4, k2, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **The carrier symbol scales as `t²`** along every ray (from `degree_two`, Paper I). -/
theorem carrier_symbol_scaling {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
    (R : PrimitiveRealization hODE M n) (hFFT : Cited.FFTOrthogonalSymbols) (hU : Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∀ (t : ℝ) k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
        symbolQ (c6 cd) (t • k) H = t ^ 2 * symbolQ (c6 cd) k H := by
  obtain ⟨cd, hcd, u, hu⟩ := R.degree_two hFFT hU
  refine ⟨cd, hcd, fun t k H hH => ?_⟩
  rw [hu _ _ hH, hu _ _ hH, Lgen_smul]; ring

/-- **A quartic part is excluded by the degree two**: if `A t² + B t⁴ = C t²` for every `t > 0`, then `B = 0` and
`A = C`. -/
theorem quartic_part_zero {A B C : ℝ} (h : ∀ t : ℝ, 0 < t → A * t ^ 2 + B * t ^ 4 = C * t ^ 2) : B = 0 ∧ A = C := by
  have h1 := h 1 one_pos
  have h2 := h 2 two_pos
  norm_num at h1 h2
  constructor <;> linarith

/-- the coefficients of the quartic symbol of `αR² + βR_{μν}R^{μν} + γR_{μνρσ}R^{μνρσ}` about flat space on the
spin-2 and on the spin-0 modes, each up to a nonzero universal factor (cited, Stelle, *Phys. Rev. D* 16 (1977) 953;
the Riemann square enters through the Gauss–Bonnet identity `Riem² = 4 Ric² − R² + total derivative`) -/
def quartic2 (_α β γ : ℝ) : ℝ := β + 4 * γ
def quartic0 (α β γ : ℝ) : ℝ := 3 * α + β + γ

/-- **Only the Gauss–Bonnet combination has no quartic symbol.** -/
theorem gauss_bonnet_iff (α β γ : ℝ) : (quartic2 α β γ = 0 ∧ quartic0 α β γ = 0) ↔ (α = γ ∧ β = -4 * γ) := by
  unfold quartic2 quartic0
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; constructor <;> ring

/-- **The quadratic symbol excludes the curvature-squared densities except Gauss–Bonnet**: if adding
`αR² + βR_{μν}R^{μν} + γR_{μνρσ}R^{μνρσ}` gives on the spin-2 and spin-0 modes the symbols `A₂ t² + κ₂ quartic2 t⁴` and
`A₀ t² + κ₀ quartic0 t⁴` (Stelle, `κ₂, κ₀ ≠ 0`), and the symbol is that of the carrier, which scales as `t²`
(`carrier_symbol_scaling`), with values `C₂ t²`, `C₀ t²`, then the density is the Gauss–Bonnet density. -/
theorem curvature_squared_excluded {α β γ A₂ A₀ C₂ C₀ κ₂ κ₀ : ℝ} (h₂ : κ₂ ≠ 0) (h₀ : κ₀ ≠ 0)
    (hs₂ : ∀ t : ℝ, 0 < t → A₂ * t ^ 2 + κ₂ * quartic2 α β γ * t ^ 4 = C₂ * t ^ 2)
    (hs₀ : ∀ t : ℝ, 0 < t → A₀ * t ^ 2 + κ₀ * quartic0 α β γ * t ^ 4 = C₀ * t ^ 2) :
    α = γ ∧ β = -4 * γ := by
  have e₂ := (quartic_part_zero hs₂).1
  have e₀ := (quartic_part_zero hs₀).1
  exact (gauss_bonnet_iff α β γ).1 ⟨(mul_eq_zero.1 e₂).resolve_left h₂, (mul_eq_zero.1 e₀).resolve_left h₀⟩

/-- **The quadratic symbol excludes the curvature-squared densities except Gauss–Bonnet**, with the carrier side
derived: the Hessian symbol of the metric action with `αR² + βR_{μν}R^{μν} + γR_{μνρσ}R^{μνρσ}` added is `F + q`, with
`F` the two-derivative part (homogeneous of degree two in the momentum) and `q` the quartic part of the curvature
squares (homogeneous of degree four; on a spin-2 and a spin-0 test pair it is `κ₂ quartic2` and `κ₀ quartic0`,
`κ₂, κ₀ ≠ 0`, Stelle). If this symbol is the symbol of the carrier Hessian, `symbolQ`, which scales as `t²`
(`carrier_symbol_scaling`, from `degree_two`), the density is the Gauss–Bonnet density. -/
theorem curvature_squared_of_carrier {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
    (R : PrimitiveRealization hODE M n) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧
      ∀ (F q : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ → ℝ) (α β γ κ₂ κ₀ : ℝ)
        (k₂ k₀ : Idx n → ℝ) (H₂ H₀ : Matrix (Idx n) (Idx n) ℝ),
        H₂ᵀ = H₂ → H₀ᵀ = H₀ → κ₂ ≠ 0 → κ₀ ≠ 0 →
        (∀ (t : ℝ) k H, F (t • k) H = t ^ 2 * F k H) → (∀ (t : ℝ) k H, q (t • k) H = t ^ 4 * q k H) →
        q k₂ H₂ = κ₂ * quartic2 α β γ → q k₀ H₀ = κ₀ * quartic0 α β γ →
        (∀ k H, Hᵀ = H → F k H + q k H = symbolQ (c6 cd) k H) →
        α = γ ∧ β = -4 * γ := by
  obtain ⟨cd, hcd, hsc⟩ := carrier_symbol_scaling R hFFT hU
  refine ⟨cd, hcd, fun F q α β γ κ₂ κ₀ k₂ k₀ H₂ H₀ h2s h0s hk2 hk0 hF hq hq2 hq0 hSym => ?_⟩
  have ray : ∀ (k : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      ∀ t : ℝ, 0 < t → F k H * t ^ 2 + q k H * t ^ 4 = symbolQ (c6 cd) k H * t ^ 2 := by
    intro k H hH t _
    have := hSym (t • k) H hH
    rw [hF, hq, hsc t k H hH, ← hSym k H hH] at this
    rw [← hSym k H hH]; linarith
  refine curvature_squared_excluded hk2 hk0 (A₂ := F k₂ H₂) (C₂ := symbolQ (c6 cd) k₂ H₂)
    (A₀ := F k₀ H₀) (C₀ := symbolQ (c6 cd) k₀ H₀) (fun t ht => ?_) (fun t ht => ?_)
  · rw [← hq2]; exact ray k₂ H₂ h2s t ht
  · rw [← hq0]; exact ray k₀ H₀ h0s t ht

end QEG.Unification.Chain
