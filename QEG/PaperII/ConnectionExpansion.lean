module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul
public import QEG.PaperII.EinsteinSeed

@[expose] public section

/-!
# Paper II, Supplement, Propositions S2.4 and S2.5: the explicit cubic and quartic coefficients

The proofs of the text: insert the expansions of the densitized inverse metric and of the
connection into the boundary-stripped density `√−G G^{μν}(Γ^ρ_{μν}Γ^σ_{ρσ} − Γ^ρ_{μσ}Γ^σ_{νρ})`
and collect the powers of `κ`.

* `inverse_expansion`: for `G = η + κh` with `η² = 1`, `G⁻¹ = η − κ h^♯ + κ² h^♯h^♯ − κ³ G⁻¹(hη)³`
  exactly (`h^♯ = ηhη`), from `(η + κh)(η − κηhη + κ²ηhηhη) = 1 + κ³(hη)³`.
* `christoffel_expansion`: `Γ(G) = ½G⁻¹ ∂G = κC + κ²D + κ³E + κ⁴R₄`, with `C = ½η·T`,
  `D = −(ηh)·C`, `E = (ηh)(ηh)·C` (Definition S2.3 and Equation (S2.5)).
* `densitized_expansion`: with the determinant series `√−G = 1 + κs₁ + κ²s₂ + κ³σ₃` (standard,
  quoted in the text), `√−G G^{μν} = η + κH + κ²J + κ³R₃` with `H = s₁η − h^♯` and
  `J = s₂η − s₁h^♯ + h^♯h^♯`; with `s₁ = h/2`, `s₂ = (h² − 2h·h)/8` these are the text's `H`, `J`.
* `collect`: for any bilinear `Q` and pairing `P`, the density `P(𝔤, Q(Γ, Γ))` has the coefficients
  `κ²: P(η, Q(C,C))`, `κ³: P(H, Q(C,C)) + P(η, Q(C,D) + Q(D,C))`,
  `κ⁴: P(J, Q(C,C)) + P(H, Q(C,D) + Q(D,C)) + P(η, Q(D,D) + Q(C,E) + Q(E,C))`, with an explicit
  remainder `colRem` of order `κ⁵`.
* `s3_s4_coefficients`: Propositions S2.4 and S2.5 on the density.
-/

namespace QEG.PaperII.ConnectionExpansion

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The inverse metric to second order, exactly.** -/
theorem inverse_expansion (η h Ginv : Matrix ι ι ℝ) (κ : ℝ) (hη : η * η = 1)
    (hinv : Ginv * (η + κ • h) = 1) :
    Ginv = η - κ • (η * h * η) + κ ^ 2 • (η * h * η * h * η) - κ ^ 3 • (Ginv * (h * η * (h * η) * (h * η))) := by
  have hprod : (η + κ • h) * (η - κ • (η * h * η) + κ ^ 2 • (η * h * η * h * η)) =
      1 + κ ^ 3 • (h * η * (h * η) * (h * η)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, hη, Matrix.one_mul, smul_smul]
    simp only [Matrix.mul_assoc, hη, Matrix.mul_one]
    module
  have : Ginv = Ginv * ((η + κ • h) * (η - κ • (η * h * η) + κ ^ 2 • (η * h * η * h * η))) -
      κ ^ 3 • (Ginv * (h * η * (h * η) * (h * η))) := by
    rw [hprod, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]; abel
  conv_lhs => rw [this]
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- contraction of the first index of a connection-type array with a matrix -/
def contract (A : Matrix ι ι ℝ) (T : ι → ι → ι → ℝ) : ι → ι → ι → ℝ :=
  fun ρ μ ν => ∑ σ, A ρ σ * T σ μ ν

theorem contract_add (A B : Matrix ι ι ℝ) (T : ι → ι → ι → ℝ) :
    contract (A + B) T = contract A T + contract B T := by
  funext ρ μ ν; simp [contract, add_mul, Finset.sum_add_distrib]

theorem contract_sub (A B : Matrix ι ι ℝ) (T : ι → ι → ι → ℝ) :
    contract (A - B) T = contract A T - contract B T := by
  funext ρ μ ν; simp [contract, sub_mul, Finset.sum_sub_distrib]

theorem contract_smul (c : ℝ) (A : Matrix ι ι ℝ) (T : ι → ι → ι → ℝ) :
    contract (c • A) T = c • contract A T := by
  funext ρ μ ν; simp [contract, Finset.mul_sum, mul_assoc]

theorem contract_smul_right (c : ℝ) (A : Matrix ι ι ℝ) (T : ι → ι → ι → ℝ) :
    contract A (c • T) = c • contract A T := by
  funext ρ μ ν; simp [contract, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem contract_mul (A B : Matrix ι ι ℝ) (T : ι → ι → ι → ℝ) :
    contract (A * B) T = contract A (contract B T) := by
  funext ρ μ ν
  simp only [contract, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- the Christoffel symbols `Γ^ρ_{μν} = ½ G^{ρσ} dG_{σμν}` from `dG = ∂_μG_{σν} + ∂_νG_{σμ} − ∂_σG_{μν}` -/
noncomputable def chr (Ginv : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ) : ι → ι → ι → ℝ :=
  (1 / 2 : ℝ) • contract Ginv dG

/-- **The connection to third order, exactly** (Equation (S2.5) and the proof of S2.5). For
`G = η + κh` the derivative array is `κ T` with `T_{σμν} = ∂_μh_{σν} + ∂_νh_{σμ} − ∂_σh_{μν}`. -/
theorem christoffel_expansion (η h Ginv : Matrix ι ι ℝ) (T : ι → ι → ι → ℝ) (κ : ℝ)
    (hη : η * η = 1) (hinv : Ginv * (η + κ • h) = 1) :
    chr Ginv (κ • T) =
      κ • ((1 / 2 : ℝ) • contract η T) + κ ^ 2 • (-contract (η * h) ((1 / 2 : ℝ) • contract η T)) +
      κ ^ 3 • contract (η * h * (η * h)) ((1 / 2 : ℝ) • contract η T) +
      κ ^ 4 • (-(1 / 2 : ℝ) • contract (Ginv * (h * η * (h * η) * (h * η))) T) := by
  conv_lhs => rw [chr, inverse_expansion η h Ginv κ hη hinv]
  simp only [contract_add, contract_sub, contract_smul, contract_smul_right]
  have e1 : contract (η * h * η) T = contract (η * h) (contract η T) := by rw [contract_mul]
  have e2 : contract (η * h * η * h * η) T = contract (η * h * (η * h)) (contract η T) := by
    rw [← contract_mul]; congr 1; simp only [Matrix.mul_assoc]
  rw [e1, e2]
  funext ρ μ ν
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- **The densitized inverse metric to second order** (proof of S2.5), from the determinant series
`√−G = 1 + κs₁ + κ²s₂ + κ³σ₃`. -/
theorem densitized_expansion (η h Ginv : Matrix ι ι ℝ) (κ s₁ s₂ σ₃ : ℝ)
    (hη : η * η = 1) (hinv : Ginv * (η + κ • h) = 1) :
    (1 + κ * s₁ + κ ^ 2 * s₂ + κ ^ 3 * σ₃) • Ginv =
      η + κ • (s₁ • η - η * h * η) + κ ^ 2 • (s₂ • η - s₁ • (η * h * η) + η * h * η * h * η) +
      κ ^ 3 • (σ₃ • η - s₂ • (η * h * η) + s₁ • (η * h * η * h * η) - Ginv * (h * η * (h * η) * (h * η)) +
        κ • (-(σ₃ • (η * h * η)) + s₂ • (η * h * η * h * η) - s₁ • (Ginv * (h * η * (h * η) * (h * η)))) +
        κ ^ 2 • (σ₃ • (η * h * η * h * η) - s₂ • (Ginv * (h * η * (h * η) * (h * η)))) -
        κ ^ 3 • (σ₃ • (Ginv * (h * η * (h * η) * (h * η))))) := by
  conv_lhs => rw [inverse_expansion η h Ginv κ hη hinv]
  module

variable {V W M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup M] [Module ℝ M]

/-- the terms of order `κ⁵` and higher in `P(𝔤, Q(Γ, Γ))`, divided by `κ⁵` -/
def colRem (Q : V →ₗ[ℝ] V →ₗ[ℝ] M) (P : W →ₗ[ℝ] M →ₗ[ℝ] ℝ) (η H J R3 : W) (C D E R4 : V)
    (κ : ℝ) : ℝ :=
    κ ^ 0 * (P η (Q C R4) + P η (Q D E) + P η (Q E D) + P η (Q R4 C) + P H (Q C E) + P H (Q D D) + P H (Q E C) + P J (Q C D) + P J (Q D C) + P R3 (Q C C)) +
    κ ^ 1 * (P η (Q D R4) + P η (Q E E) + P η (Q R4 D) + P H (Q C R4) + P H (Q D E) + P H (Q E D) + P H (Q R4 C) + P J (Q C E) + P J (Q D D) + P J (Q E C) + P R3 (Q C D) + P R3 (Q D C)) +
    κ ^ 2 * (P η (Q E R4) + P η (Q R4 E) + P H (Q D R4) + P H (Q E E) + P H (Q R4 D) + P J (Q C R4) + P J (Q D E) + P J (Q E D) + P J (Q R4 C) + P R3 (Q C E) + P R3 (Q D D) + P R3 (Q E C)) +
    κ ^ 3 * (P η (Q R4 R4) + P H (Q E R4) + P H (Q R4 E) + P J (Q D R4) + P J (Q E E) + P J (Q R4 D) + P R3 (Q C R4) + P R3 (Q D E) + P R3 (Q E D) + P R3 (Q R4 C)) +
    κ ^ 4 * (P H (Q R4 R4) + P J (Q E R4) + P J (Q R4 E) + P R3 (Q D R4) + P R3 (Q E E) + P R3 (Q R4 D)) +
    κ ^ 5 * (P J (Q R4 R4) + P R3 (Q E R4) + P R3 (Q R4 E)) +
    κ ^ 6 * (P R3 (Q R4 R4))

/-- **Collection of the powers of `κ`** in `P(𝔤, Q(Γ, Γ))`, with the explicit remainder `colRem`. -/
theorem collect (Q : V →ₗ[ℝ] V →ₗ[ℝ] M) (P : W →ₗ[ℝ] M →ₗ[ℝ] ℝ) (η H J R3 : W) (C D E R4 : V)
    (κ : ℝ) :
    P (η + κ • H + κ ^ 2 • J + κ ^ 3 • R3)
        (Q (κ • C + κ ^ 2 • D + κ ^ 3 • E + κ ^ 4 • R4) (κ • C + κ ^ 2 • D + κ ^ 3 • E + κ ^ 4 • R4)) =
      κ ^ 2 * P η (Q C C) + κ ^ 3 * (P H (Q C C) + P η (Q C D + Q D C)) +
      κ ^ 4 * (P J (Q C C) + P H (Q C D + Q D C) + P η (Q D D + Q C E + Q E C)) +
      κ ^ 5 * colRem Q P η H J R3 C D E R4 κ := by
  simp only [colRem, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-! ### Propositions S2.4 and S2.5 on the density -/

/-- the connection bilinear `Q_{μν}(A, B) = A^ρ_{μν} B^σ_{ρσ} − A^ρ_{μσ} B^σ_{νρ}` (Definition S2.3) -/
def Qbil : (ι → ι → ι → ℝ) →ₗ[ℝ] (ι → ι → ι → ℝ) →ₗ[ℝ] (ι → ι → ℝ) :=
  LinearMap.mk₂ ℝ (fun A B μ ν => ∑ ρ, ∑ σ, (A ρ μ ν * B σ ρ σ - A ρ μ σ * B σ ν ρ))
    (fun A A' B => by funext μ ν; simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun c A B => by
      funext μ ν; simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun A B B' => by funext μ ν; simp [mul_add, Finset.sum_add_distrib]; ring)
    (fun c A B => by
      funext μ ν; simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- the contraction `𝔤^{μν} X_{μν}` -/
def Pair : Matrix ι ι ℝ →ₗ[ℝ] (ι → ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun g X => ∑ μ, ∑ ν, g μ ν * X μ ν)
    (fun g g' X => by simp [add_mul, Finset.sum_add_distrib])
    (fun c g X => by simp [Finset.mul_sum, mul_assoc])
    (fun g X X' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c g X => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring)

/-- **Propositions S2.4 and S2.5 (density form).** For `G = η + κh` (`η² = 1`) with inverse
`Ginv`, derivative array `κ T`, and the determinant series `√−G = 1 + κ h/2 + κ²(h² − 2h·h)/8 + κ³σ₃`
(standard, quoted in the text), the boundary-stripped density
`√−G G^{μν} Q_{μν}(Γ, Γ)` has the coefficients `κ²: η·Q(C, C)` (`S₂`), `κ³: H·Q(C, C) + η·(Q(C, D) + Q(D, C))`
(`S₃`) and `κ⁴: J·Q(C, C) + H·(Q(C, D) + Q(D, C)) + η·(Q(D, D) + Q(C, E) + Q(E, C))` (`S₄`), with
`C`, `D`, `H` of Definition S2.3 and `J`, `E` of Proposition S2.5, and the explicit remainder
`κ⁵ colRem(…, R₃, R₄)` with `R₃`, `R₄` the exact third-order terms of the densitized inverse and the
connection. The left side is `√−G G^{μν} Q_{μν}(Γ, Γ)` when `σ₃` is the exact remainder of the cited
determinant series; the coefficients of `κ²`, `κ³`, `κ⁴` do not depend on `σ₃`, which enters only the
remainder. The text's `S_n` is `ζ_QEG = 2/κ²` times the `κⁿ` coefficient, integrated. -/
theorem s3_s4_coefficients (η h Ginv : Matrix ι ι ℝ) (T : ι → ι → ι → ℝ) (κ σ₃ : ℝ)
    (hη : η * η = 1) (hinv : Ginv * (η + κ • h) = 1) :
    let hh := trace (η * h)
    let hsq := trace (η * h * η * h)
    let C := (1 / 2 : ℝ) • contract η T
    let D := -contract (η * h) C
    let E := contract (η * h * (η * h)) C
    let H := (hh / 2) • η - η * h * η
    let J := η * h * η * h * η - (hh / 2) • (η * h * η) + ((hh ^ 2 - 2 * hsq) / 8) • η
    let X := Ginv * (h * η * (h * η) * (h * η))
    let s₁ := hh / 2
    let s₂ := (hh ^ 2 - 2 * hsq) / 8
    let R3 := σ₃ • η - s₂ • (η * h * η) + s₁ • (η * h * η * h * η) - X +
      κ • (-(σ₃ • (η * h * η)) + s₂ • (η * h * η * h * η) - s₁ • X) +
      κ ^ 2 • (σ₃ • (η * h * η * h * η) - s₂ • X) - κ ^ 3 • (σ₃ • X)
    let R4 := -(1 / 2 : ℝ) • contract X T
    Pair ((1 + κ * (hh / 2) + κ ^ 2 * ((hh ^ 2 - 2 * hsq) / 8) + κ ^ 3 * σ₃) • Ginv)
        (Qbil (chr Ginv (κ • T)) (chr Ginv (κ • T))) =
      κ ^ 2 * Pair η (Qbil C C) + κ ^ 3 * (Pair H (Qbil C C) + Pair η (Qbil C D + Qbil D C)) +
      κ ^ 4 * (Pair J (Qbil C C) + Pair H (Qbil C D + Qbil D C) +
        Pair η (Qbil D D + Qbil C E + Qbil E C)) +
      κ ^ 5 * colRem Qbil Pair η H J R3 C D E R4 κ := by
  intro hh hsq C D E H J X s₁ s₂ R3 R4
  rw [densitized_expansion η h Ginv κ (hh / 2) ((hh ^ 2 - 2 * hsq) / 8) σ₃ hη hinv,
    christoffel_expansion η h Ginv T κ hη hinv, collect]
  have hJ : ((hh ^ 2 - 2 * hsq) / 8) • η - (hh / 2) • (η * h * η) + η * h * η * h * η = J := by
    simp only [J]; abel
  rw [hJ]

/-- **Nonvacuity**: the hypotheses of `s3_s4_coefficients` hold with `η = 1`, `h = 1`, `κ = 1`,
`Ginv = ½`. -/
theorem s3_s4_nonvacuous :
    ∃ (η h Ginv : Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ), η * η = 1 ∧ Ginv * (η + κ • h) = 1 ∧ h ≠ 0 ∧ κ ≠ 0 := by
  refine ⟨1, 1, (1 / 2 : ℝ) • 1, 1, by simp, ?_, one_ne_zero, one_ne_zero⟩
  rw [one_smul, Matrix.smul_mul, Matrix.one_mul, ← two_smul ℝ (1 : Matrix (Fin 4) (Fin 4) ℝ), smul_smul]
  norm_num

end QEG.PaperII.ConnectionExpansion
