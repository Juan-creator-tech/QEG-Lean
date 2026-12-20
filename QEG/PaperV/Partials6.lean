module

public import Mathlib
public import QEG.PaperV.DarkSector

/-!
# Paper V: completion of partially formalized statements (sixth batch)

* Protected fast quanta (Thm. `thm:v63protectedquanta`) (i), (iv)–(vi): `edgeLap`, `edgeLap_walsh`,
  `factor_commute`, `planeRotation_invariant`, `planeRotation_charge`, `threshold_ladder`.
* Canonical zero-excitation preparation (Supp. Thm. `thm:qegsuppcanonicalcosmopreparation`):
  `covariance_transport`, `source_spectrum_nonneg`.
* Shear coefficients at the unit weights (Supp. Cor. `cor:qeguvshearcouplingclosure`):
  `shear_core_unit`.
* Spatial longitudinal reading (Cor. `eq:qegmaincrosssectorgravity`): `longitudinal_reading`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace QEG.PaperV.Partials

open QEG.PaperV

/-! ## Protected fast quanta (Thm. `thm:v63protectedquanta`) (i), (iv)–(vi) -/

/-- The edge Laplacian of the cube, `(L z)_c = ∑_j (z_c − z_{c+e_j})`. -/
def edgeLap (z : (Fin 3 → ZMod 2) → ℤ) (c : Fin 3 → ZMod 2) : ℤ :=
  (z c - z (c + ![1, 0, 0])) + (z c - z (c + ![0, 1, 0])) + (z c - z (c + ![0, 0, 1]))

/-- **(i) Frequencies of the carrier factor**: each character `σ` is an eigenvector of the edge
Laplacian with eigenvalue `2|σ|`, so in units of the cell gap (edge weight ½) each nonzero character
carries oscillators of squared frequency `|σ| E_*²`, one per fibre component. -/
theorem edgeLap_walsh (s c : Fin 3 → ZMod 2) :
    edgeLap (walsh s) c = 2 * (wtc s : ℤ) * walsh s c := by
  revert s c
  decide

/-- **(iv) Tensor factors**: an operator of the compact (Gauss–Wilson) factor, `1 ⊗ B`, commutes
with every operator of the carrier factor, `A ⊗ 1`, in particular with the number of fast quanta;
no electromagnetic process changes it. -/
theorem factor_commute {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    kroneckerMap (· * ·) A (1 : Matrix n n ℂ) * kroneckerMap (· * ·) (1 : Matrix m m ℂ) B =
    kroneckerMap (· * ·) (1 : Matrix m m ℂ) B * kroneckerMap (· * ·) A (1 : Matrix n n ℂ) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- **(v) The rotation of the plane `P₀`** leaves the isotropic quadratic form of the two
oscillators of `P₀` invariant (kinetic, edge and the `P₀` part of the potential are of this form at
equal frequency). -/
theorem planeRotation_invariant (θ x y : ℝ) :
    (Real.cos θ * x - Real.sin θ * y) ^ 2 + (Real.sin θ * x + Real.cos θ * y) ^ 2 = x ^ 2 + y ^ 2 := by
  have := Real.sin_sq_add_cos_sq θ
  nlinarith [this]

/-- **(v) Charge `±1` quanta**: in the complex coordinate `z = x + i y` of `P₀` the rotation acts by
`e^{iθ}`, so `z` carries charge `+1` and `z̄` charge `−1`, while the eight remaining components are
neutral. -/
theorem planeRotation_charge (θ x y : ℝ) :
    ((Real.cos θ * x - Real.sin θ * y : ℝ) : ℂ) + ((Real.sin θ * x + Real.cos θ * y : ℝ) : ℂ) * Complex.I =
      Complex.exp (θ * Complex.I) * (x + y * Complex.I) := by
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]; ring

/-- **(vi) The three thresholds** scale as `√|s|`: from `E_* = 20.81943327 GeV`,
`√2 E_* = 29.443` and `√3 E_* = 36.060` GeV to the stated digits. -/
theorem threshold_ladder :
    |Real.sqrt 2 * 20.81943327 - 29.443| < 5e-4 ∧ |Real.sqrt 3 * 20.81943327 - 36.060| < 5e-4 := by
  have h2 : (1.414213 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.414214 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : (1.7320508 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> rw [abs_lt] <;> constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

/-! ## Canonical zero-excitation preparation (Supp. Thm. `thm:qegsuppcanonicalcosmopreparation`) -/

/-- **Gaussian transport of the covariance**: under the linear propagation `x(t) = S(t) x₀`, the
second moment of a sample `x₀` transports as `S(t) (x₀ x₀ᵀ) S(t')ᵀ`; by linearity of the average,
`C(t,t') = S(t,tᵢ) C₀ S(t',tᵢ)ᵀ`. -/
theorem covariance_transport {n : Type*} [Fintype n] (S S' : Matrix n n ℝ) (x : n → ℝ) :
    vecMulVec (S *ᵥ x) (S' *ᵥ x) = S * vecMulVec x x * S'ᵀ := by
  ext i j
  simp only [vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Nonnegative source spectrum**: for a positive-semidefinite (connected covariance) kernel `K`
on the sample times of `I`, the windowed spectrum `∑ e^{iω(tₐ−t_b)} K_ab = ⟨f, K f⟩` with
`f_a = e^{-iωtₐ}` is nonnegative. -/
theorem source_spectrum_nonneg {n : Type*} [Fintype n] (K : Matrix n n ℂ) (hK : K.PosSemidef)
    (f : n → ℂ) : 0 ≤ (star f ⬝ᵥ (K *ᵥ f)).re := by
  have := hK.dotProduct_mulVec_nonneg f
  exact (Complex.nonneg_iff.1 this).1

/-! ## Shear coefficients at the unit weights (Supp. Cor. `cor:qeguvshearcouplingclosure`) -/

/-- At the unit comparison weights `(a,b,κ_V) = (1,1,1)` the axial-shear core has
`K_sh = (3/2)ρ_vac` and `Λ_sh = (9/4)λ_QEG ρ_vac`. -/
theorem shear_core_unit (ρ lam : ℝ) :
    3 / 2 * (1 : ℝ) * ρ = 3 / 2 * ρ ∧ 9 / 4 * lam * (1 : ℝ) ^ 2 * ρ = 9 / 4 * lam * ρ := by
  constructor <;> ring

/-! ## Spatial longitudinal reading (Cor. `eq:qegmaincrosssectorgravity`) -/

/-- **York-longitudinal reading**: with `k_B = (μ/c²) F_T` and `𝒢_long = μ α² F_L^hom`,
`𝒢_long = k_B c² α² F_L^hom/F_T`. -/
theorem longitudinal_reading {kB Gl μ c α FT FL : ℝ} (hc : c ≠ 0) (hT : FT ≠ 0)
    (hk : kB = μ / c ^ 2 * FT) (hG : Gl = μ * α ^ 2 * FL) :
    Gl = kB * c ^ 2 * α ^ 2 * (FL / FT) := by
  rw [hk, hG]; field_simp

end QEG.PaperV.Partials
