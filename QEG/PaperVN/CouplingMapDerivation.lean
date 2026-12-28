module

public import Mathlib
public import QEG.PaperV.Partials11
public import QEG.N.Principle.Flow

/-!
# Paper V: the one-step coupling map from the Gaussian blocking

Supp. Thm. `thm:qeguvcouplingmap`, through first order in `γ₄`.

* `WickMoments`: the Gaussian moments up to fourth order of a centred fast field (the conclusion
  of the Wick–Isserlis theorem, cited).
* `expect_D`, `expect_D2`, `expect_B2`, `expect_BD` and their integrability: the fast expectations
  `⟨D⟩ = Σ cₖkₖ`, `⟨D²⟩ = (Σ ck)² + 2Σ c²k²`, `⟨B²⟩ = Σ (cu)²k`, `⟨BD⟩ = 0`.
* `block_expectation`: the fast expectation of the block quartic, through `quartic_decomposition`.
* `blockedPotential`, `blockedPotential_eq`: the first-order blocked potential of the retained
  mode in closed form, with the tadpoles `3Θ + 18v_τ` and `κ_VΘ + 2κ_V²v_S` and the quartic ray
  `(3τ² + κ_V|S|²)²`.
* `massCoeff`, `massCoeffS`, `massCoeff_blocked`, `massCoeffS_blocked`: the trace and shear masses
  as second derivatives of the blocked potential; `engineering_mass`: the factor `2^{4-2r} = 4`.
* `qeg_carrier_flow_blocked`: the trace flow `μ'_τ = 4[μ_τ + γ₄(3Θ + 18v_τ)] + R_τ` derived from the
  blocking, and the carrier flow conclusions through `qeg_carrier_flow_coupling`.
-/

@[expose] public section

open MeasureTheory Matrix Finset

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω] {m : Type*} [Fintype m] [DecidableEq m]

/-- **Gaussian moments up to fourth order** of a centred random vector `y` with covariance `K`:
the conclusion of the Wick–Isserlis theorem (cited, `CITED.md`), together with the integrability
of the monomials of degree two to four. -/
structure WickMoments (P : Measure Ω) (y : Ω → m → ℝ) (K : Matrix m m ℝ) : Prop where
  int2 : ∀ i j, Integrable (fun ω => y ω i * y ω j) P
  int3 : ∀ i j k, Integrable (fun ω => y ω i * y ω j * y ω k) P
  int4 : ∀ i j k l, Integrable (fun ω => y ω i * y ω j * y ω k * y ω l) P
  m2 : ∀ i j, ∫ ω, y ω i * y ω j ∂P = K i j
  m3 : ∀ i j k, ∫ ω, y ω i * y ω j * y ω k ∂P = 0
  m4 : ∀ i j k l, ∫ ω, y ω i * y ω j * y ω k * y ω l ∂P =
    K i j * K k l + K i k * K j l + K i l * K j k

variable {P : Measure Ω} {y : Ω → m → ℝ}

theorem quad_diag (c : m → ℝ) (v w : m → ℝ) : v ⬝ᵥ (diagonal c *ᵥ w) = ∑ i, c i * (v i * w i) := by
  simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun i _ => by ring

/-- `E[yᵀ C y] = Σ cᵢ kᵢ` for diagonal `C = diag c`, `K = diag k`. -/
theorem expect_D (c k : m → ℝ) (hW : WickMoments P y (diagonal k)) :
    ∫ ω, y ω ⬝ᵥ (diagonal c *ᵥ y ω) ∂P = ∑ i, c i * k i := by
  simp_rw [quad_diag]
  rw [integral_finsetSum _ fun i _ => (hW.int2 i i).const_mul (c i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hW.m2]; simp

/-- `E[(yᵀ C y)²] = (Σ cᵢkᵢ)² + 2 Σ cᵢ²kᵢ²` (Wick). -/
theorem expect_D2 (c k : m → ℝ) (hW : WickMoments P y (diagonal k)) :
    ∫ ω, (y ω ⬝ᵥ (diagonal c *ᵥ y ω)) ^ 2 ∂P = (∑ i, c i * k i) ^ 2 + 2 * ∑ i, c i ^ 2 * k i ^ 2 := by
  have e : ∀ ω, (y ω ⬝ᵥ (diagonal c *ᵥ y ω)) ^ 2 =
      ∑ i, ∑ j, c i * c j * (y ω i * y ω i * y ω j * y ω j) := fun ω => by
    rw [quad_diag, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hW.int4 i i j j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (hW.int4 _ _ j j).const_mul _, integral_const_mul,
    hW.m4, diagonal_apply]
  have h1 : ∀ i j : m, c i * c j *
      ((((if True then k i else 0) * if True then k j else 0) +
        (if i = j then k i else 0) * if i = j then k i else 0) +
        (if i = j then k i else 0) * if i = j then k i else 0) =
      c i * k i * (c j * k j) + if i = j then 2 * (c j ^ 2 * k j ^ 2) else 0 := by
    intro i j; by_cases h : i = j
    · subst h; simp; ring
    · simp [h]; ring
  simp_rw [h1, sum_add_distrib, sum_ite_eq, Finset.mem_univ, if_true]
  rw [sq, sum_mul_sum, mul_sum]

/-- `E[(uᵀ C y)²] = Σ (cᵢuᵢ)² kᵢ` (Wick). -/
theorem expect_B2 (c k u : m → ℝ) (hW : WickMoments P y (diagonal k)) :
    ∫ ω, (u ⬝ᵥ (diagonal c *ᵥ y ω)) ^ 2 ∂P = ∑ i, (c i * u i) ^ 2 * k i := by
  have e : ∀ ω, (u ⬝ᵥ (diagonal c *ᵥ y ω)) ^ 2 =
      ∑ i, ∑ j, (c i * u i) * (c j * u j) * (y ω i * y ω j) := fun ω => by
    rw [quad_diag, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hW.int2 i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (hW.int2 _ j).const_mul _, integral_const_mul,
    hW.m2, diagonal_apply, mul_ite, mul_zero, sum_ite_eq, if_pos (mem_univ _)]
  exact sum_congr rfl fun i _ => by ring

/-- `E[(uᵀ C y)(yᵀ C y)] = 0` (odd moments vanish). -/
theorem expect_BD (c k u : m → ℝ) (hW : WickMoments P y (diagonal k)) :
    ∫ ω, (u ⬝ᵥ (diagonal c *ᵥ y ω)) * (y ω ⬝ᵥ (diagonal c *ᵥ y ω)) ∂P = 0 := by
  have e : ∀ ω, (u ⬝ᵥ (diagonal c *ᵥ y ω)) * (y ω ⬝ᵥ (diagonal c *ᵥ y ω)) =
      ∑ i, ∑ j, (c i * u i) * c j * (y ω i * y ω j * y ω j) := fun ω => by
    rw [quad_diag, quad_diag, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hW.int3 i j j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (hW.int3 _ j j).const_mul _, integral_const_mul,
    hW.m3, mul_zero, sum_const_zero]

theorem integrable_D (c k : m → ℝ) (hW : WickMoments P y (diagonal k)) :
    Integrable (fun ω => y ω ⬝ᵥ (diagonal c *ᵥ y ω)) P := by
  simp_rw [quad_diag]
  exact integrable_finsetSum _ fun i _ => (hW.int2 i i).const_mul (c i)

theorem integrable_D2 (c k : m → ℝ) (hW : WickMoments P y (diagonal k)) :
    Integrable (fun ω => (y ω ⬝ᵥ (diagonal c *ᵥ y ω)) ^ 2) P := by
  have e : (fun ω => (y ω ⬝ᵥ (diagonal c *ᵥ y ω)) ^ 2) =
      fun ω => ∑ i, ∑ j, c i * c j * (y ω i * y ω i * y ω j * y ω j) := funext fun ω => by
    rw [quad_diag, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hW.int4 i i j j).const_mul _

theorem integrable_B2 (c k u : m → ℝ) (hW : WickMoments P y (diagonal k)) :
    Integrable (fun ω => (u ⬝ᵥ (diagonal c *ᵥ y ω)) ^ 2) P := by
  have e : (fun ω => (u ⬝ᵥ (diagonal c *ᵥ y ω)) ^ 2) =
      fun ω => ∑ i, ∑ j, (c i * u i) * (c j * u j) * (y ω i * y ω j) := funext fun ω => by
    rw [quad_diag, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hW.int2 i j).const_mul _

theorem integrable_BD (c k u : m → ℝ) (hW : WickMoments P y (diagonal k)) :
    Integrable (fun ω => (u ⬝ᵥ (diagonal c *ᵥ y ω)) * (y ω ⬝ᵥ (diagonal c *ᵥ y ω))) P := by
  have e : (fun ω => (u ⬝ᵥ (diagonal c *ᵥ y ω)) * (y ω ⬝ᵥ (diagonal c *ᵥ y ω))) =
      fun ω => ∑ i, ∑ j, (c i * u i) * c j * (y ω i * y ω j * y ω j) := funext fun ω => by
    rw [quad_diag, quad_diag, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hW.int3 i j j).const_mul _

/-- **Fast expectation of the block quartic** (Supp. Thm. `thm:qeguvcouplingmap`): for fast fields
`y_c` (`Σ_c y_c = 0`) whose cells have the Gaussian moments of covariance `diag k` (Wick, cited),
`E[Σ_c (ξ_cᵀCξ_c)²]` with `ξ_c = a u + y_c` equals
`n a⁴ A² + n((Σck)² + 2Σc²k²) + 2a²A·n(Σck) + 4a²·n Σ(cu)²k`, `A = uᵀCu`, `n` cells. -/
theorem block_expectation {ι : Type*} [Fintype ι] [IsProbabilityMeasure P] (c k u : m → ℝ)
    (a : ℝ) (Y : Ω → ι → m → ℝ) (hsum : ∀ ω, ∑ j, Y ω j = 0)
    (hW : ∀ j, WickMoments P (fun ω => Y ω j) (diagonal k)) :
    ∫ ω, ∑ j, ((a • u + Y ω j) ⬝ᵥ (diagonal c *ᵥ (a • u + Y ω j))) ^ 2 ∂P =
      Fintype.card ι * a ^ 4 * (u ⬝ᵥ (diagonal c *ᵥ u)) ^ 2 +
      Fintype.card ι * ((∑ i, c i * k i) ^ 2 + 2 * ∑ i, c i ^ 2 * k i ^ 2) +
      2 * a ^ 2 * (u ⬝ᵥ (diagonal c *ᵥ u)) * (Fintype.card ι * ∑ i, c i * k i) +
      4 * a ^ 2 * (Fintype.card ι * ∑ i, (c i * u i) ^ 2 * k i) := by
  have hC : (diagonal c)ᵀ = diagonal c := diagonal_transpose c
  have hpt := fun ω => QEG.PaperV.Partials.quartic_decomposition univ (diagonal c) hC a u (Y ω)
    (hsum ω)
  simp_rw [hpt]
  have i1 : Integrable (fun ω => ∑ j, (Y ω j ⬝ᵥ (diagonal c *ᵥ Y ω j)) ^ 2) P :=
    integrable_finsetSum _ fun j _ => integrable_D2 c k (hW j)
  have i2 : Integrable (fun ω => ∑ j, Y ω j ⬝ᵥ (diagonal c *ᵥ Y ω j)) P :=
    integrable_finsetSum _ fun j _ => integrable_D c k (hW j)
  have i3 : Integrable (fun ω => ∑ j, (u ⬝ᵥ (diagonal c *ᵥ Y ω j)) ^ 2) P :=
    integrable_finsetSum _ fun j _ => integrable_B2 c k u (hW j)
  have i4 : Integrable (fun ω => ∑ j, (u ⬝ᵥ (diagonal c *ᵥ Y ω j)) *
      (Y ω j ⬝ᵥ (diagonal c *ᵥ Y ω j))) P :=
    integrable_finsetSum _ fun j _ => integrable_BD c k u (hW j)
  set K0 := (#(univ : Finset ι) : ℝ) * a ^ 4 * (u ⬝ᵥ (diagonal c *ᵥ u)) ^ 2
  set A := u ⬝ᵥ (diagonal c *ᵥ u)
  have j1 : Integrable (fun ω => K0 + ∑ j, (Y ω j ⬝ᵥ (diagonal c *ᵥ Y ω j)) ^ 2) P :=
    (integrable_const _).add i1
  have j2 : Integrable (fun ω => K0 + ∑ j, (Y ω j ⬝ᵥ (diagonal c *ᵥ Y ω j)) ^ 2 +
      2 * a ^ 2 * A * ∑ j, Y ω j ⬝ᵥ (diagonal c *ᵥ Y ω j)) P := j1.add (i2.const_mul _)
  have j3 : Integrable (fun ω => K0 + ∑ j, (Y ω j ⬝ᵥ (diagonal c *ᵥ Y ω j)) ^ 2 +
      2 * a ^ 2 * A * ∑ j, Y ω j ⬝ᵥ (diagonal c *ᵥ Y ω j) +
      4 * a ^ 2 * ∑ j, (u ⬝ᵥ (diagonal c *ᵥ Y ω j)) ^ 2) P := j2.add (i3.const_mul _)
  rw [integral_add j3 (i4.const_mul _), integral_add j2 (i3.const_mul _),
    integral_add j1 (i2.const_mul _), integral_add (integrable_const _) i1, integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => integrable_D2 c k (hW j),
    integral_finsetSum _ fun j _ => integrable_D c k (hW j),
    integral_finsetSum _ fun j _ => integrable_B2 c k u (hW j),
    integral_finsetSum _ fun j _ => integrable_BD c k u (hW j)]
  simp_rw [expect_D2 c k (hW _), expect_D c k (hW _), expect_B2 c k u (hW _),
    expect_BD c k u (hW _)]
  simp only [K0, card_univ]
  simp
  ring

/-- The trace–shear weight vector `(3, κ_V, κ_V, κ_V, κ_V, κ_V)` (`weightC`). -/
def wvec (κ : ℝ) : Fin 6 → ℝ := ![3, κ, κ, κ, κ, κ]

/-- The fast covariance vector `(v_τ, v_S, …, v_S)` (`covK`). -/
def kvec (vτ vS : ℝ) : Fin 6 → ℝ := ![vτ, vS, vS, vS, vS, vS]

/-- The first-order blocked potential of the retained mode `u = (τ, S)`:
`(μ_τ/2)τ² + (μ_S/2)|S|² + (γ₄/4) E[Σ_c (ξ_cᵀ C ξ_c)²]`, `ξ_c = u/√8 + y_c` (cumulant expansion of
the fast integral through first order in `γ₄`). -/
noncomputable def blockedPotential (P : Measure Ω) (Y : Ω → Fin 8 → Fin 6 → ℝ) (μτ μS γ κ : ℝ)
    (u : Fin 6 → ℝ) : ℝ :=
  μτ / 2 * u 0 ^ 2 + μS / 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) +
    γ * (1 / 4) * ∫ ω, ∑ j, (((1 / √8 : ℝ) • u + Y ω j) ⬝ᵥ
      (diagonal (wvec κ) *ᵥ ((1 / √8 : ℝ) • u + Y ω j))) ^ 2 ∂P

/-- **The blocked potential in closed form** (Supp. Thm. `thm:qeguvcouplingmap`): with
`Θ = 3v_τ + 5κ_V v_S`, `Ξ = 9v_τ² + 5κ_V²v_S²`,
`V_eff(u) = ½(μ_τ + γ₄(3Θ + 18v_τ))τ² + ½(μ_S + γ₄(κ_VΘ + 2κ_V²v_S))|S|²
  + (γ₄/32)(3τ² + κ_V|S|²)² + 2γ₄(Θ² + 2Ξ)`. -/
theorem blockedPotential_eq [IsProbabilityMeasure P] (Y : Ω → Fin 8 → Fin 6 → ℝ)
    (hsum : ∀ ω, ∑ j, Y ω j = 0) (μτ μS γ κ vτ vS : ℝ)
    (hW : ∀ j, WickMoments P (fun ω => Y ω j) (diagonal (kvec vτ vS))) (u : Fin 6 → ℝ) :
    let Θ := 3 * vτ + 5 * κ * vS
    let Ξ := 9 * vτ ^ 2 + 5 * κ ^ 2 * vS ^ 2
    let S2 := u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2
    blockedPotential P Y μτ μS γ κ u =
      1 / 2 * (μτ + γ * (3 * Θ + 18 * vτ)) * u 0 ^ 2 +
      1 / 2 * (μS + γ * (κ * Θ + 2 * κ ^ 2 * vS)) * S2 +
      γ / 32 * (3 * u 0 ^ 2 + κ * S2) ^ 2 + 2 * γ * (Θ ^ 2 + 2 * Ξ) := by
  intro Θ Ξ S2
  unfold blockedPotential
  rw [block_expectation (wvec κ) (kvec vτ vS) u (1 / √8) Y hsum hW]
  have h8 : (√8 : ℝ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have ha2 : (1 / √8 : ℝ) ^ 2 = 1 / 8 := by rw [div_pow, h8]; norm_num
  have ha4 : (1 / √8 : ℝ) ^ 4 = 1 / 64 := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, ha2]; norm_num
  simp only [quad_diag, wvec, kvec, Fin.sum_univ_six, Fintype.card_fin, ha2, ha4]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Θ, Ξ, S2]
  ring

/-- The mass coefficient of a retained potential: the second `τ`-derivative at the origin. -/
noncomputable def massCoeff (V : (Fin 6 → ℝ) → ℝ) : ℝ :=
  deriv (deriv fun t : ℝ => V (Pi.single 0 t)) 0

theorem deriv2_quartic (α β c0 : ℝ) :
    deriv (deriv fun t : ℝ => α * t ^ 2 + β * t ^ 4 + c0) 0 = 2 * α := by
  have h1 : deriv (fun t : ℝ => α * t ^ 2 + β * t ^ 4 + c0) = fun t => 2 * α * t + 4 * β * t ^ 3 := by
    funext t
    have hd : HasDerivAt (fun t : ℝ => α * t ^ 2 + β * t ^ 4 + c0) (2 * α * t + 4 * β * t ^ 3) t := by
      have := (((hasDerivAt_pow 2 t).const_mul α).add ((hasDerivAt_pow 4 t).const_mul β)).add_const c0
      convert this using 1; push_cast; ring
    exact hd.deriv
  rw [h1]
  have hd : HasDerivAt (fun t : ℝ => 2 * α * t + 4 * β * t ^ 3) (2 * α) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul (2 * α)).add ((hasDerivAt_pow 3 (0:ℝ)).const_mul (4 * β))
    convert this using 1
    · funext t; simp
    · simp
  exact hd.deriv

/-- **The trace mass of the blocked potential**: `massCoeff V_eff = μ_τ + γ₄(3Θ + 18v_τ)`. -/
theorem massCoeff_blocked [IsProbabilityMeasure P] (Y : Ω → Fin 8 → Fin 6 → ℝ)
    (hsum : ∀ ω, ∑ j, Y ω j = 0) (μτ μS γ κ vτ vS : ℝ)
    (hW : ∀ j, WickMoments P (fun ω => Y ω j) (diagonal (kvec vτ vS))) :
    massCoeff (blockedPotential P Y μτ μS γ κ) =
      μτ + γ * (3 * (3 * vτ + 5 * κ * vS) + 18 * vτ) := by
  unfold massCoeff
  have e : (fun t : ℝ => blockedPotential P Y μτ μS γ κ (Pi.single 0 t)) =
      fun t => (1 / 2 * (μτ + γ * (3 * (3 * vτ + 5 * κ * vS) + 18 * vτ))) * t ^ 2 +
        (γ / 32 * 9) * t ^ 4 +
        2 * γ * ((3 * vτ + 5 * κ * vS) ^ 2 + 2 * (9 * vτ ^ 2 + 5 * κ ^ 2 * vS ^ 2)) := by
    funext t
    rw [blockedPotential_eq Y hsum μτ μS γ κ vτ vS hW]
    simp [Pi.single_apply]
    ring
  rw [e, deriv2_quartic]; ring

/-- The shear mass coefficient: the second derivative along one shear direction. -/
noncomputable def massCoeffS (V : (Fin 6 → ℝ) → ℝ) : ℝ :=
  deriv (deriv fun t : ℝ => V (Pi.single 1 t)) 0

/-- **The shear mass of the blocked potential**: `massCoeffS V_eff = μ_S + γ₄(κ_VΘ + 2κ_V²v_S)`
(eq. `eq:qeguvshearflow` before the engineering factor). -/
theorem massCoeffS_blocked [IsProbabilityMeasure P] (Y : Ω → Fin 8 → Fin 6 → ℝ)
    (hsum : ∀ ω, ∑ j, Y ω j = 0) (μτ μS γ κ vτ vS : ℝ)
    (hW : ∀ j, WickMoments P (fun ω => Y ω j) (diagonal (kvec vτ vS))) :
    massCoeffS (blockedPotential P Y μτ μS γ κ) =
      μS + γ * (κ * (3 * vτ + 5 * κ * vS) + 2 * κ ^ 2 * vS) := by
  unfold massCoeffS
  have e : (fun t : ℝ => blockedPotential P Y μτ μS γ κ (Pi.single 1 t)) =
      fun t => (1 / 2 * (μS + γ * (κ * (3 * vτ + 5 * κ * vS) + 2 * κ ^ 2 * vS))) * t ^ 2 +
        (γ / 32 * κ ^ 2) * t ^ 4 +
        2 * γ * ((3 * vτ + 5 * κ * vS) ^ 2 + 2 * (9 * vτ ^ 2 + 5 * κ ^ 2 * vS ^ 2)) := by
    funext t
    rw [blockedPotential_eq Y hsum μτ μS γ κ vτ vS hW]
    simp [Pi.single_apply]
    ring
  rw [e, deriv2_quartic]; ring

/-- The engineering factor `2^{d+1-r(d-1)}` of a degree-`2r` monomial at `d = 3`, `z = 1`, for the
mass (`r = 1`). -/
theorem engineering_mass : (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) = 4 := by norm_num

/-- **The carrier flow from the Gaussian blocking** (Supp. Thm. `thm:qeguvcouplingmap`, eq.
`eq:qeguvtraceflow`): if at each step the fast fields of the block have the Gaussian moments of
covariance `diag(v_τ, v_S, …)` with `v = 𝔳(μ)` (Wick, cited) and the next trace mass is the
engineering factor `2^{d+1-r(d-1)} = 4` times the mass coefficient of the first-order blocked
potential plus the remainder, then the trace flow `μ'_τ = 4[μ_τ + γ₄(3Θ + 18v_τ)] + R_τ` is
derived, and with the window and the remainder bound the rescaled mass converges, with the pole
condition (`qeg_carrier_flow_coupling`). -/
theorem qeg_carrier_flow_blocked (κ K Rb : ℝ) (hκ : 0 ≤ κ) (hK : κ ≤ K) (μτ μS R : ℕ → ℝ)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μτ n)) (QEG.N.Principle.vfast (μS n)))))
    (hwin : ∀ n, -(1 / 2) ≤ μτ n ∧ -(1 / 2) ≤ μS n) (hR : ∀ n, |R n| ≤ Rb)
    (hflow : ∀ n, μτ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μτ n) (μS n) QEG.N.Principle.gammaQEG κ) + R n) :
    let f := fun n => QEG.N.Principle.tadTrace κ (μτ n) (μS n) + R n / (4 * QEG.N.Principle.gammaQEG)
    Summable (fun k => (4:ℝ)⁻¹ ^ k * f k) ∧
      Filter.Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μτ n) Filter.atTop
        (nhds (μτ 0 + QEG.N.Principle.gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k)) ∧
      ∀ target : ℝ, Filter.Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μτ n) Filter.atTop (nhds target) ↔
        μτ 0 = target - QEG.N.Principle.gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k := by
  have hstep : ∀ n, μτ (n + 1) = 4 * (μτ n + QEG.N.Principle.gammaQEG *
      QEG.N.Principle.tadTrace κ (μτ n) (μS n)) + R n := fun n => by
    have := hP n
    rw [hflow n, engineering_mass, massCoeff_blocked (Y n) (hsum n) _ _ _ _ _ _ (hW n)]
    rfl
  exact QEG.N.Principle.qeg_carrier_flow_coupling κ K Rb hκ hK μτ μS R hwin hR hstep

end QEG.PaperVN.Blocking
