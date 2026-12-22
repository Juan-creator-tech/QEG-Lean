module

public import QEG.PaperI.RealizationNoether
public import QEG.PaperI.PrimitiveBlock

/-!
# Paper I, Proposition «Covariant symplectic structure of the carrier action» (l. 3796): the reduced form on
the realization

«The density is fixed by `𝒮⁽²⁾` up to a horizontal boundary term»: among the densities with the symbol of the
realization there is the one symmetric in the derivative indices and in the components (`fullCoeff`). «On TT data the
trace and divergence terms of the Fierz–Pauli density vanish, `Θ` reduces to `π^{ij}δh^TT_{ij}`, and `ω` to» the
reduced form. In flat coordinates adapted to the history direction, on fields with `h_{0μ} = 0` and `tr h = 0`:

* `coeff_zero_zero`: `C^{00}(x, y) = κ x·y`, `κ ≠ 0`;
* `coeff_zero_space`: `C^{0i}(x, y) = 0`;
* `reduced_symplectic`: the symplectic current of the realization is `ω⁰ = κ Σ (∂_t h₁ h₂ − ∂_t h₂ h₁)`.
-/

@[expose] public section

open Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Density

namespace QEG.PaperI

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "N" n => Fintype.card (Idx n × Idx n)

/-- The density coefficients symmetric in the derivative indices and in the components. -/
noncomputable def fullCoeff (cd : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ) : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ :=
  fun μ ν p q => (cd μ ν p q + cd ν μ p q + (cd μ ν q p + cd ν μ q p)) / 4

theorem fullCoeff_deriv (cd : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ) (μ ν p q) :
    fullCoeff cd μ ν p q = fullCoeff cd ν μ p q := by simp only [fullCoeff]; ring

theorem fullCoeff_comp (cd : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ) (μ ν p q) :
    fullCoeff cd μ ν p q = fullCoeff cd μ ν q p := by simp only [fullCoeff]; ring

theorem full_sum (cd : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ) (k : Idx n → ℝ) (p q : Fin (N n)) :
    ∑ μ, ∑ ν, fullCoeff cd μ ν p q * k μ * k ν =
      ((∑ μ, ∑ ν, cd μ ν p q * k μ * k ν) + ∑ μ, ∑ ν, cd μ ν q p * k μ * k ν) / 2 := by
  have hsw : ∀ p q, ∑ μ, ∑ ν, cd ν μ p q * k μ * k ν = ∑ μ, ∑ ν, cd μ ν p q * k μ * k ν := fun p q => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by ring
  have e : ∑ μ, ∑ ν, fullCoeff cd μ ν p q * k μ * k ν = ((∑ μ, ∑ ν, cd μ ν p q * k μ * k ν) +
      (∑ μ, ∑ ν, cd ν μ p q * k μ * k ν) + ((∑ μ, ∑ ν, cd μ ν q p * k μ * k ν) +
      ∑ μ, ∑ ν, cd ν μ q p * k μ * k ν)) / 4 := by
    simp only [fullCoeff, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [e, hsw, hsw]; ring

/-- **The symmetric density is a density of the realization.** -/
theorem AnalyticRealization.full_density {M : CarrierModel} (R : AnalyticRealization M n) (hU : Cited.SymbolUnique (W n))
    (cd : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ) (hcd : densitySym cd = R.K) : densitySym (fullCoeff cd) = R.K := by
  funext y; ext p q
  have hK : ∀ p q, R.K y p q = ((4 * Real.pi ^ 2 * ∑ μ, ∑ ν, cd μ ν p q * y μ * y ν : ℝ) : ℂ) := by
    intro p q; rw [← hcd]; rfl
  have hherm := symbol_hermitian hU R.D R.toFlatRealization.D_symm R.K R.K_symbol R.K_cont R.K_bound y
  have hsym : ∑ μ, ∑ ν, cd μ ν q p * y μ * y ν = ∑ μ, ∑ ν, cd μ ν p q * y μ * y ν := by
    have := congrFun (congrFun hherm p) q
    rw [Matrix.conjTranspose_apply, hK, hK, Complex.star_def, Complex.conj_ofReal] at this
    have h4 : (4 * Real.pi ^ 2) ≠ 0 := by positivity
    exact mul_left_cancel₀ h4 (by exact_mod_cast this)
  rw [hK]
  show ((4 * Real.pi ^ 2 * ∑ μ, ∑ ν, fullCoeff cd μ ν p q * y μ * y ν : ℝ) : ℂ) = _
  rw [full_sum cd (fun i => y i), hsym]
  congr 2; ring

/-- The tensor with components `x`. -/
noncomputable def tens (x : Fin (N n) → ℝ) : Matrix (Idx n) (Idx n) ℝ := Matrix.of fun i j => x (eP (i, j))

/-- The block form of the coefficients at one covector. -/
noncomputable def coeffForm (C : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ) (k : Idx n → ℝ) (x : Fin (N n) → ℝ) : ℝ :=
  ∑ p, ∑ q, (∑ μ, ∑ ν, C μ ν p q * k μ * k ν) * x p * x q

theorem coeffForm_full (cd : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ) (k : Idx n → ℝ) (x : Fin (N n) → ℝ) :
    4 * Real.pi ^ 2 * coeffForm (fullCoeff cd) k x = symbolQ (c6 cd) k (tens x) := by
  rw [symbolQ_c6]
  have h1 : ∑ i, ∑ j, tens x i.1 i.2 * Kd cd k i j * tens x j.1 j.2 =
      ∑ p, ∑ q, x p * (4 * Real.pi ^ 2 * ∑ μ, ∑ ν, cd μ ν p q * k μ * k ν) * x q := by
    rw [← Equiv.sum_comp eP]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp eP]
    rfl
  rw [h1]
  have h2 : ∑ p, ∑ q, (∑ μ, ∑ ν, cd μ ν q p * k μ * k ν) * x p * x q =
      ∑ p, ∑ q, (∑ μ, ∑ ν, cd μ ν p q * k μ * k ν) * x p * x q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have h3 : coeffForm (fullCoeff cd) k x = ∑ p, ∑ q, (∑ μ, ∑ ν, cd μ ν p q * k μ * k ν) * x p * x q := by
    have : coeffForm (fullCoeff cd) k x = ((∑ p, ∑ q, (∑ μ, ∑ ν, cd μ ν p q * k μ * k ν) * x p * x q) +
        ∑ p, ∑ q, (∑ μ, ∑ ν, cd μ ν q p * k μ * k ν) * x p * x q) / 2 := by
      simp only [coeffForm, full_sum]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [this, h2]; ring
  rw [h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **The values of the TT sector** (`h_{0μ} = 0`, `tr h = 0`; the condition `∂^i h_{ij} = 0` is not needed here), in flat
coordinates with comparison `diag σ` and history direction `z`:
symmetric, `h_{zμ} = 0`, `tr h = 0`. -/
structure IsTTval (σ : Idx n → ℝ) (z : Idx n) (x : Fin (N n) → ℝ) : Prop where
  symm : ∀ i j, x (eP (i, j)) = x (eP (j, i))
  zero : ∀ i, x (eP (i, z)) = 0
  trace : ∑ i, σ i * x (eP (i, i)) = 0

theorem IsTTval.add {σ : Idx n → ℝ} {z : Idx n} {x y : Fin (N n) → ℝ} (hx : IsTTval σ z x) (hy : IsTTval σ z y) (c : ℝ) :
    IsTTval σ z (x + c • y) := by
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hx.symm i j, hy.symm i j]
  · simp [hx.zero, hy.zero]
  · have : ∑ i, σ i * (x + c • y) (eP (i, i)) = (∑ i, σ i * x (eP (i, i))) + c * ∑ i, σ i * y (eP (i, i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hx.trace, hy.trace]; ring

section
variable {σ : Idx n → ℝ} {z : Idx n} {x : Fin (N n) → ℝ}

theorem tens_mul (x : Fin (N n) → ℝ) (v : Idx n → ℝ) (i : Idx n) : (tens x *ᵥ v) i = ∑ j, x (eP (i, j)) * v j := rfl

/-- The Fierz–Pauli form on TT values, at `a e_z + b e_i`: the cross term vanishes. -/
theorem lgen_TT (hx : IsTTval σ z x) (i : Idx n) (hi : i ≠ z) (a b : ℝ) :
    Lgen (M := diagonal σ) ![-1, 2, -2, 1] (Pi.single z a + Pi.single i b) (tens x) =
      -((σ z * a ^ 2 + σ i * b ^ 2) * trace (diagonal σ * tens x * diagonal σ * tens x)) +
        b ^ 2 * (2 * I2 (diagonal σ) (Pi.single i 1) (tens x)) := by
  have htr : trace (diagonal σ * tens x) = 0 := by
    rw [← hx.trace]; simp [Matrix.trace, tens, Matrix.diagonal_mul]
  have hv : tens x *ᵥ (diagonal σ *ᵥ (Pi.single z a + Pi.single i b)) = b • (tens x *ᵥ (diagonal σ *ᵥ Pi.single i 1)) := by
    funext l
    rw [Pi.smul_apply, tens_mul, tens_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mulVec_diagonal, Pi.add_apply, smul_eq_mul]
    by_cases hj : j = z
    · subst hj; rw [hx.zero]; ring
    · by_cases hji : j = i
      · subst hji; simp [Pi.single_apply, hj]; ring
      · simp [Pi.single_apply, hj, hji]
  have hk : k2 (diagonal σ) (Pi.single z a + Pi.single i b) = σ z * a ^ 2 + σ i * b ^ 2 := by
    have hz : z ≠ i := hi.symm
    unfold k2
    rw [add_dotProduct, single_dotProduct, single_dotProduct]
    simp only [mulVec_diagonal, Pi.add_apply, Pi.single_eq_same, Pi.single_apply, hi, hz, if_false]
    ring
  have h2 : I2 (diagonal σ) (Pi.single z a + Pi.single i b) (tens x) = b ^ 2 * I2 (diagonal σ) (Pi.single i 1) (tens x) := by
    unfold I2
    rw [hv, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  simp only [Lgen, I1, I3, I4, h2, htr, hk]
  simp
  ring

/-- On TT values with transverse signs `s = ±1`, `tr(G⁻¹HG⁻¹H) = Σ x²`. -/
theorem trace_TT (hx : IsTTval σ z x) {s : ℝ} (hs : ∀ i, i ≠ z → σ i = s) (hs2 : s ^ 2 = 1) :
    trace (diagonal σ * tens x * diagonal σ * tens x) = ∑ p, x p ^ 2 := by
  have e : ∑ p, x p ^ 2 = ∑ i, ∑ j, x (eP (i, j)) ^ 2 := by
    rw [← Equiv.sum_comp eP, Fintype.sum_prod_type]
  rw [e]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  show σ i * x (eP (i, j)) * σ j * x (eP (j, i)) = _
  rw [hx.symm j i]
  by_cases hj : j = z
  · subst hj; rw [hx.zero]; ring
  · by_cases hi : i = z
    · subst hi; rw [hx.symm, hx.zero]; ring
    · rw [hs i hi, hs j hj]; linear_combination x (eP (i, j)) ^ 2 * hs2

end

theorem coeffForm_single (C : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ) (hC : ∀ μ ν p q, C μ ν p q = C ν μ p q)
    {z i : Idx n} (hi : i ≠ z) (a b : ℝ) (x : Fin (N n) → ℝ) :
    coeffForm C (Pi.single z a + Pi.single i b) x = a ^ 2 * (∑ p, ∑ q, C z z p q * x p * x q) +
      2 * a * b * (∑ p, ∑ q, C z i p q * x p * x q) + b ^ 2 * ∑ p, ∑ q, C i i p q * x p * x q := by
  have h : ∀ p q, ∑ μ, ∑ ν, C μ ν p q * (Pi.single z a + Pi.single i b : Idx n → ℝ) μ * (Pi.single z a + Pi.single i b : Idx n → ℝ) ν =
      a ^ 2 * C z z p q + 2 * a * b * C z i p q + b ^ 2 * C i i p q := by
    intro p q
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hC i z]; ring
  simp only [coeffForm, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- A symmetric bilinear form on a subspace of values is determined by its quadratic form. -/
theorem polar_coeff (B : Fin (N n) → Fin (N n) → ℝ) (hB : ∀ p q, B p q = B q p) (κ : ℝ) {σ : Idx n → ℝ} {z : Idx n}
    (h : ∀ x, IsTTval σ z x → ∑ p, ∑ q, B p q * x p * x q = κ * ∑ p, x p ^ 2) {x y : Fin (N n) → ℝ}
    (hx : IsTTval σ z x) (hy : IsTTval σ z y) : ∑ p, ∑ q, B p q * (y q * x p) = κ * ∑ p, y p * x p := by
  have h1 := h _ (hx.add hy 1)
  have h2 := h _ (hx.add hy (-1))
  have hs : ∑ p, ∑ q, B p q * (y p * x q) = ∑ p, ∑ q, B p q * (y q * x p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hB q p]
  have e1 : (∑ p, ∑ q, B p q * (x + (1 : ℝ) • y) p * (x + (1 : ℝ) • y) q) - ∑ p, ∑ q, B p q * (x + (-1 : ℝ) • y) p * (x + (-1 : ℝ) • y) q =
      2 * (∑ p, ∑ q, B p q * (y q * x p)) + 2 * ∑ p, ∑ q, B p q * (y p * x q) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : (κ * ∑ p, (x + (1 : ℝ) • y) p ^ 2) - κ * ∑ p, (x + (-1 : ℝ) • y) p ^ 2 = 4 * (κ * ∑ p, y p * x p) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2, e2, hs] at e1
  linarith

namespace PrimitiveRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- **The two coefficient conditions on TT values**, for the symmetric density of the realization in flat
coordinates adapted to the history direction `z`: `C^{zz}(x, y) = κ x·y` with `κ ≠ 0`, and `C^{zi}(x, y) = 0`. -/
theorem coeff_TT (R : PrimitiveRealization hODE M n) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (W n)) {σ : Idx n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hG : R.G = diagonal σ) (z : Idx n)
    {s : ℝ} (hs : ∀ i, i ≠ z → σ i = s) (hs2 : s ^ 2 = 1) :
    ∃ C : Idx n → Idx n → Fin (N n) → Fin (N n) → ℝ, densitySym C = R.K ∧ (∀ μ ν p q, C μ ν p q = C ν μ p q) ∧
      (∀ μ ν p q, C μ ν p q = C μ ν q p) ∧ ∃ κ : ℝ, κ ≠ 0 ∧
      (∀ x y, IsTTval σ z x → IsTTval σ z y → ∑ p, ∑ q, C z z p q * (y q * x p) = κ * ∑ p, y p * x p) ∧
      ∀ i, i ≠ z → ∀ x y, IsTTval σ z x → IsTTval σ z y → ∑ p, ∑ q, C z i p q * (y q * x p) = 0 := by
  obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
  have hGi : R.G⁻¹ = diagonal σ := by
    rw [hG]
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rcases hσ i with h | h <;> rw [h] <;> norm_num
  have hπ : (4 * Real.pi ^ 2) ≠ 0 := by positivity
  have key : ∀ x, IsTTval σ z x → ∀ i, i ≠ z → ∀ a b : ℝ,
      4 * Real.pi ^ 2 * coeffForm (fullCoeff cd) (Pi.single z a + Pi.single i b) x =
        u * (-((σ z * a ^ 2 + σ i * b ^ 2) * ∑ p, x p ^ 2) + b ^ 2 * (2 * I2 (diagonal σ) (Pi.single i 1) (tens x))) := by
    intro x hx i hi a b
    have hsymm : (tens x)ᵀ = tens x := by ext i j; exact hx.symm j i
    rw [coeffForm_full, hu _ _ hsymm, hGi, lgen_TT hx i hi, trace_TT hx hs hs2]
  have hzi : ∀ i, i ≠ z → ∀ x, IsTTval σ z x → ∑ p, ∑ q, fullCoeff cd z i p q * x p * x q = 0 := by
    intro i hi x hx
    have k1 := key x hx i hi 1 1
    have k2 := key x hx i hi 1 (-1)
    rw [coeffForm_single _ (fullCoeff_deriv cd) hi] at k1 k2
    have : 4 * Real.pi ^ 2 * (4 * ∑ p, ∑ q, fullCoeff cd z i p q * x p * x q) = 0 := by linear_combination k1 - k2
    have := (mul_eq_zero.1 this).resolve_left hπ
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Idx n, i ≠ z := by
    by_cases h : z = .inl 0
    · exact ⟨.inl 1, by rw [h]; simp⟩
    · exact ⟨.inl 0, fun h' => h h'.symm⟩
  have hσz : σ z ≠ 0 := by rcases hσ z with h | h <;> rw [h] <;> norm_num
  refine ⟨fullCoeff cd, R.toAnalyticRealization.full_density hU cd hcd, fullCoeff_deriv cd, fullCoeff_comp cd,
    -(u * σ z) / (4 * Real.pi ^ 2), div_ne_zero (neg_ne_zero.2 (mul_ne_zero hu0 hσz)) hπ, fun x y hx hy => ?_,
    fun i hi x y hx hy => ?_⟩
  · refine polar_coeff (fullCoeff cd z z) (fullCoeff_comp cd z z) _ (fun x hx => ?_) hx hy
    have k1 := key x hx i₀ hi₀ 1 0
    rw [coeffForm_single _ (fullCoeff_deriv cd) hi₀] at k1
    rw [div_mul_eq_mul_div, eq_div_iff hπ]
    linear_combination k1
  · have := polar_coeff (fullCoeff cd z i) (fullCoeff_comp cd z i) 0 (fun x hx => by rw [hzi i hi x hx, zero_mul]) hx hy
    rw [this, zero_mul]

/-- **The density of the reduced symplectic form of the realization** (Proposition l. 3796, first expression of `Ω_red`).
That the coordinates are adapted (`hG`, equal transverse signs) is a hypothesis on the chart of the realization. In flat coordinates
adapted to the history direction, on the four-dimensional chart, the symplectic current of the realization's density on
transverse traceless fields is `ω⁰ = κ Σ (∂_t h₁ h₂ − ∂_t h₂ h₁)`, `κ ≠ 0`: the momentum conjugate to `h^TT` is
`κ ∂_t h^TT`. -/
theorem reduced_symplectic (R : PrimitiveRealization hODE M 2) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (W 2)) {σ : Idx 2 → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hG : R.G = diagonal σ)
    (e : Idx 2 ≃ Fin 4) {s : ℝ} (hs : ∀ i, i ≠ e.symm 0 → σ i = s) (hs2 : s ^ 2 = 1) :
    ∃ C : Idx 2 → Idx 2 → Fin (N 2) → Fin (N 2) → ℝ, densitySym C = R.K ∧ (∀ μ ν p q, C μ ν p q = C ν μ q p) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ ∀ h₁ h₂ : Symplectic.ST → Fin (N 2) → ℝ, (∀ p, DifferentiableAt ℝ h₁ p) →
        (∀ p, DifferentiableAt ℝ h₂ p) → (∀ p, IsTTval σ (e.symm 0) (h₁ p)) → (∀ p, IsTTval σ (e.symm 0) (h₂ p)) →
        ∀ p, Symplectic.curr (fun μ ν => C (e.symm μ) (e.symm ν)) h₁ h₂ 0 p =
          κ * ∑ a, (Symplectic.d1 h₁ 0 p a * h₂ p a - Symplectic.d1 h₂ 0 p a * h₁ p a) := by
  obtain ⟨C, hC, hC1, hC2, κ, hκ, h00, h0i⟩ := R.coeff_TT hFFT hU hσ hG (e.symm 0) hs hs2
  refine ⟨C, hC, fun μ ν p q => by rw [hC1, hC2], κ, hκ, fun h₁ h₂ hd₁ hd₂ hL₁ hL₂ p => ?_⟩
  -- the constraints as a matrix
  let c : (Idx 2 × Idx 2) ⊕ Idx 2 ⊕ Unit → Fin (N 2) → ℝ := fun j a => match j with
    | .inl (i, j) => (if a = eP (i, j) then 1 else 0) - if a = eP (j, i) then 1 else 0
    | .inr (.inl i) => if a = eP (i, e.symm 0) then 1 else 0
    | .inr (.inr _) => ∑ i, σ i * if a = eP (i, i) then 1 else 0
  let eq := Fintype.equivFin ((Idx 2 × Idx 2) ⊕ Idx 2 ⊕ Unit)
  have hiff : ∀ x : Fin (N 2) → ℝ, (∀ j, ∑ a, c (eq.symm j) a * x a = 0) ↔ IsTTval σ (e.symm 0) x := by
    intro x
    have h1 : ∀ i j, ∑ a, c (.inl (i, j)) a * x a = x (eP (i, j)) - x (eP (j, i)) := fun i j => by
      simp [c, sub_mul, Finset.sum_sub_distrib]
    have h2 : ∀ i, ∑ a, c (.inr (.inl i)) a * x a = x (eP (i, e.symm 0)) := fun i => by simp [c]
    have h3 : ∑ a, c (.inr (.inr ())) a * x a = ∑ i, σ i * x (eP (i, i)) := by
      simp only [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    constructor
    · intro h
      have h' : ∀ j, ∑ a, c j a * x a = 0 := fun j => by simpa using h (eq j)
      exact ⟨fun i j => sub_eq_zero.1 ((h1 i j).symm.trans (h' (.inl (i, j)))), fun i => (h2 i).symm.trans (h' (.inr (.inl i))), h3.symm.trans (h' (.inr (.inr ())))⟩
    · intro h j
      rcases eq.symm j with ⟨i, k⟩ | i | ⟨⟩
      · rw [h1, h.symm i k, sub_self]
      · rw [h2, h.zero]
      · rw [h3, h.trace]
  refine Symplectic.omega_constrained (fun μ ν => C (e.symm μ) (e.symm ν)) (fun j => c (eq.symm j)) κ
    (fun x y hx hy => h00 x y ((hiff x).1 hx) ((hiff y).1 hy)) (fun i x y hx hy => ?_) hd₁ hd₂
    (fun p => (hiff _).2 (hL₁ p)) (fun p => (hiff _).2 (hL₂ p)) p
  exact h0i (e.symm i.succ) (fun h => Fin.succ_ne_zero i (e.symm.injective h)) x y ((hiff x).1 hx) ((hiff y).1 hy)

end PrimitiveRealization

end QEG.PaperI
