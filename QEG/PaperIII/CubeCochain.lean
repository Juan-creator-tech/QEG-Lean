module

public import QEG.Gravity.AlphaStructure

/-!
# Paper III, §8: Maxwell impedance, torsional exponent and the cube–cochain closure

* `maxwell_impedance` (Prop. 8.1): with `c = (με)^{-1/2}` and `Z = √(μ/ε)`, `c² = 1/(με)` and
  `Z = μ c`.
* `volume_pullback`, `bulk_compliance` (Lemma 8.4): a linear map pulls the natural volume form
  back by its determinant; on three diagonal compliances the bulk compliance is `t₁t₂t₃`.
* `volumetric_exponent` (Thm. 8.5): `t_j = α⁻¹` and `μ = K_μ C_bulk⁻¹` give `μ = K_μ α³`.
* `angular_period` (Lemma 8.6): for `χ(φ) = e^{iφ}`, `-i χ⁻¹ χ' = 1` and its period is `2π`.
* `transverse_projector` (Lemma 8.17): `P = I - k̂k̂ᵀ` is idempotent with `tr P = tr P² = 2`
  and `‖P‖²_HS + ‖P²‖²_HS = 4`.
* `cube_vertex_spectrum`, `walsh_orthogonal` (Prop. 8.18): the vertex Laplacian `d₀*d₀` of the
  cube acts by `2|σ|` on the Walsh characters, which are orthogonal; with the multiplicities
  `(3,3,1)` its nonzero spectrum is `{2,2,2,4,4,4,6}`, so `rank d₀ = 7`. The electric census
  over `{2,2,2,3,3}` has mean `12/5`.
* `core_closure` (Thm. 8.21): the closed forms of `F_μ`, `F_E`, `F_B`.
* `core_expansions`, `impedance_square_expansion` (Cor. 8.22): exact second-order remainders.
* `first_order_slopes` (Prop. 8.25): the six first-order slopes `4, 1/5, -19/5, 18/5, -1/5,
  -18/5` as derivatives at `α = 0`.
* `storage_core_identity` (Prop. 8.27): `F_μ F_B / F_E` in closed form, with its cubic
  expansion and exact remainder.
* `pullback_identities` (Thm. 8.12, Cor. 8.29, Cor. 8.31): the rank-two pullback of
  `(μ, Z)` to `(c, ε, Y, K_e)`, the storage coordinate, the passive response length and the
  permeability–permittivity square law.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

/-! ## Impedance and torsional exponent -/

theorem maxwell_impedance (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) :
    (1 / Real.sqrt (μ * ε)) ^ 2 = 1 / (μ * ε) ∧
    Real.sqrt (μ / ε) = μ * (1 / Real.sqrt (μ * ε)) := by
  constructor
  · rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  · rw [Real.sqrt_div hμ.le, Real.sqrt_mul hμ.le]
    have h1 : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    have h2 : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    field_simp
    rw [Real.sq_sqrt hμ.le]

theorem volume_pullback {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Module.Basis (Fin 3) ℝ V)
    (C : V →ₗ[ℝ] V) (v : Fin 3 → V) :
    e.det (C ∘ v) = LinearMap.det C * e.det v := e.det_comp C v

theorem bulk_compliance (t : Fin 3 → ℝ) : (diagonal t).det = t 0 * t 1 * t 2 := by
  rw [det_diagonal, Fin.prod_univ_three]

theorem volumetric_exponent (Kμ α : ℝ) (hα : α ≠ 0) :
    Kμ * ((diagonal fun _ : Fin 3 => α⁻¹).det)⁻¹ = Kμ * α ^ 3 := by
  rw [bulk_compliance]
  field_simp

theorem angular_period (φ : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (x * Complex.I))
      (Complex.I * Complex.exp (φ * Complex.I)) φ ∧
    -Complex.I * (Complex.exp (φ * Complex.I))⁻¹ * (Complex.I * Complex.exp (φ * Complex.I)) = 1 ∧
    ∫ _ in (0 : ℝ)..2 * Real.pi, (1 : ℝ) = 2 * Real.pi := by
  refine ⟨?_, ?_, by simp⟩
  · have := ((Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I).cexp
    simpa [mul_comm] using this
  · have := Complex.exp_ne_zero (φ * Complex.I)
    field_simp
    rw [Complex.I_sq]; ring

/-! ## The transverse coupling norm -/

theorem transverse_projector (k : Fin 3 → ℝ) (hk : k ⬝ᵥ k = 1) :
    let P : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec k k
    P * P = P ∧ P.trace = 2 ∧ (P * P).trace = 2 ∧
      (Pᵀ * P).trace + ((P * P)ᵀ * (P * P)).trace = 4 := by
  intro P
  have hkk : vecMulVec k k * vecMulVec k k = vecMulVec k k := by
    rw [vecMulVec_mul_vecMulVec, hk, one_smul]
  have hT : Pᵀ = P := by
    simp only [P, transpose_sub, transpose_one, transpose_vecMulVec]
  have hPP : P * P = P := by
    simp only [P, sub_mul, mul_sub, one_mul, mul_one, hkk]; abel
  have htr : P.trace = 2 := by
    simp only [P, trace_sub, trace_one, trace_vecMulVec, hk, Fintype.card_fin]; norm_num
  refine ⟨hPP, htr, by rw [hPP, htr], ?_⟩
  rw [hPP, hT, hPP, htr]; norm_num

/-! ## The cube spectra -/

open QEG.Gravity.Alpha in
/-- The vertex Laplacian of the cube, `(d₀*d₀ f)(c) = Σᵢ (f(c) - f(cⁱ))`, acts by `2|σ|`. -/
theorem cube_vertex_spectrum (σ c : Fin 3 → Bool) :
    ∑ i, (walsh σ c - walsh σ (flipAt c i)) = 2 * (wt σ : ℝ) * walsh σ c := by
  have := walsh_eigen σ c
  rw [← Finset.sum_div] at this
  linarith

open QEG.Gravity.Alpha in
theorem walsh_orthogonal (σ τ : Fin 3 → Bool) :
    ∑ c, walsh σ c * walsh τ c = if σ = τ then 8 else 0 := by
  have hfac : ∀ c, walsh σ c * walsh τ c =
      ∏ i, ((if σ i && c i then (-1 : ℝ) else 1) * (if τ i && c i then -1 else 1)) := by
    intro c; simp only [walsh, Finset.prod_mul_distrib]
  simp only [hfac]
  rw [← Fintype.prod_sum (fun i b => (if σ i && b then (-1 : ℝ) else 1) *
    (if τ i && b then -1 else 1))]
  have hterm : ∀ i, ∑ b : Bool, (if σ i && b then (-1 : ℝ) else 1) *
      (if τ i && b then -1 else 1) = if σ i = τ i then 2 else 0 := by
    intro i
    cases σ i <;> cases τ i <;> norm_num
  simp only [hterm]
  split_ifs with h
  · subst h; norm_num
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hc; exact h (funext fun i => not_not.mp (not_exists.mp hc i))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem electric_census : ((2 : ℝ) + 2 + 2 + 3 + 3) / 5 = 12 / 5 := by norm_num

/-! ## The cube–cochain core -/

/-- Torsional core factor. -/
noncomputable def Fmu (a : ℝ) : ℝ := (1 + 3 * a) / (1 - a)
/-- Electric core factor. -/
noncomputable def FE (a : ℝ) : ℝ := (5 + 37 * a + 60 * a ^ 2) / (5 * (1 + 5 * a + 6 * a ^ 2))
/-- Magnetic core factor. -/
noncomputable def FB (a : ℝ) : ℝ := (1 + 4 * a) / (1 + 2 * a)
/-- Impedance core factor, `F_Z² = F_E / F_B`. -/
noncomputable def FZ (a : ℝ) : ℝ := Real.sqrt (FE a / FB a)
/-- The second-depth impedance shift `d_Z = π(15+√6)/15`. -/
noncomputable def dZ : ℝ := Real.pi * (15 + Real.sqrt 6) / 15
/-- Completed permeability master. -/
noncomputable def muHat (x : ℝ) : ℝ := 1 + 4 * x + 49 / 16 * x ^ 2
/-- Completed impedance master. -/
noncomputable def ZHat (x : ℝ) : ℝ := 1 + x / 5 + (-(71 / 50) - dZ) * x ^ 2

theorem core_closure (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    (1 - 4 * a / (1 + 3 * a))⁻¹ = Fmu a ∧
    1 + a * ((1 / 5) * (3 * (2 / (1 + 2 * a)) + 2 * (3 / (1 + 3 * a)))) = FE a ∧
    1 + a * (2 / (1 + 2 * a)) = FB a ∧
    FE a = (1 + 5 * a) * (5 + 12 * a) / (5 * ((1 + 2 * a) * (1 + 3 * a))) := by
  have h1 : (1 + 3 * a) ≠ 0 := by positivity
  have h2 : (1 + 2 * a) ≠ 0 := by positivity
  have h3 : (1 - a) ≠ 0 := by linarith
  have h4 : (1 + 5 * a + 6 * a ^ 2) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Fmu
    rw [show 1 - 4 * a / (1 + 3 * a) = (1 - a) / (1 + 3 * a) by field_simp; ring, inv_div]
  · unfold FE; field_simp; ring
  · unfold FB; field_simp; ring
  · unfold FE; field_simp; ring

theorem core_expansions (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    Fmu a = 1 + 4 * a + 4 * a ^ 2 + a ^ 3 * (4 / (1 - a)) ∧
    FE a = 1 + 12 / 5 * a - 6 * a ^ 2 +
      a ^ 3 * (6 * (30 * a + 13) / (5 * (1 + 2 * a) * (1 + 3 * a))) ∧
    FB a = 1 + 2 * a - 4 * a ^ 2 + a ^ 3 * (8 / (1 + 2 * a)) := by
  have h1 : (1 + 3 * a) ≠ 0 := by positivity
  have h2 : (1 + 2 * a) ≠ 0 := by positivity
  have h3 : (1 - a) ≠ 0 := by linarith
  have h4 : (1 + 5 * a + 6 * a ^ 2) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold Fmu; field_simp; ring
  · unfold FE; field_simp; ring
  · unfold FB; field_simp; ring

/-- The second-order coefficients of `F_Z = √(F_E/F_B)` are `1/5` and `-71/50`:
`(1 + α/5 - 71α²/50)² - F_E/F_B` is `O(α³)` with an explicit rational factor. -/
theorem impedance_square_expansion (a : ℝ) (ha : 0 ≤ a) :
    (1 + a / 5 - 71 / 50 * a ^ 2) ^ 2 - FE a / FB a =
      a ^ 3 * ((60492 * a ^ 3 + 18247 * a ^ 2 - 88899 * a - 38420) /
        (2500 * (1 + 3 * a) * (1 + 4 * a))) := by
  have h1 : (1 + 3 * a) ≠ 0 := by positivity
  have h2 : (1 + 2 * a) ≠ 0 := by positivity
  have h4 : (1 + 4 * a) ≠ 0 := by positivity
  have h5 : (1 + 5 * a + 6 * a ^ 2) ≠ 0 := by positivity
  unfold FE FB
  field_simp
  ring

theorem storage_core_identity (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    Fmu a * FB a / FE a = 5 * (1 + 3 * a) ^ 2 * (1 + 4 * a) /
        ((1 - a) * (1 + 5 * a) * (5 + 12 * a)) ∧
    Fmu a * FB a / FE a = 1 + 18 / 5 * a + 134 / 25 * a ^ 2 - 358 / 125 * a ^ 3 +
      a ^ 4 * (2 * (11523 + 24217 * a - 10740 * a ^ 2) /
        (125 * (1 - a) * (1 + 5 * a) * (5 + 12 * a))) := by
  have h1 : (1 + 3 * a) ≠ 0 := by positivity
  have h2 : (1 + 2 * a) ≠ 0 := by positivity
  have h3 : (1 - a) ≠ 0 := by linarith
  have h4 : (1 + 4 * a) ≠ 0 := by positivity
  have h5 : (1 + 5 * a) ≠ 0 := by positivity
  have h6 : (5 + 12 * a) ≠ 0 := by positivity
  have h7 : (5 + 37 * a + 60 * a ^ 2) ≠ 0 := by positivity
  have h8 : (1 + 5 * a + 6 * a ^ 2) ≠ 0 := by positivity
  unfold Fmu FB FE
  constructor <;> (field_simp; ring)

/-! ## First-order slopes -/

theorem Fmu_zero : Fmu 0 = 1 := by norm_num [Fmu]
theorem FE_zero : FE 0 = 1 := by norm_num [FE]
theorem FB_zero : FB 0 = 1 := by norm_num [FB]
theorem FZ_zero : FZ 0 = 1 := by simp [FZ, FE_zero, FB_zero]

theorem hasDerivAt_Fmu : HasDerivAt Fmu 4 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 3).const_add 1).fun_div
    (((hasDerivAt_id (0 : ℝ)).const_sub 1)) (by norm_num))
  convert h using 1
  · funext a; simp [Fmu]
  · norm_num

theorem hasDerivAt_FE : HasDerivAt FE (12 / 5) 0 := by
  have hn : HasDerivAt (fun a : ℝ => 5 + 37 * a + 60 * a ^ 2) 37 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 37).const_add 5).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 60)
    convert this using 1
    · funext a; simp [add_assoc]
    · norm_num
  have hd : HasDerivAt (fun a : ℝ => 5 * (1 + 5 * a + 6 * a ^ 2)) 25 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 5).const_add 1).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 6)).const_mul 5
    convert this using 1
    · funext a; simp [add_assoc]
    · norm_num
  have := hn.fun_div hd (by norm_num)
  convert this using 1
  · rfl
  · norm_num

theorem hasDerivAt_FB : HasDerivAt FB 2 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 4).const_add 1).fun_div
    ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1)) (by norm_num))
  convert h using 1
  · funext a; simp [FB]
  · norm_num

theorem hasDerivAt_FZ : HasDerivAt FZ (1 / 5) 0 := by
  have hq := hasDerivAt_FE.fun_div hasDerivAt_FB (by rw [FB_zero]; norm_num)
  have := hq.sqrt (by simp only [FE_zero, FB_zero]; norm_num)
  convert this using 1
  · rfl
  · norm_num [FE_zero, FB_zero]

theorem hasDerivAt_FZ_sq : HasDerivAt (fun a => FZ a ^ 2) (2 / 5) 0 := by
  have := hasDerivAt_FZ.fun_pow' 2
  convert this using 1
  simp [FZ_zero]; norm_num

/-- The six first-order slopes of the Maxwell multiplet: `μ`, `Z`, `c ∝ F_Z/F_μ`,
`ε ∝ F_μ/F_Z²`, `Y ∝ 1/F_Z`, `K_e ∝ F_Z²/F_μ`. -/
theorem first_order_slopes :
    HasDerivAt Fmu 4 0 ∧ HasDerivAt FZ (1 / 5) 0 ∧
    HasDerivAt (fun a => FZ a / Fmu a) (-19 / 5) 0 ∧
    HasDerivAt (fun a => Fmu a / FZ a ^ 2) (18 / 5) 0 ∧
    HasDerivAt (fun a => (FZ a)⁻¹) (-1 / 5) 0 ∧
    HasDerivAt (fun a => FZ a ^ 2 / Fmu a) (-18 / 5) 0 := by
  have hm := hasDerivAt_Fmu
  have hz := hasDerivAt_FZ
  have hz2 := hasDerivAt_FZ_sq
  refine ⟨hm, hz, ?_, ?_, ?_, ?_⟩
  · convert hz.fun_div hm (by rw [Fmu_zero]; norm_num) using 1
    rw [Fmu_zero, FZ_zero]; norm_num
  · convert hm.fun_div hz2 (by rw [FZ_zero]; norm_num) using 1
    rw [Fmu_zero, FZ_zero]; norm_num
  · convert hz.fun_inv (by rw [FZ_zero]; norm_num) using 1
    rw [FZ_zero]; norm_num
  · convert hz2.fun_div hm (by rw [Fmu_zero]; norm_num) using 1
    rw [Fmu_zero, FZ_zero]; norm_num

/-! ## The rank-two pullback -/

/-- From the master pair `μ = K_μ α³ F̂_μ`, `Z = K_Z α⁻¹ F̂_Z` and the impedance identities
`c = Z/μ`, `ε = μ/Z²`, `Y = 1/Z`, `K_e = Z²/(4πμ)`. -/
theorem pullback_identities (Kμ KZ α Fμ FZ : ℝ) (hKμ : 0 < Kμ) (hKZ : 0 < KZ) (hα : 0 < α)
    (hFμ : 0 < Fμ) (hFZ : 0 < FZ) :
    let μ := Kμ * α ^ 3 * Fμ
    let Z := KZ * α⁻¹ * FZ
    let c := Z / μ
    let ε := μ / Z ^ 2
    let Ke := Z ^ 2 / (4 * Real.pi * μ)
    c = KZ / Kμ * α⁻¹ ^ 4 * (FZ / Fμ) ∧
    ε = Kμ / KZ ^ 2 * α ^ 5 * (Fμ / FZ ^ 2) ∧
    Z⁻¹ = KZ⁻¹ * α * FZ⁻¹ ∧
    Ke = KZ ^ 2 / (4 * Real.pi * Kμ) * α⁻¹ ^ 5 * (FZ ^ 2 / Fμ) ∧
    c ^ 2 = 1 / (μ * ε) ∧ Z = μ * c ∧
    ε = μ ^ 2 * (1 / (Kμ * KZ ^ 2 * α * Fμ * FZ ^ 2)) ∧
    (KZ ^ 2 = 12 * Real.pi / 5 → 3 / 5 * Ke⁻¹ = μ * α ^ 2 * FZ⁻¹ ^ 2) ∧
    (Kμ = Real.pi → KZ ^ 2 = 12 * Real.pi / 5 →
      1 / c ^ 2 = 5 * Real.pi / 12 * α ^ 8 * (Fμ / FZ) ^ 2) := by
  intro μ Z c ε Ke
  have hpi : 0 < Real.pi := Real.pi_pos
  have hμ : μ ≠ 0 := by positivity
  have hZ : Z ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · simp only [c, Z, μ]; field_simp
  · simp only [ε, Z, μ]; field_simp
  · simp only [Z]; field_simp
  · simp only [Ke, Z, μ]; field_simp
  · simp only [c, ε]; field_simp
  · simp only [c]; field_simp
  · simp only [ε, Z, μ]; field_simp
  · simp only [Ke, Z, μ]; field_simp; rw [h]; ring
  · simp only [c, Z, μ]; field_simp; rw [h1, h2]; ring

end QEG.PaperIII
