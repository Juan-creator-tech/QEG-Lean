module

public import Mathlib
public import QEG.PaperIV.Partials1
public import QEG.PaperIV.ChargedFactors
public import QEG.PaperIV.ElectronSector
public import QEG.Cited.AbelianHiggs

/-!
# Paper IV: completion of partially formalized statements (second batch)

* Scalar-port coefficient along the affine traceless family (Thm. `thm:geometricmass`(ii)):
  `det_one_add_traceless`, `log_one_add_sub_O2`, `trace_affine_series`, `scalar_port_coefficient`.
* Telegrapher channel: diffusive and fast branches (Thm. `thm:telegrapher`): `telegrapher_branches`.
* Oscillatory memory: rational spectral form (Thm. `thm:recoverednoblockfriction`):
  `memory_spectral_form`.
* Principal part and reduced blocks of the generalized masses (Thm. `thm:massmatrix`):
  `null_cone_proportional`, `affine_pencil`.
* Flux in the two Maxwell charts (Thm. `thm:qegIVv45twoChartMaxwell`(iii)): `vortex_flux_charts`.
* Gauss variational principle (Prop. `prop:qegIVv43gaussInterface`): `gauss_variational`.
* Logarithmic cost of an unscreened winding (Prop. `prop:unscreened`): `ii_sq_div`,
  `unscreened_liminf`.
* Equivariant elimination keeps the `1 + 2` form (Lemma `lem:qegIVv36TripletDynamicSchur`):
  `schur_equivariant`, `triplet_commutant`.
* Tau/electron return ratio (Prop. `prop:tau`): `tau_ratio_assembled`.
* Composite doublet (Prop. `prop:doublet`): `doublet_gluing`.
-/

@[expose] public section

open Filter Topology Asymptotics Matrix intervalIntegral
open scoped ComplexOrder

namespace QEG.PaperIV.Partials

/-! ## Scalar-port coefficient along the affine traceless family (Thm. `thm:geometricmass`(ii)) -/

theorem det_one_add_traceless (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0) (t : ℝ) :
    (1 + t • A).det = 1 - t ^ 2 / 2 * (A * A).trace + t ^ 3 * A.det := by
  have h0 : A 0 0 + A 1 1 + A 2 2 = 0 := by simpa [Matrix.trace_fin_three] using hA
  have h2 : A 2 2 = -(A 0 0 + A 1 1) := by linarith
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp
  rw [h2]; ring

/-- `log(1 + u) − u = O(u²)`. -/
theorem log_one_add_sub_O2 :
    (fun u : ℝ => Real.log (1 + u) - u) =O[𝓝 0] fun u => u ^ 2 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [ev_abs_lt (show (0:ℝ) < 1 / 2 by norm_num)] with u hu
  have h1 : |-u| < 1 := by rw [abs_neg]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le h1 1
  simp only [Finset.sum_range_one, sub_neg_eq_add] at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
  have e : (-u) ^ (0 + 1) / ((0:ℕ) + 1 : ℝ) + Real.log (1 + u) = Real.log (1 + u) - u := by
    norm_num; ring
  rw [e, abs_neg, show (1:ℕ) + 1 = 2 from rfl, sq_abs] at hb
  have hden : 1 / 2 ≤ 1 - |u| := by linarith
  calc |Real.log (1 + u) - u| ≤ u ^ 2 / (1 - |u|) := hb
    _ ≤ 2 * u ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg u]

/-- **Trace of the affine traceless family**: `I₁(t) = log det(1 + tA) = −(t²/2) tr A² + O(t³)`. -/
theorem trace_affine_series (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0) :
    (fun t : ℝ => Real.log (1 + t • A).det + t ^ 2 / 2 * (A * A).trace) =O[𝓝 0] fun t => t ^ 3 := by
  set u : ℝ → ℝ := fun t => -(t ^ 2 / 2 * (A * A).trace) + t ^ 3 * A.det
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := by
    have : Continuous u := by fun_prop
    simpa [u] using this.tendsto 0
  have hu2 : u =O[𝓝 0] fun t => t ^ 2 :=
    bigO_of_poly_mul 2 (g := fun t => -((A * A).trace / 2) + t * A.det) (by fun_prop)
      (fun t => by simp only [u]; ring)
  have h42 : (fun t : ℝ => (t ^ 2) ^ 2) =O[𝓝 0] fun t => t ^ 3 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [ev_abs_lt one_pos] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow, abs_pow]
    calc (|t| ^ 2) ^ 2 = |t| ^ 3 * |t| := by ring
      _ ≤ |t| ^ 3 * 1 := by gcongr
      _ = |t| ^ 3 := mul_one _
  have hlog : (fun t => Real.log (1 + u t) - u t) =O[𝓝 0] fun t => (t ^ 2) ^ 2 :=
    (log_one_add_sub_O2.comp_tendsto hu0).trans (hu2.pow 2)
  have hdet : (fun t : ℝ => t ^ 3 * A.det) =O[𝓝 0] fun t => t ^ 3 :=
    bigO_of_poly_mul 3 (g := fun _ => A.det) (by fun_prop) (fun t => by ring)
  refine ((hlog.trans h42).add hdet).congr_left fun t => ?_
  rw [det_one_add_traceless A hA t]; simp only [u]; ring_nf

/-- **Scalar-port coefficient** (Thm. `thm:geometricmass`(ii)): for `f(I₁) = V₀ + c₂I₁² + c₄I₁⁴`
along `1 + tA` with `tr A = 0`, `−f'(I₁(t))/k₃ = (c₂/k₃) t² tr A² + O(t³)`. -/
theorem scalar_port_coefficient (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0) (c₂ c₄ k₃ : ℝ) :
    (fun t : ℝ => -(2 * c₂ * Real.log (1 + t • A).det + 4 * c₄ * Real.log (1 + t • A).det ^ 3) / k₃ -
      c₂ / k₃ * t ^ 2 * (A * A).trace) =O[𝓝 0] fun t => t ^ 3 := by
  set I : ℝ → ℝ := fun t => Real.log (1 + t • A).det
  have hT := trace_affine_series A hA
  have hI2 : I =O[𝓝 0] fun t => t ^ 2 := by
    have hp : (fun t : ℝ => -(t ^ 2 / 2 * (A * A).trace)) =O[𝓝 0] fun t => t ^ 2 :=
      bigO_of_poly_mul 2 (g := fun _ => -((A * A).trace / 2)) (by fun_prop) (fun t => by ring)
    have h32 : (fun t : ℝ => t ^ 3) =O[𝓝 0] fun t => t ^ 2 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [ev_abs_lt one_pos] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
      calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
        _ ≤ |t| ^ 2 * 1 := by gcongr
        _ = |t| ^ 2 := mul_one _
    exact ((hT.trans h32).add hp).congr_left fun t => by simp only [I]; ring
  have hI3 : (fun t => I t ^ 3) =O[𝓝 0] fun t => t ^ 3 := by
    have h63 : (fun t : ℝ => (t ^ 2) ^ 3) =O[𝓝 0] fun t => t ^ 3 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [ev_abs_lt one_pos] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow, abs_pow]
      calc (|t| ^ 2) ^ 3 = |t| ^ 3 * |t| ^ 3 := by ring
        _ ≤ |t| ^ 3 * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg _) ht.le
        _ = |t| ^ 3 := mul_one _
    exact (hI2.pow 3).trans h63
  have := ((hT.const_mul_left (-2 * c₂ / k₃)).add (hI3.const_mul_left (-4 * c₄ / k₃)))
  refine this.congr_left fun t => ?_
  simp only [I]; ring

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

/-! ## Telegrapher equation: diffusive and fast branches (Thm. `thm:telegrapher`) -/

/-- **Overdamped branches at `μ_Θ = 0`**: with `a = 1/(2τ)` and `x = c²|k|² ≤ a²`, the decay rates
`γ_∓ = a ∓ √(a² − x)` solve `τγ² − γ + D_th|k|² = 0` (i.e. `ω = −iγ` solves the dispersion
relation), the slow rate is diffusive, `|γ₋ − D_th|k|²| ≤ x²/(2a³)`, i.e. `γ₋ = D_th|k|² + O(|k|⁴)`,
and the fast rate tends to `2a = 1/τ`. -/
theorem telegrapher_branches {τ c : ℝ} (hτ : 0 < τ) (k : ℝ)
    (hx : c ^ 2 * k ^ 2 ≤ (1 / (2 * τ)) ^ 2) :
    let a := 1 / (2 * τ)
    let x := c ^ 2 * k ^ 2
    let γs := a - Real.sqrt (a ^ 2 - x)
    let γf := a + Real.sqrt (a ^ 2 - x)
    τ * γs ^ 2 - γs + c ^ 2 * τ * k ^ 2 = 0 ∧ τ * γf ^ 2 - γf + c ^ 2 * τ * k ^ 2 = 0 ∧
      |γs - c ^ 2 * τ * k ^ 2| ≤ x ^ 2 / (2 * a ^ 3) ∧ 0 ≤ γs ∧ γs + γf = 1 / τ := by
  intro a x γs γf
  have ha : 0 < a := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hd : 0 ≤ a ^ 2 - x := by linarith
  set r := Real.sqrt (a ^ 2 - x) with hr
  have hr2 : r ^ 2 = a ^ 2 - x := Real.sq_sqrt hd
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hra : r ≤ a := by nlinarith
  have hτa : τ = 1 / (2 * a) := by simp only [a]; field_simp
  have hD : c ^ 2 * τ * k ^ 2 = x / (2 * a) := by rw [hτa]; simp only [x]; field_simp
  refine ⟨?_, ?_, ?_, by simp only [γs]; linarith, ?_⟩
  · simp only [γs]; rw [hD, hτa]; field_simp; nlinarith [hr2]
  · simp only [γf]; rw [hD, hτa]; field_simp; nlinarith [hr2]
  · -- γs = x/(a + r), so γs − x/(2a) = x(a − r)/(2a(a + r))
    have hpos : 0 < a + r := by linarith
    have hγ : γs = x / (a + r) := by
      simp only [γs]; rw [eq_div_iff hpos.ne']; nlinarith [hr2]
    rw [hD, hγ]
    have e : x / (a + r) - x / (2 * a) = x * (a - r) / (2 * a * (a + r)) := by
      field_simp; ring
    rw [e]
    have har : a - r = x / (a + r) := by rw [eq_div_iff hpos.ne']; nlinarith [hr2]
    rw [har, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : a ^ 2 ≤ (a + r) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ x ^ 2 * (2 * a))
    have e2 : x * (x / (a + r)) * (2 * a ^ 3) * (a + r) = x ^ 2 * (2 * a) * a ^ 2 := by
      field_simp
    rw [← mul_le_mul_iff_of_pos_right hpos, e2]
    nlinarith
  · simp only [γs, γf]; rw [hτa]; field_simp; ring

/-! ## Oscillatory memory: rational spectral form (Thm. `thm:recoverednoblockfriction`) -/

/-- **Spectral form of the eliminated resolvent**: for a self-adjoint block `H_Q = Σ λ_j P_j` with
orthogonal spectral projectors (`P_i P_j = δ_ij P_j`, `Σ P_j = 1`), and `z` off the spectrum,
`(z − H_Q) Σ_j (z − λ_j)⁻¹ P_j = 1`, so `Σ_M(z) = Σ_j V†P_jV/(z − λ_j)` is rational with simple poles at
the eigenvalues, and each residue `V†P_jV` is positive semidefinite. -/
theorem memory_spectral_form {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] (P : ι → Matrix n n ℂ) (lam : ι → ℝ)
    (horth : ∀ i j, P i * P j = if i = j then P j else 0) (hsum : ∑ j, P j = 1)
    (hsa : ∀ j, (P j)ᴴ = P j) (z : ℂ) (hz : ∀ j, z ≠ lam j) :
    (z • 1 - ∑ j, (lam j : ℂ) • P j) * (∑ j, (z - lam j)⁻¹ • P j) = 1 ∧
    ∀ {m : Type*} [Fintype m] (V : Matrix n m ℂ) (j : ι), (Vᴴ * P j * V).PosSemidef := by
  refine ⟨?_, fun V j => ?_⟩
  · have hP : ∀ i, (z • (1 : Matrix n n ℂ) - ∑ j, (lam j : ℂ) • P j) * P i = (z - lam i) • P i := by
      intro i
      rw [sub_mul, Finset.sum_mul, smul_mul_assoc, Matrix.one_mul]
      simp_rw [smul_mul_assoc, horth]
      simp [sub_smul]
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, hP, smul_smul]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hz i)), one_smul]
  · have hPP : P j = (P j)ᴴ * P j := by
      rw [hsa, horth]; simp
    have : Vᴴ * P j * V = (P j * V)ᴴ * (P j * V) := by
      calc Vᴴ * P j * V = Vᴴ * (P j * P j) * V := by rw [horth]; simp
        _ = (P j * V)ᴴ * (P j * V) := by rw [conjTranspose_mul, hsa]; simp [Matrix.mul_assoc]
    rw [this]; exact posSemidef_conjTranspose_mul_self _

/-! ## Principal part with the carrier null cone (Thm. `thm:massmatrix`) -/

/-- **A principal form with the carrier null cone is proportional to the carrier metric**: a
symmetric form on spacetime covectors that vanishes on the null cone of `η = diag(1, −1, −1, −1)`
equals `B₀₀ η`. -/
theorem null_cone_proportional (B : Matrix (Fin 4) (Fin 4) ℝ) (hB : Bᵀ = B)
    (hnull : ∀ v : Fin 4 → ℝ, v 0 ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 → v ⬝ᵥ B *ᵥ v = 0) :
    B = B 0 0 • diagonal ![1, -1, -1, -1] := by
  have s := fun i j => congrFun (congrFun hB i) j
  simp only [transpose_apply] at s
  have q : ∀ a b c d : ℝ, a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 →
      ![a, b, c, d] ⬝ᵥ B *ᵥ ![a, b, c, d] = 0 := fun a b c d h => hnull _ (by simpa using h)
  have e1p := q 1 1 0 0 (by norm_num); have e1m := q 1 (-1) 0 0 (by norm_num)
  have e2p := q 1 0 1 0 (by norm_num); have e2m := q 1 0 (-1) 0 (by norm_num)
  have e3p := q 1 0 0 1 (by norm_num); have e3m := q 1 0 0 (-1) (by norm_num)
  have h5 : (5:ℝ) ^ 2 = 3 ^ 2 + 4 ^ 2 + 0 ^ 2 := by norm_num
  have h5' : (5:ℝ) ^ 2 = 3 ^ 2 + 0 ^ 2 + 4 ^ 2 := by norm_num
  have h5'' : (5:ℝ) ^ 2 = 0 ^ 2 + 3 ^ 2 + 4 ^ 2 := by norm_num
  have f12 := q 5 3 4 0 h5; have f13 := q 5 3 0 4 h5'; have f23 := q 5 0 3 4 h5''
  simp [dotProduct, mulVec, Fin.sum_univ_four] at e1p e1m e2p e2m e3p e3m f12 f13 f23
  have s01 := s 0 1; have s02 := s 0 2; have s03 := s 0 3
  have s12 := s 1 2; have s13 := s 1 3; have s23 := s 2 3
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

/-- **Reduced blocks**: a Fourier-reduced pencil affine in `ω²`, `F(s) = H − s K`, has `F(0) = H`
and temporal coefficient `−F'(0) = K` (for the Schur-reduced pencil, `K = TᵀMT` by
`EnergyReduction.pencil_slope`). -/
theorem affine_pencil {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (H K : V) :
    (fun s : ℝ => H - s • K) 0 = H ∧ HasDerivAt (fun s : ℝ => H - s • K) (-K) 0 := by
  refine ⟨by simp, ?_⟩
  have := ((hasDerivAt_id (0:ℝ)).smul_const K).const_sub H
  simpa using this

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

/-! ## Flux of the vortex in the two Maxwell charts (Thm. `thm:qegIVv45twoChartMaxwell`(iii)) -/

/-- **Quantized flux in both charts**: a smooth finite-energy configuration of the critical model
has flux `2πn` (Jaffe–Taubes); in the physical chart `A = (ħ/q*) a` the flux is `2πħn/q*`. -/
theorem vortex_flux_charts (hJT : QEG.Cited.JaffeTaubesFlux) (F : QEG.Cited.AHField)
    (hs : F.Smooth) (he : F.FiniteEnergy) (ħ q : ℝ) :
    ∃ n : ℤ, F.flux = 2 * Real.pi * n ∧ ħ / q * F.flux = 2 * Real.pi * ħ * n / q := by
  obtain ⟨n, -, -, -, hn⟩ := hJT F hs he
  exact ⟨n, hn, by rw [hn]; ring⟩

/-! ## Gauss variational principle (Prop. `prop:qegIVv43gaussInterface`) -/

/-- **Weak form and stationary value of the Gauss functional**: for `𝒜(φ) = ½ a(φ, φ) − ℓ(φ)` with
`a` symmetric bilinear (the stiffness `c_V ∫|∇φ|²` summed over the subregions) and `ℓ` the sources
(bulk and interface), `φ` is stationary exactly when `a(φ, ψ) = ℓ(ψ)` for every variation `ψ`
(whose strong form is the bulk equation and the jump condition), and then `𝒜(φ) = −½ ℓ(φ)`; if
`a` is positive, the stationary point is the unique minimizer. -/
theorem gauss_variational {V : Type*} [AddCommGroup V] [Module ℝ V] (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ha : ∀ u w, a u w = a w u) (ℓ : V →ₗ[ℝ] ℝ) (φ : V) :
    (∀ ψ (t : ℝ), 1 / 2 * a (φ + t • ψ) (φ + t • ψ) - ℓ (φ + t • ψ) =
      (1 / 2 * a φ φ - ℓ φ) + t * (a φ ψ - ℓ ψ) + t ^ 2 / 2 * a ψ ψ) ∧
    (∀ ψ, HasDerivAt (fun t : ℝ => 1 / 2 * a (φ + t • ψ) (φ + t • ψ) - ℓ (φ + t • ψ))
      (a φ ψ - ℓ ψ) 0) ∧
    ((∀ ψ, a φ ψ = ℓ ψ) → 1 / 2 * a φ φ - ℓ φ = -(1 / 2) * ℓ φ) ∧
    ((∀ ψ, a φ ψ = ℓ ψ) → (∀ ψ, ψ ≠ 0 → 0 < a ψ ψ) → ∀ χ, χ ≠ φ →
      1 / 2 * a φ φ - ℓ φ < 1 / 2 * a χ χ - ℓ χ) := by
  have hexp : ∀ ψ (t : ℝ), 1 / 2 * a (φ + t • ψ) (φ + t • ψ) - ℓ (φ + t • ψ) =
      (1 / 2 * a φ φ - ℓ φ) + t * (a φ ψ - ℓ ψ) + t ^ 2 / 2 * a ψ ψ := by
    intro ψ t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha ψ φ]
    ring
  refine ⟨hexp, fun ψ => ?_, fun h => by have := h φ; linarith, fun h hpos χ hχ => ?_⟩
  · have hq : HasDerivAt (fun t : ℝ => (1 / 2 * a φ φ - ℓ φ) + t * (a φ ψ - ℓ ψ) +
        t ^ 2 / 2 * a ψ ψ) (a φ ψ - ℓ ψ) 0 := by
      have h1 := ((hasDerivAt_id (0:ℝ)).mul_const (a φ ψ - ℓ ψ)).const_add (1 / 2 * a φ φ - ℓ φ)
      have h2 := ((hasDerivAt_pow 2 (0:ℝ)).div_const 2).mul_const (a ψ ψ)
      convert h1.add h2 using 1 <;> first | (funext t; simp) | simp
    exact hq.congr_of_eventuallyEq (Eventually.of_forall fun t => hexp ψ t)
  · have e := hexp (χ - φ) 1
    simp only [one_smul, add_sub_cancel, one_mul, one_pow] at e
    rw [e, h (χ - φ), sub_self, add_zero]
    have := hpos (χ - φ) (sub_ne_zero.mpr hχ)
    linarith

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

theorem ii_sq_div {u : ℝ → ℝ} (hu : Continuous u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => u r ^ 2 / r) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (hu.pow 2).continuousOn continuousOn_id
  intro x hx
  have : 0 < x := by
    rcases Set.mem_uIcc.mp hx with h | h <;> linarith [h.1]
  exact this.ne'

/-- **Liminf bound** (Prop. `prop:unscreened`): for a continuous amplitude `u → v`, the angular
gradient energy `T(L) = πκn² ∫_{r_c}^L u²/r dr` satisfies, for every `ε > 0`, eventually
`T(L)/log L ≥ πκn²(v² − ε)`; i.e. `liminf T(L)/log L ≥ πκv²n²`. -/
theorem unscreened_liminf {u : ℝ → ℝ} {v rc κ : ℝ} (n : ℝ) (hrc : 0 < rc) (hκ : 0 ≤ κ)
    (hu : Continuous u) (hlim : Tendsto u atTop (𝓝 v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, Real.pi * κ * n ^ 2 * (v ^ 2 - ε) ≤
      (Real.pi * κ * n ^ 2 * ∫ r in rc..L, u r ^ 2 / r) / Real.log L := by
  set C := Real.pi * κ * n ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hsq : Tendsto (fun r => u r ^ 2) atTop (𝓝 (v ^ 2)) := hlim.pow 2
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hsq.eventually (Ioi_mem_nhds (show v ^ 2 - ε / 2 < v ^ 2 by linarith)))
  set R := max R₀ (max rc 1) with hR
  have hRrc : rc ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRpos : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR1
  -- eventually log L is large
  have hbig : ∀ᶠ L in atTop, 2 * |v ^ 2 - ε / 2| * Real.log R / ε + 1 ≤ Real.log L :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hbig, eventually_ge_atTop (max R (Real.exp 1))] with L hL hLR
  have hRL : R ≤ L := le_trans (le_max_left _ _) hLR
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := by
    have : Real.exp 1 ≤ L := le_trans (le_max_right _ _) hLR
    have := Real.log_le_log (Real.exp_pos 1) this
    rw [Real.log_exp] at this; linarith
  -- lower bound on the integral
  have hsplit : ∫ r in rc..L, u r ^ 2 / r = (∫ r in rc..R, u r ^ 2 / r) + ∫ r in R..L, u r ^ 2 / r :=
    (integral_add_adjacent_intervals (ii_sq_div hu hrc hRpos) (ii_sq_div hu hRpos hLpos)).symm
  have hnn1 : 0 ≤ ∫ r in rc..R, u r ^ 2 / r := by
    apply integral_nonneg hRrc
    intro x hx; have : 0 < x := by linarith [hx.1]
    positivity
  have hnn2 : 0 ≤ ∫ r in R..L, u r ^ 2 / r := by
    apply integral_nonneg hRL
    intro x hx; have : 0 < x := by linarith [hx.1]
    positivity
  have hlow : (v ^ 2 - ε / 2) * (Real.log L - Real.log R) ≤ ∫ r in R..L, u r ^ 2 / r := by
    have h1 : ∫ r in R..L, (v ^ 2 - ε / 2) / r = (v ^ 2 - ε / 2) * (Real.log L - Real.log R) := by
      rw [show (fun r : ℝ => (v ^ 2 - ε / 2) / r) = fun r => (v ^ 2 - ε / 2) * (1 / r) by
        funext r; ring, intervalIntegral.integral_const_mul, integral_one_div_of_pos hRpos hLpos,
        Real.log_div hLpos.ne' hRpos.ne']
    rw [← h1]
    apply integral_mono_on hRL
    · exact (continuousOn_const.div continuousOn_id (fun x hx => by
        have : 0 < x := by linarith [hx.1]
        exact this.ne')).intervalIntegrable_of_Icc hRL
    · exact ii_sq_div hu hRpos hLpos
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have := hR₀ x (le_trans (le_max_left _ _) hx.1)
      exact div_le_div_of_nonneg_right (le_of_lt this) hx0.le
  rw [le_div_iff₀ hlogL, hsplit]
  by_cases hv : v ^ 2 - ε ≤ 0
  · have : C * (v ^ 2 - ε) * Real.log L ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC0 hv) hlogL.le
    have : 0 ≤ C * ((∫ r in rc..R, u r ^ 2 / r) + ∫ r in R..L, u r ^ 2 / r) := by positivity
    linarith
  · push_neg at hv
    have hpos : 0 < v ^ 2 - ε / 2 := by linarith
    have habs : |v ^ 2 - ε / 2| = v ^ 2 - ε / 2 := abs_of_pos hpos
    rw [habs] at hL
    -- (v² − ε/2)(log L − log R) ≥ (v² − ε) log L
    have hkey : (v ^ 2 - ε) * Real.log L ≤ (v ^ 2 - ε / 2) * (Real.log L - Real.log R) := by
      have h2 : 2 * (v ^ 2 - ε / 2) * Real.log R ≤ ε * Real.log L := by
        have := hL
        rw [div_add_one hε.ne', div_le_iff₀ hε] at this
        nlinarith [hlogL]
      nlinarith
    have := mul_le_mul_of_nonneg_left (hkey.trans (hlow.trans (le_add_of_nonneg_left hnn1))) hC0
    linarith

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

/-! ## Equivariant elimination keeps the `1 + 2` form (Lemma `lem:qegIVv36TripletDynamicSchur`) -/

/-- **The Schur complement of an equivariant family is equivariant**: if `A` commutes with a
block-diagonal symmetry `diag(g₃, g_C)` and its `CC` block is invertible, the effective operator
`A₃₃ − A₃C A_CC⁻¹ A_C₃` commutes with `g₃`. -/
theorem schur_equivariant {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A33 : Matrix m m ℂ) (A3C : Matrix m k ℂ) (AC3 : Matrix k m ℂ) (ACC : Matrix k k ℂ)
    (g3 : Matrix m m ℂ) (gC : Matrix k k ℂ) (hU : IsUnit ACC.det)
    (h33 : g3 * A33 = A33 * g3) (h3C : g3 * A3C = A3C * gC) (hC3 : gC * AC3 = AC3 * g3)
    (hCC : gC * ACC = ACC * gC) :
    g3 * (A33 - A3C * ACC⁻¹ * AC3) = (A33 - A3C * ACC⁻¹ * AC3) * g3 := by
  have hinv : gC * ACC⁻¹ = ACC⁻¹ * gC := by
    have h1 : ACC⁻¹ * ACC = 1 := nonsing_inv_mul _ hU
    have h2 : ACC * ACC⁻¹ = 1 := mul_nonsing_inv _ hU
    calc gC * ACC⁻¹ = ACC⁻¹ * ACC * gC * ACC⁻¹ := by rw [h1, Matrix.one_mul]
      _ = ACC⁻¹ * (gC * ACC) * ACC⁻¹ := by rw [hCC]; simp [Matrix.mul_assoc]
      _ = ACC⁻¹ * gC := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, h33]
  congr 1
  calc g3 * (A3C * ACC⁻¹ * AC3) = A3C * (gC * ACC⁻¹) * AC3 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3C]; simp [Matrix.mul_assoc]
    _ = A3C * ACC⁻¹ * (gC * AC3) := by rw [hinv]; simp [Matrix.mul_assoc]
    _ = A3C * ACC⁻¹ * AC3 * g3 := by rw [hC3]; simp [Matrix.mul_assoc]

/-- The axis stabilizer `O(2)` on the triplet: a quarter turn about `e₃` and a reflection. -/
def tripRot : Matrix (Fin 3) (Fin 3) ℂ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
def tripRefl : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]
/-- Projectors on the axis (`P₀`) and on the transverse plane (`P₁`). -/
def tripP0 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
def tripP1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]

/-- **The `1 + 2` form for complex non-symmetric families**: a complex operator on the triplet
commuting with the axis stabilizer is `d₀P₀ + d₁P₁`, and its determinant is `d₀d₁²`. -/
theorem triplet_commutant (M : Matrix (Fin 3) (Fin 3) ℂ) (hr : tripRot * M = M * tripRot)
    (hs : tripRefl * M = M * tripRefl) :
    M = M 2 2 • tripP0 + M 0 0 • tripP1 ∧ M.det = M 2 2 * M 0 0 ^ 2 := by
  have r := fun i j => congrFun (congrFun hr i) j
  have s := fun i j => congrFun (congrFun hs i) j
  simp only [tripRot, tripRefl, Matrix.mul_apply, Fin.sum_univ_three] at r s
  have r00 := r 0 0; have r01 := r 0 1; have r02 := r 0 2; have r10 := r 1 0
  have r12 := r 1 2; have r20 := r 2 0; have r21 := r 2 1
  have s01 := s 0 1; have s10 := s 1 0; have s12 := s 1 2; have s21 := s 2 1
  simp at r00 r01 r02 r10 r12 r20 r21 s01 s10 s12 s21
  have e01 : M 0 1 = 0 := by linear_combination (exp := 1) s01 / 2
  have e10 : M 1 0 = 0 := by linear_combination (exp := 1) -s10 / 2
  have e12 : M 1 2 = 0 := by linear_combination -s12 / 2
  have e21 : M 2 1 = 0 := by linear_combination s21 / 2
  have e02 : M 0 2 = 0 := by linear_combination r12 + e12
  have e20 : M 2 0 = 0 := by linear_combination r21 - e21
  have e11 : M 1 1 = M 0 0 := by linear_combination -r10
  have hM : M = M 2 2 • tripP0 + M 0 0 • tripP1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tripP0, tripP1, e01, e10, e12, e21, e02, e20, e11]
  refine ⟨hM, ?_⟩
  rw [Matrix.det_fin_three, e01, e10, e12, e21, e02, e20, e11]; ring

/-! ## Tau/electron return ratio (Prop. `prop:tau`) -/

/-- **The tau/electron ratio with the self-return of the ground closure**: the selected factors
(C1), (C5) give `8π α⁻¹ e^{4α/3}`, and the ground closure's projective self-return through second
order is `D_e = 1 + α/(18π) + α²/(162π²)` (`ElectronSector.electron_envelope`, with
`c_{e,2} = 2c_{e,1}²`). -/
theorem tau_ratio_assembled (α : ℝ) :
    (8 * Real.pi) * α⁻¹ * (Real.exp (2 / 3 * α) * Real.exp (2 / 3 * α)) /
        ((1 + 1 / (18 * Real.pi) * α) + α ^ 2 * (2 * (1 / (18 * Real.pi)) ^ 2)) =
      8 * Real.pi / α * Real.exp (4 / 3 * α) /
        (1 + α / (18 * Real.pi) + α ^ 2 / (162 * Real.pi ^ 2)) := by
  rw [QEG.PaperIV.ChargedFactors.tau_from_factors]
  congr 1
  have := QEG.PaperIV.ElectronSector.electron_envelope 1 α
  simpa using this

/-! ## Composite doublet (Prop. `prop:doublet`) -/

/-- **Gluing of the composite doublet**: if local unit spinors satisfy `u_j = y_jk λ_jk u_k` with
`|y_jk| = 1` and the lifts obey `λ_jk λ_kl = ζ_jkl λ_jl`, then `y_jk y_kl = ζ_jkl y_jl`; hence
`g_jk = y_jk λ_jk` is a `U(2)` cocycle, the local fields `Φ_j = (χ/√2) u_j` satisfy
`Φ_j = g_jk Φ_k`, and `|Φ_j|² = χ²/2`. -/
theorem doublet_gluing (uj uk ul : Fin 2 → ℂ) (Ljk Lkl Ljl : Matrix (Fin 2) (Fin 2) ℂ)
    (yjk ykl yjl ζ : ℂ) (hul : Ljl *ᵥ ul ≠ 0)
    (hjk : uj = yjk • (Ljk *ᵥ uk)) (hkl : uk = ykl • (Lkl *ᵥ ul)) (hjl : uj = yjl • (Ljl *ᵥ ul))
    (hL : Ljk * Lkl = ζ • Ljl) (χ : ℝ) (hunit : star uj ⬝ᵥ uj = 1) :
    yjk * ykl * ζ = yjl ∧
      (yjk • Ljk) * (ykl • Lkl) = yjl • Ljl ∧
      ((χ / Real.sqrt 2 : ℝ) : ℂ) • uj = (yjk • Ljk) *ᵥ (((χ / Real.sqrt 2 : ℝ) : ℂ) • uk) ∧
      star (((χ / Real.sqrt 2 : ℝ) : ℂ) • uj) ⬝ᵥ (((χ / Real.sqrt 2 : ℝ) : ℂ) • uj) =
        ((χ ^ 2 / 2 : ℝ) : ℂ) := by
  have h1 : uj = (yjk * ykl * ζ) • (Ljl *ᵥ ul) := by
    rw [hjk, hkl, mulVec_smul, mulVec_mulVec, hL, smul_mulVec, smul_smul, smul_smul]
  have hy : yjk * ykl * ζ = yjl := by
    have h2 : (yjk * ykl * ζ - yjl) • (Ljl *ᵥ ul) = 0 := by rw [sub_smul, ← h1, ← hjl, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hul
  refine ⟨hy, ?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, hL, smul_smul, ← hy]
  · rw [smul_mulVec, mulVec_smul, smul_comm, ← hjk]
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hunit]
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [smul_eq_mul, mul_one, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]; congr 1
    field_simp; rw [hs]

end QEG.PaperIV.Partials
