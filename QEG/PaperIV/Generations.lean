module

public import Mathlib

/-!
# Paper IV, Sections 10, 11 and 14: generational spectra, gauge structures, core characters

* Isotropic incidence trace and the ratio `3/2`: `incidence_trace`, `transverse_trace`.
* Continuous positive character on a lifted path: `positive_character`.
* Cayley transfer and the node half-amplitude: `cayley_transfer`, `node_transfer`.
* Constitutive polarity: `constitutive_polarity`.
* Frame change of interface comparisons: `face_frame`.
* Composite doublet of a unit triplet: `hopf_section`, `doublet_norm`.
* Vector mass matrix of the stationary doublet and the electroweak couplings: `ew_mass_form`,
  `ew_neutral`, `ewFwd`, `ewInv`, `ew_matching_left`, `ew_matching_right`.
* Hypercharges from Dirac pairings and anomaly freedom: `hypercharges`; mixing matrices:
  `mixing_unitary`.
* Core constitutive character and eight-sector weights: `core_character`, `partition_weights`.
-/

@[expose] public section

open Real Matrix

namespace QEG.PaperIV

/-- Isotropic incidence trace of an orthonormal frame. -/
theorem incidence_trace {n r : ℕ} (e : Fin r → Fin n → ℝ)
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    (∑ a, vecMulVec (e a) (e a)).trace = r := by
  rw [trace_sum]
  simp only [trace, diag, vecMulVec_apply]
  have : ∀ a, ∑ i, e a i * e a i = 1 := fun a => by simpa [dotProduct] using he a a
  simp [this]

theorem transverse_trace (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    (1 - vecMulVec n n : Matrix (Fin 3) (Fin 3) ℝ).trace = 2 ∧
    (1 : Matrix (Fin 3) (Fin 3) ℝ).trace / (1 - vecMulVec n n).trace = 3 / 2 := by
  have h : (1 - vecMulVec n n : Matrix (Fin 3) (Fin 3) ℝ).trace = 2 := by
    simp only [dotProduct, Fin.sum_univ_three] at hn
    simp [Matrix.trace, Fin.sum_univ_three, vecMulVec_apply] <;> linarith
  refine ⟨h, ?_⟩; rw [h]; simp

/-- Continuous positive character on a lifted path. -/
theorem positive_character {Ξ : ℝ → ℝ} (hc : Continuous Ξ) (hpos : ∀ θ, 0 < Ξ θ)
    (hmul : ∀ θ φ, Ξ (θ + φ) = Ξ θ * Ξ φ) {γ : ℝ}
    (hγ : HasDerivAt (fun θ => Real.log (Ξ θ)) γ 0) :
    (∀ θ, Ξ θ = exp (γ * θ)) ∧ (Ξ (2 * π) = 1 ↔ γ = 0) := by
  have h0 : Ξ 0 = 1 := by
    have h := hmul 0 0; rw [add_zero] at h
    have h' : Ξ 0 * (Ξ 0 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' (hpos 0).ne'
    · linarith
  let f : ℝ →+ ℝ := { toFun := fun θ => Real.log (Ξ θ),
                      map_zero' := by simp [h0]
                      map_add' := fun θ φ => by
                        rw [hmul, Real.log_mul (hpos θ).ne' (hpos φ).ne'] }
  have hfc : Continuous f := Continuous.log hc fun θ => (hpos θ).ne'
  have hlin : ∀ θ, f θ = θ * f 1 := by
    intro θ
    have := map_real_smul f hfc θ 1
    rw [smul_eq_mul, smul_eq_mul, mul_one] at this; exact this
  have hd : HasDerivAt (fun θ => θ * f 1) γ 0 := by
    have : (fun θ => Real.log (Ξ θ)) = fun θ => θ * f 1 := funext hlin
    rwa [this] at hγ
  have hγ' : γ = f 1 := by
    have := (hasDerivAt_id' (0:ℝ)).mul_const (f 1)
    rw [one_mul] at this; exact hd.unique this
  have hall : ∀ θ, Ξ θ = exp (γ * θ) := by
    intro θ
    have : Real.log (Ξ θ) = γ * θ := by
      have h1 := hlin θ; have h2 : γ = Real.log (Ξ 1) := hγ'
      have h3 : f θ = Real.log (Ξ θ) := rfl
      have h4 : f 1 = Real.log (Ξ 1) := rfl
      rw [← h3, h1, h4, h2]; ring
    rw [← this, Real.exp_log (hpos θ)]
  refine ⟨hall, ?_⟩
  rw [hall, Real.exp_eq_one_iff]
  constructor
  · intro h; rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h (by positivity)
  · intro h; simp [h]

/-- Rank-one boundary Cayley transfer. -/
theorem cayley_transfer :
    let f := fun z : ℝ => (1 - z) / (1 + z)
    f 0 = 1 ∧ (∀ z, -1 < z → z < 1 → f (-z) = (f z)⁻¹) ∧ HasDerivAt f (-2) 0 ∧
    (∀ z, 0 ≤ z → z < 1 → 0 < f z ∧ f z ≤ 1) := by
  intro f
  refine ⟨by simp [f], fun z h1 h2 => ?_, ?_, fun z h1 h2 => ⟨?_, ?_⟩⟩
  · have : 1 - z ≠ 0 := by linarith
    have : 1 + z ≠ 0 := by linarith
    show (1 - -z) / (1 + -z) = ((1 - z) / (1 + z))⁻¹
    rw [inv_div]; ring
  · have := ((hasDerivAt_id' (0:ℝ)).const_sub 1).div ((hasDerivAt_id' (0:ℝ)).const_add 1) (by norm_num)
    convert this using 1; norm_num
  · simp only [f]; apply div_pos <;> linarith
  · simp only [f]; rw [div_le_one (by linarith)]; linarith

/-- Constitutive polarity: storage scales as `g`, the Legendre dual as `g⁻¹`. -/
theorem constitutive_polarity {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ)
    (hK : IsUnit K.det) (u J : n → ℝ) {g : ℝ} (hg : 0 < g) :
    (1 / 2 : ℝ) * (u ⬝ᵥ (g • K) *ᵥ u) = g * ((1 / 2 : ℝ) * (u ⬝ᵥ K *ᵥ u)) ∧
    (1 / 2 : ℝ) * (J ⬝ᵥ (g • K)⁻¹ *ᵥ J) = g⁻¹ * ((1 / 2 : ℝ) * (J ⬝ᵥ K⁻¹ *ᵥ J)) := by
  constructor
  · rw [smul_mulVec, dotProduct_smul]; simp [smul_eq_mul]; ring
  · have hi : (g • K)⁻¹ = g⁻¹ • K⁻¹ := Matrix.inv_eq_left_inv (by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hg.ne', one_smul, nonsing_inv_mul _ hK])
    rw [hi, smul_mulVec, dotProduct_smul]
    simp [smul_eq_mul]; ring

/-- Cayley node transfer: `ρ_Σ` and the half-amplitude `√((1-x)/(1+x))`. -/
theorem node_transfer {α : ℝ} (h0 : 0 < α) (h5 : α < 5) :
    ((1 - α / 5) / (1 + α / 5))⁻¹ = (1 + α / 5) / (1 - α / 5) ∧
    √((1 - α / 5) / (1 + α / 5)) = exp (-(1 / 2 * Real.log ((1 + α / 5) / (1 - α / 5)))) := by
  constructor
  · rw [inv_div]
  · have hp : 0 < (1 + α / 5) / (1 - α / 5) := div_pos (by linarith) (by linarith)
    have hq : 0 < (1 - α / 5) / (1 + α / 5) := div_pos (by linarith) (by linarith)
    have : -(1 / 2 * Real.log ((1 + α / 5) / (1 - α / 5))) = Real.log (√((1 - α / 5) / (1 + α / 5))) := by
      rw [Real.log_sqrt hq.le, show (1 - α / 5) / (1 + α / 5) = ((1 + α / 5) / (1 - α / 5))⁻¹ by rw [inv_div],
        Real.log_inv]; ring
    rw [this, Real.exp_log (Real.sqrt_pos.mpr hq)]

/-- Frame change of interface comparisons. -/
theorem face_frame {G : Type*} [Group G] (Ft Fs Θ Mt Ms : G) :
    (Ft⁻¹ * Θ * Fs)⁻¹ = Fs⁻¹ * Θ⁻¹ * Ft ∧
    (Ft * Mt)⁻¹ * Θ * (Fs * Ms) = Mt⁻¹ * (Ft⁻¹ * Θ * Fs) * Ms := by
  constructor <;> group

/-- Composite doublet: every unit triplet is the Pauli expectation of a unit spinor. -/
theorem hopf_section (n₀ n₁ n₂ : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 = 1) :
    ∃ u₀ u₁ : ℂ, Complex.normSq u₀ + Complex.normSq u₁ = 1 ∧
      2 * ((starRingEnd ℂ) u₀ * u₁).re = n₀ ∧ 2 * ((starRingEnd ℂ) u₀ * u₁).im = n₁ ∧
      Complex.normSq u₀ - Complex.normSq u₁ = n₂ := by
  by_cases h : n₂ = -1
  · have h0 : n₀ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁]
    have h1 : n₁ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁]
    exact ⟨0, 1, by simp, by simp [h0], by simp [h1], by simp [h]⟩
  · have hpos : 0 < (1 + n₂) / 2 := by
      have : -1 ≤ n₂ := by nlinarith [sq_nonneg n₀, sq_nonneg n₁, sq_nonneg (n₂ + 1)]
      have : -1 < n₂ := lt_of_le_of_ne this (Ne.symm h)
      linarith
    set s := √((1 + n₂) / 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hs2 : s ^ 2 = (1 + n₂) / 2 := Real.sq_sqrt hpos.le
    refine ⟨s, ⟨n₀ / (2 * s), n₁ / (2 * s)⟩, ?_, ?_, ?_, ?_⟩
    · simp [Complex.normSq_apply]; field_simp; rw [hs2]; nlinarith [hn]
    · simp; field_simp
    · simp; field_simp
    · simp [Complex.normSq_apply]; field_simp; rw [hs2]; nlinarith [hn]

/-- The glued doublet has `|Φ|² = χ²/2`. -/
theorem doublet_norm (χ : ℝ) (u₀ u₁ : ℂ) (hu : Complex.normSq u₀ + Complex.normSq u₁ = 1) :
    Complex.normSq ((χ / √2 : ℝ) * u₀) + Complex.normSq ((χ / √2 : ℝ) * u₁) = χ ^ 2 / 2 := by
  simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← mul_add, hu, mul_one, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; ring

/-- Vector mass terms of the stationary doublet `Φ = (0, v/√2)`. -/
theorem ew_mass_form (g g' v W₁ W₂ W₃ B : ℝ) :
    let a : ℂ := (v / (2 * √2) : ℝ) * (g * (W₁ - Complex.I * W₂))
    let b : ℂ := (v / (2 * √2) : ℝ) * (-g * W₃ + g' * B)
    Complex.normSq a + Complex.normSq b
      = g ^ 2 * v ^ 2 / 4 * ((W₁ ^ 2 + W₂ ^ 2) / 2) +
        (1 / 2) * (v ^ 2 / 4 * (g ^ 2 * W₃ ^ 2 - 2 * g * g' * W₃ * B + g' ^ 2 * B ^ 2)) := by
  intro a b
  have hk : (v / (2 * √2)) * (v / (2 * √2)) = v ^ 2 / 8 := by
    rw [div_mul_div_comm, show 2 * √2 * (2 * √2) = 4 * (√2 * √2) by ring,
      Real.mul_self_sqrt (by norm_num)]; ring
  have e1 : Complex.normSq ((g : ℂ) * (W₁ - Complex.I * W₂)) = g ^ 2 * (W₁ ^ 2 + W₂ ^ 2) := by
    simp [Complex.normSq_apply]; ring
  have e2 : Complex.normSq (-(g : ℂ) * W₃ + g' * B) = (-g * W₃ + g' * B) ^ 2 := by
    rw [show -(g : ℂ) * W₃ + g' * B = ((-g * W₃ + g' * B : ℝ) : ℂ) by push_cast; ring,
      Complex.normSq_ofReal]; ring
  simp only [a, b, Complex.normSq_mul, Complex.normSq_ofReal, e1, e2, hk]
  ring

/-- Neutral mass matrix: eigenvalues `0` and `m_Z²`, photon direction and couplings. -/
theorem ew_neutral {g g' v : ℝ} (hg : 0 < g) (hg' : 0 < g') (hv : 0 < v) :
    let M := (v ^ 2 / 4) • !![g ^ 2, -(g * g'); -(g * g'), g' ^ 2]
    let sW := g' / √(g ^ 2 + g' ^ 2)
    let cW := g / √(g ^ 2 + g' ^ 2)
    (∀ l : ℝ, (M - l • 1).det = l * (l - (g ^ 2 + g' ^ 2) * v ^ 2 / 4)) ∧
    M *ᵥ ![sW, cW] = 0 ∧ g * sW = g' * cW ∧
    1 / (g * sW) ^ 2 = 1 / g ^ 2 + 1 / g' ^ 2 ∧
    sW ^ 2 = 1 - (g ^ 2 * v ^ 2 / 4) / ((g ^ 2 + g' ^ 2) * v ^ 2 / 4) := by
  intro M sW cW
  have hS : 0 < g ^ 2 + g' ^ 2 := by positivity
  have hq : √(g ^ 2 + g' ^ 2) ^ 2 = g ^ 2 + g' ^ 2 := Real.sq_sqrt hS.le
  have hq0 : 0 < √(g ^ 2 + g' ^ 2) := Real.sqrt_pos.mpr hS
  refine ⟨fun l => ?_, ?_, ?_, ?_, ?_⟩
  · simp [M, det_fin_two]; ring
  · ext i; fin_cases i <;> simp [M, sW, cW, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · simp only [sW, cW]; ring
  · simp only [sW]; field_simp; rw [hq]; ring
  · simp only [sW]; field_simp; rw [hq]; ring

/-- Hypercharges from Dirac pairings and anomaly freedom. -/
theorem hypercharges (YQ Yu Yd YL Ye Yν : ℝ)
    (hu : Yu = YQ + 1 / 2) (hd : Yd = YQ - 1 / 2) (he : Ye = YL - 1 / 2) (hν : Yν = YL + 1 / 2)
    (hC : 3 * YQ + YL = 0) :
    6 * YQ + 2 * YL - 3 * Yu - 3 * Yd - Ye - Yν = 0 ∧
    2 * YQ - Yu - Yd = 0 ∧
    (Yν = 0 → YQ = 1 / 6 ∧ Yu = 2 / 3 ∧ Yd = -1 / 3 ∧ YL = -1 / 2 ∧ Ye = -1 ∧
      6 * YQ ^ 3 + 2 * YL ^ 3 - 3 * Yu ^ 3 - 3 * Yd ^ 3 - Ye ^ 3 - Yν ^ 3 = 0) := by
  refine ⟨by subst hu hd he hν; linarith, by subst hu hd; ring, fun h0 => ?_⟩
  have hL : YL = -1 / 2 := by linarith
  have hQ : YQ = 1 / 6 := by linarith
  subst hu hd he
  refine ⟨hQ, by rw [hQ]; norm_num, by rw [hQ]; norm_num, hL, by rw [hL]; norm_num, ?_⟩
  rw [hQ, hL, h0]; norm_num

/-- Mixing matrices of biunitary diagonalizations are unitary. -/
theorem mixing_unitary {n : Type*} [Fintype n] [DecidableEq n] (U V : Matrix n n ℂ)
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ)) :
    star U * V ∈ unitary (Matrix n n ℂ) :=
  Submonoid.mul_mem _ (Unitary.star_mem hU) hV

/-- The core constitutive character `r(α)`. -/
theorem core_character {α : ℝ} (hα : 0 < α) :
    (1 + 5 * α) * (5 + 12 * α) / (5 * (1 + 3 * α) * (1 + 4 * α))
      = 1 + 2 * α / (5 * (1 + 3 * α) * (1 + 4 * α)) ∧
    1 < (1 + 5 * α) * (5 + 12 * α) / (5 * (1 + 3 * α) * (1 + 4 * α)) := by
  have hden : 0 < 5 * (1 + 3 * α) * (1 + 4 * α) := by positivity
  constructor
  · field_simp; ring
  · rw [lt_div_iff₀ hden]; nlinarith

/-- Trace and amplitude weights of the eight-sector representation. -/
theorem partition_weights :
    (1 / 8 : ℝ) * (diagonal ![1, 1, 1, 1, 1, 0, 0, 0] : Matrix (Fin 8) (Fin 8) ℝ).trace = 5 / 8 ∧
    (1 / √2) ^ 2 + (1 / √2) ^ 2 = (1 : ℝ) ∧ (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp [trace, Fin.sum_univ_eight]; norm_num
  · rw [div_pow, h2]; norm_num
  · rw [div_pow, h2]; norm_num

/-- Electroweak couplings from the core masses: forward map. -/
noncomputable def ewFwd (α mW mZ mH : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let e := √(4 * π * α); let s := √(1 - mW ^ 2 / mZ ^ 2); let c := mW / mZ
  let g := e / s; let g' := e / c; let v := 2 * mW / g
  (e, g, g', v, mH ^ 2 / (2 * v ^ 2))

noncomputable def ewInv (e g g' v l : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (e ^ 2 / (4 * π), g * v / 2, v / 2 * √(g ^ 2 + g' ^ 2), v * √(2 * l))

theorem ew_matching_left {α mW mZ mH : ℝ} (hα : 0 < α) (hW : 0 < mW) (hWZ : mW < mZ) (hH : 0 < mH) :
    let p := ewFwd α mW mZ mH
    0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧
    1 / p.1 ^ 2 = 1 / p.2.1 ^ 2 + 1 / p.2.2.1 ^ 2 ∧
    ewInv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = (α, mW, mZ, mH) := by
  intro p
  have hZ : 0 < mZ := hW.trans hWZ
  have hr : mW ^ 2 / mZ ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  set e := √(4 * π * α) with he_def
  set s := √(1 - mW ^ 2 / mZ ^ 2) with hs_def
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have he2 : e ^ 2 = 4 * π * α := Real.sq_sqrt (by positivity)
  have hs2 : s ^ 2 = 1 - mW ^ 2 / mZ ^ 2 := Real.sq_sqrt (by linarith)
  have hp : p = (e, e / s, e / (mW / mZ), 2 * mW / (e / s), mH ^ 2 / (2 * (2 * mW / (e / s)) ^ 2)) := rfl
  rw [hp]
  refine ⟨he, by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
  · field_simp; rw [hs2]; field_simp; ring
  · simp only [ewInv, Prod.mk.injEq]
    have hsum : (e / s) ^ 2 + (e / (mW / mZ)) ^ 2 = (e * mZ / (s * mW)) ^ 2 := by
      field_simp; rw [hs2]; field_simp; ring
    refine ⟨by rw [he2]; field_simp, by field_simp, ?_, ?_⟩
    · rw [hsum, Real.sqrt_sq (by positivity)]; field_simp
    · have hv : 0 < 2 * mW / (e / s) := by positivity
      rw [show 2 * (mH ^ 2 / (2 * (2 * mW / (e / s)) ^ 2)) = (mH / (2 * mW / (e / s))) ^ 2 by
        field_simp, Real.sqrt_sq (by positivity)]
      field_simp

theorem ew_matching_right {e g g' v l : ℝ} (he : 0 < e) (hg : 0 < g) (hg' : 0 < g') (hv : 0 < v)
    (hl : 0 < l) (hc : 1 / e ^ 2 = 1 / g ^ 2 + 1 / g' ^ 2) :
    let q := ewInv e g g' v l
    0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ 0 < q.2.2.2 ∧
    ewFwd q.1 q.2.1 q.2.2.1 q.2.2.2 = (e, g, g', v, l) := by
  intro q
  have hS : 0 < g ^ 2 + g' ^ 2 := by positivity
  set R := √(g ^ 2 + g' ^ 2) with hR_def
  have hR : 0 < R := Real.sqrt_pos.mpr hS
  have hR2 : R ^ 2 = g ^ 2 + g' ^ 2 := Real.sq_sqrt hS.le
  have hgR : g < R := by
    rw [hR_def, Real.lt_sqrt hg.le]; nlinarith
  have he2 : e ^ 2 = g ^ 2 * g' ^ 2 / R ^ 2 := by
    rw [hR2]; field_simp at hc ⊢; linarith
  have heR : e = g * g' / R := by
    have : (g * g' / R) ^ 2 = e ^ 2 := by rw [he2]; ring
    have := (sq_eq_sq₀ (by positivity : (0:ℝ) ≤ g * g' / R) he.le).mp this
    exact this.symm
  have hq : q = (e ^ 2 / (4 * π), g * v / 2, v / 2 * R, v * √(2 * l)) := rfl
  rw [hq]
  refine ⟨by positivity, by positivity, by nlinarith, by positivity, ?_⟩
  simp only [ewFwd, Prod.mk.injEq]
  have h1 : √(4 * π * (e ^ 2 / (4 * π))) = e := by
    rw [show 4 * π * (e ^ 2 / (4 * π)) = e ^ 2 by field_simp, Real.sqrt_sq he.le]
  have h2 : √(1 - (g * v / 2) ^ 2 / (v / 2 * R) ^ 2) = g' / R := by
    rw [show 1 - (g * v / 2) ^ 2 / (v / 2 * R) ^ 2 = (g' / R) ^ 2 by
      field_simp; rw [hR2]; ring, Real.sqrt_sq (by positivity)]
  rw [h1, h2]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [heR]; field_simp
  · rw [heR]; field_simp
  · rw [heR]; field_simp
  · have hsq : √(2 * l) ^ 2 = 2 * l := Real.sq_sqrt (by positivity)
    rw [heR]; field_simp; rw [hsq]

end QEG.PaperIV
