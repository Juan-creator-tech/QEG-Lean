module

public import Mathlib

/-!
# Paper IV, Sections 8 and 9: flux tubes, residual interactions and the scalar sector

* Virial identity for the three-term functional: `virial`, `virial_two`, `virial_three`.
* Spherical zero-point pressure and the Dirichlet value `x₁ = π`: `zero_point_pressure`,
  `dirichlet_first_zero`.
* Yukawa kernel, static source energies and the dominant channel: `yukawa_radial`,
  `source_energy`, `cross_energy`, `yukawa_dominance`.
* Relative volume: `det_one_add_smul_three`, `logdet_differentials`, `relative_volume_factor`,
  `logdet_local`, `scalar_port_hessian`.
* Spatial trace channel and its uniqueness: `trace_channel`, `invariant_trace_line`.
* Scalar plane: `trace_eigenline`, `two_scalar_spectrum`, `scalar_schur_static`,
  `scalar_quadratic_pencil`, `pencil_transpose`, `channel_decomposition`.
* Gauge-invariant vector masses: `no_proca`, `higgs_vector_mass`, `triplet_gauge_masses`.
* Stationary defect–trace coupling: `trace_coupling`.
* Tube energies and flux quantization: `tube_energy_bound`, `winding_flux`.
-/

@[expose] public section

open Real Filter Topology Matrix

namespace QEG.PaperIV

/-- Virial identity for the three-term functional. -/
theorem virial {N E₂ E₀ EF : ℝ}
    (hst : HasDerivAt (fun l : ℝ => l ^ (2 - N) * E₂ + l ^ (-N) * E₀ + l ^ (4 - N) * EF) 0 1) :
    (N - 2) * E₂ + N * E₀ = (4 - N) * EF := by
  have h : HasDerivAt (fun l : ℝ => l ^ (2 - N) * E₂ + l ^ (-N) * E₀ + l ^ (4 - N) * EF)
      ((2 - N) * 1 ^ (2 - N - 1) * E₂ + (-N) * 1 ^ (-N - 1) * E₀ + (4 - N) * 1 ^ (4 - N - 1) * EF) 1 := by
    have hr : ∀ r : ℝ, HasDerivAt (fun l : ℝ => l ^ r) (r * 1 ^ (r - 1)) 1 :=
      fun r => Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    exact (((hr _).mul_const E₂).add ((hr _).mul_const E₀)).add ((hr _).mul_const EF)
  have := h.unique hst
  simp only [one_rpow, mul_one] at this
  linarith

theorem virial_two {E₂ E₀ EF : ℝ} (h : ((2:ℝ) - 2) * E₂ + 2 * E₀ = (4 - 2) * EF) : E₀ = EF := by linarith

theorem virial_three {E₂ E₀ EF : ℝ} (h : ((3:ℝ) - 2) * E₂ + 3 * E₀ = (4 - 3) * EF)
    (h0 : 0 < E₂ + E₀) (h2 : 0 ≤ E₂) (h00 : 0 ≤ E₀) : EF = E₂ + 3 * E₀ ∧ 0 < EF := by
  constructor <;> linarith

/-- Spherical zero-point pressure. -/
theorem zero_point_pressure {ħ c x₁ R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun r : ℝ => ħ * (x₁ * c / r) / 2) (-(ħ * x₁ * c) / (2 * R ^ 2)) R ∧
    HasDerivAt (fun r : ℝ => 4 * π * r ^ 3 / 3) (4 * π * R ^ 2) R ∧
    -(-(ħ * x₁ * c) / (2 * R ^ 2)) / (4 * π * R ^ 2) = x₁ * ħ * c / (8 * π * R ^ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have := ((hasDerivAt_inv hR.ne').const_mul (ħ * (x₁ * c))).div_const 2
    convert this using 1
    · funext r; simp [div_eq_mul_inv]; ring
    · field_simp
  · have := ((hasDerivAt_pow 3 R).const_mul (4 * π)).div_const 3
    convert this using 1; push_cast; ring
  · field_simp; ring

/-- The Dirichlet value `x₁ = π`: first positive zero of `sin x / x`. -/
theorem dirichlet_first_zero :
    Real.sin π / π = 0 ∧ ∀ x : ℝ, 0 < x → x < π → Real.sin x / x ≠ 0 := by
  refine ⟨by simp, fun x hx hxπ => ?_⟩
  exact div_ne_zero (Real.sin_pos_of_pos_of_lt_pi hx hxπ).ne' hx.ne'

/-- The Yukawa kernel solves the radial massive equation and has unit flux at the origin. -/
theorem yukawa_radial {μ r : ℝ} (hr : 0 < r) :
    let f := fun s : ℝ => exp (-μ * s) / (4 * π * s)
    let f' := fun s : ℝ => -(1 + μ * s) * exp (-μ * s) / (4 * π * s ^ 2)
    let f'' := fun s : ℝ => (2 + 2 * μ * s + μ ^ 2 * s ^ 2) * exp (-μ * s) / (4 * π * s ^ 3)
    HasDerivAt f (f' r) r ∧ HasDerivAt f' (f'' r) r ∧
    f'' r + 2 / r * f' r = μ ^ 2 * f r ∧ -(4 * π * r ^ 2 * f' r) = (1 + μ * r) * exp (-μ * r) := by
  intro f f' f''
  have hpi : 0 < π := pi_pos
  have he : ∀ s, HasDerivAt (fun s : ℝ => exp (-μ * s)) (exp (-μ * s) * (-μ)) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul (-μ)).exp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ => 4 * π * s) (4 * π) r := by
      simpa using (hasDerivAt_id r).const_mul (4 * π)
    convert (he r).div hd (by positivity) using 1
    simp only [f']; field_simp; ring
  · have hn : HasDerivAt (fun s : ℝ => -(1 + μ * s) * exp (-μ * s))
        (-μ * exp (-μ * r) + -(1 + μ * r) * (exp (-μ * r) * (-μ))) r := by
      have h1 : HasDerivAt (fun s : ℝ => -(1 + μ * s)) (-μ) r := by
        have := (((hasDerivAt_id' r).const_mul μ).const_add 1).neg
        convert this using 1; ring
      exact h1.mul (he r)
    have hd : HasDerivAt (fun s : ℝ => 4 * π * s ^ 2) (4 * π * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (4 * π)
    convert hn.div hd (by positivity) using 1
    simp only [f'']; field_simp; ring
  · simp only [f, f', f'']; field_simp; ring
  · simp only [f']; field_simp

/-- The slowest-decaying channels dominate the Yukawa sum. -/
theorem yukawa_dominance {ι : Type*} (s : Finset ι) (μ g : ι → ℝ) (m : ℝ)
    (hm : ∀ i ∈ s, m ≤ μ i) :
    Tendsto (fun R : ℝ => (∑ i ∈ s, g i * exp (-μ i * R)) * exp (m * R)) atTop
      (𝓝 (∑ i ∈ s with μ i = m, g i)) := by
  rw [Finset.sum_filter]
  have : (fun R : ℝ => (∑ i ∈ s, g i * exp (-μ i * R)) * exp (m * R))
      = fun R => ∑ i ∈ s, g i * exp (-(μ i - m) * R) := by
    funext R; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [this]
  refine tendsto_finsetSum s fun i hi => ?_
  split_ifs with h
  · simp [h]
  · have hpos : 0 < μ i - m := lt_of_le_of_ne (sub_nonneg.mpr (hm i hi)) (fun h' => h (by linarith))
    have : Tendsto (fun R : ℝ => exp (-(μ i - m) * R)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
      convert this using 2; simp; ring_nf
    simpa using this.const_mul (g i)

/-- Cubic expansion of `det (1 + t A)` in dimension three. -/
lemma det_one_add_smul_three (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (1 + t • A).det = 1 + t * A.trace + t ^ 2 * ((A.trace ^ 2 - (A * A).trace) / 2) + t ^ 3 * A.det := by
  simp [det_fin_three, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply]; ring

/-- Second derivative of `f ∘ g` at `0`. -/
lemma second_deriv_comp {f f' f'' g g' : ℝ → ℝ} {g₂ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hg : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g₂ 0) :
    deriv (deriv (fun t => f (g t))) 0 = f'' (g 0) * g' 0 ^ 2 + f' (g 0) * g₂ := by
  have h1 : deriv (fun t => f (g t)) =ᶠ[𝓝 0] fun t => f' (g t) * g' t :=
    hg.mono fun t ht => ((hf (g t)).comp t ht).deriv
  rw [h1.deriv_eq]
  have hg0 : HasDerivAt g (g' 0) 0 := hg.self_of_nhds
  have h2 : HasDerivAt (fun t => f' (g t) * g' t) (f'' (g 0) * g' 0 * g' 0 + f' (g 0) * g₂) (0:ℝ) :=
    ((hf' (g 0)).comp (0:ℝ) hg0).mul hg'
  rw [h2.deriv]; ring

/-- First and second differentials of the relative volume along `1 + t A`. -/
theorem logdet_differentials (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t • A).det) A.trace 0 ∧
    deriv (deriv (fun t : ℝ => Real.log (1 + t • A).det)) 0 = -(A * A).trace := by
  set a := A.trace; set b := (A.trace ^ 2 - (A * A).trace) / 2; set d := A.det
  have hp : ∀ t, (1 + t • A).det = 1 + t * a + t ^ 2 * b + t ^ 3 * d := det_one_add_smul_three A
  set p := fun t : ℝ => 1 + t * a + t ^ 2 * b + t ^ 3 * d
  have hpd : ∀ t, HasDerivAt p (a + 2 * t * b + 3 * t ^ 2 * d) t := by
    intro t
    have := ((((hasDerivAt_id' t).mul_const a).const_add 1).add ((hasDerivAt_pow 2 t).mul_const b)).add
      ((hasDerivAt_pow 3 t).mul_const d)
    convert this using 1; push_cast; ring
  have hpc : Continuous p := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), p t ≠ 0 := hpc.continuousAt.eventually_ne (by simp [p])
  have hlog : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun t => Real.log (p t))
      ((a + 2 * t * b + 3 * t ^ 2 * d) / p t) t :=
    hev.mono fun t ht => (hpd t).log ht
  have hfun : (fun t : ℝ => Real.log (1 + t • A).det) = fun t => Real.log (p t) := by funext t; rw [hp]
  rw [hfun]
  constructor
  · have := hlog.self_of_nhds; simpa [p] using this
  · have hev2 : deriv (fun t => Real.log (p t)) =ᶠ[𝓝 0] fun t => (a + 2 * t * b + 3 * t ^ 2 * d) / p t :=
      hlog.mono fun t ht => ht.deriv
    rw [hev2.deriv_eq]
    have hq : HasDerivAt (fun t => a + 2 * t * b + 3 * t ^ 2 * d) (2 * b) 0 := by
      have := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const b).const_add a |>.add
        ((hasDerivAt_pow 2 (0:ℝ)).const_mul 3 |>.mul_const d)
      convert this using 1; simp
    have h3 : HasDerivAt (fun t => (a + 2 * t * b + 3 * t ^ 2 * d) / p t)
        ((2 * b * p 0 - (a + 2 * 0 * b + 3 * 0 ^ 2 * d) * (a + 2 * 0 * b + 3 * 0 ^ 2 * d)) / p 0 ^ 2) 0 :=
      hq.div (hpd 0) (by simp [p])
    rw [h3.deriv]; simp [p, b]; ring

/-- Relative volume factorizes: `det(Ḡ⁻¹(G + t h)) = det(Ḡ⁻¹ G) det(1 + t G⁻¹ h)`. -/
theorem relative_volume_factor (Gb G h : Matrix (Fin 3) (Fin 3) ℝ) (hG : IsUnit G.det) (t : ℝ) :
    (Gb⁻¹ * (G + t • h)).det = (Gb⁻¹ * G).det * (1 + t • (G⁻¹ * h)).det := by
  have : G + t • h = G * (1 + t • (G⁻¹ * h)) := by
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, mul_nonsing_inv _ hG, one_mul]
  rw [this, ← mul_assoc, det_mul]

/-- The spatial trace channel: rank-one Hessian at the background. -/
theorem trace_channel (c₂ c₄ V₀ : ℝ) (h k : Matrix (Fin 3) (Fin 3) ℝ) :
    let f := fun L : ℝ => V₀ + c₂ * L ^ 2 + c₄ * L ^ 4
    (∀ L, HasDerivAt f (2 * c₂ * L + 4 * c₄ * L ^ 3) L) ∧
    (∀ L, HasDerivAt (fun L => 2 * c₂ * L + 4 * c₄ * L ^ 3) (2 * c₂ + 12 * c₄ * L ^ 2) L) ∧
    (2 * c₂ + 12 * c₄ * 0 ^ 2) * h.trace * k.trace
      = 3 * (2 * c₂) * (((h.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
          ((k.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).trace := by
  intro f
  refine ⟨fun L => ?_, fun L => ?_, ?_⟩
  · have := (((hasDerivAt_pow 2 L).const_mul c₂).const_add V₀).add ((hasDerivAt_pow 4 L).const_mul c₄)
    convert this using 1; push_cast; ring
  · have := ((hasDerivAt_id' L).const_mul (2 * c₂)).add ((hasDerivAt_pow 3 L).const_mul (4 * c₄))
    convert this using 1; push_cast; ring
  · simp [Matrix.trace, Fin.sum_univ_three, smul_smul]; ring

/-- The trace line is the unique rotation-invariant line of symmetric forms. -/
theorem invariant_trace_line (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S)
    (hz : !![0, -1, 0; 1, 0, 0; 0, 0, 1] * S = S * !![0, -1, 0; 1, 0, 0; 0, 0, 1])
    (hx : !![1, 0, 0; 0, 0, -1; 0, 1, 0] * S = S * !![1, 0, 0; 0, 0, -1; 0, 1, 0]) :
    S = S 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have z01 := congrFun (congrFun hz 0) 1
  have z00 := congrFun (congrFun hz 0) 0
  have z02 := congrFun (congrFun hz 0) 2
  have z12 := congrFun (congrFun hz 1) 2
  have x11 := congrFun (congrFun hx 1) 1
  have x12 := congrFun (congrFun hx 1) 2
  have x01 := congrFun (congrFun hx 0) 1
  have s01 := congrFun (congrFun hS 0) 1
  have s02 := congrFun (congrFun hS 0) 2
  have s12 := congrFun (congrFun hS 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at z01 z00 z02 z12 x11 x12 x01 s01 s02 s12
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Trace eigenline criterion on the scalar plane. -/
theorem trace_eigenline (H K : Matrix (Fin 2) (Fin 2) ℝ) (μ2 : ℝ) :
    H *ᵥ ![0, 1] = μ2 • (K *ᵥ ![0, 1]) ↔ H 1 1 = μ2 * K 1 1 ∧ H 0 1 = μ2 * K 0 1 := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exact ⟨h1, h0⟩
  · rintro ⟨h1, h0⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0, h1]

/-- Generalized spectrum of the scalar plane. -/
theorem two_scalar_spectrum (a b c p q r : ℝ) (ha : 0 < a) (hK : 0 < a * c - b ^ 2)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hH : 0 ≤ p * r - q ^ 2) :
    let δK := a * c - b ^ 2; let δH := p * r - q ^ 2; let β := p * c + r * a - 2 * q * b
    (∀ l : ℝ, (!![p, q; q, r] - l • !![a, b; b, c]).det = δK * l ^ 2 - β * l + δH) ∧
    0 ≤ β ^ 2 - 4 * δK * δH ∧ 0 ≤ β ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 →
      let l := (β + s * √(β ^ 2 - 4 * δK * δH)) / (2 * δK)
      δK * l ^ 2 - β * l + δH = 0 ∧ 0 ≤ l) := by
  intro δK δH β
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hdisc : 0 ≤ β ^ 2 - 4 * δK * δH := by
    have key : a ^ 2 * (β ^ 2 - 4 * δK * δH) =
        (a * (a * r - c * p) - 2 * b * (a * q - b * p)) ^ 2 + 4 * δK * (a * q - b * p) ^ 2 := by
      simp only [δK, δH, β]; ring
    have : 0 ≤ a ^ 2 * (β ^ 2 - 4 * δK * δH) := by rw [key]; positivity
    by_contra hneg; push Not at hneg
    have : a ^ 2 * (β ^ 2 - 4 * δK * δH) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have hβ : 0 ≤ β := by
    simp only [β]
    nlinarith [sq_nonneg (p * c - r * a), sq_nonneg (q * c - b * r), sq_nonneg (q * a - b * p),
      mul_nonneg hp hr, mul_nonneg hp hc.le, mul_nonneg hr ha.le, sq_nonneg (b * q)]
  refine ⟨fun l => ?_, hdisc, hβ, fun s hs => ?_⟩
  · simp [det_fin_two]; ring
  · intro l
    have hsq := Real.sq_sqrt hdisc
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hδ : 0 < δK := hK
    constructor
    · have e : δK * l ^ 2 - β * l + δH
          = (s ^ 2 * √(β ^ 2 - 4 * δK * δH) ^ 2 - (β ^ 2 - 4 * δK * δH)) / (4 * δK) := by
        simp only [l]; field_simp; ring
      rw [e, hsq, hs2]; simp
    · apply div_nonneg _ (by positivity)
      have hle : √(β ^ 2 - 4 * δK * δH) ≤ β := by
        rw [Real.sqrt_le_left hβ]; nlinarith [mul_nonneg hδ.le hH]
      rcases hs with rfl | rfl
      · nlinarith [Real.sqrt_nonneg (β ^ 2 - 4 * δK * δH)]
      · linarith

/-- Completed square of a static quadratic source problem; minimum `-½ J·A⁻¹J`. -/
theorem source_energy {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : Aᵀ = A)
    (hU : IsUnit A.det) (J φ : n → ℝ) :
    (1 / 2 : ℝ) * (φ ⬝ᵥ A *ᵥ φ) - J ⬝ᵥ φ
      = (1 / 2 : ℝ) * ((φ - A⁻¹ *ᵥ J) ⬝ᵥ A *ᵥ (φ - A⁻¹ *ᵥ J)) - (1 / 2 : ℝ) * (J ⬝ᵥ A⁻¹ *ᵥ J) := by
  have hAu : A *ᵥ (A⁻¹ *ᵥ J) = J := by rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  have hsym : ∀ x y : n → ℝ, x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have e1 : (A⁻¹ *ᵥ J) ⬝ᵥ A *ᵥ φ = J ⬝ᵥ φ := by rw [hsym, hAu, dotProduct_comm]
  have e2 : (A⁻¹ *ᵥ J) ⬝ᵥ A *ᵥ (A⁻¹ *ᵥ J) = J ⬝ᵥ A⁻¹ *ᵥ J := by rw [hAu, dotProduct_comm]
  have e3 : φ ⬝ᵥ A *ᵥ (A⁻¹ *ᵥ J) = J ⬝ᵥ φ := by rw [hAu, dotProduct_comm]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, e1, e2, e3]
  ring

/-- The interaction energy of two sources: `-J₁·A⁻¹J₂`. -/
theorem cross_energy {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : Aᵀ = A)
    (J₁ J₂ : n → ℝ) :
    -(1 / 2 : ℝ) * ((J₁ + J₂) ⬝ᵥ A⁻¹ *ᵥ (J₁ + J₂)) - (-(1 / 2 : ℝ) * (J₁ ⬝ᵥ A⁻¹ *ᵥ J₁))
      - (-(1 / 2 : ℝ) * (J₂ ⬝ᵥ A⁻¹ *ᵥ J₂)) = -(J₁ ⬝ᵥ A⁻¹ *ᵥ J₂) := by
  have hs : J₂ ⬝ᵥ A⁻¹ *ᵥ J₁ = J₁ ⬝ᵥ A⁻¹ *ᵥ J₂ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hA, dotProduct_comm]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hs]
  ring

/-- Local first-order data of the relative volume along `1 + t A`. -/
lemma logdet_local (L₀ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ g' : ℝ → ℝ, (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun t : ℝ => L₀ + Real.log (1 + t • A).det) (g' t) t) ∧
      g' 0 = A.trace ∧ HasDerivAt g' (-(A * A).trace) 0 := by
  set a := A.trace; set b := (A.trace ^ 2 - (A * A).trace) / 2; set d := A.det
  set p := fun t : ℝ => 1 + t * a + t ^ 2 * b + t ^ 3 * d
  have hp : ∀ t : ℝ, (1 + t • A).det = p t := det_one_add_smul_three A
  have hpd : ∀ t, HasDerivAt p (a + 2 * t * b + 3 * t ^ 2 * d) t := by
    intro t
    have := ((((hasDerivAt_id' t).mul_const a).const_add 1).add ((hasDerivAt_pow 2 t).mul_const b)).add
      ((hasDerivAt_pow 3 t).mul_const d)
    convert this using 1; push_cast; ring
  have hpc : Continuous p := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), p t ≠ 0 := hpc.continuousAt.eventually_ne (by simp [p])
  refine ⟨fun t => (a + 2 * t * b + 3 * t ^ 2 * d) / p t, ?_, by simp [p], ?_⟩
  · refine hev.mono fun t ht => ?_
    have := ((hpd t).log ht).const_add L₀
    simp only [hp]; exact this
  · have hq : HasDerivAt (fun t => a + 2 * t * b + 3 * t ^ 2 * d) (2 * b) 0 := by
      have := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const b).const_add a |>.add
        ((hasDerivAt_pow 2 (0:ℝ)).const_mul 3 |>.mul_const d)
      convert this using 1; simp
    have h3 := hq.div (hpd 0) (by simp [p])
    convert h3 using 1; simp [p, b]; ring

/-- Hessian of a scalar-port potential of the relative volume. -/
theorem scalar_port_hessian {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (L₀ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    deriv (deriv (fun t : ℝ => f (L₀ + Real.log (1 + t • A).det))) 0
      = f'' L₀ * A.trace ^ 2 - f' L₀ * (A * A).trace := by
  obtain ⟨g', hg, hg0, hg'⟩ := logdet_local L₀ A
  rw [second_deriv_comp hf hf' hg hg', hg0]; simp; ring

/-- Schur reduction of the scalar pencil, case (ii): no complementary kinetic terms. -/
theorem scalar_schur_static {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (Hxx Kxx : Matrix m m ℝ) (Hxy : Matrix m k ℝ) (Hyx : Matrix k m ℝ) (Hyy : Matrix k k ℝ)
    (hY : IsUnit Hyy.det) (z : ℝ) :
    (fromBlocks Hxx Hxy Hyx Hyy - z • fromBlocks Kxx 0 0 0).det
      = Hyy.det * ((Hxx - Hxy * Hyy⁻¹ * Hyx) - z • Kxx).det := by
  have := Hyy.invertibleOfIsUnitDet hY
  have hs : fromBlocks Hxx Hxy Hyx Hyy - z • fromBlocks Kxx 0 0 0
      = fromBlocks (Hxx - z • Kxx) Hxy Hyx Hyy := by
    ext (i | i) (j | j) <;> simp
  rw [hs, det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  congr 2; abel

/-- Case (iii): the effective quadratic pencil. -/
theorem scalar_quadratic_pencil {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (Hxx Kxx : Matrix m m ℝ) (Hxy Kxy : Matrix m k ℝ) (Hyx Kyx : Matrix k m ℝ) (Hyy : Matrix k k ℝ)
    (hY : IsUnit Hyy.det) (z : ℝ) :
    (fromBlocks Hxx Hxy Hyx Hyy - z • fromBlocks Kxx Kxy Kyx 0).det
      = Hyy.det * ((Hxx - Hxy * Hyy⁻¹ * Hyx)
          - z • (Kxx - Kxy * (Hyy⁻¹ * Hyx) - (Hxy * Hyy⁻¹) * Kyx) - (z ^ 2) • (Kxy * Hyy⁻¹ * Kyx)).det := by
  have := Hyy.invertibleOfIsUnitDet hY
  have hs : fromBlocks Hxx Hxy Hyx Hyy - z • fromBlocks Kxx Kxy Kyx 0
      = fromBlocks (Hxx - z • Kxx) (Hxy - z • Kxy) (Hyx - z • Kyx) Hyy := by
    ext (i | i) (j | j) <;> simp
  rw [hs, det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  congr 2
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul,
    Matrix.mul_assoc, sq]
  abel

/-- With symmetric `H`, the two mixed terms of the pencil are transposes. -/
theorem pencil_transpose {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (Hxy : Matrix m k ℝ) (Hyx : Matrix k m ℝ) (Hyy : Matrix k k ℝ)
    (h1 : Hyxᵀ = Hxy) (h2 : Hyyᵀ = Hyy) : (Hyy⁻¹ * Hyx)ᵀ = Hxy * Hyy⁻¹ := by
  rw [transpose_mul, transpose_nonsing_inv, h1, h2]

/-- A local vector mass term is gauge invariant only when it vanishes. -/
theorem no_proca (m : ℝ) :
    (∀ a v : Fin 4 → ℝ, m ^ 2 * ((a 0 + v 0) ^ 2 - (a 1 + v 1) ^ 2 - (a 2 + v 2) ^ 2 - (a 3 + v 3) ^ 2)
      = m ^ 2 * (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2 - a 3 ^ 2)) ↔ m = 0 := by
  constructor
  · intro h
    have := h 0 ![1, 0, 0, 0]
    simp at this; exact this
  · rintro rfl a v; simp

/-- The covariant derivative of a charged field and its gauge-invariant mass term. -/
theorem higgs_vector_mass (q a : ℝ) (Φ₀ : ℂ) :
    Complex.normSq (0 - Complex.I * q * a * Φ₀) = q ^ 2 * Complex.normSq Φ₀ * a ^ 2 := by
  simp [Complex.normSq_mul, Complex.normSq_neg]; ring

/-- Envelope theorem: the stationary energy responds only through the explicit volume. -/
theorem trace_coupling {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : F × ℝ → ℝ} {η : ℝ → F} {I : ℝ} {dη : F} {D : F × ℝ →L[ℝ] ℝ}
    (hE : HasFDerivAt E D (η I, I)) (hη : HasDerivAt η dη I) (hstat : ∀ u : F, D (u, 0) = 0) :
    HasDerivAt (fun J => E (η J, J)) (D (0, 1)) I := by
  have hp : HasDerivAt (fun J => (η J, J)) (dη, 1) I := hη.prodMk (hasDerivAt_id I)
  have h := HasFDerivAt.comp_hasDerivAt (f := fun J => (η J, J)) I hE hp
  have hv : D (dη, 1) = D (0, 1) := by
    rw [show ((dη, (1:ℝ)) : F × ℝ) = (dη, 0) + (0, 1) by simp, map_add, hstat, zero_add]
  rw [hv] at h; exact h

/-- Decomposition of the static Green operator into reducing channels. -/
theorem channel_decomposition {n : Type*} [Fintype n] [DecidableEq n]
    (K H V : Matrix n n ℝ) (m2 : n → ℝ) (hK : Vᵀ * K * V = 1) (hH : Vᵀ * H * V = diagonal m2)
    (ε : ℝ) (hε : ∀ i, ε + m2 i ≠ 0) :
    (ε • K + H) * (V * diagonal (fun i => (ε + m2 i)⁻¹) * Vᵀ) = 1 := by
  have h1 : K * V * Vᵀ = 1 := by
    rw [mul_eq_one_comm, ← mul_assoc]; exact hK
  have h3 : Vᵀ * (ε • K + H) * V = diagonal (fun i => ε + m2 i) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hK, hH]
    ext i j; by_cases h : i = j <;> simp [diagonal, h]
  have h4 : (ε • K + H) * V = K * V * diagonal (fun i => ε + m2 i) := by
    calc (ε • K + H) * V = (K * V * Vᵀ) * ((ε • K + H) * V) := by rw [h1, one_mul]
      _ = K * V * (Vᵀ * (ε • K + H) * V) := by simp only [mul_assoc]
      _ = _ := by rw [h3]
  have h5 : diagonal (fun i => ε + m2 i) * diagonal (fun i => (ε + m2 i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hε i)
  calc (ε • K + H) * (V * diagonal (fun i => (ε + m2 i)⁻¹) * Vᵀ)
      = ((ε • K + H) * V) * diagonal (fun i => (ε + m2 i)⁻¹) * Vᵀ := by simp only [mul_assoc]
    _ = K * V * (diagonal (fun i => ε + m2 i) * diagonal (fun i => (ε + m2 i)⁻¹)) * Vᵀ := by
        rw [h4]; simp only [mul_assoc]
    _ = 1 := by rw [h5, mul_one, h1]

/-- Triplet expectation and the connection masses `g²σ₀²(1,1,0)`. -/
theorem triplet_gauge_masses (g σ₀ : ℝ) (ω : Fin 3 → ℝ) :
    let c := crossProduct ω ![0, 0, σ₀]
    (g * c 0) ^ 2 + (g * c 1) ^ 2 + (g * c 2) ^ 2 = g ^ 2 * σ₀ ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + 0 * ω 2 ^ 2) := by
  simp [crossProduct]; ring

/-- Lower bound and attainment of the tube energy in a fixed-flux class. -/
theorem tube_energy_bound {T E : ℝ → ℝ} {Tn L : ℝ} (hL : 0 ≤ L)
    (hT : IntervalIntegrable T MeasureTheory.volume 0 L) (hE : IntervalIntegrable E MeasureTheory.volume 0 L)
    (hlow : ∀ z ∈ Set.Icc 0 L, Tn ≤ T z) (hpos : ∀ z ∈ Set.Icc 0 L, 0 ≤ E z) :
    Tn * L ≤ ∫ z in (0:ℝ)..L, (T z + E z) ∧ ∫ z in (0:ℝ)..L, (Tn + 0) = Tn * L := by
  refine ⟨?_, by simp; ring⟩
  have := intervalIntegral.integral_mono_on (f := fun _ => Tn) (g := fun z => T z + E z) hL
    intervalIntegrable_const (hT.add hE)
    (fun z hz => by linarith [hlow z hz, hpos z hz])
  simpa [mul_comm] using this

/-- Unit character on large circles: covariant constancy fixes the holonomy `2π n`. -/
theorem winding_flux (n a v θ : ℝ) (hv : v ≠ 0) :
    (Complex.I * n * (v * Complex.exp (Complex.I * n * θ))
        - Complex.I * a * (v * Complex.exp (Complex.I * n * θ)) = 0 ↔ a = n) ∧
    ∫ _ in (0:ℝ)..2 * π, n = 2 * π * n := by
  refine ⟨?_, by simp⟩
  have hne : (v : ℂ) * Complex.exp (Complex.I * n * θ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hv) (Complex.exp_ne_zero _)
  constructor
  · intro h
    have : Complex.I * (n - a) * (v * Complex.exp (Complex.I * n * θ)) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' Complex.I_ne_zero
      · exact_mod_cast (sub_eq_zero.mp h'').symm
    · exact absurd h' hne
  · rintro rfl; ring

end QEG.PaperIV
