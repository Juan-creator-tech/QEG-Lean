module

public import Mathlib
public import QEG.PaperIV.Scalar

/-!
# Paper IV, Section 9: the scalar sector

Lemmas completing Lemma 9.1, Proposition 9.2, Theorem 9.4(ii), Theorem 9.5, Proposition 9.6,
Proposition 9.7(ii), Proposition 9.8 and Supplemental Corollary S5.2, for the volume-entry scalar-port
function `f(I) = V₀ + ρ(e^{I/2} − 1 − I/2) + c₄I⁴` of v86 (`ρ = ρ_vac = 8c₂`).

* `fvac`, `fvac_deriv`, `fvac_deriv2`, `fvac_deriv_zero`, `fvac_deriv2_zero`, `fvac_deriv_sign`,
  `fvac_deriv2_pos`.
* Relative volume along `G + th`: `relvol_line`, `logdet_line_deriv`, `scalar_port_line`,
  `hessian_polarization`, `hessian_symm`.
* The trace channel: `inv_mul_smul_self`, `trace_projector_pairing`, `trace_channel_vac`,
  `trace_channel_kernel`.
* Supplemental Corollary S5.2: `trace_conj_sq_pos`, `affine_hessian_pos`, `diag_shear_values`.
* `traceless_isotropic` (the affine point is anisotropic for `t ≠ 0`).
* `quadratic_roots_complete`, `eigenline_range`, `reducing_line`, `covariant_transform`,
  `normSq_unit_phase`, `two_exp_independent`, `single_yukawa_iff`.
-/

@[expose] public section

open Real Filter Topology Matrix

namespace QEG.PaperIV.ScalarNine

/-! ## The volume-entry scalar-port function -/

/-- `f(I) = V₀ + ρ(e^{I/2} − 1 − I/2) + c₄I⁴` (Paper IV Eq. `volumetricpotential`, v86). -/
noncomputable def fvac (V₀ ρ c₄ x : ℝ) : ℝ := V₀ + ρ * (exp (x / 2) - 1 - x / 2) + c₄ * x ^ 4

theorem fvac_deriv (V₀ ρ c₄ x : ℝ) :
    HasDerivAt (fvac V₀ ρ c₄) (ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3) x := by
  have h := ((((hasDerivAt_id' x).div_const 2).exp.sub_const 1).sub
    ((hasDerivAt_id' x).div_const 2)).const_mul ρ
  have h2 := (hasDerivAt_pow 4 x).const_mul c₄
  have := (h.const_add V₀).add h2
  unfold fvac
  convert this using 1; push_cast; ring

theorem fvac_deriv2 (ρ c₄ x : ℝ) :
    HasDerivAt (fun x : ℝ => ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3)
      (ρ / 4 * exp (x / 2) + 12 * c₄ * x ^ 2) x := by
  have h := (((hasDerivAt_id' x).div_const 2).exp.sub_const 1).const_mul (ρ / 2)
  have h2 := (hasDerivAt_pow 3 x).const_mul (4 * c₄)
  convert h.add h2 using 1; push_cast; ring

theorem fvac_deriv_zero (ρ c₄ : ℝ) : ρ / 2 * (exp (0 / 2) - 1) + 4 * c₄ * 0 ^ 3 = 0 := by simp

theorem fvac_deriv2_zero (ρ c₄ : ℝ) : ρ / 4 * exp (0 / 2) + 12 * c₄ * 0 ^ 2 = 2 * (ρ / 8) := by
  simp; ring

/-- `f'(I)` has the sign of `I` (for `ρ > 0`, `c₄ ≥ 0`). -/
theorem fvac_deriv_sign {ρ c₄ x : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c₄) :
    (0 < x → 0 < ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3) ∧
    (x < 0 → ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3 < 0) := by
  constructor
  · intro hx
    have : exp 0 < exp (x / 2) := Real.exp_lt_exp.mpr (by linarith)
    rw [exp_zero] at this
    have : 0 ≤ c₄ * x ^ 3 := mul_nonneg hc (by positivity)
    nlinarith
  · intro hx
    have : exp (x / 2) < exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [exp_zero] at this
    have h3 : x ^ 3 < 0 := by
      have : 0 < (-x) ^ 3 := by have : 0 < -x := by linarith
                                positivity
      nlinarith
    have : c₄ * x ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc h3.le
    nlinarith

theorem fvac_deriv2_pos {ρ c₄ : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c₄) (x : ℝ) :
    0 < ρ / 4 * exp (x / 2) + 12 * c₄ * x ^ 2 := by
  have : 0 < ρ / 4 * exp (x / 2) := by positivity
  have : 0 ≤ 12 * c₄ * x ^ 2 := by positivity
  linarith

/-! ## Lemma 9.1: relative volume along `G + t h` -/

/-- On the positive-form domain, `L(G + th) = L(G) + log det(1 + t G⁻¹h)` near `t = 0`. -/
theorem relvol_line (Gb G h : Matrix (Fin 3) (Fin 3) ℝ) (hGb : Gb.PosDef) (hG : G.PosDef) :
    (fun t : ℝ => Real.log (Gb⁻¹ * (G + t • h)).det) =ᶠ[𝓝 0]
      fun t => Real.log (Gb⁻¹ * G).det + Real.log (1 + t • (G⁻¹ * h)).det := by
  have hGu : IsUnit G.det := (hG.det_pos).ne'.isUnit
  have hpos : 0 < (Gb⁻¹ * G).det := by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (inv_pos.mpr hGb.det_pos) hG.det_pos
  have hc : Continuous fun t : ℝ => (1 + t • (G⁻¹ * h)).det := by
    have : Continuous fun t : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • (G⁻¹ * h) := by fun_prop
    exact this.matrix_det
  have h1 : Tendsto (fun t : ℝ => (1 + t • (G⁻¹ * h)).det) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto 0
  filter_upwards [h1.eventually (lt_mem_nhds one_pos)] with t ht
  rw [relative_volume_factor Gb G h hGu t, Real.log_mul hpos.ne' ht.ne']

/-- `DL_G[h] = tr(G⁻¹h)`. -/
theorem logdet_line_deriv (Gb G h : Matrix (Fin 3) (Fin 3) ℝ) (hGb : Gb.PosDef) (hG : G.PosDef) :
    HasDerivAt (fun t : ℝ => Real.log (Gb⁻¹ * (G + t • h)).det) (G⁻¹ * h).trace 0 := by
  have := ((logdet_differentials (G⁻¹ * h)).1.const_add (Real.log (Gb⁻¹ * G).det))
  exact this.congr_of_eventuallyEq (relvol_line Gb G h hGb hG)

/-- **Lemma 9.1** along a line: `d²/dt² f(L(G + th))|₀ = f''(L) tr(G⁻¹h)² − f'(L) tr(G⁻¹hG⁻¹h)`;
with `f = id` (`f' = 1`, `f'' = 0`) this is `D²L_G[h,h] = −tr(G⁻¹hG⁻¹h)`. -/
theorem scalar_port_line {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (Gb G h : Matrix (Fin 3) (Fin 3) ℝ) (hGb : Gb.PosDef)
    (hG : G.PosDef) :
    deriv (deriv (fun t : ℝ => f (Real.log (Gb⁻¹ * (G + t • h)).det))) 0
      = f'' (Real.log (Gb⁻¹ * G).det) * (G⁻¹ * h).trace ^ 2
        - f' (Real.log (Gb⁻¹ * G).det) * (G⁻¹ * h * (G⁻¹ * h)).trace := by
  have hev : (fun t : ℝ => f (Real.log (Gb⁻¹ * (G + t • h)).det)) =ᶠ[𝓝 0]
      fun t => f (Real.log (Gb⁻¹ * G).det + Real.log (1 + t • (G⁻¹ * h)).det) :=
    (relvol_line Gb G h hGb hG).fun_comp f
  rw [hev.deriv.deriv_eq, scalar_port_hessian hf hf' _ (G⁻¹ * h)]

/-- Polarization: the bilinear form `B(h,k) = f₂ tr(Ph)tr(Pk) − f₁ tr(PhPk)` is recovered from its
diagonal, `B(h+k,h+k) − B(h,h) − B(k,k) = 2B(h,k)`. -/
theorem hessian_polarization (f₁ f₂ : ℝ) (P h k : Matrix (Fin 3) (Fin 3) ℝ) :
    let B := fun a b : Matrix (Fin 3) (Fin 3) ℝ =>
      f₂ * (P * a).trace * (P * b).trace - f₁ * (P * a * (P * b)).trace
    B (h + k) (h + k) - B h h - B k k = 2 * B h k := by
  intro B
  simp only [B, Matrix.mul_add, Matrix.add_mul, trace_add]
  have : (P * k * (P * h)).trace = (P * h * (P * k)).trace := trace_mul_comm _ _
  rw [this]; ring

theorem hessian_symm (f₁ f₂ : ℝ) (P h k : Matrix (Fin 3) (Fin 3) ℝ) :
    f₂ * (P * h).trace * (P * k).trace - f₁ * (P * h * (P * k)).trace
      = f₂ * (P * k).trace * (P * h).trace - f₁ * (P * k * (P * h)).trace := by
  rw [trace_mul_comm (P * k)]; ring

/-! ## Proposition 9.2: the trace channel -/

theorem inv_mul_smul_self {Gb : Matrix (Fin 3) (Fin 3) ℝ} (hGb : IsUnit Gb.det) (a : ℝ) :
    Gb⁻¹ * (a • Gb) = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.mul_smul, nonsing_inv_mul _ hGb]

/-- `⟨Π_V h, Π_V k⟩_Ḡ = ⅓ tr(Ḡ⁻¹h) tr(Ḡ⁻¹k)` with `Π_V h = ⅓tr(Ḡ⁻¹h) Ḡ`. -/
theorem trace_projector_pairing {Gb : Matrix (Fin 3) (Fin 3) ℝ} (hGb : IsUnit Gb.det)
    (h k : Matrix (Fin 3) (Fin 3) ℝ) :
    (Gb⁻¹ * (((Gb⁻¹ * h).trace / 3) • Gb) * (Gb⁻¹ * (((Gb⁻¹ * k).trace / 3) • Gb))).trace
      = (Gb⁻¹ * h).trace * (Gb⁻¹ * k).trace / 3 := by
  rw [inv_mul_smul_self hGb, inv_mul_smul_self hGb]
  simp [Matrix.smul_mul, trace_smul, Fin.sum_univ_three, Matrix.trace]; ring

/-- **Proposition 9.2**: at `G = Ḡ`, the affine Hessian of `f ∘ L` along `Ḡ + th` is
`f''(0) tr(Ḡ⁻¹h)² = 3f''(0)⟨Π_Vh, Π_Vh⟩_Ḡ` with `f''(0) = 2c₂`, `c₂ = ρ/8`. -/
theorem trace_channel_vac (V₀ ρ c₄ : ℝ) (Gb h : Matrix (Fin 3) (Fin 3) ℝ) (hGb : Gb.PosDef) :
    deriv (deriv (fun t : ℝ => fvac V₀ ρ c₄ (Real.log (Gb⁻¹ * (Gb + t • h)).det))) 0
      = 2 * (ρ / 8) * (Gb⁻¹ * h).trace ^ 2 ∧
    2 * (ρ / 8) * (Gb⁻¹ * h).trace ^ 2
      = 3 * (2 * (ρ / 8)) *
        (Gb⁻¹ * (((Gb⁻¹ * h).trace / 3) • Gb) * (Gb⁻¹ * (((Gb⁻¹ * h).trace / 3) • Gb))).trace := by
  have hu : IsUnit Gb.det := hGb.det_pos.ne'.isUnit
  refine ⟨?_, ?_⟩
  · rw [scalar_port_line (fvac_deriv V₀ ρ c₄) (fvac_deriv2 ρ c₄) Gb Gb h hGb hGb]
    rw [nonsing_inv_mul _ hu, det_one, Real.log_one, fvac_deriv2_zero, fvac_deriv_zero]
    ring
  · rw [trace_projector_pairing hu]; ring

/-- The kernel of the rank-one form is the `Ḡ`-traceless space. -/
theorem trace_channel_kernel {c : ℝ} (hc : c ≠ 0) {Gb : Matrix (Fin 3) (Fin 3) ℝ} (hGb : IsUnit Gb.det)
    (h : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ k : Matrix (Fin 3) (Fin 3) ℝ, c * (Gb⁻¹ * h).trace * (Gb⁻¹ * k).trace = 0) ↔
      (Gb⁻¹ * h).trace = 0 := by
  constructor
  · intro H
    have := H Gb
    rw [nonsing_inv_mul _ hGb, trace_one] at this
    simpa [hc] using this
  · intro H k; rw [H]; ring

/-! ## Supplemental Corollary S5.2 -/

/-- For `P > 0` and a nonzero symmetric `h`, `tr(PhPh) > 0`. -/
theorem trace_conj_sq_pos {n : Type*} [Fintype n] [DecidableEq n] {P h : Matrix n n ℝ}
    (hP : P.PosDef) (hh : hᵀ = h) (h0 : h ≠ 0) : 0 < (P * h * P * h).trace := by
  set U : Matrix n n ℝ := (hP.1.eigenvectorUnitary : Matrix n n ℝ)
  set ev := hP.1.eigenvalues
  have hspec : P = U * diagonal (fun i => ev i) * Uᴴ := by
    have := hP.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← Matrix.star_eq_conjTranspose]
    convert this using 3
    congr 1
  set B : Matrix n n ℝ := diagonal (fun i => Real.sqrt (ev i)) * Uᴴ
  have hU : Uᴴ * U = 1 := by
    have := (hP.1.eigenvectorUnitary).property
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp this
  have hBB : Bᴴ * B = P := by
    rw [hspec]
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
    have : star (fun i => Real.sqrt (ev i)) = fun i => Real.sqrt (ev i) := by
      funext i; simp
    rw [this]
    have hd : diagonal (fun i => Real.sqrt (ev i)) * diagonal (fun i => Real.sqrt (ev i))
        = diagonal (fun i => ev i) := by
      rw [diagonal_mul_diagonal]; congr 1; funext i
      exact Real.mul_self_sqrt (hP.eigenvalues_pos i).le
    calc U * diagonal (fun i => √(ev i)) * (diagonal (fun i => √(ev i)) * Uᴴ)
        = U * (diagonal (fun i => √(ev i)) * diagonal (fun i => √(ev i))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => ev i) * Uᴴ := by rw [hd]
  have hBdet : B.det ≠ 0 := by
    have hUd : (Uᴴ).det ≠ 0 := by
      intro h0'
      have := congrArg det hU
      rw [det_mul, h0', zero_mul, det_one] at this
      exact zero_ne_one this
    simp only [B, det_mul, det_diagonal]
    refine mul_ne_zero ?_ hUd
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hP.eigenvalues_pos i)).ne'
  set M := B * h * Bᴴ
  have hM : Mᴴ = M := by
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have : hᴴ = h := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hh]
    rw [this]
  have htr : (P * h * P * h).trace = (Mᴴ * M).trace := by
    rw [hM, ← hBB]; simp only [M, Matrix.mul_assoc]
    rw [trace_mul_comm Bᴴ]; simp only [Matrix.mul_assoc]
  rw [htr]
  have hnn : 0 ≤ (Mᴴ * M).trace := (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have hne : (Mᴴ * M).trace ≠ 0 := by
    rw [Ne, trace_conjTranspose_mul_self_eq_zero_iff]
    intro hM0
    apply h0
    have hBdu : IsUnit B.det := hBdet.isUnit
    have hBhdu : IsUnit (Bᴴ).det := by rw [det_conjTranspose, star_trivial]; exact hBdu
    have h1 : B * (h * Bᴴ) = 0 := by rw [← Matrix.mul_assoc]; exact hM0
    have h2 : h * Bᴴ = 0 := by
      calc h * Bᴴ = B⁻¹ * (B * (h * Bᴴ)) := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ hBdu, Matrix.one_mul]
        _ = 0 := by rw [h1, Matrix.mul_zero]
    calc h = h * Bᴴ * (Bᴴ)⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hBhdu, Matrix.mul_one]
      _ = 0 := by rw [h2, Matrix.zero_mul]
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- **Corollary S5.2 (positivity)**: with `f'' > 0` and `f' < 0` (`I₁ < 0`), the affine Hessian
`f''·tr(G⁻¹h)² − f'·tr(G⁻¹hG⁻¹h)` is positive on nonzero symmetric `h`. -/
theorem affine_hessian_pos {G h : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (hh : hᵀ = h) (h0 : h ≠ 0)
    {f₁ f₂ : ℝ} (h1 : f₁ < 0) (h2 : 0 < f₂) :
    0 < f₂ * (G⁻¹ * h).trace ^ 2 - f₁ * (G⁻¹ * h * (G⁻¹ * h)).trace := by
  have hp := trace_conj_sq_pos hG.inv hh h0
  rw [← Matrix.mul_assoc] at *
  have : 0 ≤ f₂ * (G⁻¹ * h).trace ^ 2 := by positivity
  nlinarith

/-- **Corollary S5.2 (anisotropic eigenvalues)**: for `G = diag(g₁,g₂,g₃)` the unit shear directions
in the `(1,2)` and `(1,3)` planes have `tr(G⁻¹h) = 0`, `tr(G⁻¹hG⁻¹h) = 1/(g₁g_j)`, and no mixed term
with each other, with the `(2,3)` shear or with diagonal directions. -/
theorem diag_shear_values (g₁ g₂ g₃ : ℝ) (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0) (h3 : g₃ ≠ 0) :
    let G := diagonal ![g₁, g₂, g₃]
    let a : Matrix (Fin 3) (Fin 3) ℝ := (1 / √2) • !![0, 1, 0; 1, 0, 0; 0, 0, 0]
    let b : Matrix (Fin 3) (Fin 3) ℝ := (1 / √2) • !![0, 0, 1; 0, 0, 0; 1, 0, 0]
    (G⁻¹ * a).trace = 0 ∧ (G⁻¹ * b).trace = 0 ∧
    (G⁻¹ * a * (G⁻¹ * a)).trace = 1 / (g₁ * g₂) ∧
    (G⁻¹ * b * (G⁻¹ * b)).trace = 1 / (g₁ * g₃) ∧
    (G⁻¹ * a * (G⁻¹ * b)).trace = 0 ∧
    (G⁻¹ * a * (G⁻¹ * !![0, 0, 0; 0, 0, 1; 0, 1, 0])).trace = 0 ∧
    (G⁻¹ * b * (G⁻¹ * !![0, 0, 0; 0, 0, 1; 0, 1, 0])).trace = 0 ∧
    ∀ d : Fin 3 → ℝ, (G⁻¹ * a * (G⁻¹ * diagonal d)).trace = 0 ∧ (G⁻¹ * b * (G⁻¹ * diagonal d)).trace = 0 := by
  intro G a b
  have hG : G⁻¹ = diagonal ![g₁⁻¹, g₂⁻¹, g₃⁻¹] := by
    rw [inv_diagonal]
    have : IsUnit ![g₁, g₂, g₃] := by
      rw [Pi.isUnit_iff]; intro i; fin_cases i <;> simp [h1, h2, h3]
    simp only [Ring.inverse, this]
    congr 1; funext i; fin_cases i <;> simp
  have s2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, ← sq, s2]; norm_num
  rw [hG]
  simp only [a, b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun d => ⟨?_, ?_⟩⟩ <;>
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.smul_apply, diagonal] <;>
  field_simp <;> rw [s2] <;> ring

/-! ## Theorem 9.4(ii): the affine point is anisotropic for `t ≠ 0` -/

theorem traceless_isotropic {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.trace = 0) {t c : ℝ} (ht : t ≠ 0)
    (hiso : 1 + t • A = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) : A = 0 := by
  have hA' : A = ((c - 1) / t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have : t • A = (c - 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [sub_smul, one_smul, ← hiso]; abel
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have htr := hA
  rw [hA', trace_smul, trace_one] at htr
  simp at htr
  rcases htr with h | h
  · rw [hA', h]; simp
  · exact absurd h ht

/-! ## Theorem 9.5: every root of the pencil is `λ₊` or `λ₋` -/

theorem quadratic_roots_complete {δK β δH l : ℝ} (hK : 0 < δK) (hd : 0 ≤ β ^ 2 - 4 * δK * δH)
    (hl : δK * l ^ 2 - β * l + δH = 0) :
    l = (β + √(β ^ 2 - 4 * δK * δH)) / (2 * δK) ∨ l = (β - √(β ^ 2 - 4 * δK * δH)) / (2 * δK) := by
  have hdisc : discrim δK (-β) δH = √(β ^ 2 - 4 * δK * δH) * √(β ^ 2 - 4 * δK * δH) := by
    rw [discrim, Real.mul_self_sqrt hd]; ring
  have := (quadratic_eq_zero_iff hK.ne' hdisc l).mp (by rw [sq] at hl; linear_combination hl)
  rcases this with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

/-- If `e_V` is a generalized eigenvector, its squared inverse range is `H_VV/K_VV`. -/
theorem eigenline_range {H K : Matrix (Fin 2) (Fin 2) ℝ} {μ2 : ℝ} (hK : 0 < K 1 1)
    (h : H *ᵥ ![0, 1] = μ2 • (K *ᵥ ![0, 1])) : μ2 = H 1 1 / K 1 1 := by
  have := ((trace_eigenline H K μ2).mp h).1
  field_simp; linarith

/-! ## Proposition 9.6: reducing lines -/

/-- If `H_sc v = λ K v` with `H_sc`, `K` symmetric, the `K`-orthogonal complement of `v` is
`H_sc`-orthogonal to `v`, and `H_S = λ Z_S`. -/
theorem reducing_line {m : Type*} [Fintype m] {Hs K : Matrix m m ℝ} (hH : Hsᵀ = Hs) (hK : Kᵀ = K)
    {v : m → ℝ} {l : ℝ} (hv : Hs *ᵥ v = l • (K *ᵥ v)) :
    (∀ w : m → ℝ, w ⬝ᵥ (K *ᵥ v) = 0 → w ⬝ᵥ (Hs *ᵥ v) = 0) ∧
    v ⬝ᵥ (Hs *ᵥ v) = l * (v ⬝ᵥ (K *ᵥ v)) := by
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [hv, dotProduct_smul, hw, smul_zero]
  · rw [hv, dotProduct_smul, smul_eq_mul]

/-! ## Proposition 9.7(ii): covariance of `D_μΦ` -/

/-- Along a coordinate, `(∂ − Iq a')(e^{Iqχ}Φ) = e^{Iqχ}(∂ − Iq a)Φ` with `a' = a + ∂χ`. -/
theorem covariant_transform {q : ℝ} {χ : ℝ → ℝ} {Φ : ℝ → ℂ} {x χ' a : ℝ} {Φ' : ℂ}
    (hχ : HasDerivAt χ χ' x) (hΦ : HasDerivAt Φ Φ' x) :
    HasDerivAt (fun y => Complex.exp (Complex.I * q * χ y) * Φ y)
      (Complex.exp (Complex.I * q * χ x) * (Φ' - Complex.I * q * a * Φ x)
        + Complex.I * q * (a + χ') * (Complex.exp (Complex.I * q * χ x) * Φ x)) x := by
  have hc : HasDerivAt (fun y => (χ y : ℂ)) (χ' : ℂ) x := hχ.ofReal_comp
  have he := ((hc.const_mul (Complex.I * q)).cexp)
  convert he.mul hΦ using 1; ring

theorem normSq_unit_phase (q χ : ℝ) (z : ℂ) :
    Complex.normSq (Complex.exp (Complex.I * q * χ) * z) = Complex.normSq z := by
  rw [Complex.normSq_mul]
  have : Complex.normSq (Complex.exp (Complex.I * q * χ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, show Complex.I * q * χ = ((q * χ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [this, one_mul]

/-! ## Proposition 9.8: a single Yukawa kernel -/

/-- `p e^{−ar} = w e^{−br}` for all `r > 0` with `a ≠ b` forces `p = 0`. -/
theorem two_exp_independent {a b p w : ℝ} (hab : a ≠ b)
    (h : ∀ r : ℝ, 0 < r → p * exp (-a * r) = w * exp (-b * r)) : p = 0 := by
  have h1 := h 1 one_pos
  have h2 := h 2 two_pos
  set x := exp (-a); set y := exp (-b)
  have e1 : exp (-a * 1) = x := by simp [x]
  have e2 : exp (-a * 2) = x ^ 2 := by rw [show -a * 2 = -a + -a by ring, exp_add]; simp [x, sq]
  have f1 : exp (-b * 1) = y := by simp [y]
  have f2 : exp (-b * 2) = y ^ 2 := by rw [show -b * 2 = -b + -b by ring, exp_add]; simp [y, sq]
  rw [e1, f1] at h1; rw [e2, f2] at h2
  have hy : 0 < y := exp_pos _
  have hx : 0 < x := exp_pos _
  have hxy : x ≠ y := fun e => hab (by simpa using Real.exp_injective e)
  have : p * x * (x - y) = 0 := by
    have : p * x ^ 2 * y = w * y ^ 2 * y := by rw [h2]
    have h3 : p * x * y = w * y * y := by rw [h1]
    nlinarith [this, h3]
  rcases mul_eq_zero.mp this with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · exact absurd h5 hx.ne'
  · exact absurd (sub_eq_zero.mp h4) hxy

/-- **Proposition 9.8 (last statement)**: in the coordinates of the eigenbasis, the static field
`Σᵢ pᵢ e^{−μᵢr}/(4πr) vᵢ` equals `w e^{−μr}/(4πr)` for a fixed `w` iff every nonzero projection
`pᵢ` has `μᵢ = μ`. -/
theorem single_yukawa_iff {n : Type*} (p μi : n → ℝ) (μ : ℝ) :
    (∃ w : n → ℝ, ∀ i, ∀ r : ℝ, 0 < r →
        p i * exp (-μi i * r) / (4 * π * r) = w i * exp (-μ * r) / (4 * π * r)) ↔
      ∀ i, p i ≠ 0 → μi i = μ := by
  constructor
  · rintro ⟨w, hw⟩ i hp
    by_contra hne
    apply hp
    refine two_exp_independent (w := w i) hne fun r hr => ?_
    have := hw i r hr
    have h4 : 4 * π * r ≠ 0 := by positivity
    field_simp at this
    rw [show -μi i * r = -(μi i * r) by ring, show -μ * r = -(r * μ) by ring]; exact this
  · intro H
    refine ⟨p, fun i r _ => ?_⟩
    by_cases hp : p i = 0
    · simp [hp]
    · rw [H i hp]

end QEG.PaperIV.ScalarNine
