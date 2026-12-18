module

public import Mathlib
public import QEG.PaperIV.Scalar
public import QEG.PaperIV.Shear
public import QEG.PaperIV.Series

/-!
# Paper IV, Supplemental Material

* Stored Riesz energy of an orthonormal source frame: `riesz_frame`.
* Electron incidence mean and orbit measures: `electron_mean`.
* Rigidity of a positive Hessian-isometric return: `return_rigidity`.
* Second-order weight of a unit return (i): `unit_return_weights`.
* Upper electric-shell trace: `upper_shell_trace`.
* Haar zero mode of the primitive cell energy: `haar_cell`.
* Residual of a truncated character: `truncation_residual`.
* One-mode symplectic frequency: `symplectic_frequency`, `symplectic_energy_ratio`.
* Two-zone magnetic–core surrogate and radius–tension identity: `tube_surrogate`.
* Exterior fraction of a spherical storage: `exterior_fraction`.
* Scalar-port triplet coefficient: `triplet_scalar_port`, `triplet_port_sign`.
* Adjoint mass pattern (charged plane has no triplet component): `shear_plane_no_triplet`.
* Convex trace–shear family: `second_deriv_quartic`, `convex_trace_shear`.
* Matrix mass gap (frozen symbol): `vortex_symbol`.
* Affine compression: `affine_compression`.
* Rigidity of the deviatoric projector: `deviatoric_rigidity`.
* Groupoid holonomy of returned edges: `hol`, `hol_frame`.
* Unique lowest-bidegree rational profile: `minimal_rational_profile`.
* Stationary value and Hessian as separate data: `stationary_value_shift`.
-/

@[expose] public section

open Real Matrix Filter Topology Asymptotics MeasureTheory Set

namespace QEG.PaperIV

/-- Stored Riesz energy of a `K⁻¹`-orthonormal source frame. -/
theorem riesz_frame {n r : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = K) (hU : IsUnit K.det)
    (j : Fin r → Fin n → ℝ) (u : Fin n → ℝ) (a : Fin r) :
    ((1 / 2 : ℝ) * (u ⬝ᵥ K *ᵥ u) - j a ⬝ᵥ u) - ((1 / 2 : ℝ) * ((K⁻¹ *ᵥ j a) ⬝ᵥ K *ᵥ (K⁻¹ *ᵥ j a)) - j a ⬝ᵥ (K⁻¹ *ᵥ j a))
      = (1 / 2 : ℝ) * ((u - K⁻¹ *ᵥ j a) ⬝ᵥ K *ᵥ (u - K⁻¹ *ᵥ j a)) ∧
    (0 : ℝ) - ((1 / 2 : ℝ) * ((K⁻¹ *ᵥ j a) ⬝ᵥ K *ᵥ (K⁻¹ *ᵥ j a)) - j a ⬝ᵥ (K⁻¹ *ᵥ j a))
      = (1 / 2 : ℝ) * (j a ⬝ᵥ K⁻¹ *ᵥ j a) ∧
    ((∀ a b, j a ⬝ᵥ K⁻¹ *ᵥ j b = if a = b then 1 else 0) →
      ∑ b, (1 / 2 : ℝ) * (j b ⬝ᵥ K⁻¹ *ᵥ j b) = r / 2) := by
  have hAu : ∀ v, K *ᵥ (K⁻¹ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  have hsym : ∀ x y : Fin n → ℝ, x ⬝ᵥ K *ᵥ y = y ⬝ᵥ K *ᵥ x := by
    intro x y; rw [dotProduct_mulVec, ← mulVec_transpose, hK, dotProduct_comm]
  refine ⟨?_, ?_, fun h => ?_⟩
  · set w := K⁻¹ *ᵥ j a
    have e1 : w ⬝ᵥ K *ᵥ u = j a ⬝ᵥ u := by rw [hsym, show K *ᵥ w = j a from hAu _, dotProduct_comm]
    have e2 : u ⬝ᵥ K *ᵥ w = j a ⬝ᵥ u := by rw [show K *ᵥ w = j a from hAu _, dotProduct_comm]
    have e3 : w ⬝ᵥ K *ᵥ w = j a ⬝ᵥ w := by rw [show K *ᵥ w = j a from hAu _, dotProduct_comm]
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, e1, e2, e3]; ring
  · rw [hAu, dotProduct_comm]; ring
  · simp only [h, if_true]; simp; ring

/-- Uniform incidence mean and the electron orbit measures. -/
theorem electron_mean {n : ℕ} (P : Fin 18 → Matrix (Fin n) (Fin n) ℝ) (hP : ∑ a, P a = 1)
    (X : ℝ → Fin n → ℝ) :
    (1 / 18 : ℝ) • ∑ a, P a = (1 / 18 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    (1 / π) * ∫ θ in (0:ℝ)..π, (1 / 2) * (X θ ⬝ᵥ ((1 / 18 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ X θ)
      = (1 / (18 * π)) * ∫ θ in (0:ℝ)..π, (1 / 2) * (X θ ⬝ᵥ X θ) := by
  refine ⟨by rw [hP], ?_⟩
  have : ∀ θ, (1 / 2 : ℝ) * (X θ ⬝ᵥ ((1 / 18 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ X θ)
      = (1 / 18) * ((1 / 2) * (X θ ⬝ᵥ X θ)) := fun θ => by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]; ring
  simp only [this, intervalIntegral.integral_const_mul]
  have := pi_pos.ne'; field_simp

/-- Rigidity of a positive return: `U ≥ 0`, `U² = 1` force `U = 1`. -/
theorem return_rigidity {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (hU : U.PosSemidef) (h : U * U = 1) : U = 1 ∧ (U * U).trace = Fintype.card n := by
  have hpd : (U + 1).PosDef := by
    have := (Matrix.PosDef.one (n := n) (R := ℝ))
    exact this.add_posSemidef hU |> fun h' => by rwa [add_comm] at h'
  have hdet : IsUnit (U + 1).det := (hpd.det_pos).ne'.isUnit
  have e : (U - 1) * (U + 1) = 0 := by
    rw [sub_mul, mul_add, h, mul_one, one_mul]; abel
  have hU1 : U - 1 = 0 := by
    have := congrArg (· * (U + 1)⁻¹) e
    simpa [Matrix.mul_assoc, mul_nonsing_inv _ hdet] using this
  have hU' : U = 1 := sub_eq_zero.mp hU1
  exact ⟨hU', by rw [h, trace_one]⟩

/-- Second-order weight of a rank-one unit return (i). -/
theorem unit_return_weights {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ)
    (hU : IsUnit K.det) (j : n → ℝ) (ε : ℝ) (hε : 1 + ε ≠ 0) :
    (1 / 2 : ℝ) * (((1 + ε) • j) ⬝ᵥ K⁻¹ *ᵥ ((1 + ε) • j)) = (1 / 2 * (j ⬝ᵥ K⁻¹ *ᵥ j)) * (1 + 2 * ε + ε ^ 2) ∧
    (1 / 2 : ℝ) * (j ⬝ᵥ ((1 + ε) • K)⁻¹ *ᵥ j) = (1 / 2 * (j ⬝ᵥ K⁻¹ *ᵥ j)) * (1 + ε)⁻¹ ∧
    (1 + ε)⁻¹ - (1 - ε) = ε ^ 2 / (1 + ε) := by
  refine ⟨?_, ?_, by field_simp; ring⟩
  · simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  · have hi : ((1 + ε) • K)⁻¹ = (1 + ε)⁻¹ • K⁻¹ := Matrix.inv_eq_left_inv (by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hε, one_smul, nonsing_inv_mul _ hU])
    rw [hi, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- Upper electric-shell trace: `(3 + 2 q₃)/5 = F_E/F_B`. -/
theorem upper_shell_trace {a : ℝ} (ha : 0 < a) {n : Type*} [Fintype n] [DecidableEq n]
    (P₂ P₃ : Matrix n n ℝ) (h2 : P₂.trace = 3) (h3 : P₃.trace = 2) :
    let q₃ := (1 + 6 * a) * (1 + 2 * a) / ((1 + 3 * a) * (1 + 4 * a))
    (P₂ + q₃ • P₃).trace = 3 + 2 * q₃ ∧
    (3 + 2 * q₃) / 5 = (1 + 5 * a) * (5 + 12 * a) / (5 * (1 + 3 * a) * (1 + 4 * a)) ∧
    q₃ = (1 + 2 * 3 * a) / (1 + 3 * a) / ((1 + 2 * 2 * a) / (1 + 2 * a)) := by
  intro q₃
  refine ⟨by rw [trace_add, trace_smul, h2, h3, smul_eq_mul]; ring, ?_, ?_⟩
  · simp only [q₃]; field_simp; ring
  · simp only [q₃]; field_simp; ring

/-- Haar zero mode of the primitive cell energy. -/
theorem haar_cell {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) :
    let ħ := ℓ ^ 2; let ω := c / ℓ; let E := ħ * ω; let L := c ^ 2 * ℓ
    let ρ := E / (2 * π) / L ^ 3
    E = c * ℓ ∧ ρ * L ^ 3 = ħ * (ω / (2 * π)) ∧ ρ = 1 / (2 * π * c * L ^ 2) ∧ E ^ 2 * ρ = 1 / (2 * π * c ^ 3) := by
  intro ħ ω E L ρ
  have hpi := pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ħ, ω, E, L, ρ] <;> field_simp <;> ring

/-- Decomposition of the residual of a truncated character. -/
theorem truncation_residual {B : ℝ → ℝ} {κ b₀ b₁ b₂ b₃ : ℝ}
    (hB : (fun a => B a - (b₀ + b₁ * a + b₂ * a ^ 2 + b₃ * a ^ 3)) =O[𝓝 0] fun a => a ^ 4)
    (Robs y : ℝ) (a : ℝ) :
    (κ / a * (b₀ + b₁ * a + b₂ * a ^ 2) - y = (Robs - y) - (Robs - κ / a * B a)
        - (κ / a * B a - κ / a * (b₀ + b₁ * a + b₂ * a ^ 2))) ∧
    (fun a => κ / a * B a - κ / a * (b₀ + b₁ * a + b₂ * a ^ 2) - κ * b₃ * a ^ 2) =O[𝓝 0] fun a => a ^ 3 := by
  refine ⟨by ring, ?_⟩
  have h : (fun a : ℝ => κ / a * (B a - (b₀ + b₁ * a + b₂ * a ^ 2 + b₃ * a ^ 3))) =O[𝓝 0]
      fun a => a⁻¹ * a ^ 4 := by
    have h1 : (fun a : ℝ => κ / a) =O[𝓝 0] fun a => a⁻¹ :=
      IsBigO.of_bound |κ| (Eventually.of_forall fun a => by simp [div_eq_mul_inv, abs_mul])
    exact h1.mul hB
  refine (h.trans ?_).congr_left fun a => ?_
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun a => ?_)
    by_cases ha : a = 0
    · simp [ha]
    · rw [show a⁻¹ * a ^ 4 = a ^ 3 by field_simp]; simp
  · by_cases ha : a = 0
    · simp [ha]
    · field_simp; ring

/-- One-mode symplectic frequency: `ω² = C Δ`, symplectic invariance and the energy ratio. -/
theorem symplectic_frequency {A B C : ℝ} (hC : 0 < C) (hD : 0 < A * C - B ^ 2)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.det = 1) :
    A * C - B ^ 2 = C * (A - B ^ 2 / C) ∧
    (Sᵀ * !![C, B; B, A] * S).det = A * C - B ^ 2 ∧
    ∀ J ω : ℝ, 0 < ω → 2 * (ω * J) / ω ^ 2 = 2 * J / ω := by
  refine ⟨by field_simp, ?_, fun J ω hω => by field_simp⟩
  rw [det_mul, det_mul, det_transpose, hS, det_fin_two]; simp; ring

theorem symplectic_energy_ratio {C₀ Cα Δ₀ Δα J₀ Jα : ℝ} (h0 : 0 < C₀) (hα : 0 < Cα)
    (hd0 : 0 < Δ₀) (hdα : 0 < Δα) (hJ0 : 0 < J₀) :
    √(Cα * Δα) * Jα / (√(C₀ * Δ₀) * J₀) = √(Cα / C₀) * (Jα / J₀) * √(Δα / Δ₀) := by
  rw [Real.sqrt_mul hα.le, Real.sqrt_mul h0.le, Real.sqrt_div hα.le, Real.sqrt_div hdα.le]
  have : 0 < √C₀ := Real.sqrt_pos.mpr h0
  have : 0 < √Δ₀ := Real.sqrt_pos.mpr hd0
  field_simp

/-- Two-zone magnetic–core surrogate: unique minimum, its value, radius–tension identity. -/
theorem tube_surrogate {K Φ ΔV : ℝ} (hK : 0 < K) (hΦ : Φ ≠ 0) (hV : 0 < ΔV) :
    let T := fun r : ℝ => K * Φ ^ 2 / (2 * π * r ^ 2) + π * r ^ 2 * ΔV
    let r₄ := K * Φ ^ 2 / (2 * π ^ 2 * ΔV)
    ∃ rs : ℝ, 0 < rs ∧ rs ^ 4 = r₄ ∧ T rs = 2 * √(K * ΔV / 2) * |Φ| ∧
      (∀ r, 0 < r → r ≠ rs → T rs < T r) ∧ T rs * rs ^ 2 = K * Φ ^ 2 / π := by
  intro T r₄
  have hpi := pi_pos
  have hr4 : 0 < r₄ := by simp only [r₄]; positivity
  set rs := √(√r₄) with hrs
  have hs1 : 0 < √r₄ := Real.sqrt_pos.mpr hr4
  have hrs0 : 0 < rs := Real.sqrt_pos.mpr hs1
  have hrs2 : rs ^ 2 = √r₄ := Real.sq_sqrt hs1.le
  have hrs4 : rs ^ 4 = r₄ := by rw [show rs ^ 4 = (rs ^ 2) ^ 2 by ring, hrs2, Real.sq_sqrt hr4.le]
  have hΦ2 : 0 < Φ ^ 2 := by positivity
  have hk : 2 * π ^ 2 * ΔV * rs ^ 4 = K * Φ ^ 2 := by rw [hrs4]; simp only [r₄]; field_simp
  have hTs : T rs = 2 * π * ΔV * rs ^ 2 := by
    simp only [T]; rw [← hk]; field_simp; ring
  refine ⟨rs, hrs0, hrs4, ?_, ?_, ?_⟩
  · rw [hTs]
    have h1 : K * ΔV / 2 * Φ ^ 2 = (π * rs ^ 2 * ΔV) ^ 2 := by linear_combination (ΔV / 2) * hk.symm
    have hsq : √(K * ΔV / 2) * |Φ| = π * rs ^ 2 * ΔV := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity), h1, Real.sqrt_sq (by positivity)]
    linear_combination (-2) * hsq
  · intro r hr hne
    have hx : r ^ 2 ≠ rs ^ 2 := by
      intro h; exact hne ((sq_eq_sq₀ hr.le hrs0.le).mp h)
    have hd : T r - T rs = π * ΔV * (r ^ 2 - rs ^ 2) ^ 2 / r ^ 2 := by
      rw [hTs]; simp only [T]; rw [← hk]; field_simp; ring
    have : 0 < π * ΔV * (r ^ 2 - rs ^ 2) ^ 2 / r ^ 2 := by
      have := sub_ne_zero.mpr hx; positivity
    linarith
  · rw [hTs, ← hk]; field_simp

/-- Exterior and interior fractions of a uniformly stored charge. -/
theorem exterior_fraction {Q κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (hQ : Q ≠ 0) :
    ∫ r in (0:ℝ)..R, κ / 2 * (Q * r / (4 * π * κ * R ^ 3)) ^ 2 * (4 * π * r ^ 2)
      = 1 / 10 * Q ^ 2 / (4 * π * κ * R) ∧
    (1 / 2 * Q ^ 2 / (4 * π * κ * R)) / (3 / 5 * Q ^ 2 / (4 * π * κ * R)) = 5 / 6 ∧
    1 / 10 + 1 / 2 = (3 / 5 : ℝ) := by
  have hpi := pi_pos
  refine ⟨?_, ?_, by norm_num⟩
  · have : ∀ r : ℝ, κ / 2 * (Q * r / (4 * π * κ * R ^ 3)) ^ 2 * (4 * π * r ^ 2)
        = Q ^ 2 / (8 * π * κ * R ^ 6) * r ^ 4 := fun r => by field_simp; ring
    simp only [this, intervalIntegral.integral_const_mul, integral_pow]
    field_simp; ring
  · field_simp; ring


/-- Scalar-port triplet coefficient: on traceless directions the affine Hessian is `-f'(I₁*)`. -/
theorem triplet_scalar_port {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (L₀ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0) :
    deriv (deriv (fun t : ℝ => f (L₀ + Real.log (1 + t • A).det))) 0 = -f' L₀ * (A * A).trace := by
  rw [scalar_port_hessian hf hf' L₀ A, hA]; ring

theorem triplet_port_sign {c₂ c₄ I : ℝ} (h2 : 0 < c₂) (h4 : 0 < c₄) :
    (0 < I → -(2 * c₂ * I + 4 * c₄ * I ^ 3) < 0) ∧ (I < 0 → 0 < -(2 * c₂ * I + 4 * c₄ * I ^ 3)) := by
  constructor
  · intro hI; have : 0 < I ^ 3 := by positivity
    nlinarith
  · intro hI
    have : I ^ 3 < 0 := by
      have : 0 < (-I) ^ 3 := by have : 0 < -I := by linarith
                                positivity
      nlinarith [this]
    nlinarith

/-- Adjoint mass pattern: the charged-plane shear has zero triplet components. -/
theorem shear_plane_no_triplet (A : ℝ) (hA : A ≠ 0) :
    let S : Matrix (Fin 3) (Fin 3) ℝ := !![A, 0, 0; 0, -A, 0; 0, 0, 0]
    S = recon 0 0 0 (2 * A) 0 ∧ wS (2 * A) 0 ≠ 0 := by
  intro S
  refine ⟨?_, ?_⟩
  · rw [recon_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · intro h; have := congrFun (congrFun h 0) 0; simp [wS] at this; exact hA this

/-- Second derivative of a quartic polynomial at `0`. -/
lemma second_deriv_quartic (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    deriv (deriv (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)) 0 = 2 * c₂ := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)
      (c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3) t := by
    intro t
    have := ((((hasDerivAt_id' t).const_mul c₁).const_add c₀).add ((hasDerivAt_pow 2 t).const_mul c₂)).add
      ((hasDerivAt_pow 3 t).const_mul c₃) |>.add ((hasDerivAt_pow 4 t).const_mul c₄)
    convert this using 1; push_cast; ring
  rw [show deriv (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)
      = fun t => c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 from funext fun t => (h1 t).deriv]
  have := (((hasDerivAt_id' (0:ℝ)).const_mul (2 * c₂)).const_add c₁).add
    ((hasDerivAt_pow 2 (0:ℝ)).const_mul (3 * c₃)) |>.add ((hasDerivAt_pow 3 (0:ℝ)).const_mul (4 * c₄))
  have h2 : HasDerivAt (fun t : ℝ => c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3) (2 * c₂) 0 := by
    convert this using 1; simp
  exact h2.deriv

/-- A convex trace–shear family: Hessian bound along every line. -/
theorem convex_trace_shear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ a b l κ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 ≤ b) (hl : 0 < l) (hκ : 0 < κ)
    (x h : ℝ) (S K : E) :
    let U := fun t : ℝ => ρ * (a / 2 * (x + t * h) ^ 2 + b / 2 * ‖S + t • K‖ ^ 2 +
      l / 4 * ((x + t * h) ^ 2 + κ * ‖S + t • K‖ ^ 2) ^ 2)
    min a b * (h ^ 2 + ‖K‖ ^ 2) * ρ ≤ deriv (deriv U) 0 := by
  intro U
  set q₀ := ‖S‖ ^ 2; set q₁ := inner ℝ S K; set q₂ := ‖K‖ ^ 2
  have hQ : ∀ t : ℝ, ‖S + t • K‖ ^ 2 = q₀ + 2 * t * q₁ + t ^ 2 * q₂ := by
    intro t
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  set A := x ^ 2 + κ * q₀; set B := 2 * x * h + 2 * κ * q₁; set C := h ^ 2 + κ * q₂
  have hU : U = fun t : ℝ => ρ * (a / 2 * x ^ 2 + b / 2 * q₀ + l / 4 * A ^ 2) +
      ρ * (a * x * h + b * q₁ + l / 2 * A * B) * t +
      ρ * (a / 2 * h ^ 2 + b / 2 * q₂ + l / 4 * (B ^ 2 + 2 * A * C)) * t ^ 2 +
      ρ * (l / 2 * B * C) * t ^ 3 + ρ * (l / 4 * C ^ 2) * t ^ 4 := by
    funext t; simp only [U, hQ]; ring
  rw [hU, second_deriv_quartic]
  have hA0 : 0 ≤ A := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hq2 : 0 ≤ q₂ := by positivity
  have hm1 : min a b ≤ a := min_le_left a b
  have hm2 : min a b ≤ b := min_le_right a b
  have : min a b * (h ^ 2 + q₂) ≤ a * h ^ 2 + b * q₂ := by nlinarith [sq_nonneg h]
  have hextra : 0 ≤ l / 4 * (B ^ 2 + 2 * A * C) := by positivity
  nlinarith

/-- Frozen exterior symbol of the vortex matrix operator. -/
theorem vortex_symbol (ξx ξy : ℝ) (Δ : ℂ) :
    (Complex.I * ξx - ξy) * (Complex.I * ξx + ξy) - Δ * (starRingEnd ℂ) Δ
      = -((ξx ^ 2 + ξy ^ 2 : ℝ) + Complex.normSq Δ) := by
  rw [Complex.mul_conj]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Affine compression: `I₁(G_aff(t)) = I₁* - (t²/2) tr A² + O(t³)`. -/
theorem affine_compression (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0) :
    (fun t : ℝ => Real.log (1 + t • A).det - (-(t ^ 2 / 2) * (A * A).trace)) =O[𝓝 0] fun t => t ^ 3 := by
  set u := fun t : ℝ => -(t ^ 2 / 2) * (A * A).trace + t ^ 3 * A.det
  have hdet : ∀ t : ℝ, (1 + t • A).det = 1 + u t := by
    intro t; rw [det_one_add_smul_three, hA]; simp only [u]; ring
  have hu : u =O[𝓝 0] fun t => t := by
    have h2 : (fun t : ℝ => -(t ^ 2 / 2) * (A * A).trace) =O[𝓝 0] fun t => t :=
      ((pow_bigO (m := 1) (n := 2) (by norm_num)).const_mul_left (-(A * A).trace / 2)).congr
        (fun t => by ring) (fun t => by ring)
    have h3 : (fun t : ℝ => t ^ 3 * A.det) =O[𝓝 0] fun t => t :=
      ((pow_bigO (m := 1) (n := 3) (by norm_num)).const_mul_left A.det).congr
        (fun t => by ring) (fun t => by ring)
    exact h2.add h3
  have L := log_comp hu
  have hu2 : (fun t : ℝ => u t ^ 2) =O[𝓝 0] fun t => t ^ 3 := by
    have h : u =O[𝓝 0] fun t => t ^ 2 := by
      have h2 : (fun t : ℝ => -(t ^ 2 / 2) * (A * A).trace) =O[𝓝 0] fun t => t ^ 2 :=
        IsBigO.of_bound (|(A * A).trace| / 2) (Eventually.of_forall fun t => by
          simp [abs_mul, abs_div]; ring_nf; rfl)
      have h3 : (fun t : ℝ => t ^ 3 * A.det) =O[𝓝 0] fun t => t ^ 2 :=
        ((pow_bigO (m := 2) (n := 3) (by norm_num)).mul (isBigO_const_const A.det one_ne_zero _)).congr
          (fun t => by ring) (fun t => by simp)
      exact h2.add h3
    exact (h.pow 2).trans (by simpa [← pow_mul] using pow_bigO (m := 3) (n := 4) (by norm_num))
  have h3 : (fun t : ℝ => t ^ 3 * A.det) =O[𝓝 0] fun t => t ^ 3 :=
    (isBigO_refl _ _).mul (isBigO_const_const A.det one_ne_zero _) |>.congr (fun t => rfl) (fun t => by simp)
  refine ((L.sub (hu2.const_mul_left (1 / 2))).add h3).congr_left fun t => ?_
  simp only [hdet, u]; ring

section Holonomy
open Matrix
/-- Rigidity of the deviatoric projector: a self-adjoint idempotent with range the traceless
symmetric tensors is `S ↦ S - (tr S/3) 1`. -/
theorem deviatoric_rigidity (P : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : ∀ S, Sᵀ = S → (P S)ᵀ = P S)
    (hadj : ∀ S T, Sᵀ = S → Tᵀ = T → (P S * T).trace = (S * P T).trace)
    (hran : ∀ S, Sᵀ = S → (P S).trace = 0) (hfix : ∀ S, Sᵀ = S → S.trace = 0 → P S = S) :
    ∀ S, Sᵀ = S → P S = S - (S.trace / 3) • 1 := by
  have hP1 : P 1 = 0 := by
    have h1s : (P 1)ᵀ = P 1 := hsym 1 transpose_one
    have hfx : P (P 1) = P 1 := hfix _ h1s (hran 1 transpose_one)
    have h := hadj 1 (P 1) transpose_one h1s
    rw [hfx, one_mul, hran 1 transpose_one] at h
    -- tr(M M) = 0 for symmetric M forces M = 0
    set M := P 1
    have hsum : (M * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
      simp only [trace, diag]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : M j i = M i j := by simpa using congrFun (congrFun h1s i) j
      rw [this]; ring
    rw [hsum] at h
    ext i j
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, M i j ^ 2 := fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (M i j)).mp hi j (Finset.mem_univ _)
    simpa using hij
  intro S hS
  have hdec : S = (S - (S.trace / 3) • 1) + (S.trace / 3) • 1 := by abel
  have hS0 : (S - (S.trace / 3) • 1)ᵀ = S - (S.trace / 3) • 1 := by
    rw [transpose_sub, transpose_smul, transpose_one, hS]
  have htr : (S - (S.trace / 3) • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one]; simp
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, hP1, smul_zero, add_zero, hfix _ hS0 htr]

/-- Groupoid holonomy of returned edges and its frame law. -/
def hol {G : Type*} [Group G] : List G → G
  | [] => 1
  | V :: Vs => hol Vs * V

theorem hol_frame {G : Type*} [Group G] {ι : Type*} (W : ι → G) :
    ∀ (x : List ι) (V : List G) (x₀ : ι), x.length = V.length →
      hol (List.zipWith (fun (p : ι × ι) v => (W p.2)⁻¹ * v * W p.1)
        (List.zip (x₀ :: x) x) V)
        = (W ((x₀ :: x).getLast (by simp)))⁻¹ * hol V * W x₀ := by
  intro x
  induction x with
  | nil => intro V x₀ h; cases V with
    | nil => simp [hol]
    | cons _ _ => simp at h
  | cons y ys ih =>
    intro V x₀ h
    cases V with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [List.zip_cons_cons, List.zipWith_cons_cons, hol]
      rw [ih vs y h]
      simp only [List.getLast_cons_cons]
      group
end Holonomy

section Rational
open Polynomial
/-- Unique lowest-bidegree rational profile. -/
theorem minimal_rational_profile (N D : ℝ[X]) (hN : N.natDegree ≤ 3) (hD : D.natDegree ≤ 3)
    (hD0 : D.coeff 0 ≠ 0) (hz : X ^ 6 ∣ N - X ^ 3 * D) (hlim : N.coeff 3 = D.coeff 3) :
    ∀ z : ℝ, N.eval z / D.eval z = z ^ 3 / (1 + z ^ 3) := by
  rw [X_pow_dvd_iff] at hz
  have c : ∀ k, (N - X ^ 3 * D).coeff k = N.coeff k - (if k < 3 then 0 else D.coeff (k - 3)) := by
    intro k; rw [coeff_sub, coeff_X_pow_mul']; split_ifs <;> simp_all <;> omega
  have e0 := hz 0 (by norm_num); have e1 := hz 1 (by norm_num); have e2 := hz 2 (by norm_num)
  have e3 := hz 3 (by norm_num); have e4 := hz 4 (by norm_num); have e5 := hz 5 (by norm_num)
  rw [c] at e0 e1 e2 e3 e4 e5
  simp at e0 e1 e2 e3 e4 e5
  have hN4 : N.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hN5 : N.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hN4] at e4; rw [hN5] at e5
  have hNe : ∀ z : ℝ, N.eval z = D.coeff 0 * z ^ 3 := by
    intro z
    rw [eval_eq_sum_range' (n := 4) (by omega)]
    simp [Finset.sum_range_succ, e0, e1, e2]
    rw [show N.coeff 3 = D.coeff 0 by linarith]; simp
  have hDe : ∀ z : ℝ, D.eval z = D.coeff 0 * (1 + z ^ 3) := by
    intro z
    rw [eval_eq_sum_range' (n := 4) (by omega)]
    simp [Finset.sum_range_succ]
    have hd1 : D.coeff 1 = 0 := by linarith
    have hd2 : D.coeff 2 = 0 := by linarith
    rw [hd1, hd2, ← hlim, show N.coeff 3 = D.coeff 0 by linarith]; ring
  intro z
  rw [hNe, hDe, mul_div_mul_left _ _ hD0]
end Rational

/-- Stationary value and Hessian are separate data: `E + b` shares the derivative and Hessian of `E`. -/
theorem stationary_value_shift (E : ℝ → ℝ) (b : ℝ) :
    deriv (fun q => E q + b) = deriv E ∧ deriv (deriv (fun q => E q + b)) = deriv (deriv E) := by
  have h : deriv (fun q => E q + b) = deriv E := funext fun q => deriv_add_const b
  exact ⟨h, by rw [h]⟩

end QEG.PaperIV
