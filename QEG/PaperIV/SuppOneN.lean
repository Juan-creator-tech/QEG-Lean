module

public import Mathlib

/-!
# Paper IV, Supplement §S1: complements (one-mode frequency, Riesz energy on a Hilbert space,
two-mode pencil, second-order eigenvalue)
-/

@[expose] public section

open Matrix Filter Topology

namespace QEG.PaperIV.SuppOneN

/-- **Frequency of a one-mode block** (Thm S1.2): for `K = [[C, B], [B, A]]` and
`𝕁 = [[0, 1], [−1, 0]]`, `det(λ − 𝕁K) = λ² + det K`, so the eigenvalues of the flow are `±i√det K`. -/
theorem flow_charpoly (A B C l : ℝ) :
    (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![0, 1; -1, 0] * !![C, B; B, A]).det =
      l ^ 2 + (!![C, B; B, A] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **Canonical invariance**: a linear canonical change `S` (`det S = 1`) preserves `det K`. -/
theorem canonical_invariance (K S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.det = 1) :
    (Sᵀ * K * S).det = K.det := by
  rw [det_mul, det_mul, det_transpose, hS]; ring

/-- **Canonically normalized orbit** (Thm S1.2 (i)): with `H = ½(p² + ω²q²)`, the orbit
`q = √(2E)ω⁻¹cos ωt`, `p = −√(2E) sin ωt` has energy `E` at every time, `q̇ = p`, and squared
amplitude `2E/ω² = 2J/ω` for `J = E/ω`; at fixed `J` the amplitude ratio is `ω₀/ω_α` and the
energy ratio `ω_α/ω₀`. -/
theorem normalized_orbit {E ω J ω₀ : ℝ} (hE : 0 ≤ E) (hω : 0 < ω) (hω₀ : 0 < ω₀) (hJ : 0 < J) (t : ℝ) :
    (1 / 2) * ((-(√(2 * E) * Real.sin (ω * t))) ^ 2 + ω ^ 2 * (√(2 * E) / ω * Real.cos (ω * t)) ^ 2) = E ∧
    HasDerivAt (fun s => √(2 * E) / ω * Real.cos (ω * s)) (-(√(2 * E) * Real.sin (ω * t))) t ∧
    (√(2 * E) / ω) ^ 2 = 2 * (E / ω) / ω ∧
    (2 * J / ω) / (2 * J / ω₀) = ω₀ / ω ∧ (ω * J) / (ω₀ * J) = ω / ω₀ := by
  have h2 : √(2 * E) ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, by field_simp, by field_simp⟩
  · have := Real.sin_sq_add_cos_sq (ω * t)
    have e1 : (√(2 * E) / ω * Real.cos (ω * t)) ^ 2 = 2 * E / ω ^ 2 * Real.cos (ω * t) ^ 2 := by
      rw [mul_pow, div_pow, h2]
    rw [neg_sq, mul_pow, h2, e1]
    field_simp; nlinarith [this]
  · have := ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul (√(2 * E) / ω)
    convert this using 1
    · funext s; simp [Function.comp]
    · field_simp
  · rw [div_pow, h2]; field_simp

/-- **Energy character** (Thm S1.2 (ii), (iii)): with `ω = √(CΔ)` and `E = ωJ`,
`E_α/E₀ = √(C_α/C₀)(J_α/J₀)√(Δ_α/Δ₀)`; with `C_α/C₀ = D²`, `D > 0`, it is `D(J_α/J₀)√(Δ_α/Δ₀)`;
at constant action and kinetic coefficient it is `√(C_α/C₀)`. -/
theorem energy_character {Cα C0 Δα Δ0 Jα J0 D : ℝ} (hC0 : 0 < C0) (hCα : 0 < Cα) (hΔ0 : 0 < Δ0)
    (hΔα : 0 < Δα) (hJ0 : 0 < J0) (hD : 0 < D) :
    √(Cα * Δα) * Jα / (√(C0 * Δ0) * J0) = √(Cα / C0) * (Jα / J0) * √(Δα / Δ0) ∧
      (Cα / C0 = D ^ 2 → √(Cα * Δα) * Jα / (√(C0 * Δ0) * J0) = D * (Jα / J0) * √(Δα / Δ0)) ∧
      (Jα = J0 → Δα = Δ0 → √(Cα * Δα) * Jα / (√(C0 * Δ0) * J0) = √(Cα / C0)) := by
  have key : √(Cα * Δα) * Jα / (√(C0 * Δ0) * J0) = √(Cα / C0) * (Jα / J0) * √(Δα / Δ0) := by
    rw [Real.sqrt_mul hCα.le, Real.sqrt_mul hC0.le, Real.sqrt_div hCα.le, Real.sqrt_div hΔα.le]
    have : 0 < √C0 := Real.sqrt_pos.mpr hC0
    have : 0 < √Δ0 := Real.sqrt_pos.mpr hΔ0
    field_simp
  refine ⟨key, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [key, h, Real.sqrt_sq hD.le]
  · rw [key, h1, h2, div_self hJ0.ne', div_self hΔ0.ne', Real.sqrt_one]; ring

/-- **Riesz energy on a real inner-product space** (Prop S1.4): for a symmetric `K` with a
right inverse `Kinv` and the source vector `j`, `F(u) − F(Kinv j) = ½⟨K(u − u_a), u − u_a⟩`
(so for `K > 0` the minimizer is unique) and the stored energy is `½⟨j, Kinv j⟩`. -/
theorem riesz_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K Kinv : E →ₗ[ℝ] E) (hsym : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hinv : ∀ x, K (Kinv x) = x) (j u : E) :
    let F := fun v : E => (1 / 2 : ℝ) * inner ℝ (K v) v - inner ℝ j v
    F u - F (Kinv j) = (1 / 2 : ℝ) * inner ℝ (K (u - Kinv j)) (u - Kinv j) ∧
      F 0 - F (Kinv j) = (1 / 2 : ℝ) * inner ℝ j (Kinv j) := by
  intro F
  have hK := hinv j
  simp only [F, map_sub, map_zero, inner_zero_right, hK, inner_sub_left,
    inner_sub_right]
  have hs := hsym u (Kinv j)
  rw [hK] at hs
  have hc : inner ℝ j u = inner ℝ u j := real_inner_comm _ _
  constructor
  · rw [hc] at *; linarith [hs, real_inner_comm (Kinv j) j, real_inner_comm u j]
  · ring

/-- Sum over a `Kinv`-orthonormal frame: `Σ_a ½⟨j_a, Kinv j_a⟩ = r/2`. -/
theorem riesz_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Kinv : E →ₗ[ℝ] E) {r : ℕ} (j : Fin r → E)
    (hon : ∀ a b, inner ℝ (j a) (Kinv (j b)) = if a = b then 1 else 0) :
    ∑ a, (1 / 2 : ℝ) * inner ℝ (j a) (Kinv (j a)) = r / 2 := by
  simp [hon]; ring

/-- **The lower pencil eigenvalue** (Cor S1.9 (b)): `det(H − sM) = (k − s)(λ − m_ys) − g²` is a
quadratic with leading coefficient `m_y > 0`, positive at `s = 0` and equal to `−g² < 0` at
`s = λ/m_y`; so it has one root in `(0, λ/m_y)` and the other above `λ/m_y`: the root `s₁` of
`D_eff` in `(0, λ/m_y)` is the lower eigenvalue. -/
theorem pencil_lower {k g l my : ℝ} (hl : 0 < l) (hm : 0 < my) (hkl : g ^ 2 < k * l) (hg : g ≠ 0) :
    (!![k, g; g, l] - s • !![1, 0; 0, my] : Matrix (Fin 2) (Fin 2) ℝ).det = (k - s) * (l - my * s) - g ^ 2 ∧
      0 < (k - 0) * (l - my * 0) - g ^ 2 ∧ (k - l / my) * (l - my * (l / my)) - g ^ 2 < 0 ∧
      ∀ s, l / my < s → ∀ s', 0 ≤ s' → s' < l / my → (k - s') * (l - my * s') - g ^ 2 = 0 →
        (k - s) * (l - my * s) - g ^ 2 = 0 → s' < s := by
  refine ⟨?_, by nlinarith, ?_, fun s hs s' _ hs' _ _ => by linarith⟩
  · simp [Matrix.det_fin_two]; ring
  · have : l - my * (l / my) = 0 := by field_simp; ring
    rw [this]; nlinarith [sq_pos_of_ne_zero hg]

/-- **Second-order eigenvalue coefficient** (Prop S1.10): for symmetric `K₀`, `V₁`, `V₂` and an
orthonormal eigenbasis `e` of `K₀` with eigenvalues `λ`, if `u₀ = e 0` and
`K₀u₁ + V₁u₀ = λ₁u₀ + λ₀u₁`, `K₀u₂ + V₁u₁ + V₂u₀ = λ₂u₀ + λ₁u₁ + λ₀u₂` with `⟨u₀, u₁⟩ = 0`,
and `λ_n ≠ λ₀` for `n ≠ 0`, then `λ₂ = ⟨u₀, V₂u₀⟩ + Σ_{n≠0} ⟨e_n, V₁u₀⟩²/(λ₀ − λ_n)`. -/
theorem second_order_eigen {n : ℕ} (K₀ V₁ V₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hV₁ : V₁ᵀ = V₁) (hK : K₀ᵀ = K₀) (e : Fin (n + 1) → Fin (n + 1) → ℝ) (lam : Fin (n + 1) → ℝ)
    (hon : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0)
    (hcomp : ∀ v, v = ∑ m, (e m ⬝ᵥ v) • e m)
    (heig : ∀ m, K₀ *ᵥ e m = lam m • e m) (hgap : ∀ m, m ≠ 0 → lam m ≠ lam 0)
    (u₁ u₂ : Fin (n + 1) → ℝ) (l₁ l₂ : ℝ)
    (h1 : K₀ *ᵥ u₁ + V₁ *ᵥ e 0 = l₁ • e 0 + lam 0 • u₁)
    (h2 : K₀ *ᵥ u₂ + V₁ *ᵥ u₁ + V₂ *ᵥ e 0 = l₂ • e 0 + l₁ • u₁ + lam 0 • u₂)
    (h01 : e 0 ⬝ᵥ u₁ = 0) :
    l₂ = e 0 ⬝ᵥ V₂ *ᵥ e 0 +
      ∑ m ∈ Finset.univ.erase 0, (e m ⬝ᵥ V₁ *ᵥ e 0) ^ 2 / (lam 0 - lam m) := by
  have sym : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), Aᵀ = A → ∀ x y, x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x :=
    fun A hA x y => by rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have e00 : e 0 ⬝ᵥ e 0 = 1 := by simpa using hon 0 0
  -- pairing the second-order equation with u₀ = e 0
  have p2 := congrArg (fun v => e 0 ⬝ᵥ v) h2
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, e00, h01] at p2
  have hK2 : e 0 ⬝ᵥ K₀ *ᵥ u₂ = lam 0 * (e 0 ⬝ᵥ u₂) := by
    rw [sym K₀ hK, heig 0, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  rw [hK2] at p2
  have hl2 : l₂ = e 0 ⬝ᵥ V₂ *ᵥ e 0 + e 0 ⬝ᵥ V₁ *ᵥ u₁ := by linarith
  -- components of u₁ from the first-order equation
  have comp : ∀ m, m ≠ 0 → e m ⬝ᵥ u₁ = (e m ⬝ᵥ V₁ *ᵥ e 0) / (lam 0 - lam m) := by
    intro m hm
    have p1 := congrArg (fun v => e m ⬝ᵥ v) h1
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at p1
    have hKm : e m ⬝ᵥ K₀ *ᵥ u₁ = lam m * (e m ⬝ᵥ u₁) := by
      rw [sym K₀ hK, heig m, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have hm0 : e m ⬝ᵥ e 0 = 0 := by simpa [hm] using hon m 0
    rw [hKm, hm0, mul_zero] at p1
    have hd : lam 0 - lam m ≠ 0 := sub_ne_zero.mpr (hgap m hm).symm
    field_simp; linarith
  -- expand V₁u₁ in the eigenbasis
  have hexp : e 0 ⬝ᵥ V₁ *ᵥ u₁ = ∑ m, (e m ⬝ᵥ u₁) * (e 0 ⬝ᵥ V₁ *ᵥ e m) := by
    conv_lhs => rw [hcomp u₁]
    rw [mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [hl2, hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h01, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [comp m (Finset.ne_of_mem_erase hm), sym V₁ hV₁ (e 0) (e m)]
  ring

/-! ## Relative stationary envelope (Supp. Thm. `thm:qegIVv39relativeenvelope`) -/

/-- **Curvature of the relative slope**: with `E_j' = ℰ_{j,α}` (envelope) and `E_j'' = A_j`
(`stationary_second`), the relative slope `g_s = 1/α + E_s'/E_s − E_e'/E_e` has derivative
`g_s' = −1/α² + A_s/E_s − (E_s'/E_s)² − A_e/E_e + (E_e'/E_e)²`. -/
theorem relative_curvature {Es Ee Es' Ee' : ℝ → ℝ} {As Ae α : ℝ} (hα : α ≠ 0)
    (hEs : HasDerivAt Es (Es' α) α) (hEe : HasDerivAt Ee (Ee' α) α)
    (hEs' : HasDerivAt Es' As α) (hEe' : HasDerivAt Ee' Ae α) (hs : Es α ≠ 0) (he : Ee α ≠ 0) :
    HasDerivAt (fun a => 1 / a + Es' a / Es a - Ee' a / Ee a)
      (-1 / α ^ 2 + As / Es α - (Es' α / Es α) ^ 2 - Ae / Ee α + (Ee' α / Ee α) ^ 2) α := by
  have h1 : HasDerivAt (fun a : ℝ => 1 / a) (-1 / α ^ 2) α := by
    convert hasDerivAt_inv hα using 1
    · funext a; simp [one_div]
    · field_simp
  have h2 := hEs'.div hEs hs
  have h3 := hEe'.div hEe he
  convert (h1.add h2).sub h3 using 1
  field_simp; ring

/-- **Second-order coefficient of `log D_e`** (Thm S2.3 (ii)): with
`D_e = 1 + α/(18π) + α²/(162π²)`, the quadratic coefficient of `log D_e` is
`1/(162π²) − ½(1/(18π))² = (3/2)/(18π)²`. -/
theorem logDe_coefficient : 1 / (162 * Real.pi ^ 2) - (1 / 2) * (1 / (18 * Real.pi)) ^ 2 =
    (3 / 2) / (18 * Real.pi) ^ 2 := by
  have := Real.pi_pos; field_simp; ring

/-! ## Overlap index (Supp. Prop. `prop:recoveredoverlap`) -/

/-- **Integrality of the spectral index**: for an involution `ε` (`ε² = 1`) on a balanced module of
dimension `2n`, `ν = −½ tr ε = rank((1 − ε)/2) − n` is an integer. -/
theorem overlap_index_integer (n : ℕ) (ε : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hε : ε * ε = 1) : ∃ k : ℤ, -(1 / 2 : ℂ) * ε.trace = k := by
  set P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := (1 / 2 : ℂ) • (1 - ε)
  have hP : P * P = P := by
    simp only [P, smul_mul_smul_comm, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hε]
    ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; ring
  have hidem : IsIdempotentElem (Matrix.toLin' P) := by
    show Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem (Matrix.toLin' P)).mpr hidem).trace
  rw [Matrix.trace_toLin'_eq] at htr
  have hPtr : P.trace = (1 / 2 : ℂ) * ((2 * n : ℕ) : ℂ) - (1 / 2 : ℂ) * ε.trace := by
    simp [P, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, mul_sub]
  refine ⟨(Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) : ℤ) - n, ?_⟩
  have : -(1 / 2 : ℂ) * ε.trace = P.trace - (n : ℂ) := by rw [hPtr]; push_cast; ring
  rw [this, htr]; push_cast; ring

/-- **Spectral measure of a retained memory direction** (Supp. Prop. `prop:recoveredspectralmeasure`),
finite realization: for `H_Q = UΛUᴴ` with `UᴴU = 1`, the moments of the atomic measure
`ρ_M = Σ_j |(Uᴴv_M)_j|² δ_{λ_j}` are `⟨v_M, H_Q^k v_M⟩`; `k = 0` gives the mass `‖v_M‖²`. -/
theorem spectral_moments {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (lam : n → ℝ) (v : n → ℂ) (k : ℕ) :
    star v ⬝ᵥ ((U * diagonal (fun j => (lam j : ℂ)) * Uᴴ) ^ k *ᵥ v) =
      ∑ j, ((Complex.normSq ((Uᴴ *ᵥ v) j) * lam j ^ k : ℝ) : ℂ) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  set D := diagonal (fun j => (lam j : ℂ))
  have hpow : ∀ m : ℕ, (U * D * Uᴴ) ^ m = U * D ^ m * Uᴴ := by
    intro m
    induction m with
    | zero => simp [hU']
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc U * D ^ m * Uᴴ * (U * D * Uᴴ) = U * D ^ m * (Uᴴ * U) * D * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow, diagonal_pow, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have hs : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [hs]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.pow_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

/-- **Charges of `W±`** (Cor 14.6): with `T₃ = diag(½, −½)` and hypercharge `0` on the adjoint of
`SU(2)`, `Q = T₃` acts on the raising and lowering generators by `[Q, τ₊] = τ₊`,
`[Q, τ₋] = −τ₋`; `W∓ ∝ W¹ ± iW²` couple through `τ±`, so `W±` carry `Q = ±1`. -/
theorem w_charges :
    let T3 : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
    let tp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let tm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    T3 * tp - tp * T3 = tp ∧ T3 * tm - tm * T3 = -tm := by
  intro T3 tp tm
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [T3, tp, tm, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

end QEG.PaperIV.SuppOneN
