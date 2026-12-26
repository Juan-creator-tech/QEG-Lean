module

public import QEG.PaperIII.StoragePort
public import QEG.Gravity.SchurSandwich

/-!
# Paper III, §8, §10 and §11: assembly of the closure

* `feshbach_quadratic`, `residue_unique`, `einstein_hilbert_coefficient` (Thm. 10.2): for a
  block Hessian `[[A, B], [Bᵀ, C]]` with `C` symmetric and invertible, the solution of the block
  system satisfies `S u = f_eff` with `S = A - BC⁻¹Bᵀ`, `f_eff = f - BC⁻¹g`, and
  `⟨J, u⊕v⟩ = ⟨f_eff, u⟩ + ⟨g, C⁻¹g⟩`; a `1/p²` residue is unique when the remainder is
  continuous at `p = 0`; and `ζ = c³/(16π𝒢) ↔ 𝒢 = c³/(16πζ)`, with `κ_g² = 32π𝒢/c³ = 2/ζ`.
* `static_hooke`, `block_stiffness` (Lemma 10.26): for a positive definite stiffness the static
  response `u = K⁻¹J` solves `Ku = J` and minimizes `½⟨u,Ku⟩ - ⟨J,u⟩`; on the line of a unit
  field `e`, with `K = κ A`, the block stiffness is `κ 𝒞(e)`, `𝒞(e) = ⟨e, Ae⟩`.
* `force_energy`, `flux_energy`, `interaction_coefficients` (Lemma 10.28(ii),(iii)): the force
  reading has minimum `-(1/2k)⟨J, L⁻¹J⟩`, the flux reading `(k/2)⟨J, L⁻¹J⟩`, so two sources
  with Green pairing `γ` interact with `-γ/k` and `+kγ`; with `γ = 1/r` this is `-1/(kr)` and
  `+k/r`, and matching `1/r` coefficients gives `k_⊥ = K_e`, `k_∥ = 𝒢⋆⁻¹`.
* `primitive_storage` (Cor. 10.30) and `static_modulus` (Cor. 10.32): at
  `α_prim = (16πK_Z)⁻¹`, `N_C ε⁽⁰⁾ = π α⁵ = N_g N_Δ / c⁽⁰⁾ = 1/(16π c⁽⁰⁾)`, and
  `K_e⁽⁰⁾/𝒞(S_ph) = 1/(𝒞(S_E) 𝒢⋆⁽⁰⁾) = 144π c⁽⁰⁾`.
* `dressing_ledger`, `dressing_series` (Cor. 10.16): the dressing ratios satisfy
  `ρ_rec = ρ_ε = ρ_μ ρ_Z⁻² = ρ_Y ρ_c⁻¹ = ρ_{K_e}⁻¹`, and the exact completed functions have the
  tabulated second-order series with explicit continuous remainders.
* `quarter_orbit_jacobi`, `torsional_normalization` (Thm. 8.7): `Υ(x) = x/sin x` gives
  `Υ(π/2) = π/2`, the Wallis product converges to the same value, and
  `K_μ = tr((π/2) P_T) = π` on the rank-two transverse fibre.
* `rank_one_constitutive` (Cor. 8.30): the Maxwell multiplet factors through `(μ, Z)`.
* `determinant_energy_diagnostic` (Cor. 11.8): `E₀ = L/(2c³)`, `E_* = 2c²E₀`,
  `2(c⁽⁰⁾)³(Y₀⁽⁰⁾)¹⁰ = 512/(π K_Z⁵) ∈ (1.04403, 1.04405)`.
* `universal_closure` (Thm. 11.11): `𝒢⋆ = 𝒟_G N_C ε = 𝒟_G (3/5) K_e⁻¹` and
  `ζ = μ c⁵/(16π N_C 𝒟_G)`.
-/

@[expose] public section

open Matrix Filter Topology Finset

namespace QEG.PaperIII

/-! ## Thm. 10.2: one coefficient across the metric readouts -/

theorem feshbach_quadratic {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ) (hC : IsUnit C.det)
    (hCs : Cᵀ = C) (u f : m → ℝ) (v g : n → ℝ)
    (h1 : A *ᵥ u + B *ᵥ v = f) (h2 : Bᵀ *ᵥ u + C *ᵥ v = g) :
    (A - B * C⁻¹ * Bᵀ) *ᵥ u = f - B *ᵥ (C⁻¹ *ᵥ g) ∧
      f ⬝ᵥ u + g ⬝ᵥ v = (f - B *ᵥ (C⁻¹ *ᵥ g)) ⬝ᵥ u + g ⬝ᵥ (C⁻¹ *ᵥ g) := by
  have hv : v = C⁻¹ *ᵥ g - C⁻¹ *ᵥ (Bᵀ *ᵥ u) := by
    have : C *ᵥ v = g - Bᵀ *ᵥ u := by rw [← h2]; abel
    rw [← mulVec_sub, ← this, mulVec_mulVec, nonsing_inv_mul C hC, one_mulVec]
  have hCi : (C⁻¹)ᵀ = C⁻¹ := by rw [transpose_nonsing_inv, hCs]
  constructor
  · rw [← h1, hv, sub_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec]
    abel
  · have hx : g ⬝ᵥ C⁻¹ *ᵥ (Bᵀ *ᵥ u) = (B *ᵥ (C⁻¹ *ᵥ g)) ⬝ᵥ u := by
      rw [dotProduct_mulVec, dotProduct_mulVec, ← vecMul_transpose, ← vecMul_transpose,
        hCi]
    rw [hv, dotProduct_sub, sub_dotProduct, hx]
    ring

/-- A `1/p²` residue is unique when the remainder is continuous at `p = 0`: the analytic part of a
gapped complement cannot create a second massless-pole coefficient. -/
theorem residue_unique (a b : ℝ) (h₁ h₂ : ℝ → ℝ) (hc₁ : ContinuousAt h₁ 0)
    (hc₂ : ContinuousAt h₂ 0) (h : ∀ᶠ p in 𝓝[≠] (0 : ℝ), a / p ^ 2 + h₁ p = b / p ^ 2 + h₂ p) :
    a = b := by
  have hlim : Tendsto (fun p : ℝ => p ^ 2 * (h₂ p - h₁ p)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun p : ℝ => p ^ 2 * (h₂ p - h₁ p)) (𝓝 0) (𝓝 (0 ^ 2 * (h₂ 0 - h₁ 0))) :=
      ((continuous_pow 2).continuousAt.mul (hc₂.sub hc₁)).tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  have heq : (fun _ : ℝ => a - b) =ᶠ[𝓝[≠] 0] fun p => p ^ 2 * (h₂ p - h₁ p) := by
    filter_upwards [h, self_mem_nhdsWithin] with p hp hp0
    have hp0' : p ≠ 0 := hp0
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0'
    calc a - b = p ^ 2 * (a / p ^ 2 - b / p ^ 2) := by field_simp
      _ = p ^ 2 * (h₂ p - h₁ p) := by rw [show a / p ^ 2 - b / p ^ 2 = h₂ p - h₁ p by linarith]
  have := (tendsto_const_nhds (x := a - b)).congr' heq
  exact sub_eq_zero.mp (tendsto_nhds_unique this hlim)

theorem einstein_hilbert_coefficient (c ζ G : ℝ) (hc : 0 < c) (hζ : 0 < ζ) (hG : 0 < G) :
    (ζ = c ^ 3 / (16 * Real.pi * G) ↔ G = c ^ 3 / (16 * Real.pi * ζ)) ∧
      (G = c ^ 3 / (16 * Real.pi * ζ) → 32 * Real.pi * G / c ^ 3 = 2 / ζ) := by
  have hpi := Real.pi_pos
  constructor
  · constructor <;> intro h <;> rw [h] <;> field_simp
  · intro h; rw [h]; field_simp; ring

/-! ## Lemma 10.26 and Lemma 10.28: static stiffness and unit-source interactions -/

section Static

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem symm_quad (L : Matrix n n ℝ) (hL : Lᵀ = L) (v w : n → ℝ) :
    v ⬝ᵥ L *ᵥ w = w ⬝ᵥ L *ᵥ v := by
  first
  | exact QEG.Gravity.Sandwich.pair_symm
  | apply QEG.Gravity.Sandwich.pair_symm <;> assumption
theorem posDef_symm {L : Matrix n n ℝ} (hL : L.PosDef) : Lᵀ = L := by
  first
  | exact QEG.Gravity.Sandwich.transpose_of_posDef
  | apply QEG.Gravity.Sandwich.transpose_of_posDef <;> assumption

/-- Completing the square: `⟨w, Lw⟩ - 2⟨b, w⟩ ≥ -⟨b, L⁻¹b⟩`, with equality at `w = L⁻¹b`. -/
theorem quad_min (L : Matrix n n ℝ) (hL : L.PosDef) (b : n → ℝ) :
    (∀ w, -(b ⬝ᵥ L⁻¹ *ᵥ b) ≤ w ⬝ᵥ L *ᵥ w - 2 * (b ⬝ᵥ w)) ∧
      L *ᵥ (L⁻¹ *ᵥ b) = b ∧
      (L⁻¹ *ᵥ b) ⬝ᵥ L *ᵥ (L⁻¹ *ᵥ b) - 2 * (b ⬝ᵥ L⁻¹ *ᵥ b) = -(b ⬝ᵥ L⁻¹ *ᵥ b) := by
  have hu : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL.isUnit
  have hs := posDef_symm hL
  set x := L⁻¹ *ᵥ b with hxdef
  have hLx : L *ᵥ x = b := by simp only [x, mulVec_mulVec, mul_nonsing_inv L hu, one_mulVec]
  have h1 : ∀ w, x ⬝ᵥ L *ᵥ w = w ⬝ᵥ b := fun w => by rw [symm_quad L hs x w, hLx]
  have hbx : x ⬝ᵥ b = b ⬝ᵥ x := dotProduct_comm _ _
  have key : ∀ w, w ⬝ᵥ L *ᵥ w - 2 * (b ⬝ᵥ w) + b ⬝ᵥ x = (w - x) ⬝ᵥ L *ᵥ (w - x) := by
    intro w
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hLx, h1, dotProduct_comm w b, hbx]
    ring
  have hpsd : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ L *ᵥ v := by
    intro v
    have := (posSemidef_iff_dotProduct_mulVec.mp hL.posSemidef).2 v
    simpa using this
  refine ⟨fun w => ?_, hLx, ?_⟩
  · have := key w; have := hpsd (w - x); linarith
  · rw [hLx, hbx]; ring

/-- Lemma 10.26: the static response `u = K⁻¹J` of a positive definite stiffness solves `Ku = J`
and minimizes the static energy `½⟨u, Ku⟩ - ⟨J, u⟩`. -/
theorem static_hooke (K : Matrix n n ℝ) (hK : K.PosDef) (J : n → ℝ) :
    K *ᵥ (K⁻¹ *ᵥ J) = J ∧
      ∀ w, 1 / 2 * ((K⁻¹ *ᵥ J) ⬝ᵥ K *ᵥ (K⁻¹ *ᵥ J)) - J ⬝ᵥ (K⁻¹ *ᵥ J) ≤
        1 / 2 * (w ⬝ᵥ K *ᵥ w) - J ⬝ᵥ w := by
  obtain ⟨h1, h2, h3⟩ := quad_min K hK J
  refine ⟨h2, fun w => ?_⟩
  have := h1 w
  linarith

omit [DecidableEq n] in
/-- Lemma 10.26: on the line of a unit field `e`, a stiffness `κ A` has block stiffness
`κ 𝒞(e)`, `𝒞(e) = ⟨e, Ae⟩`, and the block response to a source `J_e` is `J_e/(κ𝒞(e))`. -/
theorem block_stiffness (A : Matrix n n ℝ) (e : n → ℝ) (κ t Je : ℝ)
    (hk : κ * (e ⬝ᵥ A *ᵥ e) ≠ 0) :
    (t • e) ⬝ᵥ (κ • A) *ᵥ (t • e) = κ * (e ⬝ᵥ A *ᵥ e) * t ^ 2 ∧
      (κ * (e ⬝ᵥ A *ᵥ e)) * (Je / (κ * (e ⬝ᵥ A *ᵥ e))) = Je := by
  refine ⟨?_, by rw [mul_div_assoc']; exact mul_div_cancel_left₀ Je hk⟩
  simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Lemma 10.28(ii), force reading: the energy `(k/2)⟨u, Lu⟩ - ⟨J, u⟩` has minimum
`-(1/2k)⟨J, L⁻¹J⟩`, attained at `u = k⁻¹ L⁻¹ J`. -/
theorem force_energy (L : Matrix n n ℝ) (hL : L.PosDef) (k : ℝ) (hk : 0 < k) (J : n → ℝ) :
    (∀ u, -(1 / (2 * k)) * (J ⬝ᵥ L⁻¹ *ᵥ J) ≤ k / 2 * (u ⬝ᵥ L *ᵥ u) - J ⬝ᵥ u) ∧
      k / 2 * ((k⁻¹ • (L⁻¹ *ᵥ J)) ⬝ᵥ L *ᵥ (k⁻¹ • (L⁻¹ *ᵥ J))) - J ⬝ᵥ (k⁻¹ • (L⁻¹ *ᵥ J)) =
        -(1 / (2 * k)) * (J ⬝ᵥ L⁻¹ *ᵥ J) := by
  obtain ⟨h1, h2, h3⟩ := quad_min L hL (k⁻¹ • J)
  have hk' : k ≠ 0 := hk.ne'
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1 h3 ⊢
  refine ⟨fun u => ?_, ?_⟩
  · have := h1 u
    have e : k / 2 * (u ⬝ᵥ L *ᵥ u) - J ⬝ᵥ u = k / 2 * (u ⬝ᵥ L *ᵥ u - 2 * (k⁻¹ * (J ⬝ᵥ u))) := by
      field_simp
    rw [e]
    have e2 : -(1 / (2 * k)) * (J ⬝ᵥ L⁻¹ *ᵥ J) = k / 2 * -(k⁻¹ * (k⁻¹ * (J ⬝ᵥ L⁻¹ *ᵥ J))) := by
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · have hLx : L *ᵥ (L⁻¹ *ᵥ J) = J := by
      have hu : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL.isUnit
      rw [mulVec_mulVec, mul_nonsing_inv L hu, one_mulVec]
    rw [hLx, dotProduct_comm (L⁻¹ *ᵥ J) J]
    field_simp
    ring

/-- Lemma 10.28(ii), flux reading: among fields `D` with `Bᵀ D = J` the energy `(k/2)|D|²` is
minimized by `D₀ = B L⁻¹ J`, `L = BᵀB`, with minimum `(k/2)⟨J, L⁻¹J⟩`. -/
theorem flux_energy {m : Type*} [Fintype m] (B : Matrix m n ℝ) (hL : IsUnit (Bᵀ * B).det)
    (J : n → ℝ) :
    Bᵀ *ᵥ (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ J)) = J ∧
      (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ J)) ⬝ᵥ (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ J)) = J ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J ∧
      ∀ D : m → ℝ, Bᵀ *ᵥ D = J → J ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J ≤ D ⬝ᵥ D := by
  set x := (Bᵀ * B)⁻¹ *ᵥ J
  have hJ : Bᵀ *ᵥ (B *ᵥ x) = J := by
    simp only [x, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hL, one_mulVec]
  have hdot : ∀ D : m → ℝ, (B *ᵥ x) ⬝ᵥ D = (Bᵀ *ᵥ D) ⬝ᵥ x := by
    intro D
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have h0 : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = J ⬝ᵥ x := by rw [hdot, hJ]
  refine ⟨hJ, h0, fun D hD => ?_⟩
  have hnn : 0 ≤ (D - B *ᵥ x) ⬝ᵥ (D - B *ᵥ x) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : (D - B *ᵥ x) ⬝ᵥ (D - B *ᵥ x) = D ⬝ᵥ D - 2 * (J ⬝ᵥ x) + J ⬝ᵥ x := by
    have h1 : D ⬝ᵥ (B *ᵥ x) = J ⬝ᵥ x := by rw [dotProduct_comm, hdot, hD]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h0, h1, dotProduct_comm (B *ᵥ x) D, h1]
    ring
  linarith

/-- Lemma 10.28(ii),(iii): the Green pairing of a sum of sources splits into self terms and
twice the cross pairing `γ = ⟨J₁, L⁻¹J₂⟩`; the force reading gives the interaction `-γ/k`, the
flux reading `+kγ`. With `γ = 1/r` these are `-1/(kr)` and `+k/r`, and matching the `1/r`
coefficients with `U = K_e q₁q₂/r` and `U = -𝒢⋆ M₁M₂/r` gives `k_⊥ = K_e`, `k_∥ = 𝒢⋆⁻¹`. -/
theorem interaction_energies (L : Matrix n n ℝ) (hs : Lᵀ = L) (J₁ J₂ : n → ℝ) (k : ℝ) :
    (J₁ + J₂) ⬝ᵥ L⁻¹ *ᵥ (J₁ + J₂) =
        J₁ ⬝ᵥ L⁻¹ *ᵥ J₁ + J₂ ⬝ᵥ L⁻¹ *ᵥ J₂ + 2 * (J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) ∧
      -(1 / (2 * k)) * ((J₁ + J₂) ⬝ᵥ L⁻¹ *ᵥ (J₁ + J₂)) -
          (-(1 / (2 * k)) * (J₁ ⬝ᵥ L⁻¹ *ᵥ J₁) - (1 / (2 * k)) * (J₂ ⬝ᵥ L⁻¹ *ᵥ J₂)) =
        -(J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) / k ∧
      k / 2 * ((J₁ + J₂) ⬝ᵥ L⁻¹ *ᵥ (J₁ + J₂)) -
          (k / 2 * (J₁ ⬝ᵥ L⁻¹ *ᵥ J₁) + k / 2 * (J₂ ⬝ᵥ L⁻¹ *ᵥ J₂)) =
        k * (J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) := by
  have hsi : (L⁻¹)ᵀ = L⁻¹ := by rw [transpose_nonsing_inv, hs]
  have hsplit : (J₁ + J₂) ⬝ᵥ L⁻¹ *ᵥ (J₁ + J₂) =
      J₁ ⬝ᵥ L⁻¹ *ᵥ J₁ + J₂ ⬝ᵥ L⁻¹ *ᵥ J₂ + 2 * (J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, symm_quad _ hsi J₂ J₁]
    ring
  refine ⟨hsplit, ?_, ?_⟩ <;> rw [hsplit] <;> field_simp <;> ring

theorem interaction_coefficients (k K G : ℝ) :
    (∀ r : ℝ, 0 < r → k / r = K / r) → (∀ r : ℝ, 0 < r → -1 / (k * r) = -G / r) →
      k = K ∧ k = G⁻¹ := by
  intro h1 h2
  have e1 := h1 1 one_pos
  have e2 := h2 1 one_pos
  simp only [div_one, mul_one] at e1 e2
  refine ⟨e1, ?_⟩
  have : k⁻¹ = G := by rw [inv_eq_one_div]; linarith [show -1 / k = -(1 / k) by ring]
  rw [← this, inv_inv]

end Static

/-! ## Cor. 10.30 and Cor. 10.32: the primitive storage residue and the static modulus -/

theorem primitive_storage (KZ : ℝ) (hKZ : 0 < KZ) (hsq : KZ ^ 2 = 12 * Real.pi / 5) :
    let α := 1 / (16 * Real.pi * KZ)
    let μ0 := Real.pi * α ^ 3
    let Z0 := KZ / α
    let c0 := Z0 / μ0
    let ε0 := μ0 / Z0 ^ 2
    let Ke0 := Z0 ^ 2 / (4 * Real.pi * μ0)
    KZ ^ 2 * ε0 = Real.pi * α ^ 5 ∧ Real.pi * α ^ 5 = 1 / 4 * (1 / (4 * Real.pi)) / c0 ∧
      1 / 4 * (1 / (4 * Real.pi)) / c0 = 1 / (16 * Real.pi * c0) ∧
      3 / 5 * Ke0⁻¹ = KZ ^ 2 * ε0 ∧
      Ke0 / (1 / 15) = 144 * Real.pi * c0 ∧ 1 / (1 / 9 * (KZ ^ 2 * ε0)) = 144 * Real.pi * c0 := by
  intro α μ0 Z0 c0 ε0 Ke0
  have hpi := Real.pi_pos
  have hα : 0 < α := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ε0, μ0, Z0]; field_simp
  · simp only [c0, Z0, μ0, α]; field_simp; ring
  · field_simp; ring
  · simp only [Ke0, ε0, μ0, Z0]; field_simp; rw [hsq]; ring
  · simp only [Ke0, c0, μ0, Z0, α]; field_simp; linear_combination 240 * hsq
  · simp only [ε0, c0, μ0, Z0, α]; field_simp; ring

/-! ## Cor. 10.16: the dressing ledger and the channel series -/

/-- The dressing ratios `ρ_X = X/X₀` of the Maxwell multiplet against its leading factors
satisfy `ρ_rec = ρ_ε = ρ_μ ρ_Z⁻² = ρ_Y ρ_c⁻¹ = ρ_{K_e}⁻¹ = F̂_μ/F̂_Z²`, where
`𝒢_rec = N_C ε` with `N_C = K_Z²` and leading factor `K_μ α⁵`. -/
theorem dressing_ledger (Kμ KZ α Fμ FZ : ℝ) (hKμ : 0 < Kμ) (hKZ : 0 < KZ) (hα : 0 < α)
    (hFμ : 0 < Fμ) (hFZ : 0 < FZ) :
    let μ := Kμ * α ^ 3 * Fμ
    let Z := KZ / α * FZ
    let c := Z / μ
    let ε := μ / Z ^ 2
    let Y := Z⁻¹
    let Ke := Z ^ 2 / (4 * Real.pi * μ)
    let μ0 := Kμ * α ^ 3
    let Z0 := KZ / α
    let c0 := Z0 / μ0
    let ε0 := μ0 / Z0 ^ 2
    let Y0 := Z0⁻¹
    let Ke0 := Z0 ^ 2 / (4 * Real.pi * μ0)
    let ρrec := KZ ^ 2 * ε / (Kμ * α ^ 5)
    ρrec = ε / ε0 ∧ ε / ε0 = μ / μ0 * (Z / Z0)⁻¹ ^ 2 ∧
      μ / μ0 * (Z / Z0)⁻¹ ^ 2 = Y / Y0 * (c / c0)⁻¹ ∧ Y / Y0 * (c / c0)⁻¹ = (Ke / Ke0)⁻¹ ∧
      ρrec = Fμ / FZ ^ 2 := by
  intro μ Z c ε Y Ke μ0 Z0 c0 ε0 Y0 Ke0 ρrec
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [ρrec, ε, ε0, μ, μ0, Z, Z0, c, c0, Y, Y0, Ke, Ke0]; field_simp

/-- Cor. 10.16, series: with the completed masters `F̂_μ = F_μ(1 - (15/16)α²)`,
`F̂_Z² = (F_E/F_B)(1 - d_Zα²)²` and `F_L^hom = (1 + α/3)⁻¹`, the storage dressing
`F̂_μ/F̂_Z²`, the longitudinal dressing `F̂_μ F_L^hom` and the conversion factor
`F̂_Z² F_L^hom` have the tabulated second-order series, each with an explicit remainder
`α³ R(α)`, `R` continuous at `0`. -/
theorem dressing_series :
    (∃ R : ℝ → ℝ, ContinuousAt R 0 ∧ ∀ᶠ a in 𝓝 (0 : ℝ),
      Fmu a * (1 - 15 / 16 * a ^ 2) / (FE a / FB a * (1 - dZ * a ^ 2) ^ 2) -
        (1 + 18 / 5 * a + (1769 / 400 + 2 * dZ) * a ^ 2) = a ^ 3 * R a) ∧
    (∃ R : ℝ → ℝ, ContinuousAt R 0 ∧ ∀ᶠ a in 𝓝 (0 : ℝ),
      Fmu a * (1 - 15 / 16 * a ^ 2) * (1 + a / 3)⁻¹ -
        (1 + 11 / 3 * a + 265 / 144 * a ^ 2) = a ^ 3 * R a) ∧
    (∃ R : ℝ → ℝ, ContinuousAt R 0 ∧ ∀ᶠ a in 𝓝 (0 : ℝ),
      FE a / FB a * (1 - dZ * a ^ 2) ^ 2 * (1 + a / 3)⁻¹ -
        (1 + a / 15 - (127 / 45 + 2 * dZ) * a ^ 2) = a ^ 3 * R a) := by
  have ev : ∀ g : ℝ → ℝ, Continuous g → g 0 ≠ 0 → ∀ᶠ a in 𝓝 (0 : ℝ), g a ≠ 0 :=
    fun g hg h0 => hg.continuousAt.eventually_ne h0
  have e1 := ev (fun a => 1 - a) (by fun_prop) (by norm_num)
  have e2 := ev (fun a => 1 + 2 * a) (by fun_prop) (by norm_num)
  have e3 := ev (fun a => 1 + 4 * a) (by fun_prop) (by norm_num)
  have e4 := ev (fun a => 1 + 5 * a + 6 * a ^ 2) (by fun_prop) (by norm_num)
  have e5 := ev (fun a => 5 + 37 * a + 60 * a ^ 2) (by fun_prop) (by norm_num)
  have e6 := ev (fun a => 1 - dZ * a ^ 2) (by fun_prop) (by norm_num)
  have e7 := ev (fun a => 1 + a / 3) (by fun_prop) (by norm_num)
  have e8 := ev (fun a => 5 * a + 1) (by fun_prop) (by norm_num)
  have e9 := ev (fun a => 12 * a + 5) (by fun_prop) (by norm_num)
  have e10 := ev (fun a => a + 3) (by fun_prop) (by norm_num)
  have e11 := ev (fun a => 3 * a + 1) (by fun_prop) (by norm_num)
  have e12 := ev (fun a => 4 * a + 1) (by fun_prop) (by norm_num)
  have e13 := ev (fun a => a - 1) (by fun_prop) (by norm_num)
  have e14 := ev (fun a => a ^ 2 * dZ - 1) (by fun_prop) (by norm_num)
  refine ⟨⟨fun a => (-48000*a^6*dZ^3 - 106140*a^6*dZ^2 + 18400*a^5*dZ^3 - 45713*a^5*dZ^2 +
      25600*a^4*dZ^3 + 161728*a^4*dZ^2 + 212280*a^4*dZ + 4000*a^3*dZ^3 + 27325*a^3*dZ^2 +
      91426*a^3*dZ - 31200*a^2*dZ^2 - 179456*a^2*dZ - 38640*a^2 - 6000*a*dZ^2 -
      109850*a*dZ + 16162*a - 14400*dZ + 12478) /
      (400*(a - 1)*(5*a + 1)*(12*a + 5)*(a^2*dZ - 1)^2), ?_, ?_⟩,
    ⟨fun a => (157 - 265 * a) / (144 * (a - 1) * (a + 3)), ?_, ?_⟩,
    ⟨fun a => (1620*a^3*dZ^2 + 999*a^2*dZ^2 + 1080*a^2*dZ + 1524*a^2 + 135*a*dZ^2 +
      630*a*dZ + 5425*a - 18*dZ + 2125) / (45*(a + 3)*(3*a + 1)*(4*a + 1)), ?_, ?_⟩⟩
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  · filter_upwards [e1, e2, e3, e4, e5, e6, e8, e9, e13, e14] with a h1 h2 h3 h4 h5 h6 h8 h9 h13 h14
    have hq : FE a / FB a * (1 - dZ * a ^ 2) ^ 2 =
        (5 + 37 * a + 60 * a ^ 2) * (1 + 2 * a) * (1 - dZ * a ^ 2) ^ 2 /
          (5 * (1 + 5 * a + 6 * a ^ 2) * (1 + 4 * a)) := by
      simp only [FE, FB]; field_simp
    have hN : (5 + 37 * a + 60 * a ^ 2) * (1 + 2 * a) * (1 - dZ * a ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h5 h2) (pow_ne_zero 2 h6)
    have hM : (5 * (1 + 5 * a + 6 * a ^ 2) * (1 + 4 * a)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) h4) h3
    have hF : Fmu a * (1 - 15 / 16 * a ^ 2) = (1 + 3 * a) * (16 - 15 * a ^ 2) / (16 * (1 - a)) := by
      simp only [Fmu]; field_simp
    have hD1 :
        16 * (1 - a) * ((5 + 37 * a + 60 * a ^ 2) * (1 + 2 * a) * (1 - dZ * a ^ 2) ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) h1) hN
    have hDr : 400 * (a - 1) * (5 * a + 1) * (12 * a + 5) * (a ^ 2 * dZ - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h13) h8) h9)
        (pow_ne_zero 2 h14)
    rw [hF, hq, div_div_div_eq]
    set Q := -48000*a^6*dZ^3 - 106140*a^6*dZ^2 + 18400*a^5*dZ^3 - 45713*a^5*dZ^2 +
      25600*a^4*dZ^3 + 161728*a^4*dZ^2 + 212280*a^4*dZ + 4000*a^3*dZ^3 + 27325*a^3*dZ^2 +
      91426*a^3*dZ - 31200*a^2*dZ^2 - 179456*a^2*dZ - 38640*a^2 - 6000*a*dZ^2 -
      109850*a*dZ + 16162*a - 14400*dZ + 12478 with hQ
    set Dr := 400 * (a - 1) * (5 * a + 1) * (12 * a + 5) * (a ^ 2 * dZ - 1) ^ 2 with hDrdef
    set P := 1 + 18 / 5 * a + (1769 / 400 + 2 * dZ) * a ^ 2 with hP
    have key : (1 + 3 * a) * (16 - 15 * a ^ 2) * (5 * (1 + 5 * a + 6 * a ^ 2) * (1 + 4 * a)) /
        (16 * (1 - a) * ((5 + 37 * a + 60 * a ^ 2) * (1 + 2 * a) * (1 - dZ * a ^ 2) ^ 2)) =
        (P * Dr + a ^ 3 * Q) / Dr := by
      rw [div_eq_div_iff hD1 hDr, hQ, hDrdef, hP]
      ring
    rw [key, add_div, mul_div_cancel_right₀ P hDr, mul_div_assoc]
    ring
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  · filter_upwards [e1, e7, e10, e13] with a h1 h7 h10 h13
    have h10' : 3 + a ≠ 0 := by rwa [add_comm]
    simp only [Fmu]
    field_simp
    ring
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  · filter_upwards [e2, e3, e4, e5, e6, e10, e11, e12] with a h2 h3 h4 h5 h6 h10 h11 h12
    have hq : FE a / FB a * (1 - dZ * a ^ 2) ^ 2 =
        (5 + 37 * a + 60 * a ^ 2) * (1 + 2 * a) * (1 - dZ * a ^ 2) ^ 2 /
          (5 * (1 + 5 * a + 6 * a ^ 2) * (1 + 4 * a)) := by
      simp only [FE, FB]; field_simp
    have h10' : 3 + a ≠ 0 := by rwa [add_comm]
    have hL : (1 + a / 3)⁻¹ = 3 / (3 + a) := by field_simp
    have hM : 5 * (1 + 5 * a + 6 * a ^ 2) * (1 + 4 * a) * (3 + a) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h3) h10'
    have hDr : 45 * (a + 3) * (3 * a + 1) * (4 * a + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h10) h11) h12
    rw [hq, hL, div_mul_div_comm]
    set Q := 1620*a^3*dZ^2 + 999*a^2*dZ^2 + 1080*a^2*dZ + 1524*a^2 + 135*a*dZ^2 +
      630*a*dZ + 5425*a - 18*dZ + 2125 with hQ
    set Dr := 45 * (a + 3) * (3 * a + 1) * (4 * a + 1) with hDrdef
    set P := 1 + a / 15 - (127 / 45 + 2 * dZ) * a ^ 2 with hP
    have key : (5 + 37 * a + 60 * a ^ 2) * (1 + 2 * a) * (1 - dZ * a ^ 2) ^ 2 * 3 /
        (5 * (1 + 5 * a + 6 * a ^ 2) * (1 + 4 * a) * (3 + a)) = (P * Dr + a ^ 3 * Q) / Dr := by
      rw [div_eq_div_iff hM hDr, hQ, hDrdef, hP]
      ring
    rw [key, add_div, mul_div_cancel_right₀ P hDr, mul_div_assoc]
    ring

/-! ## Thm. 8.7: the azimuthal torsional normalization -/

/-- The quarter-orbit Jacobi factor `Υ(x) = x/sin x` at the quarter turn is `π/2`, and the Wallis
product `∏ 4n²/(4n² - 1)` converges to the same value. -/
theorem quarter_orbit_jacobi :
    (Real.pi / 2) / Real.sin (Real.pi / 2) = Real.pi / 2 ∧
      Tendsto (fun k => ∏ i ∈ range k, 4 * ((i : ℝ) + 1) ^ 2 / (4 * ((i : ℝ) + 1) ^ 2 - 1))
        atTop (𝓝 ((Real.pi / 2) / Real.sin (Real.pi / 2))) := by
  have hs : (Real.pi / 2) / Real.sin (Real.pi / 2) = Real.pi / 2 := by
    rw [Real.sin_pi_div_two, div_one]
  refine ⟨hs, ?_⟩
  rw [hs]
  convert Real.tendsto_prod_pi_div_two using 1
  funext k
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (0 : ℝ) < 2 * i + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * i + 3 := by positivity
  have h3 : (4 * ((i : ℝ) + 1) ^ 2 - 1) = (2 * i + 1) * (2 * i + 3) := by ring
  rw [h3]
  field_simp
  ring

/-- Thm. 8.7: on the rank-two transverse fibre `P_T = I - kkᵀ`, the ordinary trace of the
per-direction quarter-turn factor gives `K_μ = tr((π/2) P_T) = π`, while the normalized trace
would give `π/2`; with the volumetric factor `α³` this is `μ⁽⁰⁾ = π α³`. -/
theorem torsional_normalization (k : Fin 3 → ℝ) (hk : k ⬝ᵥ k = 1) (α : ℝ) :
    let P : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec k k
    ((Real.pi / 2) • P).trace = Real.pi ∧ (P.trace)⁻¹ * ((Real.pi / 2) • P).trace = Real.pi / 2 ∧
      ((Real.pi / 2) • P).trace * α ^ 3 = Real.pi * α ^ 3 := by
  intro P
  have htr : P.trace = 2 := (transverse_projector k hk).2.1
  have h : ((Real.pi / 2) • P).trace = Real.pi := by
    rw [trace_smul, htr, smul_eq_mul]; ring
  refine ⟨h, ?_, by rw [h]⟩
  rw [h, htr]; ring

/-! ## Cor. 8.30: rank-one dependence of the Maxwell multiplet -/

/-- Cor. 8.30: the tuple `(μ, c, ε, Z, Y, K_e)` is a fixed function of the two masters `(μ, Z)`;
on the homogeneous domain, where both masters are functions of `α`, the tuple lies on the
one-dimensional curve `α ↦ Φ(μ(α), Z(α))`. -/
theorem rank_one_constitutive (μ Z : ℝ → ℝ) :
    let Φ : ℝ × ℝ → Fin 6 → ℝ := fun p =>
      ![p.1, p.2 / p.1, p.1 / p.2 ^ 2, p.2, p.2⁻¹, p.2 ^ 2 / (4 * Real.pi * p.1)]
    let T : ℝ → Fin 6 → ℝ := fun α =>
      ![μ α, Z α / μ α, μ α / Z α ^ 2, Z α, (Z α)⁻¹, Z α ^ 2 / (4 * Real.pi * μ α)]
    (∀ α, T α = Φ (μ α, Z α)) ∧
      (∀ α β, μ α = μ β → Z α = Z β → T α = T β) ∧
        Set.range T = Set.range (Φ ∘ fun α => (μ α, Z α)) := by
  intro Φ T
  have h : ∀ α, T α = Φ (μ α, Z α) := fun α => rfl
  refine ⟨h, fun α β h1 h2 => by rw [h, h, h1, h2], ?_⟩
  rfl

/-! ## Cor. 11.8: the determinant–energy diagnostic -/

/-- Cor. 11.8: in the bulk action-cell chart `ħ = L²/c⁴`, the zero-point energy of the on-cone
mode at `|k| = 1/L` is `E₀ = L/(2c³)`, the one-orbit energy at `ω_* = c/ℓ_ap`, `ℓ_ap = L/c²`, is
`2c²E₀`, and the ratio to the determinant coordinate `Y₀¹⁰ L` is `(2c³Y₀¹⁰)⁻¹`. -/
theorem determinant_energy (ħ c L Y0 : ℝ) (hc : 0 < c) (hL : 0 < L) (hY : 0 < Y0)
    (hħ : ħ = L ^ 2 / c ^ 4) :
    ħ * (c / L) / 2 = L / (2 * c ^ 3) ∧ ħ * (c / (L / c ^ 2)) = 2 * c ^ 2 * (ħ * (c / L) / 2) ∧
      ħ * (c / L) / 2 / (Y0 ^ 10 * L) = (2 * c ^ 3 * Y0 ^ 10)⁻¹ := by
  subst hħ
  refine ⟨?_, ?_, ?_⟩
  all_goals field_simp

/-- Cor. 11.8, primitive value: at `α_prim = (16πK_Z)⁻¹`, `c⁽⁰⁾ = K_Z/(π α⁴)`,
`Y₀⁽⁰⁾ = α/K_Z`, one has `2(c⁽⁰⁾)³(Y₀⁽⁰⁾)¹⁰ = 512/(πK_Z⁵)`, which lies in `(1.04403, 1.04405)`;
hence `Ξ_{det E} ∈ (0.9578, 0.9579)`. -/
theorem determinant_energy_primitive (KZ : ℝ) (hKZ : 0 < KZ) (hsq : KZ ^ 2 = 12 * Real.pi / 5) :
    let α := 1 / (16 * Real.pi * KZ)
    let c0 := KZ / (Real.pi * α ^ 4)
    let Y0 := α / KZ
    2 * c0 ^ 3 * Y0 ^ 10 = 512 / (Real.pi * KZ ^ 5) ∧
      1.04403 < 2 * c0 ^ 3 * Y0 ^ 10 ∧ 2 * c0 ^ 3 * Y0 ^ 10 < 1.04405 ∧
      0.9578 < (2 * c0 ^ 3 * Y0 ^ 10)⁻¹ ∧ (2 * c0 ^ 3 * Y0 ^ 10)⁻¹ < 0.9579 := by
  intro α c0 Y0
  have hpi := Real.pi_pos
  have hx : 2 * c0 ^ 3 * Y0 ^ 10 = 512 / (Real.pi * KZ ^ 5) := by
    simp only [c0, Y0, α]; field_simp; ring
  set x := 512 / (Real.pi * KZ ^ 5) with hxdef
  have hxpos : 0 < x := by positivity
  have hx2 : x ^ 2 = 262144 * 3125 / (248832 * Real.pi ^ 7) := by
    have h10 : KZ ^ 10 = (12 * Real.pi / 5) ^ 5 := by rw [← hsq]; ring
    rw [hxdef, div_pow, mul_pow, show (KZ ^ 5) ^ 2 = KZ ^ 10 by ring, h10]
    field_simp; ring
  have p1 : (3.141592 : ℝ) ^ 7 < Real.pi ^ 7 :=
    pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 7 < (3.141593 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num)
  have hp7 : 0 < Real.pi ^ 7 := by positivity
  have lo : (1.04403 : ℝ) ^ 2 < x ^ 2 := by
    rw [hx2, lt_div_iff₀ (by positivity)]
    nlinarith
  have hi : x ^ 2 < (1.04405 : ℝ) ^ 2 := by
    rw [hx2, div_lt_iff₀ (by positivity)]
    nlinarith
  have lo' : 1.04403 < x := by nlinarith
  have hi' : x < 1.04405 := by nlinarith
  rw [hx]
  refine ⟨rfl, lo', hi', ?_, ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) hxpos]; linarith
  · rw [inv_lt_comm₀ hxpos (by norm_num)]; linarith

/-! ## Thm. 11.11: the complete linear universal-constant closure -/

/-- Thm. 11.11: with `Z = μc`, `ε = μ/Z²`, `K_e = Z²/(4πμ)`, `N_C = 12π/5`, the gravitational
coefficient `𝒢⋆ = 𝒟_G N_C ε` equals `𝒟_G (3/5) K_e⁻¹`, and the raw stiffness
`ζ = c³/(16π𝒢⋆)` of Thm. 10.2 is `μc⁵/(16π N_C 𝒟_G)`. -/
theorem universal_closure (μ c DG : ℝ) (hμ : 0 < μ) (hc : 0 < c) (hD : 0 < DG) :
    let NC := 12 * Real.pi / 5
    let Z := μ * c
    let ε := μ / Z ^ 2
    let Ke := Z ^ 2 / (4 * Real.pi * μ)
    let G := DG * NC * ε
    G = DG * (3 / 5) * Ke⁻¹ ∧ c ^ 3 / (16 * Real.pi * G) = μ * c ^ 5 / (16 * Real.pi * NC * DG) ∧
      0 < G := by
  intro NC Z ε Ke G
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · simp only [G, NC, ε, Ke, Z]; field_simp; norm_num
  · simp only [G, NC, ε, Z]; field_simp
  · simp only [G, NC, ε, Z]; positivity

end QEG.PaperIII
