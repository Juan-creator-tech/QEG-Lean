module

public import Mathlib
public import QEG.PaperV.SupplementII

/-!
# Paper V, Supplemental Material: third block

* Pole conditions fix the cell quadratic coefficients: `flow_closed`, `flow_limit`,
  `pole_condition` (the dimensionful pole has the prescribed limit iff the initial coefficient
  takes the unique compensating value), `compensated_flow_bounds`
  (`μ_n = −γ Σ_{k ≥ n} 4^{n−k} f_k`, `−(4/3)γF ≤ μ_n < 0`).
* One-step trace–shear coupling map: `quartic_source_ray`, `schur_remainder`.
* Explicit first-block relative-form bound: `contractive_window`, `quarter_contraction`.
* Concrete QEG margin: `nu_margin`.
* Linearized one-step Jacobian: `engineering_factor`.
* Collapsed-dimensional covariance of the causal cell: `collapsed_covariance`.
* Coercivity of the full trace–shear potential: `fullV_coercive`.
* Uniform iteration and Einstein attraction (i), (v): `mass_growth`, `irrelevant_recursion`,
  `mixing_factor`.
-/

@[expose] public section

open Real Finset Filter Topology

namespace QEG.PaperV

/-- Closed form of the coefficient flow `μ_{n+1} = 4(μ_n + γ f_n)`. -/
theorem flow_closed (μ : ℕ → ℝ) (f : ℕ → ℝ) (γ : ℝ)
    (h : ∀ n, μ (n + 1) = 4 * (μ n + γ * f n)) (n : ℕ) :
    (4:ℝ)⁻¹ ^ n * μ n = μ 0 + γ * ∑ k ∈ range n, (4:ℝ)⁻¹ ^ k * f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, Finset.sum_range_succ, pow_succ]
    have : (4:ℝ)⁻¹ ^ n * (4:ℝ)⁻¹ * (4 * (μ n + γ * f n))
        = (4:ℝ)⁻¹ ^ n * μ n + γ * ((4:ℝ)⁻¹ ^ n * f n) := by
      field_simp
    rw [this, ih]; ring

/-- The rescaled flow `4⁻ⁿ μ_n` converges for bounded `f`. -/
theorem flow_limit (μ : ℕ → ℝ) (f : ℕ → ℝ) (γ F : ℝ)
    (h : ∀ n, μ (n + 1) = 4 * (μ n + γ * f n)) (hf : ∀ n, |f n| ≤ F) :
    Summable (fun k => (4:ℝ)⁻¹ ^ k * f k) ∧
    Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μ n) atTop
      (𝓝 (μ 0 + γ * ∑' k, (4:ℝ)⁻¹ ^ k * f k)) := by
  have hs : Summable (fun k => (4:ℝ)⁻¹ ^ k * f k) := by
    refine Summable.of_norm_bounded (g := fun k => F * (4:ℝ)⁻¹ ^ k)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left F) fun k => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (by norm_num : (0:ℝ) < 4),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hf k) (by positivity)
  refine ⟨hs, ?_⟩
  simp_rw [flow_closed μ f γ h]
  exact (hs.hasSum.tendsto_sum_nat.const_mul γ).const_add (μ 0)

/-- **Pole condition**: the dimensionful pole vanishes iff the initial coefficient takes the
unique compensating value. -/
theorem pole_condition (μ : ℕ → ℝ) (f : ℕ → ℝ) (γ F : ℝ)
    (h : ∀ n, μ (n + 1) = 4 * (μ n + γ * f n)) (hf : ∀ n, |f n| ≤ F) (target : ℝ) :
    Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μ n) atTop (𝓝 target) ↔
      μ 0 = target - γ * ∑' k, (4:ℝ)⁻¹ ^ k * f k := by
  obtain ⟨_, hl⟩ := flow_limit μ f γ F h hf
  constructor
  · intro ht; have := tendsto_nhds_unique hl ht; linarith
  · intro h0; convert hl using 2; rw [h0]; ring

/-- Along the compensated flow `μ_n = −γ Σ_{k ≥ n} 4^{n−k} f_k`, hence `−(4/3)γF < μ_n < 0`
for `0 < f_k ≤ F`, `γ > 0`. -/
theorem compensated_flow_bounds (μ : ℕ → ℝ) (f : ℕ → ℝ) (γ F : ℝ) (hγ : 0 < γ)
    (h : ∀ n, μ (n + 1) = 4 * (μ n + γ * f n)) (hf0 : ∀ n, 0 < f n) (hfF : ∀ n, f n ≤ F)
    (h0 : μ 0 = -(γ * ∑' k, (4:ℝ)⁻¹ ^ k * f k)) (n : ℕ) :
    μ n = -(γ * ∑' k, (4:ℝ)⁻¹ ^ k * f (k + n)) ∧
    -(4 / 3 * γ * F) ≤ μ n ∧ μ n < 0 := by
  have hfabs : ∀ n, |f n| ≤ F := fun n => by rw [abs_of_pos (hf0 n)]; exact hfF n
  have hs : ∀ m, Summable (fun k => (4:ℝ)⁻¹ ^ k * f (k + m)) := fun m =>
    (flow_limit (fun k => μ (k + m)) (fun k => f (k + m)) γ F
      (fun k => by simpa [add_right_comm] using h (k + m)) (fun k => hfabs _)).1
  -- formula by induction
  have key : ∀ n, μ n = -(γ * ∑' k, (4:ℝ)⁻¹ ^ k * f (k + n)) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [h, ih]
      have hsplit := (hs n).tsum_eq_zero_add
      simp only [pow_zero, one_mul, zero_add] at hsplit
      rw [hsplit]
      have : ∑' k, (4:ℝ)⁻¹ ^ (k + 1) * f (k + 1 + n) = (4:ℝ)⁻¹ * ∑' k, (4:ℝ)⁻¹ ^ k * f (k + (n + 1)) := by
        rw [← tsum_mul_left]; congr 1; funext k; rw [pow_succ]; ring_nf
      rw [this]; ring
  refine ⟨key n, ?_, ?_⟩
  · rw [key n]
    have hle : ∑' k, (4:ℝ)⁻¹ ^ k * f (k + n) ≤ ∑' k, F * (4:ℝ)⁻¹ ^ k :=
      (hs n).tsum_le_tsum (fun k => by nlinarith [hfF (k + n), pow_pos (by norm_num : (0:ℝ) < 4⁻¹) k])
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left F)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    have : F * (1 - (4:ℝ)⁻¹)⁻¹ = 4 / 3 * F := by norm_num; ring
    nlinarith
  · rw [key n]
    have hpos : 0 < ∑' k, (4:ℝ)⁻¹ ^ k * f (k + n) :=
      (hs n).tsum_pos (fun k => by have := hf0 (k + n); positivity) 0 (by simpa using hf0 n)
    nlinarith

/-- **Quarter contraction**: `η ≤ 1/5` gives `ρ₂ = max(1/4, η/(1−η)) = 1/4`. -/
theorem quarter_contraction {η : ℝ} (h : η ≤ 1 / 5) :
    max (1 / 4) (η / (1 - η)) = 1 / 4 := by
  apply max_eq_left
  rw [div_le_iff₀ (by linarith)]; linarith

/-- **Contractive window**: `η < 1/2` gives `η/(1−η) < 1`. -/
theorem contractive_window {η : ℝ} (h : η < 1 / 2) : η / (1 - η) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

/-- Window bound of the omitted Schur term, `Δ B² ≤ Δ B²/(1−B)`. -/
theorem schur_remainder {Δ B : ℝ} (hΔ : 0 ≤ Δ) (h0 : 0 ≤ B) (h1 : B < 1) :
    Δ * B ^ 2 ≤ Δ * (B ^ 2 / (1 - B)) := by
  apply mul_le_mul_of_nonneg_left _ hΔ
  rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg B]

/-- **Quartic source ray** `(u_ττ, u_τS, u_SS) = (9, 6κ_V, κ_V²) γ₄`. -/
theorem quartic_source_ray (lam κ τ s : ℝ) :
    lam / 4 * (3 * τ ^ 2 + κ * s ^ 2) ^ 2
      = 1 / 4 * (9 * lam * τ ^ 4 + 6 * κ * lam * τ ^ 2 * s ^ 2 + κ ^ 2 * lam * s ^ 4) := by ring

/-- **Concrete QEG margin**: `ν = 1/(2πc⁶) < 2.3·10⁻⁵²` at the SI value of `c`. -/
theorem nu_margin : 1 / (2 * π * (299792458 : ℝ) ^ 6) < 2.3e-52 := by
  have := pi_gt_d2
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [this]

section Coercive
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Coercivity of the full trace–shear potential**: every sublevel set is bounded. -/
theorem fullV_coercive {ρ a b lam κ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 ≤ b)
    (hl : 0 < lam) (hκ : 0 < κ) (M : ℝ) :
    ∃ C, ∀ p : ℝ × E, fullV ρ a b lam κ p ≤ M → ‖p‖ ≤ C := by
  refine ⟨max (1 + 2 * M / (ρ * a)) (1 + 4 * M / (ρ * lam * κ ^ 2)), fun p hp => ?_⟩
  have hq : κ * ‖p.2‖ ^ 2 ≤ srcQ κ p := by unfold srcQ; nlinarith [sq_nonneg p.1]
  have hq0 : 0 ≤ κ * ‖p.2‖ ^ 2 := by positivity
  have hq2 : κ ^ 2 * ‖p.2‖ ^ 4 ≤ srcQ κ p ^ 2 := by
    have := mul_le_mul hq hq hq0 (le_trans hq0 hq); nlinarith [this]
  unfold fullV at hp
  have hV1 : ρ * (a / 2 * p.1 ^ 2) ≤ M := by
    have : 0 ≤ ρ * (b / 2 * ‖p.2‖ ^ 2 + lam / 4 * srcQ κ p ^ 2) := by positivity
    nlinarith
  have hV2 : ρ * (lam / 4 * (κ ^ 2 * ‖p.2‖ ^ 4)) ≤ M := by
    have : 0 ≤ ρ * (a / 2 * p.1 ^ 2 + b / 2 * ‖p.2‖ ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ ρ * (lam / 4))
    nlinarith
  rw [Prod.norm_def, max_le_iff]
  constructor
  · apply le_max_of_le_left
    have h1 : p.1 ^ 2 ≤ 2 * M / (ρ * a) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs p.1, abs_nonneg p.1, sq_nonneg (|p.1| - 1)]
  · apply le_max_of_le_right
    have h2 : ‖p.2‖ ^ 4 ≤ 4 * M / (ρ * lam * κ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hn := norm_nonneg p.2
    nlinarith [sq_nonneg (‖p.2‖ ^ 2 - 1), sq_nonneg (‖p.2‖ - 1), mul_nonneg hn (sq_nonneg (‖p.2‖ - 1))]
end Coercive


/-- **Engineering factor** `2^{d+1−r(d−1)} = 2^{4−2r}`: `16, 4, 1, 1/4`, and `≤ 1/4` for `r ≥ 3`. -/
theorem engineering_factor (r : ℕ) :
    (2:ℝ) ^ ((3:ℤ) + 1 - r * (3 - 1)) = (2:ℝ) ^ (4 - 2 * (r:ℤ)) ∧
    ((2:ℝ) ^ (4 - 2 * (0:ℤ)) = 16 ∧ (2:ℝ) ^ (4 - 2 * (1:ℤ)) = 4 ∧
      (2:ℝ) ^ (4 - 2 * (2:ℤ)) = 1 ∧ (2:ℝ) ^ (4 - 2 * (3:ℤ)) = 1 / 4) ∧
    (3 ≤ r → (2:ℝ) ^ (4 - 2 * (r:ℤ)) ≤ 1 / 4) := by
  refine ⟨by congr 1; ring, by norm_num, fun hr => ?_⟩
  have : (4:ℤ) - 2 * r ≤ -2 := by omega
  calc (2:ℝ) ^ (4 - 2 * (r:ℤ)) ≤ (2:ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) this
    _ = 1 / 4 := by norm_num

/-- **Collapsed-dimensional covariance of the causal cell**: degrees `1, 2, 1` of `ℓ_UV, ħ, E_*`. -/
theorem collapsed_covariance {L c l : ℝ} (hc : c ≠ 0) :
    let ℓ := fun L : ℝ => L / c ^ 2
    let ħ := fun L : ℝ => L ^ 2 / c ^ 4
    let E := fun L : ℝ => ħ L * c / ℓ L
    ℓ (l * L) = l * ℓ L ∧ ħ (l * L) = l ^ 2 * ħ L ∧ E (l * L) = l * E L ∧ E L = L / c := by
  intro ℓ ħ E
  simp only [ℓ, ħ, E]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · rcases eq_or_ne L 0 with hL | hL
    · simp [hL]
    rcases eq_or_ne l 0 with hl | hl
    · simp [hl]
    field_simp
  · rcases eq_or_ne L 0 with hL | hL
    · simp [hL]
    field_simp

/-- **Uniform iteration** (i): the trace mass grows at least as `3ⁿ μ_{τ,0}`. -/
theorem mass_growth (μ : ℕ → ℝ) (h : ∀ n, 3 * μ n ≤ μ (n + 1)) (n : ℕ) :
    3 ^ n * μ 0 ≤ μ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith [h n]

/-- (v): irrelevant coordinates obey `‖r_n‖ ≤ 4⁻ⁿ‖r₀‖ + (4/3) C e`. -/
theorem irrelevant_recursion (r ε : ℕ → ℝ) (C e : ℝ) (hC : 0 ≤ C)
    (h : ∀ n, r (n + 1) ≤ r n / 4 + C * ε n) (hε : ∀ n, ε n ≤ e) (he : 0 ≤ e) (n : ℕ) :
    r n ≤ (4:ℝ)⁻¹ ^ n * r 0 + 4 / 3 * C * e := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    have := h n
    have hce : C * ε n ≤ C * e := mul_le_mul_of_nonneg_left (hε n) hC
    rw [pow_succ]
    have hCe : 0 ≤ C * e := mul_nonneg hC he
    nlinarith

/-- (v): with `B̂ ≤ 2B₀ ≤ 2/5`, `B̂²/(1−B̂) ≤ (20/3)B₀²`, whence the constant `80/9`. -/
theorem mixing_factor {B₀ : ℝ} (h0 : 0 ≤ B₀) (h : B₀ ≤ 1 / 5) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : B ≤ 2 * B₀) : B ^ 2 / (1 - B) ≤ 20 / 3 * B₀ ^ 2 ∧
      4 / 3 * (20 / 3 * B₀ ^ 2) = 80 / 9 * B₀ ^ 2 := by
  refine ⟨?_, by ring⟩
  have h1 : 3 / 5 ≤ 1 - B := by linarith
  rw [div_le_iff₀ (by linarith)]
  have : B ^ 2 ≤ 4 * B₀ ^ 2 := by nlinarith
  nlinarith [sq_nonneg B₀]

end QEG.PaperV
