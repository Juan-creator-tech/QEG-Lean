module

public import Mathlib

/-!
# Paper V, Supplemental Material: second block

* Local susceptibility version: `susceptibility_reversion`, `susceptibility_residual`.
* Compact block of the cube, harmonic frequencies: `octLap_apply`, `octLap_const`,
  `octLap_odd`, `octLap_even`.
* Energy density at the onset of saturation: `saturation_onset`.
* Spectral weight of the carrier Green function: `green_weight`.
* Static mode of the charged susceptibility: `staticP_deriv`, `staticP_second`,
  `chi_series`, `chi_zero_integral`, `chi_minus_zero` (`χ₋(0) = 1/3`).
* Least-cardinality block (ii): `haar1_orth`, `haar3_orth`.
* Convexity of the full trace–shear potential: `norm_sq_comb`, `srcQ_comb`,
  `fullV_strictConvex`.
* Exact spectral and symmetry properties of the block map: `feshbach_isospectral`,
  `feshbach_symmetric`.
* Masslessness of the isotropic shear term: `shear_mass_zero`.
-/

@[expose] public section

open Real Filter Topology MeasureTheory Set

namespace QEG.PaperV

/-- **Local susceptibility** (coefficient matching): `χ₁ = K⁻¹`, `χ₃ = −Λ K⁻⁴`. -/
theorem susceptibility_reversion {K Λ a b : ℝ} (hK : K ≠ 0)
    (h1 : K * a - 1 = 0) (h3 : K * b + Λ * a ^ 3 = 0) :
    a = K⁻¹ ∧ b = -Λ * K⁻¹ ^ 4 := by
  have ha : a = K⁻¹ := by field_simp; linarith
  refine ⟨ha, ?_⟩
  rw [ha] at h3
  field_simp at h3 ⊢
  linarith

/-- The reverted series solves `J = K s + Λ s³` up to an explicit `J⁵` remainder. -/
theorem susceptibility_residual {K Λ J : ℝ} (hK : K ≠ 0) :
    let s := K⁻¹ * J - Λ * K⁻¹ ^ 4 * J ^ 3
    K * s + Λ * s ^ 3 - J
      = J ^ 5 * (-3 * Λ ^ 2 / K ^ 6 + 3 * Λ ^ 3 * J ^ 2 / K ^ 9 - Λ ^ 4 * J ^ 4 / K ^ 12) := by
  intro s; simp only [s]; field_simp; ring

/-- Opposite faces of the cube. -/
def oppF : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
def octLap (i j : Fin 6) : ℝ := if i = j then 4 else if oppF i = j then 0 else -1

lemma octLap_apply (v : Fin 6 → ℝ) (i : Fin 6) :
    ∑ j, octLap i j * v j = 5 * v i + v (oppF i) - ∑ j, v j := by
  fin_cases i <;> simp [octLap, oppF, Fin.sum_univ_succ] <;> ring

/-- **Compact block of the cube**: the octahedral face Laplacian kills constants. -/
theorem octLap_const : ∀ i, ∑ j, octLap i j * (1 : ℝ) = 0 := by
  intro i; have := octLap_apply (fun _ => 1) i; simp at this ⊢; linarith [this]

/-- Eigenvalue `4` on the three face-odd modes. -/
theorem octLap_odd (v : Fin 6 → ℝ) (hv : ∀ i, v (oppF i) = - v i) :
    ∀ i, ∑ j, octLap i j * v j = 4 * v i := by
  have hs : ∑ j, v j = 0 := by
    have h0 := hv 0; have h2 := hv 2; have h4 := hv 4
    simp [oppF] at h0 h2 h4; simp [Fin.sum_univ_succ]; linarith
  intro i; rw [octLap_apply, hv, hs]; ring

/-- and eigenvalue `6` on the two face-even zero-sum modes: harmonic frequencies `(2,2,2,√6,√6)`. -/
theorem octLap_even (v : Fin 6 → ℝ) (hv : ∀ i, v (oppF i) = v i) (hs : ∑ j, v j = 0) :
    ∀ i, ∑ j, octLap i j * v j = 6 * v i := by
  intro i; rw [octLap_apply, hv, hs]; ring

/-- **Energy density at the onset of saturation**: `C_sat = 1`, total `2`, and the force balance at half the quadratic energy. -/
theorem saturation_onset {a lam ρ : ℝ} (ha : 0 < a) (hl : 0 < lam) :
    let x2 := 2 * a / lam
    ρ * lam / 4 * x2 ^ 2 = ρ * a / 2 * x2 ∧ ρ * lam / 4 * x2 ^ 2 = 1 * (ρ * a ^ 2 / lam) ∧
    ρ * lam / 4 * x2 ^ 2 + ρ * a / 2 * x2 = 2 * (ρ * a ^ 2 / lam) ∧
    lam / 4 * (a / lam) ^ 2 = 1 / 2 * (a / 2 * (a / lam)) := by
  intro x2; simp only [x2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Spectral weight of the carrier Green function**: `Im G_k⁺(r) = sin(kr)/(4πr) → k N_Δ`. -/
theorem green_weight {k : ℝ} (hk : k ≠ 0) :
    (∀ r : ℝ, (Complex.exp (Complex.I * k * r) / (4 * π * r)).im = sin (k * r) / (4 * π * r)) ∧
    Tendsto (fun r : ℝ => sin (k * r) / (4 * π * r)) (𝓝[≠] 0) (𝓝 (k * (1 / (4 * π)))) := by
  refine ⟨fun r => ?_, ?_⟩
  · have : Complex.I * k * r = ((k * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, show (4 * π * r : ℂ) = ((4 * π * r : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]
  · have hmap : Tendsto (fun r : ℝ => k * r) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun r : ℝ => k * r) (𝓝 0) (𝓝 (k * 0)) := tendsto_id.const_mul k
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_ne_zero hk hr
    have h := (tendsto_sin_div_nhdsNE_zero.comp hmap).const_mul (k * (1 / (4 * π)))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp]
    have hr' : (r : ℝ) ≠ 0 := hr
    field_simp


/-- Static Matsubara mode of a complex scalar, `P₀ = T (m² − μ²)^{3/2} / (6π)`. -/
noncomputable def staticP (T m μ : ℝ) : ℝ := T * ((m ^ 2 - μ ^ 2) * √(m ^ 2 - μ ^ 2)) / (6 * π)
noncomputable def staticP' (T m μ : ℝ) : ℝ := -(T * μ * √(m ^ 2 - μ ^ 2)) / (2 * π)

/-- First derivative of the static Matsubara mode. -/
theorem staticP_deriv {T m μ : ℝ} (h : μ ^ 2 < m ^ 2) :
    HasDerivAt (staticP T m) (staticP' T m μ) μ := by
  have hu : HasDerivAt (fun μ => m ^ 2 - μ ^ 2) (-(2 * μ)) μ := by
    simpa using (hasDerivAt_pow 2 μ).const_sub (m ^ 2)
  have hpos : 0 < m ^ 2 - μ ^ 2 := by linarith
  have hs := hu.sqrt hpos.ne'
  have hp := ((hu.mul hs).const_mul T).div_const (6 * π)
  unfold staticP staticP'
  convert hp using 1
  have hsq : √(m ^ 2 - μ ^ 2) ^ 2 = m ^ 2 - μ ^ 2 := sq_sqrt hpos.le
  have hs0 : √(m ^ 2 - μ ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  generalize √(m ^ 2 - μ ^ 2) = s at hsq hs0 ⊢
  rw [← hsq]
  field_simp
  ring

/-- **Static mode of the charged susceptibility**: `∂²_μ P₀(0) = −Tm/(2π) = −2 N_Δ y T²`. -/
theorem staticP_second {T m : ℝ} (hm : 0 < m) :
    HasDerivAt (staticP' T m) (-(T * m) / (2 * π)) 0 := by
  have hu : HasDerivAt (fun μ => m ^ 2 - μ ^ 2) (-(2 * 0)) 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).const_sub (m ^ 2)
  have hpos : (0:ℝ) < m ^ 2 - 0 ^ 2 := by simp; positivity
  have hs := hu.sqrt hpos.ne'
  have hp := ((((hasDerivAt_id (0:ℝ)).const_mul T).mul hs).neg).div_const (2 * π)
  unfold staticP'
  convert hp using 1
  · funext μ; simp
  · simp [sqrt_sq hm.le]

/-- `∫₀^∞ x² e^{−ax} dx = 2/a³`. -/
theorem moment_two (a : ℝ) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(a * x)) = 2 / a ^ 3 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) (b := a) one_pos
    (by norm_num) ha
  have hcongr : ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(a * x)) =
      ∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * exp (-a * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [rpow_one, neg_mul]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hcongr, h]
  have hG : Gamma ((2 + 1) / 1) = 2 := by
    rw [show ((2 : ℝ) + 1) / 1 = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG, show (-(2 + 1) / 1 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, rpow_intCast]
  rw [zpow_neg, zpow_ofNat]
  field_simp

theorem moment_two_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ 2 * exp (-(a * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := a) (by norm_num)
    one_pos ha
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [rpow_one, neg_mul]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]

/-- `x² eˣ/(eˣ − 1)² = Σₙ n x² e^{−nx}`. -/
theorem chi_series (x : ℝ) (hx : 0 < x) :
    ∑' n : ℕ, (n : ℝ) * (x ^ 2 * exp (-((n : ℝ) * x))) = x ^ 2 * exp x / (exp x - 1) ^ 2 := by
  have hr : ‖exp (-x)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ n : ℕ, (n : ℝ) * (x ^ 2 * exp (-((n : ℝ) * x)))
      = x ^ 2 * ((n : ℝ) * exp (-x) ^ n) := by
    intro n; rw [← exp_natCast_mul]; ring_nf
  simp only [hterm]
  rw [tsum_mul_left, (hasSum_coe_mul_geometric_of_norm_lt_one hr).tsum_eq]
  have hex : exp x - 1 ≠ 0 := by have := add_one_lt_exp hx.ne'; linarith
  have hE : exp x ≠ 0 := (exp_pos x).ne'
  rw [exp_neg]
  field_simp

/-- `∫₀^∞ x² eˣ/(eˣ − 1)² dx = π²/3`. -/
theorem chi_zero_integral :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * exp x / (exp x - 1) ^ 2 = π ^ 2 / 3 := by
  let F : ℕ → ℝ → ℝ := fun n x => (n : ℝ) * (x ^ 2 * exp (-((n : ℝ) * x)))
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · exact (moment_two_integrable _ (by exact_mod_cast hn)).const_mul _
  have hval : ∀ n, ∫ x in Ioi (0 : ℝ), F n x = 2 * (1 / (n : ℝ) ^ 2) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [F]; rw [integral_const_mul, moment_two _ hn']; field_simp
  have hnorm : ∀ n, ∫ x in Ioi (0 : ℝ), ‖F n x‖ = 2 * (1 / (n : ℝ) ^ 2) := by
    intro n; rw [← hval n]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have : 0 ≤ F n x := by
      simp only [F]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (exp_pos _).le)
    exact Real.norm_of_nonneg this
  have hsum : HasSum (fun n : ℕ => 2 * (1 / (n : ℝ) ^ 2)) (2 * (π ^ 2 / 6)) :=
    hasSum_zeta_two.mul_left 2
  have hS : Summable fun n => ∫ x in Ioi (0 : ℝ), ‖F n x‖ := by
    simp only [hnorm]; exact hsum.summable
  have hmain := hasSum_integral_of_summable_integral_norm hint hS
  simp only [hval] at hmain
  have heq : ∫ x in Ioi (0 : ℝ), (∑' n, F n x) = ∫ x in Ioi (0 : ℝ), x ^ 2 * exp x / (exp x - 1) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => chi_series x hx
  rw [← heq, hmain.unique hsum]
  ring

/-- `χ₋(0) = 1/3`. -/
theorem chi_minus_zero :
    1 / π ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * exp x / (exp x - 1) ^ 2 = 1 / 3 := by
  rw [chi_zero_integral]; have := pi_pos.ne'; field_simp

section Haar
open Matrix
open scoped Kronecker
noncomputable def haar1 : Matrix (Fin 2) (Fin 2) ℝ := (1 / √2) • !![1, 1; 1, -1]

/-- The one-axis Haar map is orthogonal with determinant `−1`. -/
theorem haar1_orth : haar1 * haar1ᵀ = 1 ∧ haar1.det = -1 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h2' : √2 ≠ 0 := by positivity
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [haar1, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith [h2]
  · simp [haar1, Matrix.det_fin_two]; field_simp; linarith [h2]

/-- **Least-cardinality block** (ii): the eight-cell Haar map is orthogonal and `|det| = 1`. -/
theorem haar3_orth :
    let H := haar1 ⊗ₖ haar1 ⊗ₖ haar1
    H * Hᵀ = 1 ∧ |H.det| = 1 := by
  intro H
  obtain ⟨ho, hd⟩ := haar1_orth
  constructor
  · show (haar1 ⊗ₖ haar1 ⊗ₖ haar1) * (haar1 ⊗ₖ haar1 ⊗ₖ haar1)ᵀ = 1
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ho,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  · simp only [H, Matrix.det_kronecker, hd]; norm_num
end Haar

section FullPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact convex-combination identity for the squared norm. -/
lemma norm_sq_comb (u v : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, real_inner_comm u v]
  ring

/-- The trace–shear source form `q = I₁² + κ_V I₂`. -/
noncomputable def srcQ (κ : ℝ) (p : ℝ × E) : ℝ := p.1 ^ 2 + κ * ‖p.2‖ ^ 2

/-- The source form satisfies `q(sx + ty) = s q(x) + t q(y) − st q(x − y)`. -/
lemma srcQ_comb (κ : ℝ) (x y : ℝ × E) {a b : ℝ} (hab : a + b = 1) :
    srcQ κ (a • x + b • y) = a * srcQ κ x + b * srcQ κ y - a * b * srcQ κ (x - y) := by
  have hb : b = 1 - a := by linarith
  simp only [srcQ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, norm_sq_comb x.2 y.2 hab]
  subst hb; ring

omit [InnerProductSpace ℝ E] in
lemma srcQ_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (p : ℝ × E) : 0 ≤ srcQ κ p := by
  unfold srcQ; positivity

omit [InnerProductSpace ℝ E] in
lemma srcQ_pos {κ : ℝ} (hκ : 0 < κ) {p : ℝ × E} (hp : p ≠ 0) : 0 < srcQ κ p := by
  unfold srcQ
  rcases eq_or_ne p.1 0 with h1 | h1
  · have h2 : p.2 ≠ 0 := by
      intro h2; exact hp (Prod.ext h1 h2)
    have : 0 < ‖p.2‖ := norm_pos_iff.mpr h2
    positivity
  · have : 0 < p.1 ^ 2 := by positivity
    have : 0 ≤ κ * ‖p.2‖ ^ 2 := by positivity
    linarith

/-- The full trace–shear potential. -/
noncomputable def fullV (ρ a b lam κ : ℝ) (p : ℝ × E) : ℝ :=
  ρ * (a / 2 * p.1 ^ 2 + b / 2 * ‖p.2‖ ^ 2 + lam / 4 * srcQ κ p ^ 2)

/-- **Convexity of the full trace–shear potential**: strictly convex for `a, b ≥ 0`, `λ, κ_V > 0`. -/
theorem fullV_strictConvex {ρ a b lam κ : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < lam) (hκ : 0 < κ) :
    StrictConvexOn ℝ Set.univ (fullV (E := E) ρ a b lam κ) := by
  refine ⟨convex_univ, fun x _ y _ hxy s t hs ht hst => ?_⟩
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hq := srcQ_comb κ x y hst
  have hpos := srcQ_pos hκ hxy'
  have hqx := srcQ_nonneg hκ.le x
  have hqy := srcQ_nonneg hκ.le y
  have hqm := srcQ_nonneg hκ.le (s • x + t • y)
  -- strict inequality for the source form
  have hlt : srcQ κ (s • x + t • y) < s * srcQ κ x + t * srcQ κ y := by
    rw [hq]; have := mul_pos (mul_pos hs ht) hpos; linarith
  have hsq : srcQ κ (s • x + t • y) ^ 2 < s * srcQ κ x ^ 2 + t * srcQ κ y ^ 2 := by
    have h1 : srcQ κ (s • x + t • y) ^ 2 < (s * srcQ κ x + t * srcQ κ y) ^ 2 := by
      exact pow_lt_pow_left₀ hlt hqm two_ne_zero
    have h2 : (s * srcQ κ x + t * srcQ κ y) ^ 2 ≤ s * srcQ κ x ^ 2 + t * srcQ κ y ^ 2 := by
      have ht' : t = 1 - s := by linarith
      subst ht'; nlinarith [sq_nonneg (srcQ κ x - srcQ κ y), mul_pos hs ht]
    linarith
  -- convexity of the quadratic part
  have hquad1 : (s * x.1 + t * y.1) ^ 2 ≤ s * x.1 ^ 2 + t * y.1 ^ 2 := by
    have ht' : t = 1 - s := by linarith
    subst ht'; nlinarith [sq_nonneg (x.1 - y.1), mul_pos hs ht]
  have hquad2 : ‖s • x.2 + t • y.2‖ ^ 2 ≤ s * ‖x.2‖ ^ 2 + t * ‖y.2‖ ^ 2 := by
    rw [norm_sq_comb x.2 y.2 hst]; have := mul_nonneg (mul_nonneg hs.le ht.le) (sq_nonneg ‖x.2 - y.2‖)
    linarith
  simp only [fullV, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e1 := mul_le_mul_of_nonneg_left hquad1 (by positivity : 0 ≤ a / 2)
  have e2 := mul_le_mul_of_nonneg_left hquad2 (by positivity : 0 ≤ b / 2)
  have e3 := mul_lt_mul_of_pos_left hsq (by positivity : 0 < lam / 4)
  have key : a / 2 * (s * x.1 + t * y.1) ^ 2 + b / 2 * ‖s • x.2 + t • y.2‖ ^ 2
      + lam / 4 * srcQ κ (s • x + t • y) ^ 2
      < s * (a / 2 * x.1 ^ 2 + b / 2 * ‖x.2‖ ^ 2 + lam / 4 * srcQ κ x ^ 2)
        + t * (a / 2 * y.1 ^ 2 + b / 2 * ‖y.2‖ ^ 2 + lam / 4 * srcQ κ y ^ 2) := by
    nlinarith [e1, e2, e3]
  have := mul_lt_mul_of_pos_left key hρ
  have hs2 : s • x + t • y = (s * x.1 + t * y.1, s • x.2 + t • y.2) := by
    ext <;> simp
  rw [hs2] at this ⊢
  nlinarith [this]

end FullPotential

section Feshbach
open Matrix
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Feshbach–Schur isospectrality**: `det M = det D · det(A − B D⁻¹ C)`. -/
theorem feshbach_isospectral (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hD : IsUnit D.det) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det ∧
    ((fromBlocks A B C D).det = 0 ↔ (A - B * D⁻¹ * C).det = 0) := by
  have : Invertible D := D.invertibleOfIsUnitDet hD
  have h := det_fromBlocks₂₂ A B C D
  rw [invOf_eq_nonsing_inv] at h
  refine ⟨h, ?_⟩
  rw [h, mul_eq_zero]
  exact ⟨fun h' => h'.resolve_left hD.ne_zero, Or.inr⟩

omit [Fintype m] [DecidableEq m] in
/-- **Reality**: the Schur complement of a symmetric matrix is symmetric. -/
theorem feshbach_symmetric (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (hA : Aᵀ = A) (hD : Dᵀ = D) : (A - B * D⁻¹ * Bᵀ)ᵀ = A - B * D⁻¹ * Bᵀ := by
  rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    hD, hA, Matrix.mul_assoc]

end Feshbach

/-- **Masslessness of the isotropic shear term.** -/
theorem shear_mass_zero {S : Fin 3 → Fin 3 → ℝ} (hS : S ≠ 0) {m2 : ℝ}
    (h : m2 * (∑ i, ∑ j, S i j * S j i) / 2 = 0) (hsym : ∀ i j, S i j = S j i) : m2 = 0 := by
  have hpos : 0 < ∑ i, ∑ j, S i j * S j i := by
    have : ∑ i, ∑ j, S i j * S j i = ∑ i, ∑ j, S i j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]; ring
    rw [this]
    obtain ⟨i, j, hij⟩ : ∃ i j, S i j ≠ 0 := by
      by_contra hc; push Not at hc; exact hS (funext fun i => funext fun j => hc i j)
    have : 0 < ∑ j, S i j ^ 2 := by
      apply lt_of_lt_of_le (by positivity : 0 < S i j ^ 2)
      exact Finset.single_le_sum (f := fun j => S i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ∑ j, S i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have : m2 * (∑ i, ∑ j, S i j * S j i) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · linarith


end QEG.PaperV
