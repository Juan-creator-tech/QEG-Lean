module

public import Mathlib
public import QEG.PaperV.Partials11
public import QEG.PaperVN.RelativeMixing

/-!
# Paper V: the fast sector in `L²` — vertex norm and window moments derived

The retained–fast mixing of Supp. Thm. `thm:qeguvrelativederivation` is realised on
`L²(P_r ⊗ P_f)`, with `P_r` the slow (retained) measure and `P_f` the fast vacuum:

* `Fnr`, `Fnr_bound`, `vbound`, `Fnr_vertex_bound`: the non-retained part of the cell quartic and
  its polynomial envelope `C_*²[|y|⁴ + (3/4)|u|²|y|² + (4/√8)|u||y|³]` (eq. `qeguvpolynomialbound`);
* `L2_triangle3`, `bessel`: Minkowski in `L²` for three terms and Bessel's inequality;
* `vertex_L2`: the weighted `L²` norm of an enveloped vertex on the fast vacuum, factorised into
  fast moments `m_k = ‖|y|^k‖` and weighted slow moments;
* `Wmix`, `vertex_operator`: the mixing matrix `W_{ij} = ⟨f_i, V(g_j ⊗ 1)⟩` between orthonormal
  slow and fast families obeys `|Wx| ≤ γC_*²(m₄/4 + 3m₂a₂/16 + m₃a₁/√8)|x|` (Cauchy–Schwarz on the
  fast vacuum);
* `window_moments`: a slow state whose collective potential stays below `N + 1/2` has
  `‖ψ|u|²‖ ≤ U₂(N)‖ψ‖`, `‖ψ|u|‖ ≤ U₂(N)^{1/2}‖ψ‖` (eq. `qeguvslowmoments`, state form);
* `master_flow_carrier_L2`: the RG closure at the carrier point with the vertex norm and the slow
  window moments derived; the fast chi-square moments remain cited.
-/

open Matrix Finset MeasureTheory

@[expose] public section


namespace QEG.PaperVN.FastSector

open QEG.PaperV.Partials

theorem weightC_apply (κ : ℝ) (v w : Fin 6 → ℝ) :
    v ⬝ᵥ (weightC κ *ᵥ w) = ∑ i, ![3, κ, κ, κ, κ, κ] i * v i * w i := by
  simp only [weightC, mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `0 ≤ vᵀCv ≤ 3|v|²` for `C = diag(3, κ_V I₅)`, `0 ≤ κ_V ≤ 3`. -/
theorem weightC_diag (κ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (v : Fin 6 → ℝ) :
    0 ≤ v ⬝ᵥ (weightC κ *ᵥ v) ∧ v ⬝ᵥ (weightC κ *ᵥ v) ≤ 3 * (v ⬝ᵥ v) := by
  rw [weightC_apply]
  simp [dotProduct, Fin.sum_univ_six]
  constructor
  · nlinarith [mul_nonneg h0 (mul_self_nonneg (v 1)), mul_nonneg h0 (mul_self_nonneg (v 2)),
      mul_nonneg h0 (mul_self_nonneg (v 3)), mul_nonneg h0 (mul_self_nonneg (v 4)),
      mul_nonneg h0 (mul_self_nonneg (v 5)), mul_self_nonneg (v 0)]
  · nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 4), sq_nonneg (v 5),
      mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (v 1)), mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (v 2)),
      mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (v 3)), mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (v 4)),
      mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (v 5))]

/-- Cauchy–Schwarz for the weight: `(vᵀCw)² ≤ (vᵀCv)(wᵀCw) ≤ 9|v|²|w|²`. -/
theorem weightC_cs (κ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (v w : Fin 6 → ℝ) :
    (v ⬝ᵥ (weightC κ *ᵥ w)) ^ 2 ≤ 9 * (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  have hc : ∀ i, 0 ≤ (![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i := by
    intro i; fin_cases i <;> simp [h0]
  have hcs : (∑ i, ![3, κ, κ, κ, κ, κ] i * v i * w i) ^ 2 ≤
      (∑ i, ![3, κ, κ, κ, κ, κ] i * v i ^ 2) * (∑ i, ![3, κ, κ, κ, κ, κ] i * w i ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (![3, κ, κ, κ, κ, κ] i) * v i)
      (fun i => Real.sqrt (![3, κ, κ, κ, κ, κ] i) * w i)
    convert this using 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      have := Real.mul_self_sqrt (hc i)
      rw [show √(![3, κ, κ, κ, κ, κ] i) * v i * (√(![3, κ, κ, κ, κ, κ] i) * w i) =
        (√(![3, κ, κ, κ, κ, κ] i) * √(![3, κ, κ, κ, κ, κ] i)) * v i * w i by ring, this]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hc i)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hc i)]
  have hv := (weightC_diag κ h0 h3 v).2
  have hw := (weightC_diag κ h0 h3 w).2
  have hv0 := (weightC_diag κ h0 h3 v).1
  have hw0 := (weightC_diag κ h0 h3 w).1
  rw [weightC_apply] at hv hw hv0 hw0 ⊢
  have e1 : ∑ i, ![3, κ, κ, κ, κ, κ] i * v i * v i = ∑ i, ![3, κ, κ, κ, κ, κ] i * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ![3, κ, κ, κ, κ, κ] i * w i * w i = ∑ i, ![3, κ, κ, κ, κ, κ] i * w i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at hv hv0; rw [e2] at hw hw0
  calc _ ≤ _ := hcs
    _ ≤ (3 * (v ⬝ᵥ v)) * (3 * (w ⬝ᵥ w)) := mul_le_mul hv hw hw0 (by nlinarith)
    _ = 9 * (v ⬝ᵥ v) * (w ⬝ᵥ w) := by ring

/-- The part of the cell quartic `Σ_c (ξ_cᵀCξ_c)²` not purely retained (`quartic_decomposition`
with `n = 8`): `Σ D_c² + (1/4)AΣD_c + (1/2)ΣB_c² + (4/√8)ΣB_cD_c`. -/
noncomputable def Fnr (κ : ℝ) (u : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 +
    1 / 4 * (u ⬝ᵥ (weightC κ *ᵥ u)) * ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) +
    1 / 2 * ∑ c, (u ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 +
    4 / √8 * ∑ c, (u ⬝ᵥ (weightC κ *ᵥ y c)) * (y c ⬝ᵥ (weightC κ *ᵥ y c))

/-- The fast radius squared `|y|² = Σ_c |y_c|²`. -/
def Ysq (y : Fin 8 → Fin 6 → ℝ) : ℝ := ∑ c, y c ⬝ᵥ y c

theorem dot_self_nonneg (v : Fin 6 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- **The polynomial bound on the fast vacuum** (Supp. eq. `qeguvpolynomialbound`):
`|F| ≤ C_*²[|y|⁴ + (3/4)|u|²|y|² + (4/√8)|u||y|³]` with `C_* = 3`. -/
theorem Fnr_bound (κ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (u : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    |Fnr κ u y| ≤ 9 * (Ysq y ^ 2 + 3 / 4 * (u ⬝ᵥ u) * Ysq y +
      4 / √8 * (√(u ⬝ᵥ u) * (Ysq y * √(Ysq y)))) := by
  set U := u ⬝ᵥ u
  have hU : 0 ≤ U := dot_self_nonneg u
  have hYc : ∀ c, 0 ≤ y c ⬝ᵥ y c := fun c => dot_self_nonneg _
  have hY : 0 ≤ Ysq y := Finset.sum_nonneg fun c _ => hYc c
  have hYle : ∀ c, y c ⬝ᵥ y c ≤ Ysq y := fun c =>
    Finset.single_le_sum (f := fun c => y c ⬝ᵥ y c) (fun c _ => hYc c) (Finset.mem_univ c)
  -- bounds on D_c, A, B_c
  have hD : ∀ c, 0 ≤ y c ⬝ᵥ (weightC κ *ᵥ y c) ∧ y c ⬝ᵥ (weightC κ *ᵥ y c) ≤ 3 * (y c ⬝ᵥ y c) :=
    fun c => weightC_diag κ h0 h3 (y c)
  have hA := weightC_diag κ h0 h3 u
  have hB : ∀ c, |u ⬝ᵥ (weightC κ *ᵥ y c)| ≤ 3 * (√U * √(y c ⬝ᵥ y c)) := by
    intro c
    have h := weightC_cs κ h0 h3 u (y c)
    have hr : 0 ≤ 3 * (√U * √(y c ⬝ᵥ y c)) := by positivity
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq hr]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, mul_pow, Real.sq_sqrt hU, Real.sq_sqrt (hYc c)]; linarith
  -- term 1
  have t1 : ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ≤ 9 * Ysq y ^ 2 := by
    calc ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ≤ ∑ c, 9 * (y c ⬝ᵥ y c) * Ysq y := by
          refine Finset.sum_le_sum fun c _ => ?_
          have := hD c
          nlinarith [hYle c, hYc c]
      _ = 9 * Ysq y ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold Ysq; ring
  have t1' : 0 ≤ ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  -- term 2
  have hSD : 0 ≤ ∑ c, y c ⬝ᵥ (weightC κ *ᵥ y c) ∧ ∑ c, y c ⬝ᵥ (weightC κ *ᵥ y c) ≤ 3 * Ysq y := by
    refine ⟨Finset.sum_nonneg fun c _ => (hD c).1, ?_⟩
    unfold Ysq; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => (hD c).2
  have t2 : 0 ≤ 1 / 4 * (u ⬝ᵥ (weightC κ *ᵥ u)) * ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ∧
      1 / 4 * (u ⬝ᵥ (weightC κ *ᵥ u)) * ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ≤ 9 / 4 * U * Ysq y := by
    constructor
    · have := hA.1; have := hSD.1; positivity
    · have := mul_le_mul hA.2 hSD.2 hSD.1 (by linarith [hA.1]); nlinarith
  -- term 3
  have t3 : 0 ≤ 1 / 2 * ∑ c, (u ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ∧
      1 / 2 * ∑ c, (u ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ≤ 9 / 2 * U * Ysq y := by
    constructor
    · have : 0 ≤ ∑ c, (u ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
      positivity
    · have : ∑ c, (u ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ≤ ∑ c, 9 * U * (y c ⬝ᵥ y c) :=
        Finset.sum_le_sum fun c _ => weightC_cs κ h0 h3 u (y c)
      rw [← Finset.mul_sum] at this
      unfold Ysq; nlinarith
  -- term 4
  have t4 : |∑ c, (u ⬝ᵥ (weightC κ *ᵥ y c)) * (y c ⬝ᵥ (weightC κ *ᵥ y c))| ≤
      9 * (√U * (Ysq y * √(Ysq y))) := by
    calc _ ≤ ∑ c, |(u ⬝ᵥ (weightC κ *ᵥ y c)) * (y c ⬝ᵥ (weightC κ *ᵥ y c))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, 3 * (√U * √(y c ⬝ᵥ y c)) * (3 * (y c ⬝ᵥ y c)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul, abs_of_nonneg (hD c).1]
          exact mul_le_mul (hB c) (hD c).2 (hD c).1 (by positivity)
      _ ≤ ∑ c, 9 * √U * √(Ysq y) * (y c ⬝ᵥ y c) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hs : √(y c ⬝ᵥ y c) ≤ √(Ysq y) := Real.sqrt_le_sqrt (hYle c)
          have := mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.sqrt_nonneg U) (hYc c))
          nlinarith
      _ = 9 * (√U * (Ysq y * √(Ysq y))) := by
          rw [← Finset.mul_sum]; unfold Ysq; ring
  have h8 : 0 < 4 / √8 := by positivity
  unfold Fnr
  have h4 := abs_le.mp t4
  have l4 := mul_le_mul_of_nonneg_left h4.1 h8.le
  have u4 := mul_le_mul_of_nonneg_left h4.2 h8.le
  have p1 : 0 ≤ Ysq y ^ 2 := sq_nonneg _
  have p2 : 0 ≤ U * Ysq y := mul_nonneg hU hY
  have p3 : 0 ≤ √U * (Ysq y * √(Ysq y)) := by positivity
  rw [abs_le]
  constructor
  · nlinarith [t2.1, t3.1]
  · nlinarith [t2.2, t3.2]


/-- Pointwise Cauchy–Schwarz with weights: `(a+b+c)² ≤ (M₁+M₂+M₃)(a²/M₁ + b²/M₂ + c²/M₃)`. -/
theorem sq_sum_le_weighted (a b c M₁ M₂ M₃ : ℝ) (h1 : 0 < M₁) (h2 : 0 < M₂) (h3 : 0 < M₃) :
    (a + b + c) ^ 2 ≤ (M₁ + M₂ + M₃) * (a ^ 2 / M₁ + b ^ 2 / M₂ + c ^ 2 / M₃) := by
  have key : (M₁ + M₂ + M₃) * (a ^ 2 / M₁ + b ^ 2 / M₂ + c ^ 2 / M₃) - (a + b + c) ^ 2 =
      (M₂ * a - M₁ * b) ^ 2 / (M₁ * M₂) + (M₃ * a - M₁ * c) ^ 2 / (M₁ * M₃) +
        (M₃ * b - M₂ * c) ^ 2 / (M₂ * M₃) := by
    field_simp; ring
  have : 0 ≤ (M₂ * a - M₁ * b) ^ 2 / (M₁ * M₂) + (M₃ * a - M₁ * c) ^ 2 / (M₁ * M₃) +
      (M₃ * b - M₂ * c) ^ 2 / (M₂ * M₃) := by positivity
  linarith

/-- **Minkowski in `L²` for three terms**: `√∫(f+g+h)² ≤ √∫f² + √∫g² + √∫h²`. -/
theorem L2_triangle3 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f g h : α → ℝ) (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hh : Integrable (fun x => h x ^ 2) μ) (hm : AEStronglyMeasurable (fun x => f x + g x + h x) μ) :
    √(∫ x, (f x + g x + h x) ^ 2 ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ) + √(∫ x, h x ^ 2 ∂μ) := by
  set N₁ := √(∫ x, f x ^ 2 ∂μ); set N₂ := √(∫ x, g x ^ 2 ∂μ); set N₃ := √(∫ x, h x ^ 2 ∂μ)
  have hN₁ : 0 ≤ N₁ := Real.sqrt_nonneg _
  have hN₂ : 0 ≤ N₂ := Real.sqrt_nonneg _
  have hN₃ : 0 ≤ N₃ := Real.sqrt_nonneg _
  have hI₁ : ∫ x, f x ^ 2 ∂μ = N₁ ^ 2 := (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)).symm
  have hI₂ : ∫ x, g x ^ 2 ∂μ = N₂ ^ 2 := (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)).symm
  have hI₃ : ∫ x, h x ^ 2 ∂μ = N₃ ^ 2 := (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)).symm
  -- for every ε > 0
  have hε : ∀ ε : ℝ, 0 < ε → ∫ x, (f x + g x + h x) ^ 2 ∂μ ≤ (N₁ + N₂ + N₃ + 3 * ε) * (N₁ + N₂ + N₃) := by
    intro ε hε
    have p1 : 0 < N₁ + ε := by linarith
    have p2 : 0 < N₂ + ε := by linarith
    have p3 : 0 < N₃ + ε := by linarith
    have hint : Integrable (fun x => ((N₁ + ε) + (N₂ + ε) + (N₃ + ε)) *
        (f x ^ 2 / (N₁ + ε) + g x ^ 2 / (N₂ + ε) + h x ^ 2 / (N₃ + ε))) μ :=
      (((hf.div_const _).add (hg.div_const _)).add (hh.div_const _)).const_mul _
    have hle : ∀ x, (f x + g x + h x) ^ 2 ≤ ((N₁ + ε) + (N₂ + ε) + (N₃ + ε)) *
        (f x ^ 2 / (N₁ + ε) + g x ^ 2 / (N₂ + ε) + h x ^ 2 / (N₃ + ε)) :=
      fun x => sq_sum_le_weighted _ _ _ _ _ _ p1 p2 p3
    have hint0 : Integrable (fun x => (f x + g x + h x) ^ 2) μ := by
      refine hint.mono' (hm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle x
    calc ∫ x, (f x + g x + h x) ^ 2 ∂μ
        ≤ ∫ x, ((N₁ + ε) + (N₂ + ε) + (N₃ + ε)) *
            (f x ^ 2 / (N₁ + ε) + g x ^ 2 / (N₂ + ε) + h x ^ 2 / (N₃ + ε)) ∂μ :=
          integral_mono hint0 hint hle
      _ = ((N₁ + ε) + (N₂ + ε) + (N₃ + ε)) *
            (N₁ ^ 2 / (N₁ + ε) + N₂ ^ 2 / (N₂ + ε) + N₃ ^ 2 / (N₃ + ε)) := by
          rw [integral_const_mul]
          have e : ∫ x, (f x ^ 2 / (N₁ + ε) + g x ^ 2 / (N₂ + ε) + h x ^ 2 / (N₃ + ε)) ∂μ =
              N₁ ^ 2 / (N₁ + ε) + N₂ ^ 2 / (N₂ + ε) + N₃ ^ 2 / (N₃ + ε) := by
            have i1 : Integrable (fun x => f x ^ 2 / (N₁ + ε)) μ := hf.div_const _
            have i2 : Integrable (fun x => g x ^ 2 / (N₂ + ε)) μ := hg.div_const _
            have i3 : Integrable (fun x => h x ^ 2 / (N₃ + ε)) μ := hh.div_const _
            have i12 : Integrable (fun x => f x ^ 2 / (N₁ + ε) + g x ^ 2 / (N₂ + ε)) μ := i1.add i2
            rw [integral_add i12 i3, integral_add i1 i2, integral_div, integral_div,
              integral_div, hI₁, hI₂, hI₃]
          rw [e]
      _ ≤ (N₁ + N₂ + N₃ + 3 * ε) * (N₁ + N₂ + N₃) := by
          have q1 : N₁ ^ 2 / (N₁ + ε) ≤ N₁ := by
            rw [div_le_iff₀ p1]; nlinarith
          have q2 : N₂ ^ 2 / (N₂ + ε) ≤ N₂ := by
            rw [div_le_iff₀ p2]; nlinarith
          have q3 : N₃ ^ 2 / (N₃ + ε) ≤ N₃ := by
            rw [div_le_iff₀ p3]; nlinarith
          have : (N₁ + ε) + (N₂ + ε) + (N₃ + ε) = N₁ + N₂ + N₃ + 3 * ε := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hS : 0 ≤ N₁ + N₂ + N₃ := by linarith
  have hlim : ∫ x, (f x + g x + h x) ^ 2 ∂μ ≤ (N₁ + N₂ + N₃) ^ 2 := by
    by_contra hc
    push Not at hc
    set d := ∫ x, (f x + g x + h x) ^ 2 ∂μ - (N₁ + N₂ + N₃) ^ 2
    have hd : 0 < d := by simp only [d]; linarith
    have hε' : 0 < d / (3 * (N₁ + N₂ + N₃) + 1) / 2 := by positivity
    have := hε _ hε'
    have : 3 * (d / (3 * (N₁ + N₂ + N₃) + 1) / 2) * (N₁ + N₂ + N₃) < d := by
      have hpos : 0 < 3 * (N₁ + N₂ + N₃) + 1 := by linarith
      rw [show 3 * (d / (3 * (N₁ + N₂ + N₃) + 1) / 2) * (N₁ + N₂ + N₃) =
        d * (3 * (N₁ + N₂ + N₃) / (3 * (N₁ + N₂ + N₃) + 1)) / 2 by ring]
      have : 3 * (N₁ + N₂ + N₃) / (3 * (N₁ + N₂ + N₃) + 1) ≤ 1 := by
        rw [div_le_one hpos]; linarith
      nlinarith
    nlinarith
  calc √(∫ x, (f x + g x + h x) ^ 2 ∂μ) ≤ √((N₁ + N₂ + N₃) ^ 2) := Real.sqrt_le_sqrt hlim
    _ = N₁ + N₂ + N₃ := Real.sqrt_sq hS


theorem sq3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

theorem Ysq_nonneg (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ Ysq y :=
  Finset.sum_nonneg fun c _ => dot_self_nonneg _

/-- The three terms of the polynomial bound on `(retained) × (fast)`. -/
noncomputable def term1 {Ω : Type*} (y : Ω → Fin 8 → Fin 6 → ℝ) (p : (Fin 6 → ℝ) × Ω) : ℝ :=
  Ysq (y p.2) ^ 2
noncomputable def term2 {Ω : Type*} (y : Ω → Fin 8 → Fin 6 → ℝ) (p : (Fin 6 → ℝ) × Ω) : ℝ :=
  3 / 4 * (p.1 ⬝ᵥ p.1) * Ysq (y p.2)
noncomputable def term3 {Ω : Type*} (y : Ω → Fin 8 → Fin 6 → ℝ) (p : (Fin 6 → ℝ) × Ω) : ℝ :=
  4 / √8 * (√(p.1 ⬝ᵥ p.1) * (Ysq (y p.2) * √(Ysq (y p.2))))

/-- The polynomial envelope `|y|⁴ + (3/4)|u|²|y|² + (4/√8)|u||y|³` of the retained–fast vertex. -/
noncomputable def vbound (u : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  Ysq y ^ 2 + 3 / 4 * (u ⬝ᵥ u) * Ysq y + 4 / √8 * (√(u ⬝ᵥ u) * (Ysq y * √(Ysq y)))

/-- The canonical cell vertex `(γ/4)F_nr` obeys the envelope with prefactor `γC_*²/4`. -/
theorem Fnr_vertex_bound (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) (u : Fin 6 → ℝ)
    (y : Fin 8 → Fin 6 → ℝ) : |γ / 4 * Fnr κ u y| ≤ γ / 4 * 9 * vbound u y := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / 4), mul_assoc]
  exact mul_le_mul_of_nonneg_left (Fnr_bound κ h0 h3 u y) (by positivity)

/-- **The vertex on the fast vacuum in `L²`** (Supp. Thm. `thm:qeguvrelativederivation`, moment
step), weighted by a slow density `w ≥ 0` (`w = |ψ_x|²` for a slow state `x`): with the fast
vacuum `P_f`, the non-retained part `F = (γ/4) F_nr` of the cell quartic has
`‖√w F‖_{L²(P_r ⊗ P_f)} ≤ γC_*²(√(∫w) m₄/4 + 3m₂a₂/16 + m₃a₁/√8)`, with the fast moments
`m_k = ‖|y|^k‖` and the weighted slow moments `a₂ = (∫w|u|⁴)^{1/2}`, `a₁ = (∫w|u|²)^{1/2}`. -/
theorem vertex_L2 {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure (Fin 6 → ℝ)) (Pf : Measure Ω)
    [IsFiniteMeasure Pr] [IsProbabilityMeasure Pf] (y : Ω → Fin 8 → Fin 6 → ℝ)
    (hy : Measurable y) (γ : ℝ) (hγ : 0 ≤ γ) (V : (Fin 6 → ℝ) × Ω → ℝ) (hVm : Measurable V)
    (hV : ∀ p, |V p| ≤ γ / 4 * 9 * vbound p.1 (y p.2))
    (w : (Fin 6 → ℝ) → ℝ) (hwm : Measurable w) (hw0 : ∀ u, 0 ≤ w u)
    (hW0 : Integrable w Pr)
    (hU1 : Integrable (fun u : Fin 6 → ℝ => w u * (u ⬝ᵥ u)) Pr)
    (hU2 : Integrable (fun u : Fin 6 → ℝ => w u * (u ⬝ᵥ u) ^ 2) Pr)
    (hY2 : Integrable (fun ω => Ysq (y ω) ^ 2) Pf) (hY3 : Integrable (fun ω => Ysq (y ω) ^ 3) Pf)
    (hY4 : Integrable (fun ω => Ysq (y ω) ^ 4) Pf) :
    Integrable (fun p => w p.1 * V p ^ 2) (Pr.prod Pf) ∧
    √(∫ p, w p.1 * V p ^ 2 ∂(Pr.prod Pf)) ≤
      γ * 9 * (√(∫ u, w u ∂Pr) * √(∫ ω, Ysq (y ω) ^ 4 ∂Pf) / 4 +
        3 * √(∫ ω, Ysq (y ω) ^ 2 ∂Pf) * √(∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr) / 16 +
        √(∫ ω, Ysq (y ω) ^ 3 ∂Pf) * √(∫ u, w u * (u ⬝ᵥ u) ∂Pr) / √8) := by
  set t1 : (Fin 6 → ℝ) × Ω → ℝ := fun p => √(w p.1) * term1 y p with ht1
  set t2 : (Fin 6 → ℝ) × Ω → ℝ := fun p => √(w p.1) * term2 y p with ht2
  set t3 : (Fin 6 → ℝ) × Ω → ℝ := fun p => √(w p.1) * term3 y p with ht3
  have hYm : Measurable fun p : (Fin 6 → ℝ) × Ω => Ysq (y p.2) := by
    have : Measurable fun p : (Fin 6 → ℝ) × Ω => y p.2 := hy.comp measurable_snd
    unfold Ysq; simp only [dotProduct]; fun_prop
  have hwm' : Measurable fun p : (Fin 6 → ℝ) × Ω => w p.1 := hwm.comp measurable_fst
  -- squares
  have s1 : ∀ p, t1 p ^ 2 = w p.1 * Ysq (y p.2) ^ 4 := fun p => by
    simp only [ht1, term1]; rw [mul_pow, Real.sq_sqrt (hw0 _)]; ring
  have s2 : ∀ p, t2 p ^ 2 = 9 / 16 * ((w p.1 * (p.1 ⬝ᵥ p.1) ^ 2) * Ysq (y p.2) ^ 2) := fun p => by
    simp only [ht2, term2]; rw [mul_pow, Real.sq_sqrt (hw0 _)]; ring
  have s3 : ∀ p, t3 p ^ 2 = 2 * ((w p.1 * (p.1 ⬝ᵥ p.1)) * Ysq (y p.2) ^ 3) := fun p => by
    simp only [ht3, term3]
    have hU : 0 ≤ p.1 ⬝ᵥ p.1 := dot_self_nonneg _
    have hY : 0 ≤ Ysq (y p.2) := Ysq_nonneg _
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hw0 _), Real.sq_sqrt hU,
      Real.sq_sqrt hY, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
    ring
  have F1 : (fun p => t1 p ^ 2) = fun p : (Fin 6 → ℝ) × Ω => w p.1 * Ysq (y p.2) ^ 4 := funext s1
  have F2 : (fun p => t2 p ^ 2) = fun p : (Fin 6 → ℝ) × Ω =>
      9 / 16 * ((w p.1 * (p.1 ⬝ᵥ p.1) ^ 2) * Ysq (y p.2) ^ 2) := funext s2
  have F3 : (fun p => t3 p ^ 2) = fun p : (Fin 6 → ℝ) × Ω =>
      2 * ((w p.1 * (p.1 ⬝ᵥ p.1)) * Ysq (y p.2) ^ 3) := funext s3
  have i1 : Integrable (fun p => t1 p ^ 2) (Pr.prod Pf) := by
    have h := hW0.mul_prod (ν := Pf) hY4
    rw [F1]; exact h
  have i2 : Integrable (fun p => t2 p ^ 2) (Pr.prod Pf) := by
    have h := (hU2.mul_prod (ν := Pf) hY2).const_mul (9 / 16 : ℝ)
    rw [F2]; exact h
  have i3 : Integrable (fun p => t3 p ^ 2) (Pr.prod Pf) := by
    have h := (hU1.mul_prod (ν := Pf) hY3).const_mul (2 : ℝ)
    rw [F3]; exact h
  have e1 : ∫ p, t1 p ^ 2 ∂(Pr.prod Pf) = (∫ u, w u ∂Pr) * ∫ ω, Ysq (y ω) ^ 4 ∂Pf := by
    rw [F1, integral_prod_mul (fun u => w u) (fun ω => Ysq (y ω) ^ 4)]
  have e2 : ∫ p, t2 p ^ 2 ∂(Pr.prod Pf) =
      9 / 16 * ((∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr) * ∫ ω, Ysq (y ω) ^ 2 ∂Pf) := by
    rw [F2, integral_const_mul, integral_prod_mul (fun u : Fin 6 → ℝ => w u * (u ⬝ᵥ u) ^ 2)
      (fun ω => Ysq (y ω) ^ 2)]
  have e3 : ∫ p, t3 p ^ 2 ∂(Pr.prod Pf) =
      2 * ((∫ u, w u * (u ⬝ᵥ u) ∂Pr) * ∫ ω, Ysq (y ω) ^ 3 ∂Pf) := by
    rw [F3, integral_const_mul, integral_prod_mul (fun u : Fin 6 → ℝ => w u * (u ⬝ᵥ u))
      (fun ω => Ysq (y ω) ^ 3)]
  have hsum_m : AEStronglyMeasurable (fun p => t1 p + t2 p + t3 p) (Pr.prod Pf) := by
    apply Measurable.aestronglyMeasurable
    simp only [ht1, ht2, ht3, term1, term2, term3]
    fun_prop
  have htri := L2_triangle3 (Pr.prod Pf) t1 t2 t3 i1 i2 i3 hsum_m
  rw [e1, e2, e3] at htri
  -- pointwise bound of the weighted vertex
  have hpt : ∀ p, w p.1 * V p ^ 2 ≤
      (γ / 4 * 9) ^ 2 * (t1 p + t2 p + t3 p) ^ 2 := by
    intro p
    have hb := hV p
    have hnn : 0 ≤ term1 y p + term2 y p + term3 y p := by
      have := Ysq_nonneg (y p.2); have := dot_self_nonneg p.1
      simp only [term1, term2, term3]; positivity
    have h9 : |V p| ≤ γ / 4 * 9 * (term1 y p + term2 y p + term3 y p) := by
      simp only [term1, term2, term3]; simp only [vbound] at hb; linarith
    have hsq : (t1 p + t2 p + t3 p) ^ 2 = w p.1 * (term1 y p + term2 y p + term3 y p) ^ 2 := by
      simp only [ht1, ht2, ht3]
      rw [show √(w p.1) * term1 y p + √(w p.1) * term2 y p + √(w p.1) * term3 y p =
        √(w p.1) * (term1 y p + term2 y p + term3 y p) by ring, mul_pow, Real.sq_sqrt (hw0 _)]
    rw [hsq, ← sq_abs (V p)]
    have : |V p| ^ 2 ≤ (γ / 4 * 9 * (term1 y p + term2 y p + term3 y p)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h9 2
    have hw := hw0 p.1
    have := mul_le_mul_of_nonneg_left this hw
    nlinarith
  have isum : Integrable (fun p => (t1 p + t2 p + t3 p) ^ 2) (Pr.prod Pf) := by
    refine ((((i1.add i2).add i3).const_mul 3)).mono' (hsum_m.pow 2)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq3_le (t1 p) (t2 p) (t3 p)
  have hFm : AEStronglyMeasurable
      (fun p : (Fin 6 → ℝ) × Ω => w p.1 * V p ^ 2) (Pr.prod Pf) :=
    (hwm'.mul (hVm.pow_const 2)).aestronglyMeasurable
  have iF : Integrable (fun p => w p.1 * V p ^ 2) (Pr.prod Pf) := by
    refine (isum.const_mul ((γ / 4 * 9) ^ 2)).mono' hFm (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 _) (sq_nonneg _))]; exact hpt p
  have hint : ∫ p, w p.1 * V p ^ 2 ∂(Pr.prod Pf) ≤
      (γ / 4 * 9) ^ 2 * ∫ p, (t1 p + t2 p + t3 p) ^ 2 ∂(Pr.prod Pf) := by
    rw [← integral_const_mul]; exact integral_mono iF (isum.const_mul _) hpt
  have hc : 0 ≤ γ / 4 * 9 := by positivity
  have hA : 0 ≤ ∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr :=
    integral_nonneg fun u => mul_nonneg (hw0 u) (sq_nonneg _)
  have hC : 0 ≤ ∫ u, w u * (u ⬝ᵥ u) ∂Pr :=
    integral_nonneg fun u => mul_nonneg (hw0 u) (dot_self_nonneg _)
  have hW : 0 ≤ ∫ u, w u ∂Pr := integral_nonneg hw0
  refine ⟨iF, ?_⟩
  calc √(∫ p, w p.1 * V p ^ 2 ∂(Pr.prod Pf))
      ≤ √((γ / 4 * 9) ^ 2 * ∫ p, (t1 p + t2 p + t3 p) ^ 2 ∂(Pr.prod Pf)) :=
        Real.sqrt_le_sqrt hint
    _ = (γ / 4 * 9) * √(∫ p, (t1 p + t2 p + t3 p) ^ 2 ∂(Pr.prod Pf)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    _ ≤ (γ / 4 * 9) * (√((∫ u, w u ∂Pr) * ∫ ω, Ysq (y ω) ^ 4 ∂Pf) +
          √(9 / 16 * ((∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr) * ∫ ω, Ysq (y ω) ^ 2 ∂Pf)) +
          √(2 * ((∫ u, w u * (u ⬝ᵥ u) ∂Pr) * ∫ ω, Ysq (y ω) ^ 3 ∂Pf))) :=
        mul_le_mul_of_nonneg_left htri hc
    _ = γ * 9 * (√(∫ u, w u ∂Pr) * √(∫ ω, Ysq (y ω) ^ 4 ∂Pf) / 4 +
          3 * √(∫ ω, Ysq (y ω) ^ 2 ∂Pf) * √(∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr) / 16 +
          √(∫ ω, Ysq (y ω) ^ 3 ∂Pf) * √(∫ u, w u * (u ⬝ᵥ u) ∂Pr) / √8) := by
        rw [Real.sqrt_mul hW, Real.sqrt_mul (by norm_num), Real.sqrt_mul hA,
          Real.sqrt_mul (by norm_num), Real.sqrt_mul hC]
        have h916 : √(9 / 16 : ℝ) = 3 / 4 := by
          rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h916]
        have h8 : √8 = 2 * √2 := by
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [h8]
        have hs2 : 0 < √2 := by positivity
        have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp
        linear_combination (γ * 128 * √(∫ u, w u * (u ⬝ᵥ u) ∂Pr) * √(∫ ω, Ysq (y ω) ^ 3 ∂Pf)) * hsq

/-- **Bessel's inequality** for a finite orthonormal family in `L²(μ)`:
`Σ_i ⟨f_i, h⟩² ≤ ‖h‖²`. -/
theorem bessel {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → α → ℝ) (h : α → ℝ)
    (hf : ∀ i k, Integrable (fun a => f i a * f k a) μ)
    (hfo : ∀ i k, ∫ a, f i a * f k a ∂μ = if i = k then 1 else 0)
    (hh : Integrable (fun a => h a ^ 2) μ) (hfh : ∀ i, Integrable (fun a => f i a * h a) μ) :
    ∑ i, (∫ a, f i a * h a ∂μ) ^ 2 ≤ ∫ a, h a ^ 2 ∂μ := by
  set c : ι → ℝ := fun i => ∫ a, f i a * h a ∂μ with hc
  have hexp : ∀ a, (h a - ∑ i, c i * f i a) ^ 2 = h a ^ 2 - 2 * ∑ i, c i * (f i a * h a) +
      ∑ i, ∑ k, c i * c k * (f i a * f k a) := by
    intro a
    have e1 : (∑ i, c i * f i a) ^ 2 = ∑ i, ∑ k, c i * c k * (f i a * f k a) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have e2 : h a * ∑ i, c i * f i a = ∑ i, c i * (f i a * h a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [sub_sq, e1, mul_assoc, e2]
  have iA : Integrable (fun a => 2 * ∑ i, c i * (f i a * h a)) μ :=
    (integrable_finsetSum _ fun i _ => (hfh i).const_mul (c i)).const_mul 2
  have iB : Integrable (fun a => ∑ i, ∑ k, c i * c k * (f i a * f k a)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hf i k).const_mul _
  have hval : ∫ a, (h a - ∑ i, c i * f i a) ^ 2 ∂μ = ∫ a, h a ^ 2 ∂μ - ∑ i, c i ^ 2 := by
    simp_rw [hexp]
    have iC : Integrable (fun a => h a ^ 2 - 2 * ∑ i, c i * (f i a * h a)) μ := hh.sub iA
    rw [integral_add iC iB, integral_sub hh iA, integral_const_mul,
      integral_finsetSum _ fun i _ => (hfh i).const_mul (c i),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hf i k).const_mul _]
    have e3 : ∀ i, ∫ a, ∑ k, c i * c k * (f i a * f k a) ∂μ = c i ^ 2 := by
      intro i
      rw [integral_finsetSum _ fun k _ => (hf i k).const_mul _]
      simp_rw [integral_const_mul, hfo]
      simp [sq]
    simp_rw [integral_const_mul, e3]
    have : ∑ i, c i * c i = ∑ i, c i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
    simp only [hc] at this ⊢
    rw [this]; ring
  have h0 : 0 ≤ ∫ a, (h a - ∑ i, c i * f i a) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
  linarith

/-- The slow amplitude `ψ_x(u) = Σ_j x_j g_j(u)` of a slow vector `x`. -/
def Gx {m : Type*} [Fintype m] (g : m → (Fin 6 → ℝ) → ℝ) (x : m → ℝ) (u : Fin 6 → ℝ) : ℝ :=
  ∑ j, x j * g j u

theorem Gx_sq_mul {m : Type*} [Fintype m] (g : m → (Fin 6 → ℝ) → ℝ) (x : m → ℝ)
    (F : (Fin 6 → ℝ) → ℝ) (u : Fin 6 → ℝ) :
    Gx g x u ^ 2 * F u = ∑ j, ∑ k, x j * x k * (g j u * g k u * F u) := by
  unfold Gx; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring

theorem Gx_sq_integrable {m : Type*} [Fintype m] (Pr : Measure (Fin 6 → ℝ))
    (g : m → (Fin 6 → ℝ) → ℝ) (x : m → ℝ) (F : (Fin 6 → ℝ) → ℝ)
    (hg : ∀ j k, Integrable (fun u => g j u * g k u * F u) Pr) :
    Integrable (fun u => Gx g x u ^ 2 * F u) Pr := by
  simp_rw [Gx_sq_mul]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hg j k).const_mul _

/-- `∫ψ_x² = |x|²` for an orthonormal slow family. -/
theorem Gx_norm {m : Type*} [Fintype m] [DecidableEq m] (Pr : Measure (Fin 6 → ℝ))
    (g : m → (Fin 6 → ℝ) → ℝ) (x : m → ℝ)
    (hg : ∀ j k, Integrable (fun u => g j u * g k u) Pr)
    (hgo : ∀ j k, ∫ u, g j u * g k u ∂Pr = if j = k then 1 else 0) :
    ∫ u, Gx g x u ^ 2 ∂Pr = x ⬝ᵥ x := by
  have := Gx_sq_mul g x (fun _ => 1)
  simp only [mul_one] at this
  simp_rw [this]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hg j k).const_mul _]
  simp_rw [integral_finsetSum _ fun k _ => (hg _ k).const_mul _, integral_const_mul, hgo]
  simp [dotProduct]

/-- The mixing matrix `W_{ij} = ⟨f_i, V(g_j ⊗ 1)⟩`: the vertex from the slow states `g_j ⊗ ψ₀`
to the fast states `f_i`. -/
noncomputable def Wmix {Ω : Type*} [MeasurableSpace Ω] {nf m : Type*}
    (P : Measure ((Fin 6 → ℝ) × Ω)) (f : nf → (Fin 6 → ℝ) × Ω → ℝ) (g : m → (Fin 6 → ℝ) → ℝ)
    (V : (Fin 6 → ℝ) × Ω → ℝ) : Matrix nf m ℝ :=
  fun i j => ∫ p, f i p * (V p * g j p.1) ∂P

theorem mul_integrable_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    (ha : Integrable (fun x => a x ^ 2) μ) (hb : Integrable (fun x => b x ^ 2) μ)
    (ham : AEStronglyMeasurable a μ) (hbm : AEStronglyMeasurable b μ) :
    Integrable (fun x => a x * b x) μ := by
  refine ((ha.add hb).div_const 2).mono' (ham.mul hbm) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|a x| - |b x|), sq_abs (a x), sq_abs (b x)]

/-- **The vertex norm** (Supp. Thm. `thm:qeguvrelativederivation`, Cauchy–Schwarz on the fast
vacuum): for an orthonormal fast family `f_i` in `L²(P_r ⊗ P_f)`, an orthonormal slow family `g_j`
in `L²(P_r)` whose states have window moments `‖ψ_x|u|²‖ ≤ a₂|x|`, `‖ψ_x|u|‖ ≤ a₁|x|`, and fast
moments `m_k ≥ ‖|y|^k‖`, the mixing matrix satisfies `|Wx| ≤ γC_*²(m₄/4 + 3m₂a₂/16 + m₃a₁/√8)|x|`. -/
theorem vertex_operator {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure (Fin 6 → ℝ))
    (Pf : Measure Ω) [IsFiniteMeasure Pr] [IsProbabilityMeasure Pf]
    (y : Ω → Fin 8 → Fin 6 → ℝ) (hy : Measurable y) (γ : ℝ) (hγ : 0 ≤ γ)
    (V : (Fin 6 → ℝ) × Ω → ℝ) (hVm : Measurable V)
    (hV : ∀ p, |V p| ≤ γ / 4 * 9 * vbound p.1 (y p.2))
    (hY2 : Integrable (fun ω => Ysq (y ω) ^ 2) Pf) (hY3 : Integrable (fun ω => Ysq (y ω) ^ 3) Pf)
    (hY4 : Integrable (fun ω => Ysq (y ω) ^ 4) Pf)
    {nf m : Type*} [Fintype nf] [DecidableEq nf] [Fintype m] [DecidableEq m]
    (f : nf → (Fin 6 → ℝ) × Ω → ℝ) (hfm : ∀ i, Measurable (f i))
    (hfi : ∀ i k, Integrable (fun p => f i p * f k p) (Pr.prod Pf))
    (hfo : ∀ i k, ∫ p, f i p * f k p ∂(Pr.prod Pf) = if i = k then 1 else 0)
    (g : m → (Fin 6 → ℝ) → ℝ) (hgm : ∀ j, Measurable (g j))
    (hg0 : ∀ j k, Integrable (fun u => g j u * g k u * 1) Pr)
    (hg1 : ∀ j k, Integrable (fun u => g j u * g k u * (u ⬝ᵥ u)) Pr)
    (hg2 : ∀ j k, Integrable (fun u => g j u * g k u * (u ⬝ᵥ u) ^ 2) Pr)
    (hgo : ∀ j k, ∫ u, g j u * g k u ∂Pr = if j = k then 1 else 0)
    (m2 m3 m4 a1 a2 : ℝ) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hm2 : √(∫ ω, Ysq (y ω) ^ 2 ∂Pf) ≤ m2) (hm3 : √(∫ ω, Ysq (y ω) ^ 3 ∂Pf) ≤ m3)
    (hm4 : √(∫ ω, Ysq (y ω) ^ 4 ∂Pf) ≤ m4)
    (hA1 : ∀ x, √(∫ u, Gx g x u ^ 2 * (u ⬝ᵥ u) ∂Pr) ≤ a1 * √(x ⬝ᵥ x))
    (hA2 : ∀ x, √(∫ u, Gx g x u ^ 2 * (u ⬝ᵥ u) ^ 2 ∂Pr) ≤ a2 * √(x ⬝ᵥ x)) (x : m → ℝ) :
    (Wmix (Pr.prod Pf) f g V *ᵥ x) ⬝ᵥ (Wmix (Pr.prod Pf) f g V *ᵥ x) ≤
      (γ * 9 * (m4 / 4 + 3 * m2 * a2 / 16 + m3 * a1 / √8)) ^ 2 * (x ⬝ᵥ x) := by
  have hg0' : ∀ j k, Integrable (fun u => g j u * g k u) Pr := fun j k => by
    simpa using hg0 j k
  -- the vertex on a slow state
  have hGm : ∀ x : m → ℝ, Measurable (Gx g x) := fun x => by
    unfold Gx; exact Finset.measurable_sum _ fun j _ => (hgm j).const_mul _
  have vx := fun x : m → ℝ => vertex_L2 Pr Pf y hy γ hγ V hVm hV (fun u => Gx g x u ^ 2)
    ((hGm x).pow_const 2) (fun u => sq_nonneg _)
    (by simpa using Gx_sq_integrable Pr g x (fun _ => 1) hg0)
    (Gx_sq_integrable Pr g x _ hg1) (Gx_sq_integrable Pr g x _ hg2) hY2 hY3 hY4
  have hsq : ∀ (x : m → ℝ) p, (V p * Gx g x p.1) ^ 2 =
      Gx g x p.1 ^ 2 * V p ^ 2 := fun x p => by ring
  have ih : ∀ x : m → ℝ, Integrable (fun p => (V p * Gx g x p.1) ^ 2) (Pr.prod Pf) :=
    fun x => by simp_rw [hsq]; exact (vx x).1
  have ifh : ∀ (x : m → ℝ) i, Integrable (fun p => f i p * (V p * Gx g x p.1)) (Pr.prod Pf) :=
    fun x i => mul_integrable_of_sq (by simpa [sq] using hfi i i) (ih x)
      (hfm i).aestronglyMeasurable (hVm.mul ((hGm x).comp measurable_fst)).aestronglyMeasurable
  -- `(Wx)_i = ⟨f_i, Vψ_x⟩`
  have hWx : ∀ i, (Wmix (Pr.prod Pf) f g V *ᵥ x) i =
      ∫ p, f i p * (V p * Gx g x p.1) ∂(Pr.prod Pf) := by
    intro i
    have hj : ∀ j, Integrable (fun p => f i p * (V p * g j p.1)) (Pr.prod Pf) := by
      intro j
      have e : (fun p : (Fin 6 → ℝ) × Ω => f i p * (V p * g j p.1)) =
          fun p => f i p * (V p * Gx g (Pi.single j 1) p.1) := by
        funext p; simp [Gx, Pi.single_apply]
      rw [e]; exact ifh _ i
    simp only [mulVec, dotProduct, Wmix]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun j _ => (hj j).mul_const (x j)]
    congr 1; funext p; simp only [Gx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB := bessel (Pr.prod Pf) f (fun p => V p * Gx g x p.1) hfi hfo (ih x) (ifh x)
  have hlhs : (Wmix (Pr.prod Pf) f g V *ᵥ x) ⬝ᵥ (Wmix (Pr.prod Pf) f g V *ᵥ x) =
      ∑ i, (∫ p, f i p * (V p * Gx g x p.1) ∂(Pr.prod Pf)) ^ 2 := by
    simp only [dotProduct, hWx, sq]
  rw [hlhs]
  refine hB.trans ?_
  simp_rw [hsq]
  -- the weighted vertex bound
  have hb := (vx x).2
  rw [Gx_norm Pr g x hg0' hgo] at hb
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs : 0 ≤ √(x ⬝ᵥ x) := Real.sqrt_nonneg _
  have p2 : 0 ≤ √(∫ ω, Ysq (y ω) ^ 2 ∂Pf) := Real.sqrt_nonneg _
  have p3 : 0 ≤ √(∫ ω, Ysq (y ω) ^ 3 ∂Pf) := Real.sqrt_nonneg _
  have p4 : 0 ≤ √(∫ ω, Ysq (y ω) ^ 4 ∂Pf) := Real.sqrt_nonneg _
  have q1 : 0 ≤ √(∫ u, Gx g x u ^ 2 * (u ⬝ᵥ u) ∂Pr) := Real.sqrt_nonneg _
  have q2 : 0 ≤ √(∫ u, Gx g x u ^ 2 * (u ⬝ᵥ u) ^ 2 ∂Pr) := Real.sqrt_nonneg _
  have h8 : 0 < √8 := by positivity
  have hbound : √(∫ p, Gx g x p.1 ^ 2 * V p ^ 2 ∂(Pr.prod Pf)) ≤
      γ * 9 * (m4 / 4 + 3 * m2 * a2 / 16 + m3 * a1 / √8) * √(x ⬝ᵥ x) := by
    refine hb.trans ?_
    rw [show γ * 9 * (m4 / 4 + 3 * m2 * a2 / 16 + m3 * a1 / √8) * √(x ⬝ᵥ x) =
      γ * 9 * (√(x ⬝ᵥ x) * m4 / 4 + 3 * m2 * (a2 * √(x ⬝ᵥ x)) / 16 +
        m3 * (a1 * √(x ⬝ᵥ x)) / √8) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have t1 : √(x ⬝ᵥ x) * √(∫ ω, Ysq (y ω) ^ 4 ∂Pf) / 4 ≤ √(x ⬝ᵥ x) * m4 / 4 := by
      have := mul_le_mul_of_nonneg_left hm4 hs; linarith
    have t2 : 3 * √(∫ ω, Ysq (y ω) ^ 2 ∂Pf) * √(∫ u, Gx g x u ^ 2 * (u ⬝ᵥ u) ^ 2 ∂Pr) / 16 ≤
        3 * m2 * (a2 * √(x ⬝ᵥ x)) / 16 := by
      have := mul_le_mul hm2 (hA2 x) q2 (p2.trans hm2); linarith
    have t3 : √(∫ ω, Ysq (y ω) ^ 3 ∂Pf) * √(∫ u, Gx g x u ^ 2 * (u ⬝ᵥ u) ∂Pr) / √8 ≤
        m3 * (a1 * √(x ⬝ᵥ x)) / √8 := by
      apply div_le_div_of_nonneg_right _ h8.le
      exact mul_le_mul hm3 (hA1 x) q1 (p3.trans hm3)
    linarith
  have hI : 0 ≤ ∫ p, Gx g x p.1 ^ 2 * V p ^ 2 ∂(Pr.prod Pf) :=
    integral_nonneg fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hR : 0 ≤ γ * 9 * (m4 / 4 + 3 * m2 * a2 / 16 + m3 * a1 / √8) * √(x ⬝ᵥ x) := by
    have := (Real.sqrt_nonneg _).trans hbound; exact this
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
  rw [Real.sq_sqrt hI, mul_pow, Real.sq_sqrt hxx] at this
  exact this

/-- **Slow moments of a window state** (Supp. eq. `qeguvslowmoments`, state form): a slow
density `w ≥ 0` whose collective potential `γ₄Q²/(4n) - νb₋|u|²/2` has expectation at most
`(N + 1/2)∫w` (the retained window; the kinetic term is nonnegative), with `Q(u) ≥ c_*|u|²` and
`nνb₋² ≤ λ c_*²`, has `∫w|u|⁴ ≤ U₂(N)²∫w` and `∫w|u|² ≤ U₂(N)∫w`. -/
theorem window_moments (Pr : Measure (Fin 6 → ℝ)) {ν lam c b n N : ℝ} (hν : 0 < ν)
    (hlam : 0 < lam) (hc : 0 < c) (hb : 0 ≤ b) (hn : 0 < n) (hN : 0 < N + 1)
    (hwin : n * ν * b ^ 2 ≤ lam * c ^ 2) (Q w : (Fin 6 → ℝ) → ℝ) (hw0 : ∀ u, 0 ≤ w u)
    (hQ : ∀ u, c * (u ⬝ᵥ u) ≤ Q u) (hW0 : Integrable w Pr)
    (hWQ : Integrable (fun u => w u * Q u ^ 2) Pr)
    (hW1 : Integrable (fun u => w u * (u ⬝ᵥ u)) Pr)
    (hW2 : Integrable (fun u => w u * (u ⬝ᵥ u) ^ 2) Pr)
    (hE : ∫ u, w u * (ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u)) ∂Pr ≤
      (N + 1 / 2) * ∫ u, w u ∂Pr) :
    ∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr ≤
        QEG.N.Gravity.Mixing.U2 c (8 * n * (N + 1)) (ν * lam) ^ 2 * ∫ u, w u ∂Pr ∧
      ∫ u, w u * (u ⬝ᵥ u) ∂Pr ≤ QEG.N.Gravity.Mixing.U2 c (8 * n * (N + 1)) (ν * lam) * ∫ u, w u ∂Pr := by
  set U := QEG.N.Gravity.Mixing.U2 c (8 * n * (N + 1)) (ν * lam) with hU
  have hγ : 0 < ν * lam := mul_pos hν hlam
  have hU2 : U ^ 2 = 8 * n * (N + 1) / (ν * lam) / c ^ 2 := by
    simp only [hU, QEG.N.Gravity.Mixing.U2]
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  -- pointwise: `|u|⁴ ≤ (8n/(γ₄c²))(H + 1/2)`
  have hpt : ∀ u, w u * (u ⬝ᵥ u) ^ 2 ≤ 8 * n / (ν * lam) / c ^ 2 *
      (w u * (ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u)) + w u / 2) := by
    intro u
    have hr := dot_self_nonneg u
    have hl := QEG.PaperVN.RelativeForm.retained_lower hν hlam hc hb hn hr (hQ u) hwin
    have hQ0 : 0 ≤ Q u := le_trans (by positivity) (hQ u)
    have hsq : c ^ 2 * (u ⬝ᵥ u) ^ 2 ≤ Q u ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hQ u) 2
    have key : (u ⬝ᵥ u) ^ 2 ≤ 8 * n / (ν * lam) / c ^ 2 *
        ((ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u)) + 1 / 2) := by
      have : ν * lam * Q u ^ 2 / (8 * n) ≤ (ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u)) + 1 / 2 := by
        linarith
      have e : 8 * n / (ν * lam) / c ^ 2 * (ν * lam * Q u ^ 2 / (8 * n)) = Q u ^ 2 / c ^ 2 := by
        field_simp
      have h2 : (u ⬝ᵥ u) ^ 2 ≤ Q u ^ 2 / c ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 8 * n / (ν * lam) / c ^ 2)
      linarith
    have := mul_le_mul_of_nonneg_left key (hw0 u)
    nlinarith
  have iH : Integrable (fun u => w u * (ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u))) Pr := by
    have : (fun u => w u * (ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u))) =
        fun u => ν * lam / (4 * n) * (w u * Q u ^ 2) - ν * b / 2 * (w u * (u ⬝ᵥ u)) := by
      funext u; ring
    rw [this]; exact (hWQ.const_mul _).sub (hW1.const_mul _)
  have iR : Integrable (fun u => 8 * n / (ν * lam) / c ^ 2 *
      (w u * (ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u)) + w u / 2)) Pr :=
    (iH.add (hW0.div_const 2)).const_mul _
  have h4 : ∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr ≤ U ^ 2 * ∫ u, w u ∂Pr := by
    calc ∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr ≤ ∫ u, 8 * n / (ν * lam) / c ^ 2 *
          (w u * (ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u)) + w u / 2) ∂Pr :=
          integral_mono hW2 iR hpt
      _ = 8 * n / (ν * lam) / c ^ 2 *
          ((∫ u, w u * (ν * lam * Q u ^ 2 / (4 * n) - ν * b / 2 * (u ⬝ᵥ u)) ∂Pr) +
            (∫ u, w u ∂Pr) / 2) := by
          rw [integral_const_mul, integral_add iH (hW0.div_const 2), integral_div]
      _ ≤ 8 * n / (ν * lam) / c ^ 2 * ((N + 1 / 2) * (∫ u, w u ∂Pr) + (∫ u, w u ∂Pr) / 2) := by
          gcongr
      _ = U ^ 2 * ∫ u, w u ∂Pr := by rw [hU2]; ring
  refine ⟨h4, ?_⟩
  -- `|u|² ≤ U/2 + |u|⁴/(2U)`
  have hU0 : 0 < U := by simp only [hU, QEG.N.Gravity.Mixing.U2]; positivity
  have hpt1 : ∀ u, w u * (u ⬝ᵥ u) ≤ U / 2 * w u + 1 / (2 * U) * (w u * (u ⬝ᵥ u) ^ 2) := by
    intro u
    have h : (u ⬝ᵥ u) ≤ U / 2 + (u ⬝ᵥ u) ^ 2 / (2 * U) := by
      rw [← sub_nonneg]
      have : U / 2 + (u ⬝ᵥ u) ^ 2 / (2 * U) - (u ⬝ᵥ u) = (U - (u ⬝ᵥ u)) ^ 2 / (2 * U) := by
        field_simp; ring
      rw [this]; positivity
    have := mul_le_mul_of_nonneg_left h (hw0 u)
    calc w u * (u ⬝ᵥ u) ≤ w u * (U / 2 + (u ⬝ᵥ u) ^ 2 / (2 * U)) := this
      _ = _ := by field_simp
  calc ∫ u, w u * (u ⬝ᵥ u) ∂Pr ≤ ∫ u, (U / 2 * w u + 1 / (2 * U) * (w u * (u ⬝ᵥ u) ^ 2)) ∂Pr :=
        integral_mono hW1 ((hW0.const_mul _).add (hW2.const_mul _)) hpt1
    _ = U / 2 * (∫ u, w u ∂Pr) + 1 / (2 * U) * ∫ u, w u * (u ⬝ᵥ u) ^ 2 ∂Pr := by
        rw [integral_add (hW0.const_mul _) (hW2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ U / 2 * (∫ u, w u ∂Pr) + 1 / (2 * U) * (U ^ 2 * ∫ u, w u ∂Pr) := by gcongr
    _ = U * ∫ u, w u ∂Pr := by field_simp; ring

theorem vbound_nonneg (u : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ vbound u y := by
  have := Ysq_nonneg y; have := dot_self_nonneg u
  unfold vbound; positivity

/-- A vertex with a negative prefactor in its envelope vanishes, and so does its mixing matrix. -/
theorem Wmix_zero {Ω : Type*} [MeasurableSpace Ω] {nf m : Type*} (P : Measure ((Fin 6 → ℝ) × Ω))
    (f : nf → (Fin 6 → ℝ) × Ω → ℝ) (g : m → (Fin 6 → ℝ) → ℝ) (y : Ω → Fin 8 → Fin 6 → ℝ)
    (γ : ℝ) (hγ : γ < 0) (V : (Fin 6 → ℝ) × Ω → ℝ)
    (hV : ∀ p, |V p| ≤ γ / 4 * 9 * vbound p.1 (y p.2)) : Wmix P f g V = 0 := by
  have hV0 : ∀ p, V p = 0 := fun p => by
    have := hV p
    have h1 : γ / 4 * 9 * vbound p.1 (y p.2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (vbound_nonneg _ _)
    exact abs_eq_zero.mp (le_antisymm (this.trans h1) (abs_nonneg _))
  funext i j
  simp [Wmix, hV0]

/-- The slow second moment `U₂` decreases with the quartic scale. -/
theorem U2_anti {c nN g g' : ℝ} (hc : 0 < c) (hn : 0 ≤ nN) (hg : 0 < g) (hgg : g ≤ g') :
    QEG.N.Gravity.Mixing.U2 c nN g' ≤ QEG.N.Gravity.Mixing.U2 c nN g := by
  unfold QEG.N.Gravity.Mixing.U2
  gcongr

end QEG.PaperVN.FastSector

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.N.Gravity.QuarticBeta QEG.PaperVN.LadderRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.SchurExtraction

theorem vfast_nonneg (μ : ℝ) : 0 ≤ QEG.N.Principle.vfast μ := by
  unfold QEG.N.Principle.vfast; positivity

/-- On `μ ≥ 0` the fast variance is at least `7/(16√(3+μ))`. -/
theorem vfast_lower {μ : ℝ} (hμ : 0 ≤ μ) : 7 / (16 * √(3 + μ)) ≤ QEG.N.Principle.vfast μ := by
  unfold QEG.N.Principle.vfast
  have h3 : 0 < √(3 + μ) := Real.sqrt_pos.2 (by linarith)
  have a1 : 3 / √(3 + μ) ≤ 3 / √(1 + μ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  have a2 : 3 / √(3 + μ) ≤ 3 / √(2 + μ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  have e : 7 / (16 * √(3 + μ)) = 1 / 16 * (3 / √(3 + μ) + 3 / √(3 + μ) + 1 / √(3 + μ)) := by
    field_simp; ring
  rw [e]; gcongr

/-- **The trace coefficient flow stays in its domain** (Supp. Thm. `thm:qeguvcouplingmap`): from
`y₀ ≥ 0`, with the higher-order part `|r_n| ≤ 1`, `κ_V ≥ 0` and `0 < γ ≤ 1`, the trace flow
`y_{n+1} = 4(y_n + γ(T(y_n, y^S_n) + r_n))` stays nonnegative: the tadpole is at least one unless
`y_n > 118`, where the step cannot cross zero. -/
theorem trace_domain (κ γ : ℝ) (hκ : 0 ≤ κ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (y yS r : ℕ → ℝ)
    (hy0 : 0 ≤ y 0) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + γ * (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n))) :
    ∀ n, 0 ≤ y n := by
  intro n
  induction n with
  | zero => exact hy0
  | succ n ih =>
    rw [hy n]
    have hrn := (abs_le.mp (hr n)).1
    have hT0 : 0 ≤ QEG.N.Principle.tadTrace κ (y n) (yS n) := by
      unfold QEG.N.Principle.tadTrace
      have := vfast_nonneg (y n); have := vfast_nonneg (yS n); positivity
    by_cases hT : 1 ≤ QEG.N.Principle.tadTrace κ (y n) (yS n)
    · have : 0 ≤ γ * (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n) :=
        mul_nonneg hγ.le (by linarith)
      positivity
    · push Not at hT
      -- the tadpole is below one only far out
      have hl := vfast_lower ih
      have hTl : 27 * QEG.N.Principle.vfast (y n) ≤ QEG.N.Principle.tadTrace κ (y n) (yS n) := by
        unfold QEG.N.Principle.tadTrace
        have := vfast_nonneg (yS n)
        nlinarith [mul_nonneg hκ this]
      have h3 : 0 < √(3 + y n) := Real.sqrt_pos.2 (by linarith)
      have hs : 11 < √(3 + y n) := by
        have : 27 * (7 / (16 * √(3 + y n))) < 1 := by linarith
        rw [show 27 * (7 / (16 * √(3 + y n))) = 189 / (16 * √(3 + y n)) by ring,
          div_lt_one (by positivity)] at this
        linarith
      have hy118 : 118 ≤ y n := by
        have := Real.sqrt_lt_sqrt (by norm_num) (show (121 : ℝ) < 3 + y n from by
          by_contra hc; push Not at hc
          have := Real.sqrt_le_sqrt hc
          rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
          linarith)
        linarith [show (121 : ℝ) < 3 + y n from by
          by_contra hc; push Not at hc
          have := Real.sqrt_le_sqrt hc
          rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
          linarith]
      have : -1 ≤ QEG.N.Principle.tadTrace κ (y n) (yS n) + r n := by linarith
      nlinarith

/-- **The RG closure at the carrier point with the fast sector in `L²`**: as
`master_flow_carrier_vertex`, with the mixing matrix the explicit vertex
`W_{ij} = ⟨f_i, V(g_j ⊗ 1)⟩` between an orthonormal slow family `g_j` and an orthonormal fast
family `f_i`. The vertex norm is derived (`vertex_operator`: Bessel plus the weighted `L²` bound of
the envelope on the fast vacuum), and the slow window moments are derived from the retained
energy of the window states (`window_moments`); the domain of the trace flow is derived
(`trace_domain`); the fast chi-square moments remain cited. -/
theorem master_flow_carrier_L2
    (u : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hwinS : ∀ n, -(1 / 2) ≤ yS n) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.N.Principle.gammaQEG *
      (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.N.Gravity.CarrierInputs.nu 299792458)))
    (hzp : ∀ n X, 1 / 24 * Qf (Lam (u 0 (n + 1)) (u 1 (n + 1)) (u 2 (n + 1))) X =
      1 / 24 * Qf (Lam (u 0 n) (u 1 n) (u 2 n)) X + zp (u 0 n) (u 1 n) (u 2 n) (μ n) (μS n) X +
      1 / 24 * Qf (Lam
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 0)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 1)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 2)) X)
    (rS : ℕ → ℝ) (hrS : ∀ n, |rS n| ≤ 1)
    (hyS : ∀ n, yS (n + 1) = 4 * (yS n + QEG.N.Principle.gammaQEG *
      (QEG.PaperVN.ShearCell.tadShear κ (y n) (yS n) + rS n)))
    (MS : ℝ) (hMS : ∀ n, |yS n| ≤ MS)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n)
    {m nf : Type*} [Fintype m] [Fintype nf] [DecidableEq nf]
    (W : ℕ → Matrix nf m ℝ) (A A₀ : ℕ → Matrix nf nf ℝ) (hA : ∀ n, (A n).PosDef)
    (hA₀ : ∀ n, (A₀ n).PosDef) (hle : ∀ n, (A n - A₀ n).PosSemidef) (Δ : ℝ)
    (hgap : ∀ n, (A₀ n - Δ • (1 : Matrix nf nf ℝ)).PosSemidef) (hΔ : (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2 ≤ Δ)
    (Pr : ℕ → Measure (Fin 6 → ℝ)) [hPr : ∀ n, IsFiniteMeasure (Pr n)]
    (hYm : ∀ n, Measurable (Y n))
    (hY2 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 2) (Pn n))
    (hY3 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 3) (Pn n))
    (hY4 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 4) (Pn n))
    (hm2 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 2 ∂(Pn n)) ≤
      (1 / 2) * Real.sqrt (42 * 44) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2)
    (hm3 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 3 ∂(Pn n)) ≤
      Real.sqrt (42 * 44 * 46 / 8) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 3)
    (hm4 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 4 ∂(Pn n)) ≤
      (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 4)
    (V : ℕ → (Fin 6 → ℝ) × Ω → ℝ) (hVm : ∀ n, Measurable (V n))
    (hV : ∀ n p, |V n p| ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n / 4 * 9 *
      FastSector.vbound p.1 (Y n p.2))
    (f : ℕ → nf → (Fin 6 → ℝ) × Ω → ℝ) (hfm : ∀ n i, Measurable (f n i))
    (hfi : ∀ n i k, Integrable (fun p => f n i p * f n k p) ((Pr n).prod (Pn n)))
    (hfo : ∀ n i k, ∫ p, f n i p * f n k p ∂((Pr n).prod (Pn n)) = if i = k then 1 else 0)
    [DecidableEq m] (g : ℕ → m → (Fin 6 → ℝ) → ℝ) (hgm : ∀ n j, Measurable (g n j))
    (hg0 : ∀ n j k, Integrable (fun u => g n j u * g n k u * 1) (Pr n))
    (hg1 : ∀ n j k, Integrable (fun u => g n j u * g n k u * (u ⬝ᵥ u)) (Pr n))
    (hg2 : ∀ n j k, Integrable (fun u => g n j u * g n k u * (u ⬝ᵥ u) ^ 2) (Pr n))
    (hgo : ∀ n j k, ∫ u, g n j u * g n k u ∂(Pr n) = if j = k then 1 else 0)
    (hWdef : ∀ n, W n = FastSector.Wmix ((Pr n).prod (Pn n)) (f n) (g n) (V n))
    (ν lam b : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 ≤ b n)
    (hwin8 : ∀ n, 8 * ν n * b n ^ 2 ≤ lam n * 1 ^ 2)
    (Q : ℕ → (Fin 6 → ℝ) → ℝ) (hQ : ∀ n u, 1 * (u ⬝ᵥ u) ≤ Q n u)
    (hgQ : ∀ n j k, Integrable (fun u => g n j u * g n k u * Q n u ^ 2) (Pr n))
    (hE : ∀ n x, ∫ u, FastSector.Gx (g n) x u ^ 2 *
      (ν n * lam n * Q n u ^ 2 / (4 * 8) - ν n * b n / 2 * (u ⬝ᵥ u)) ∂(Pr n) ≤
        (0 + 1 / 2) * ∫ u, FastSector.Gx (g n) x u ^ 2 ∂(Pr n))
    (hγ4 : ∀ n, 0 ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n →
      0 < QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n ∧
        QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n ≤ ν n * lam n)
    (Ls : ℕ → Matrix m m ℝ → ℝ) (Ks : ℝ) (hLs : ∀ n, ExtractionNorm (Ls n) Ks)
    (hKs0 : 0 ≤ Ks * Δ) (hKs : Ks * Δ ≤ 1e30)
    (hsS : ∀ n, s n = -Ls n ((W n)ᵀ * (A n)⁻¹ * W n))
    (Lg : ℕ → Matrix m m ℝ → (ι → ℝ)) (Cg : ℝ) (hLg : ∀ n, ExtractionNorm (Lg n) Cg)
    (hCg : 0 ≤ Cg * Δ) (hGS : ∀ n, G n = Lg n ((W n)ᵀ * (A n)⁻¹ * W n)) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun (QEG.PaperVN.ShearCell.kpShear (yS 0)) (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * (Cg * Δ) *
        QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0 ^ 2)  := by
  classical
  have hγ1 : QEG.N.Principle.gammaQEG ≤ 1 := by linarith [QEG.N.Principle.gammaQEG_window.2]
  have hy00 : 0 ≤ y 0 := by rw [hy0]; exact (hm 0).1
  have htd := trace_domain κ QEG.N.Principle.gammaQEG hκ QEG.N.Principle.gammaQEG_pos hγ1 y yS r
    hy00 hr hy
  have hwin : ∀ n, -(1 / 2) ≤ y n ∧ -(1 / 2) ≤ yS n := fun n =>
    ⟨by linarith [htd n], hwinS n⟩
  set GU : ℕ → ℝ := fun n => QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n with hGU
  set UU : ℕ → ℝ := fun n => QEG.N.Gravity.Mixing.U2 1 64 (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n)
    with hUU
  have hg8 : ∀ k, |QEG.PaperVN.ShearCell.tadShear κ (y k) (yS k) + rS k| ≤ 8 := by
    intro k
    have h1 := QEG.PaperVN.ShearCell.tadShear_bound hκ hκ1 (hwin k).1 (hwin k).2
    have h2 := hrS k
    have h3 := abs_add_le (QEG.PaperVN.ShearCell.tadShear κ (y k) (yS k)) (rS k)
    linarith
  have hx := QEG.PaperVN.ShearCell.shear_compensation yS _ MS hg8 hyS hMS
  have hx1 : max (-yS 0) 0 < 1 := max_lt (by linarith [neg_abs_le (yS 0)]) (by norm_num)
  have hpos : 0 < 1 - max (-yS 0) 0 := by linarith
  have hs0 : 0 < QEG.PaperVN.ShearCell.sCell (yS 0) := by
    unfold QEG.PaperVN.ShearCell.sCell; positivity
  set sc := QEG.PaperVN.ShearCell.sCell (yS 0) with hsc
  set M2 : ℝ := (1 / 2) * Real.sqrt (42 * 44) / sc ^ 2
  set M3 : ℝ := Real.sqrt (42 * 44 * 46 / 8) / sc ^ 3
  set M4 : ℝ := (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) / sc ^ 4
  have hM2 : 0 ≤ M2 := by positivity
  have hM3 : 0 ≤ M3 := by positivity
  have hM4 : 0 ≤ M4 := by positivity
  have hU0 : ∀ n, 0 ≤ UU n := fun n => by simp only [hUU, QEG.N.Gravity.Mixing.U2]; positivity
  let m2 : ℕ → ℝ := fun n => if 0 ≤ GU n then M2 else 0
  let m3 : ℕ → ℝ := fun n => if 0 ≤ GU n then M3 else 0
  let m4 : ℕ → ℝ := fun n => if 0 ≤ GU n then M4 else 0
  let a2 : ℕ → ℝ := fun n => if 0 ≤ GU n then UU n else 0
  let a1 : ℕ → ℝ := fun n => if 0 ≤ GU n then Real.sqrt (UU n) else 0
  let X : ℕ → ℝ := fun n => if 0 ≤ GU n then
    GU n * 9 * (M4 / 4 + 3 * M2 * UU n / 16 + M3 * Real.sqrt (UU n) / Real.sqrt 8) else 0
  have hX0 : ∀ n, 0 ≤ X n := fun n => by
    simp only [X]; split_ifs with h
    · have := hU0 n; positivity
    · exact le_refl 0
  -- the vertex norm, derived
  have hWX : ∀ n x, (W n *ᵥ x) ⬝ᵥ (W n *ᵥ x) ≤ X n ^ 2 * (x ⬝ᵥ x) := by
    intro n x
    rw [hWdef n]
    by_cases hG : 0 ≤ GU n
    · obtain ⟨hgl, hgle⟩ := hγ4 n hG
      have hγ' : 0 < ν n * lam n := mul_pos (hν n) (hlam n)
      -- window moments of every slow state
      have hwm : ∀ x : m → ℝ, ∫ u, FastSector.Gx (g n) x u ^ 2 * (u ⬝ᵥ u) ^ 2 ∂(Pr n) ≤
            UU n ^ 2 * (x ⬝ᵥ x) ∧
          ∫ u, FastSector.Gx (g n) x u ^ 2 * (u ⬝ᵥ u) ∂(Pr n) ≤ UU n * (x ⬝ᵥ x) := by
        intro x
        have hw := FastSector.window_moments (Pr n) (hν n) (hlam n) one_pos (hb n)
          (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) < 0 + 1) (hwin8 n) (Q n)
          (fun u => FastSector.Gx (g n) x u ^ 2) (fun u => sq_nonneg _) (hQ n)
          (by simpa using FastSector.Gx_sq_integrable (Pr n) (g n) x (fun _ => 1) (hg0 n))
          (FastSector.Gx_sq_integrable (Pr n) (g n) x _ (hgQ n))
          (FastSector.Gx_sq_integrable (Pr n) (g n) x _ (hg1 n))
          (FastSector.Gx_sq_integrable (Pr n) (g n) x _ (hg2 n)) (hE n x)
        have hg0' : ∀ j k, Integrable (fun u => g n j u * g n k u) (Pr n) := fun j k => by
          simpa using hg0 n j k
        rw [FastSector.Gx_norm (Pr n) (g n) x hg0' (hgo n)] at hw
        have e64 : (8 : ℝ) * 8 * (0 + 1) = 64 := by norm_num
        rw [e64] at hw
        have hmono : QEG.N.Gravity.Mixing.U2 1 64 (ν n * lam n) ≤ UU n :=
          FastSector.U2_anti one_pos (by norm_num) hgl hgle
        have hU' : 0 ≤ QEG.N.Gravity.Mixing.U2 1 64 (ν n * lam n) := by
          unfold QEG.N.Gravity.Mixing.U2; positivity
        have hxx : 0 ≤ x ⬝ᵥ x := by
          simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
        constructor
        · refine hw.1.trans (mul_le_mul_of_nonneg_right ?_ hxx)
          exact pow_le_pow_left₀ hU' hmono 2
        · exact hw.2.trans (mul_le_mul_of_nonneg_right hmono hxx)
      have hxs : ∀ x : m → ℝ, 0 ≤ x ⬝ᵥ x := fun x => by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hA2 : ∀ x : m → ℝ, √(∫ u, FastSector.Gx (g n) x u ^ 2 * (u ⬝ᵥ u) ^ 2 ∂(Pr n)) ≤
          UU n * √(x ⬝ᵥ x) := fun x => by
        calc √(∫ u, FastSector.Gx (g n) x u ^ 2 * (u ⬝ᵥ u) ^ 2 ∂(Pr n))
            ≤ √(UU n ^ 2 * (x ⬝ᵥ x)) := Real.sqrt_le_sqrt (hwm x).1
          _ = UU n * √(x ⬝ᵥ x) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hU0 n)]
      have hA1 : ∀ x : m → ℝ, √(∫ u, FastSector.Gx (g n) x u ^ 2 * (u ⬝ᵥ u) ∂(Pr n)) ≤
          √(UU n) * √(x ⬝ᵥ x) := fun x => by
        rw [← Real.sqrt_mul (hU0 n)]; exact Real.sqrt_le_sqrt (hwm x).2
      have := FastSector.vertex_operator (Pr n) (Pn n) (Y n) (hYm n) (GU n) hG (V n) (hVm n)
        (hV n) (hY2 n) (hY3 n) (hY4 n) (f n) (hfm n) (hfi n) (hfo n) (g n) (hgm n) (hg0 n)
        (hg1 n) (hg2 n) (hgo n) M2 M3 M4 (Real.sqrt (UU n)) (UU n) (Real.sqrt_nonneg _) (hU0 n)
        (hm2 n) (hm3 n) (hm4 n) hA1 hA2 x
      simp only [X, ite_true, hG]
      exact this
    · push Not at hG
      rw [FastSector.Wmix_zero _ (f n) (g n) (Y n) (GU n) hG (V n) (hV n)]
      simp only [zero_mulVec, dotProduct_zero]
      exact mul_nonneg (sq_nonneg _) (by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hm2' : ∀ n, 0 ≤ m2 n ∧ m2 n ≤ (1 / 2) * Real.sqrt (42 * 44) / sc ^ 2 := fun n => by
    simp only [m2]; split_ifs
    · exact ⟨hM2, le_refl _⟩
    · exact ⟨le_refl 0, hM2⟩
  have hm3' : ∀ n, 0 ≤ m3 n ∧ m3 n ≤ Real.sqrt (42 * 44 * 46 / 8) / sc ^ 3 := fun n => by
    simp only [m3]; split_ifs
    · exact ⟨hM3, le_refl _⟩
    · exact ⟨le_refl 0, hM3⟩
  have hm4' : ∀ n, 0 ≤ m4 n ∧ m4 n ≤ (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) / sc ^ 4 := fun n => by
    simp only [m4]; split_ifs
    · exact ⟨hM4, le_refl _⟩
    · exact ⟨le_refl 0, hM4⟩
  have ha2' : ∀ n, 0 ≤ a2 n ∧ a2 n ≤ UU n := fun n => by
    simp only [a2]; split_ifs
    · exact ⟨hU0 n, le_refl _⟩
    · exact ⟨le_refl 0, hU0 n⟩
  have ha1' : ∀ n, 0 ≤ a1 n ∧ a1 n ≤ Real.sqrt (UU n) := fun n => by
    simp only [a1]; split_ifs
    · exact ⟨Real.sqrt_nonneg _, le_refl _⟩
    · exact ⟨le_refl 0, Real.sqrt_nonneg _⟩
  have hXm : ∀ n, X n ≤ GU n * 3 ^ 2 *
      (m4 n / 4 + 3 * m2 n * a2 n / 16 + m3 n * a1 n / Real.sqrt 8) := fun n => by
    simp only [X, m2, m3, m4, a1, a2]
    split_ifs with h
    · norm_num
    · simp
  exact master_flow_carrier_vertex u hu0 hu1 hu2 κ hκ hκ1 μ μS s hm yS r y hy0 hwin hr hy hlim hzp
    rS hrS hyS MS hMS Pn hP Y hsum hW hflowB R J rk hrk hJdef G hR W A A₀ hA hA₀ hle Δ hgap hΔ
    X hX0 hWX m2 m3 m4 a1 a2 hm2' hm3' hm4' ha2' ha1' hXm Ls Ks hLs hKs0 hKs hsS Lg Cg hLg hCg hGS

end QEG.PaperVN.Blocking
