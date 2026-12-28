module

public import Mathlib

/-!
# Paper IV, Section 11: comparison Hessian on the colour block, colour frame action

* `hessian_split`: for `X = A + S`, `Y = A' + S'` (`A, A'` skew, `S, S'` symmetric),
  `tr(XᵀY) = −tr(AA') + tr(SS') = −tr[(A+iS)(A'+iS')]`.
* `trace_ad_invariant`: `tr(UXU⁻¹ UYU⁻¹) = tr(XY)` (Ad-invariance of the trace form).
* `gellMann_orthonormal`: `tr(λ_aλ_b) = 2δ_ab`, so `T_a = iλ_a/2` satisfy `−2tr(T_aT_b) = δ_ab`.
* `colour_coupling`: `−¼h_cmp = −(1/4g²)h_c` with `h_c = 2h_cmp` forces `g² = 2`, `α_s = g²/4π = 1/2π`.
* `link_right_action`, `vertex_generator`: the frame action `V ↦ W_t⁻¹VW_s` is a right action, and its
  generator at a vertex is `VX` (outgoing) or `−XV` (incoming), with `β(XV) = ξ(V⁻¹XV)`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.ColourHessian

/-- The comparison Hessian on `𝔰𝔩(3,ℝ) = 𝔰𝔬(3) ⊕ Sym₀` and its image under `j_c(A+S) = A + iS`. -/
theorem hessian_split (A A' S S' : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ = -A) (hA' : A'ᵀ = -A')
    (hS : Sᵀ = S) (hS' : S'ᵀ = S') :
    ((A + S)ᵀ * (A' + S')).trace = -(A * A').trace + (S * S').trace ∧
    (((A.map Complex.ofReal + Complex.I • S.map Complex.ofReal) *
      (A'.map Complex.ofReal + Complex.I • S'.map Complex.ofReal)).trace) =
      (((A * A').trace - (S * S').trace : ℝ) : ℂ) + Complex.I * (((A * S').trace + (S * A').trace : ℝ) : ℂ) ∧
    (A * S').trace + (S * A').trace = 0 := by
  have hmix1 : (A * S').trace = 0 := by
    have h1 : (A * S').trace = ((A * S')ᵀ).trace := (trace_transpose _).symm
    rw [transpose_mul, hS', hA, Matrix.mul_neg, trace_neg, trace_mul_comm S' A] at h1; linarith
  have hmix2 : (S * A').trace = 0 := by
    have h1 : (S * A').trace = ((S * A')ᵀ).trace := (trace_transpose _).symm
    rw [transpose_mul, hS, hA', Matrix.neg_mul, trace_neg, trace_mul_comm A' S] at h1; linarith
  refine ⟨?_, ?_, by rw [hmix1, hmix2]; ring⟩
  · rw [transpose_add, hA, hS, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
      trace_add, Matrix.neg_mul, Matrix.neg_mul, trace_neg, trace_neg, hmix1]
    have : (S * A').trace = 0 := hmix2
    rw [this]; ring
  · have hm : ∀ M N : Matrix (Fin 3) (Fin 3) ℝ, (M.map Complex.ofReal * N.map Complex.ofReal).trace =
        ((M * N).trace : ℂ) := by
      intro M N; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.smul_mul, Matrix.mul_smul,
      trace_smul, smul_smul, hm, smul_eq_mul]
    push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Ad-invariance of the trace form. -/
theorem trace_ad_invariant (U X Y : Matrix (Fin 3) (Fin 3) ℂ) (hU : IsUnit U.det) :
    ((U * X * U⁻¹) * (U * Y * U⁻¹)).trace = (X * Y).trace := by
  have h : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  calc ((U * X * U⁻¹) * (U * Y * U⁻¹)).trace = (U * (X * (U⁻¹ * U) * Y * U⁻¹)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((X * (U⁻¹ * U) * Y * U⁻¹) * U).trace := trace_mul_comm _ _
    _ = (X * Y).trace := by
        rw [Matrix.mul_assoc _ U⁻¹ U, h, Matrix.mul_one]
        rw [Matrix.mul_one]

/-- Gell-Mann matrices. -/
noncomputable def gellMann : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 1, 0; 1, 0, 0; 0, 0, 0], !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0],
    !![1, 0, 0; 0, -1, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0],
    (1 / Real.sqrt 3 : ℂ) • !![1, 0, 0; 0, 1, 0; 0, 0, -2]]

/-- `tr(λ_aλ_b) = 2δ_ab`. -/
theorem gellMann_orthonormal (a b : Fin 8) :
    (gellMann a * gellMann b).trace = if a = b then 2 else 0 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3' : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
  fin_cases a <;> fin_cases b <;>
    simp [gellMann, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply] <;>
    first | norm_num | (field_simp; ring_nf; simp [Complex.I_sq] ; try (rw [h3]; norm_num)) | skip
  all_goals
    have hi : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = 1 / 3 := by
      rw [← mul_inv, ← sq, h3]; norm_num
    linear_combination (6 : ℂ) * hi

/-- The colour coupling: `−¼ h_cmp = −(1/(4g²)) h_c` with `h_c = 2h_cmp ≠ 0` forces `g² = 2`, and
`α_s = g²/(4π) = 1/(2π)`. -/
theorem colour_coupling {g2 h : ℝ} (hh : h ≠ 0) (hg : -(1 / 4) * h = -(1 / (4 * g2)) * (2 * h)) :
    g2 = 2 ∧ g2 / (4 * Real.pi) = 1 / (2 * Real.pi) := by
  have hg2 : g2 ≠ 0 := by
    rintro rfl; simp at hg; exact hh hg
  have : g2 = 2 := by field_simp at hg; linarith
  refine ⟨this, ?_⟩
  rw [this]; field_simp; ring

/-- The frame action on links is a right action. -/
theorem link_right_action {G : Type*} [Group G] (V Wt Ws Wt' Ws' : G) :
    Wt'⁻¹ * (Wt⁻¹ * V * Ws) * Ws' = (Wt * Wt')⁻¹ * V * (Ws * Ws') := by group

/-- Generator at a vertex: `d/dt V e^{tX}` and `d/dt e^{−tX} V` at `0` are `VX` and `−XV`; and
`β(XV) = ξ(V⁻¹XV)` for the left-trivialized momentum `ξ(Y) = β(VY)`. -/
theorem vertex_generator {𝕜 : Type*} [Field 𝕜] (V X : Matrix (Fin 3) (Fin 3) 𝕜) (hV : IsUnit V.det)
    (β : Matrix (Fin 3) (Fin 3) 𝕜 →ₗ[𝕜] 𝕜) : β (X * V) = β (V * (V⁻¹ * X * V)) := by
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.one_mul]

/-- Plaquette bounds: for unitary `W`, `−n ≤ Re tr W ≤ n`, so `0 ≤ n − Re tr W ≤ 2n`. -/
theorem plaquette_bounds {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : Wᴴ * W = 1) : -(Fintype.card n : ℝ) ≤ (W.trace).re ∧ (W.trace).re ≤ Fintype.card n := by
  have hcol : ∀ i, ∑ j, Complex.normSq (W j i) = 1 := by
    intro i
    have := congrArg (fun M => M i i) hW
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at this
    have h2 : ∑ j, (star (W j i) * W j i) = ∑ j, ((Complex.normSq (W j i) : ℝ) : ℂ) := by
      congr 1; funext j; rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [h2] at this; exact_mod_cast this
  have hle : ∀ i, |(W i i).re| ≤ 1 := by
    intro i
    have h1 : Complex.normSq (W i i) ≤ ∑ j, Complex.normSq (W j i) :=
      Finset.single_le_sum (f := fun j => Complex.normSq (W j i)) (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [hcol i] at h1
    have h2 : (W i i).re ^ 2 ≤ Complex.normSq (W i i) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (W i i).im]
    rw [abs_le]; constructor <;> nlinarith
  have hsum : (W.trace).re = ∑ i, (W i i).re := by simp [Matrix.trace, Complex.re_sum]
  rw [hsum]
  constructor
  · have : ∑ i : n, (-1 : ℝ) ≤ ∑ i, (W i i).re :=
      Finset.sum_le_sum (fun i _ => (abs_le.mp (hle i)).1)
    simpa using this
  · have : ∑ i, (W i i).re ≤ ∑ i : n, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => (abs_le.mp (hle i)).2)
    simpa using this

/-- For anti-Hermitian `X`, `Re tr X = 0` and `Re tr X³ = 0`; so the plaquette expansion starts at
`−½tr(F²)` (local limit of Thm S7.2, with the cited exponential series). -/
theorem antiherm_traces {n : Type*} [Fintype n] (X : Matrix n n ℂ) (hX : Xᴴ = -X) :
    (X.trace).re = 0 ∧ ((X * X * X).trace).re = 0 := by
  have key : ∀ Y : Matrix n n ℂ, Yᴴ = -Y → (Y.trace).re = 0 := by
    intro Y hY
    have h := congrArg Matrix.trace hY
    rw [trace_conjTranspose, trace_neg] at h
    have := congrArg Complex.re h
    simp at this; linarith
  refine ⟨key X hX, key _ ?_⟩
  rw [conjTranspose_mul, conjTranspose_mul, hX]; noncomm_ring

/-! ## Supplemental Lemma S7.3: groupoid holonomy (neutral copies) -/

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

/-- **Uniqueness of the holonomy functor**: a map from edge paths that sends the empty path to `1`,
a single edge to its value and concatenation to the reversed product is `V_{f_m} ⋯ V_{f_1}`. -/
theorem holonomy_unique {G Edge : Type*} [Monoid G] (V : Edge → G) (F : List Edge → G)
    (h0 : F [] = 1) (h1 : ∀ f, F [f] = V f) (hc : ∀ p q, F (p ++ q) = F q * F p) (p : List Edge) :
    F p = (p.map V).reverse.prod := by
  induction p with
  | nil => simp [h0]
  | cons f p ih =>
    have := hc [f] p
    simp only [List.singleton_append] at this
    rw [this, ih, h1]
    simp [List.prod_append]

/-! ## Supplemental Prop S7.6: common centre -/

/-- The central element `(e^{2πi/3}1₃, −1₂, e^{πi/3})` acts on labels `(t, s, q)` by
`e^{2πit/3}(−1)^s e^{πiq/3} = e^{πi(2t+3s+q)/3}`. -/
theorem central_phase (t s q : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * t / 3) * (-1 : ℂ) ^ s * Complex.exp (Real.pi * Complex.I * q / 3) =
      Complex.exp (Real.pi * Complex.I * (2 * t + 3 * s + q) / 3) := by
  have hs : (-1 : ℂ) ^ s = Complex.exp (Real.pi * Complex.I * s) := by
    rw [show (Real.pi : ℂ) * Complex.I * s = s * (Real.pi * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hs, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

/-- `q = 6Y` for the hypercharges of Thm 11.16 and `Y_Φ = 1/2`, and `2t + 3s + q ≡ 0 (mod 6)`. -/
theorem centre_labels :
    ((6 : ℚ) * (1 / 6), (6 : ℚ) * (2 / 3), (6 : ℚ) * (-1 / 3), (6 : ℚ) * (-1 / 2), (6 : ℚ) * (-1),
      (6 : ℚ) * 0, (6 : ℚ) * (1 / 2)) = (1, 4, -2, -3, -6, 0, 3) ∧
    (∀ x ∈ ([(1, 1, 1), (1, 0, 4), (1, 0, -2), (0, 1, -3), (0, 0, -6), (0, 0, 0), (0, 1, 3)] :
      List (ℤ × ℤ × ℤ)), (2 * x.1 + 3 * x.2.1 + x.2.2) % 6 = 0) := by
  refine ⟨by norm_num, by decide⟩

/-- `e^{πik/3} = 1` when `6 ∣ k`; the generator has order six. -/
theorem centre_trivial (k : ℤ) (hk : 6 ∣ k) : Complex.exp (Real.pi * Complex.I * k / 3) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show (Real.pi : ℂ) * Complex.I * ((6 * m : ℤ) : ℂ) / 3 = m * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

/-- Order six: `e^{πik/3} = 1` iff `6 ∣ k`, so the generator generates `ℤ₆`, with subgroups
`ℤ₃`, `ℤ₂`, `{1}`. -/
theorem centre_order_six (k : ℤ) : Complex.exp (Real.pi * Complex.I * k / 3) = 1 ↔ 6 ∣ k := by
  refine ⟨fun h => ?_, centre_trivial k⟩
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (k : ℂ) = 6 * m := by
    have h2 : (Real.pi : ℂ) * Complex.I * (k - 6 * m) = 0 := by linear_combination 3 * hm
    rcases mul_eq_zero.mp h2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hpi
      · exact absurd h Complex.I_ne_zero
    · linear_combination h
  exact ⟨m, by exact_mod_cast this⟩

end QEG.PaperIV.ColourHessian
