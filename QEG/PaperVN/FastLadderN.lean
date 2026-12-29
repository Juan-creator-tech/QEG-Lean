module

public import QEG.PaperVN.FastHermiteN

/-!
# The ladder operators of the fast modes on few-quanta vectors (Paper V, Supplement, Lemma S1.44, step
«Explicit remainder»)

In the occupation-number basis of the Fock space of the fast block, the lowering and raising operators of mode `j`
act by `(a_j c)_k = √(k_j+1) c_{k+1_j}` and `(a_j† c)_k = √k_j c_{k−1_j}`; multiplication by the mode coordinate is
`σ_j(a_j + a_j†)` (the three-term recurrence of `HermiteONB`). On vectors with at most `M` quanta (`HasDeg M`):

* `low`, `low_norm`, `low_deg`: `‖a_j c‖² ≤ M ‖c‖²`, and `a_j c` has at most `M` quanta;
* `rai`, `rai_norm`, `rai_deg`: `‖a_j† c‖² ≤ (M+1) ‖c‖²`, and `a_j† c` has at most `M + 1` quanta;
* `xop`, `xop_norm`, `xop_deg`: `‖z_j c‖ ≤ σ_j(√M + √(M+1)) ‖c‖`, at most `M + 1` quanta;
* `xop2_norm`: `‖z_j² c‖ ≤ (4M + 8) σ_j² ‖c‖`, the bound `‖y_j²ψ‖ ≤ (4M+8)‖ψ‖/(2ω_j)` of the text.
-/

@[expose] public section

namespace QEG.PaperVN.FastLadder

open QEG.PaperVN.FastFock

/-- the total number of quanta of an occupation vector -/
def quanta (k : Fin 42 → ℕ) : ℕ := ∑ i, k i

/-- a Fock vector with at most `M` quanta -/
def HasDeg (M : ℕ) (c : Fock) : Prop := ∀ k, M < quanta k → c k = 0

/-- one quantum of mode `j` -/
def e1 (j : Fin 42) : Fin 42 → ℕ := Pi.single j 1

theorem quanta_add_e1 (k : Fin 42 → ℕ) (j : Fin 42) : quanta (k + e1 j) = quanta k + 1 := by
  unfold quanta e1
  simp [Finset.sum_add_distrib]

theorem add_e1_apply (k : Fin 42 → ℕ) (j : Fin 42) : (k + e1 j) j = k j + 1 := by
  simp [e1]

theorem add_e1_injective (j : Fin 42) : Function.Injective fun k : Fin 42 → ℕ => k + e1 j :=
  fun _ _ h => add_right_cancel h

/-- every occupation vector with `k_j ≥ 1` is a vector plus one quantum of mode `j` -/
theorem eq_add_e1 {k : Fin 42 → ℕ} {j : Fin 42} (hk : k j ≠ 0) : k - e1 j + e1 j = k := by
  funext i
  by_cases h : i = j
  · subst h; simp [e1]; omega
  · simp [e1, h]

/-- the squared norm of a Fock vector as a sum over the occupation numbers -/
theorem norm_sq_eq (c : Fock) : ‖c‖ ^ 2 = ∑' k, ‖c k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
  simp only [ENNReal.toReal_ofNat] at h
  exact_mod_cast h

theorem summable_sq (c : Fock) : Summable fun k => ‖c k‖ ^ 2 := by
  have := (lp.memℓp c).summable (p := 2) (by norm_num)
  simpa using this

theorem le_quanta (k : Fin 42 → ℕ) (j : Fin 42) : k j ≤ quanta k :=
  Finset.single_le_sum (f := fun i => k i) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

/-- on a vector with at most `M` quanta, `k_j ‖c_k‖² ≤ M ‖c_k‖²` -/
theorem weight_le {M : ℕ} {c : Fock} (hc : HasDeg M c) (k : Fin 42 → ℕ) (j : Fin 42) :
    (k j : ℝ) * ‖c k‖ ^ 2 ≤ M * ‖c k‖ ^ 2 := by
  by_cases h : M < quanta k
  · rw [hc k h]; simp
  · push Not at h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_quanta k j).trans h) (sq_nonneg _)

theorem memℓp_of_sq {f : (Fin 42 → ℕ) → ℂ} (hf : Summable fun k => ‖f k‖ ^ 2) :
    Memℓp f 2 := memℓp_gen (by simpa using hf)

/-! ## Lowering -/

theorem weighted_summable {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) :
    Summable fun k => (k j : ℝ) * ‖c k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun k => by positivity) (fun k => weight_le hc k j) ((summable_sq c).mul_left (M : ℝ))

theorem low_summable {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) :
    Summable fun k => ‖(Real.sqrt ((k j : ℝ) + 1) : ℂ) * c (k + e1 j)‖ ^ 2 := by
  have hs := (weighted_summable hc j).comp_injective (add_e1_injective j)
  refine hs.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), add_e1_apply]; push_cast; ring

/-- the lowering operator of mode `j` on a vector with at most `M` quanta -/
noncomputable def low {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) : Fock :=
  ⟨fun k => (Real.sqrt ((k j : ℝ) + 1) : ℂ) * c (k + e1 j), memℓp_of_sq (low_summable hc j)⟩

theorem low_apply {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) (k : Fin 42 → ℕ) :
    low hc j k = (Real.sqrt ((k j : ℝ) + 1) : ℂ) * c (k + e1 j) := rfl

theorem low_deg {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) : HasDeg M (low hc j) := by
  intro k hk
  rw [low_apply, hc (k + e1 j) (by rw [quanta_add_e1]; omega), mul_zero]

/-- **`‖a_j c‖² ≤ M ‖c‖²`.** -/
theorem low_norm {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) : ‖low hc j‖ ^ 2 ≤ M * ‖c‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq]
  have e : (fun k => ‖low hc j k‖ ^ 2) = fun k => (fun k' => (k' j : ℝ) * ‖c k'‖ ^ 2) (k + e1 j) := by
    funext k
    show _ = ((k + e1 j) j : ℝ) * ‖c (k + e1 j)‖ ^ 2
    rw [low_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity), add_e1_apply]; push_cast; ring
  rw [e, (add_e1_injective j).tsum_eq (f := fun k' => (k' j : ℝ) * ‖c k'‖ ^ 2), ← tsum_mul_left]
  · exact Summable.tsum_le_tsum (fun k => weight_le hc k j) (weighted_summable hc j) ((summable_sq c).mul_left (M : ℝ))
  · intro k hk
    have hkj : k j ≠ 0 := by
      intro h0; apply hk; simp [h0]
    exact ⟨k - e1 j, eq_add_e1 hkj⟩

/-! ## Raising -/

/-- the coordinates of the raised vector -/
noncomputable def raiF (c : Fock) (j : Fin 42) (k : Fin 42 → ℕ) : ℂ :=
  if k j = 0 then 0 else (Real.sqrt (k j) : ℂ) * c (k - e1 j)

theorem raiF_add (c : Fock) (j : Fin 42) (k : Fin 42 → ℕ) :
    raiF c j (k + e1 j) = (Real.sqrt ((k j : ℝ) + 1) : ℂ) * c k := by
  unfold raiF
  rw [if_neg (show ¬ (k + e1 j) j = 0 by rw [add_e1_apply]; omega), add_e1_apply, show k + e1 j - e1 j = k by funext i; simp]
  push_cast; rfl

theorem raiF_support (c : Fock) (j : Fin 42) :
    Function.support (fun k => ‖raiF c j k‖ ^ 2) ⊆ Set.range fun k => k + e1 j := by
  intro k hk
  have hkj : k j ≠ 0 := by
    intro h0; apply hk; simp [raiF, h0]
  exact ⟨k - e1 j, eq_add_e1 hkj⟩

theorem raiF_off (c : Fock) (j : Fin 42) :
    ∀ k ∉ Set.range (fun k => k + e1 j), ‖raiF c j k‖ ^ 2 = 0 := by
  intro k hk
  by_contra h
  exact hk (raiF_support c j h)

theorem raiF_sq_add (c : Fock) (j : Fin 42) (k : Fin 42 → ℕ) :
    ‖raiF c j (k + e1 j)‖ ^ 2 = (k j : ℝ) * ‖c k‖ ^ 2 + ‖c k‖ ^ 2 := by
  rw [raiF_add, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  ring

theorem rai_summable {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) :
    Summable fun k => ‖raiF c j k‖ ^ 2 := by
  refine ((add_e1_injective j).summable_iff (raiF_off c j)).mp ?_
  have := (weighted_summable hc j).add (summable_sq c)
  refine this.congr fun k => ?_
  simp only [Function.comp_apply, raiF_sq_add]

/-- the raising operator of mode `j` on a vector with at most `M` quanta -/
noncomputable def rai {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) : Fock :=
  ⟨raiF c j, memℓp_of_sq (rai_summable hc j)⟩

theorem rai_apply {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) (k : Fin 42 → ℕ) :
    rai hc j k = raiF c j k := rfl

theorem rai_deg {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) : HasDeg (M + 1) (rai hc j) := by
  intro k hk
  rw [rai_apply]; unfold raiF
  split_ifs with h0
  · rfl
  · rw [hc (k - e1 j) ?_, mul_zero]
    have := quanta_add_e1 (k - e1 j) j
    rw [eq_add_e1 h0] at this; omega

/-- **`‖a_j† c‖² ≤ (M+1) ‖c‖²`.** -/
theorem rai_norm {M : ℕ} {c : Fock} (hc : HasDeg M c) (j : Fin 42) :
    ‖rai hc j‖ ^ 2 ≤ (M + 1) * ‖c‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq]
  show ∑' k, ‖raiF c j k‖ ^ 2 ≤ _
  rw [← (add_e1_injective j).tsum_eq (raiF_support c j)]
  simp only [raiF_sq_add]
  rw [Summable.tsum_add (weighted_summable hc j) (summable_sq c), add_mul, one_mul, ← tsum_mul_left]
  exact add_le_add_left
    (Summable.tsum_le_tsum (fun k => weight_le hc k j) (weighted_summable hc j) ((summable_sq c).mul_left (M : ℝ))) _

/-! ## The mode coordinate -/

theorem HasDeg.mono {M N : ℕ} {c : Fock} (hc : HasDeg M c) (h : M ≤ N) : HasDeg N c :=
  fun k hk => hc k (lt_of_le_of_lt h hk)

theorem HasDeg.add {M : ℕ} {c d : Fock} (hc : HasDeg M c) (hd : HasDeg M d) : HasDeg M (c + d) := by
  intro k hk; simp [hc k hk, hd k hk]

theorem HasDeg.smul {M : ℕ} {c : Fock} (hc : HasDeg M c) (a : ℂ) : HasDeg M (a • c) := by
  intro k hk; simp [hc k hk]

/-- multiplication by the mode coordinate `z_j = σ_j(a_j + a_j†)` on a vector with at most `M` quanta -/
noncomputable def xop {M : ℕ} {c : Fock} (hc : HasDeg M c) (σ : ℝ) (j : Fin 42) : Fock :=
  (σ : ℂ) • (low hc j + rai hc j)

theorem xop_deg {M : ℕ} {c : Fock} (hc : HasDeg M c) (σ : ℝ) (j : Fin 42) : HasDeg (M + 1) (xop hc σ j) :=
  (((low_deg hc j).mono (Nat.le_succ M)).add (rai_deg hc j)).smul _

theorem norm_le_sqrt_mul {x : Fock} {c : Fock} {K : ℝ} (h : ‖x‖ ^ 2 ≤ K * ‖c‖ ^ 2) :
    ‖x‖ ≤ Real.sqrt K * ‖c‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

/-- **`‖z_j c‖ ≤ σ_j(√M + √(M+1)) ‖c‖`.** -/
theorem xop_norm {M : ℕ} {c : Fock} (hc : HasDeg M c) {σ : ℝ} (hσ : 0 ≤ σ) (j : Fin 42) :
    ‖xop hc σ j‖ ≤ σ * (Real.sqrt M + Real.sqrt (M + 1)) * ‖c‖ := by
  unfold xop
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hσ
  have a := norm_le_sqrt_mul (low_norm hc j)
  have b := norm_le_sqrt_mul (rai_norm hc j)
  linarith

/-- **`‖z_j² c‖ ≤ (4M + 8) σ_j² ‖c‖`** on a vector with at most `M` quanta. -/
theorem xop2_norm {M : ℕ} {c : Fock} (hc : HasDeg M c) {σ : ℝ} (hσ : 0 ≤ σ) (j : Fin 42) :
    ‖xop (xop_deg hc σ j) σ j‖ ≤ (4 * M + 8) * σ ^ 2 * ‖c‖ := by
  have h1 := xop_norm (xop_deg hc σ j) hσ j
  have h2 := xop_norm hc hσ j
  push_cast at h1
  set m : ℝ := (M : ℝ) with hmdef
  have hm : 0 ≤ m := Nat.cast_nonneg M
  have s2 : Real.sqrt (m + 2) ^ 2 = m + 2 := Real.sq_sqrt (by linarith)
  have b1 : Real.sqrt (m + 1) + Real.sqrt (m + 1 + 1) ≤ 2 * Real.sqrt (m + 2) := by
    have := Real.sqrt_le_sqrt (show m + 1 ≤ m + 2 by linarith)
    rw [show m + 1 + 1 = m + 2 by ring]; linarith
  have b2 : Real.sqrt m + Real.sqrt (m + 1) ≤ 2 * Real.sqrt (m + 2) := by
    have := Real.sqrt_le_sqrt (show m ≤ m + 2 by linarith)
    have := Real.sqrt_le_sqrt (show m + 1 ≤ m + 2 by linarith)
    linarith
  have hc0 := norm_nonneg c
  have hs : 0 ≤ Real.sqrt (m + 2) := Real.sqrt_nonneg _
  calc _ ≤ σ * (Real.sqrt (m + 1) + Real.sqrt (m + 1 + 1)) * ‖xop hc σ j‖ := h1
    _ ≤ σ * (2 * Real.sqrt (m + 2)) * (σ * (2 * Real.sqrt (m + 2)) * ‖c‖) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = (4 * m + 8) * σ ^ 2 * ‖c‖ := by
        have : σ * (2 * Real.sqrt (m + 2)) * (σ * (2 * Real.sqrt (m + 2)) * ‖c‖) =
            4 * Real.sqrt (m + 2) ^ 2 * σ ^ 2 * ‖c‖ := by ring
        rw [this, s2]; ring

end QEG.PaperVN.FastLadder
