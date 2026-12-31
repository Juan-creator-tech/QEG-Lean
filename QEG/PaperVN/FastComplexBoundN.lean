module

public import QEG.PaperVN.FastComplexN

/-!
# Bounds on the vertex at general complex retained field (Paper V, Supplement, Lemma S1.44, steps «Positivity» and
«Rank-one Feshbach map»: «the Cauchy–Schwarz inequality in each channel bounds the form by `(9/2)γ|a||b||c||d|`»,
«`|V(u)| ≤ 36γ Σ_c(|y_c|⁴ + 1/4)`», for complex `u` with `|u| ≤ 1`)

* `nc`, `absv`: the Hermitian norm of a complex retained vector and the vector of moduli;
* `pairc_le`, `Ppairc_le`, `T4c_Lam_le`: `|Λ(a, b, c, d)| ≤ 54g |a||b||c||d|` at complex arguments (the real
  inequality `pair_le` applied to the moduli);
* `cellc_le`, `vertC_le`: the pointwise bound `|V(w)| ≤ 18g Σ_c(|y_c|⁴ + 1/4)` for `|w| ≤ 1/√8`;
* `vac_vectorC`: the vacuum vector `V(w)|0⟩` obeys the same bound `(18g)² · 64 · M` as on the real lines.
-/

@[expose] public section

namespace QEG.PaperVN.FastComplexBound

open MeasureTheory Matrix QEG.PaperVN.FastSector QEG.N.Gravity.QuarticBeta QEG.PaperVN.FastCell
  QEG.PaperVN.FastComplex QEG.PaperVN.FastVertex QEG.PaperVN.EtaRemainder

/-- the vector of moduli -/
noncomputable def absv (a : Fin 6 → ℂ) : Fin 6 → ℝ := fun i => ‖a i‖

/-- the Hermitian norm of a complex retained vector -/
noncomputable def nc (a : Fin 6 → ℂ) : ℝ := nrm (absv a)

theorem nc_nonneg (a : Fin 6 → ℂ) : 0 ≤ nc a := nrm_nonneg _

theorem shc_le (a b : Fin 6 → ℂ) : ‖shc a b‖ ≤ sh (absv a) (absv b) := by
  unfold shc sh absv
  refine (norm_add_le _ _).trans ?_
  gcongr
  · refine (norm_add_le _ _).trans ?_
    gcongr
    · refine (norm_add_le _ _).trans ?_
      gcongr
      · refine (norm_add_le _ _).trans ?_
        gcongr <;> exact (norm_mul _ _).le
      · exact (norm_mul _ _).le
    · exact (norm_mul _ _).le
  · exact (norm_mul _ _).le

theorem sh_absv_nonneg (a b : Fin 6 → ℂ) : 0 ≤ sh (absv a) (absv b) := by
  unfold sh absv; positivity

/-- `3|a₀||b₀| + |sh(a, b)| ≤ 3|a||b|` at complex arguments -/
theorem pairc_le (a b : Fin 6 → ℂ) : 3 * (‖a 0‖ * ‖b 0‖) + ‖shc a b‖ ≤ 3 * (nc a * nc b) := by
  have h := pair_le (absv a) (absv b)
  rw [abs_of_nonneg (sh_absv_nonneg a b)] at h
  have e0 : |absv a 0| * |absv b 0| = ‖a 0‖ * ‖b 0‖ := by
    simp [absv]
  rw [e0] at h
  have := shc_le a b
  unfold nc nrm
  linarith

theorem Ppairc_le {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g)
    (h2 : |uss| ≤ g) (a b c d : Fin 6 → ℂ) :
    ‖Ppairc utt uts uss a b c d‖ ≤ 18 * g * ((nc a * nc b) * (nc c * nc d)) := by
  have hab := pairc_le a b
  have hcd := pairc_le c d
  have key : ‖Ppairc utt uts uss a b c d‖ ≤
      2 * g * ((3 * (‖a 0‖ * ‖b 0‖) + ‖shc a b‖) * (3 * (‖c 0‖ * ‖d 0‖) + ‖shc c d‖)) := by
    unfold Ppairc
    have nr : ∀ x : ℝ, ‖(x : ℂ)‖ = |x| := fun x => by rw [Complex.norm_real, Real.norm_eq_abs]
    have e1 : ‖2 * (utt : ℂ) * (a 0 * b 0 * (c 0 * d 0))‖ ≤ 18 * g * (‖a 0‖ * ‖b 0‖ * (‖c 0‖ * ‖d 0‖)) := by
      simp only [norm_mul, nr]; norm_num
      have : 0 ≤ ‖a 0‖ * ‖b 0‖ * (‖c 0‖ * ‖d 0‖) := by positivity
      nlinarith
    have e2 : ‖(uts : ℂ) * (a 0 * b 0 * shc c d + shc a b * (c 0 * d 0))‖ ≤
        6 * g * (‖a 0‖ * ‖b 0‖ * ‖shc c d‖ + ‖shc a b‖ * (‖c 0‖ * ‖d 0‖)) := by
      rw [norm_mul, nr]
      have : ‖a 0 * b 0 * shc c d + shc a b * (c 0 * d 0)‖ ≤
          ‖a 0‖ * ‖b 0‖ * ‖shc c d‖ + ‖shc a b‖ * (‖c 0‖ * ‖d 0‖) := by
        refine (norm_add_le _ _).trans (le_of_eq ?_); simp [norm_mul]
      exact mul_le_mul h1 this (norm_nonneg _) (by positivity)
    have e3 : ‖2 * (uss : ℂ) * (shc a b * shc c d)‖ ≤ 2 * g * (‖shc a b‖ * ‖shc c d‖) := by
      simp only [norm_mul, nr]; norm_num
      have : 0 ≤ ‖shc a b‖ * ‖shc c d‖ := by positivity
      nlinarith
    calc _ ≤ ‖2 * (utt : ℂ) * (a 0 * b 0 * (c 0 * d 0)) + uts * (a 0 * b 0 * shc c d + shc a b * (c 0 * d 0))‖ +
          ‖2 * (uss : ℂ) * (shc a b * shc c d)‖ := norm_add_le _ _
      _ ≤ ‖2 * (utt : ℂ) * (a 0 * b 0 * (c 0 * d 0))‖ + ‖(uts : ℂ) * (a 0 * b 0 * shc c d + shc a b * (c 0 * d 0))‖ +
          ‖2 * (uss : ℂ) * (shc a b * shc c d)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by nlinarith
  refine key.trans ?_
  have p2 : 0 ≤ 3 * (‖c 0‖ * ‖d 0‖) + ‖shc c d‖ := by positivity
  have := mul_le_mul hab hcd p2 (by have := nc_nonneg a; have := nc_nonneg b; positivity)
  nlinarith

/-- **Quadrilinear norm of the chart at complex arguments**: `|Λ(a, b, c, d)| ≤ 54g |a||b||c||d|`. -/
theorem T4c_Lam_le {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g)
    (h2 : |uss| ≤ g) (a b c d : Fin 6 → ℂ) :
    ‖T4c (Lam utt uts uss) a b c d‖ ≤ 54 * g * ((nc a * nc b) * (nc c * nc d)) := by
  rw [T4c_Lam]
  have q1 := Ppairc_le hg h0 h1 h2 a b c d
  have q2 := Ppairc_le hg h0 h1 h2 a c b d
  have q3 := Ppairc_le hg h0 h1 h2 a d b c
  calc _ ≤ ‖Ppairc utt uts uss a b c d‖ + ‖Ppairc utt uts uss a c b d‖ + ‖Ppairc utt uts uss a d b c‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by
        have e2 : (nc a * nc c) * (nc b * nc d) = (nc a * nc b) * (nc c * nc d) := by ring
        have e3 : (nc a * nc d) * (nc b * nc c) = (nc a * nc b) * (nc c * nc d) := by ring
        rw [e2] at q2; rw [e3] at q3; linarith

theorem nc_add (a b : Fin 6 → ℂ) : nc (a + b) ≤ nc a + nc b := by
  have hle : ∀ i, absv (a + b) i ≤ (absv a + absv b) i := fun i => by
    simp only [absv, Pi.add_apply]; exact norm_add_le _ _
  have h1 : nrm (absv (a + b)) ≤ nrm (absv a + absv b) := by
    unfold nrm
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ absv (a + b) i := norm_nonneg _
    nlinarith [hle i]
  refine h1.trans ?_
  -- triangle inequality for the Euclidean norm of real vectors
  have := norm_add_le (WithLp.toLp 2 (absv a)) (WithLp.toLp 2 (absv b))
  have en : ∀ v : Fin 6 → ℝ, ‖WithLp.toLp 2 v‖ = nrm v := fun v => by
    rw [EuclideanSpace.norm_eq]; unfold nrm; congr 1
    simp [dotProduct, sq]
  rw [← WithLp.toLp_add, en, en, en] at this
  exact this

theorem nc_cpx (y : Fin 6 → ℝ) : nc (cpx y) = nrm y := by
  unfold nc absv nrm; congr 1; simp [dotProduct, cpx, Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self]

/-- **One cell at complex retained field**: `|(1/24) Q(ξ)| ≤ (9/4) g (|y| + |w|)⁴` for `ξ = w + y`. -/
theorem cellc_le {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g)
    (w : Fin 6 → ℂ) (y : Fin 6 → ℝ) :
    ‖(1 / 24 : ℂ) * T4c (Lam utt uts uss) (w + cpx y) (w + cpx y) (w + cpx y) (w + cpx y)‖ ≤
      9 / 4 * g * (nrm y + nc w) ^ 4 := by
  have hb := T4c_Lam_le hg h0 h1 h2 (w + cpx y) (w + cpx y) (w + cpx y) (w + cpx y)
  have hn : nc (w + cpx y) ≤ nrm y + nc w := by
    have := nc_add w (cpx y); rw [nc_cpx] at this; linarith
  have hn0 := nc_nonneg (w + cpx y)
  rw [norm_mul]
  have : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
  rw [this]
  have h4 : (nc (w + cpx y) * nc (w + cpx y)) * (nc (w + cpx y) * nc (w + cpx y)) ≤ (nrm y + nc w) ^ 4 := by
    have := pow_le_pow_left₀ hn0 hn 4
    calc _ = nc (w + cpx y) ^ 4 := by ring
      _ ≤ _ := this
  nlinarith

/-- **The pointwise vertex bound at complex retained field.** In the factor-two window, for `|w| ≤ 1/√8`,
`|V(w)(z)| ≤ 18 g Σ_c (|y_c|⁴ + 1/4)`. -/
theorem vertC_le {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g)
    {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) (z : Fin 42 → ℝ) :
    ‖vertC (Lam utt uts uss) w z‖ ≤ 18 * g * ∑ c, (nrm (fastEmb z c) ^ 4 + 1 / 4) := by
  unfold vertC
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (cellc_le hg h0 h1 h2 w (fastEmb z c)).trans ?_
  have := binom_shift_le (nrm_nonneg (fastEmb z c)) (nc_nonneg w) hw
  nlinarith

/-- **The vacuum vector at complex retained field**: the bound of the real lines holds for every `|w| ≤ 1/√8`. -/
theorem vac_vectorC {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (hχ : ChiSq6) {utt uts uss g : ℝ} (hg : 0 ≤ g)
    (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g) {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) :
    Integrable (fun z => ‖vertC (Lam utt uts uss) w z‖ ^ 2) (vac μτ μS) ∧
      ∫ z, ‖vertC (Lam utt uts uss) w z‖ ^ 2 ∂vac μτ μS ≤
        (18 * g) ^ 2 * 64 * (5760 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 4 +
          24 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 2 + 1 / 16) := by
  set M := 5760 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 4 +
    24 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 2 + 1 / 16
  have hint : ∀ c, Integrable (fun z => (nrm (fastEmb z c) ^ 4 + 1 / 4) ^ 2) (vac μτ μS) :=
    fun c => (vac_cell_moment hμ hχ c).1
  have hM : ∀ c, ∫ z, (nrm (fastEmb z c) ^ 4 + 1 / 4) ^ 2 ∂vac μτ μS ≤ M := fun c => (vac_cell_moment hμ hχ c).2
  set F : (Fin 42 → ℝ) → ℝ := fun z => (18 * g) ^ 2 * (8 * ∑ c, (nrm (fastEmb z c) ^ 4 + 1 / 4) ^ 2)
  have pt : ∀ z, ‖vertC (Lam utt uts uss) w z‖ ^ 2 ≤ F z := by
    intro z
    have b := vertC_le hg h0 h1 h2 hw z
    have c8 := QEG.UnifN.cells_sq_le (fun c => nrm (fastEmb z c) ^ 4 + 1 / 4)
    calc ‖vertC (Lam utt uts uss) w z‖ ^ 2 ≤ (18 * g * ∑ c, (nrm (fastEmb z c) ^ 4 + 1 / 4)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) b 2
      _ = (18 * g) ^ 2 * (∑ c, (nrm (fastEmb z c) ^ 4 + 1 / 4)) ^ 2 := by ring
      _ ≤ F z := by simp only [F]; gcongr
  have hF : Integrable F (vac μτ μS) :=
    ((integrable_finsetSum _ fun c _ => hint c).const_mul 8).const_mul _
  have hmeas : AEStronglyMeasurable (fun z => ‖vertC (Lam utt uts uss) w z‖ ^ 2) (vac μτ μS) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold vertC T4c fastEmb cpx; fun_prop
  have hI : Integrable (fun z => ‖vertC (Lam utt uts uss) w z‖ ^ 2) (vac μτ μS) :=
    hF.mono' hmeas (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pt z)
  refine ⟨hI, (integral_mono hI hF pt).trans ?_⟩
  simp only [F]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun c _ => hint c]
  have : ∑ c : Fin 8, ∫ z, (nrm (fastEmb z c) ^ 4 + 1 / 4) ^ 2 ∂vac μτ μS ≤ 8 * M := by
    calc _ ≤ ∑ _c : Fin 8, M := Finset.sum_le_sum fun c _ => hM c
      _ = 8 * M := by simp
  nlinarith [sq_nonneg (18 * g)]

/-! ## The real part of the vertex at general complex retained field -/

open QEG.PaperVN.QuarticStep

/-- the real and imaginary parts of a complex retained vector -/
noncomputable def rev (w : Fin 6 → ℂ) : Fin 6 → ℝ := fun i => (w i).re
noncomputable def imv (w : Fin 6 → ℂ) : Fin 6 → ℝ := fun i => (w i).im

theorem split_w (w : Fin 6 → ℂ) : w = cpx (rev w) + Complex.I • cpx (imv w) := by
  funext i
  simp only [rev, imv, cpx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm]; exact (Complex.re_add_im (w i)).symm

theorem nrm_imv_le (w : Fin 6 → ℂ) : nrm (imv w) ≤ nc w := by
  unfold nrm nc absv
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct, imv]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Complex.abs_im_le_norm (w i)
  have h0 := abs_nonneg (w i).im
  nlinarith [abs_mul_abs_self (w i).im]

/-- **The real part of a cell quartic at complex argument** `x + i w`: `Q(x) − 6Λ(x,x,w,w) + Q(w)`. -/
theorem re_T4c {T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ} (hT : Sym4 T) (x w : Fin 6 → ℝ) :
    (T4c T (cpx x + Complex.I • cpx w) (cpx x + Complex.I • cpx w) (cpx x + Complex.I • cpx w)
      (cpx x + Complex.I • cpx w)).re = T4 T x x x x - 6 * T4 T x x w w + T4 T w w w w := by
  rw [Qfc_add hT]
  simp only [T4c_smul1, T4c_smul2, T4c_smul3, T4c_smul4, T4c_cpx]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_im, Complex.add_im]
  norm_num
  ring

/-- **The real part of the vertex is bounded below at every complex retained field** `|w| ≤ 1/√8`
(the text's `ξ_c = x_c + iw_c`): `Re V(w)(z) ≥ −7.6·10⁵γ`. -/
theorem re_vertC_lower {γ utt uts uss : ℝ} (hγ : 0 ≤ γ) (l0 : 9 * γ / 2 ≤ utt) (l1 : 6 * γ / 2 ≤ uts)
    (l2 : γ / 2 ≤ uss) (h0 : |utt| ≤ 9 * (2 * γ)) (h1 : |uts| ≤ 6 * (2 * γ)) (h2 : |uss| ≤ 2 * γ)
    {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) (z : Fin 42 → ℝ) :
    -(7.6e5 * γ) ≤ (vertC (Lam utt uts uss) w z).re := by
  unfold vertC
  rw [Complex.re_sum]
  refine re_V_lower γ _ fun c => ?_
  set y := fastEmb z c
  set xv := rev w + y
  set wv := imv w
  have hsplit : w + cpx y = cpx xv + Complex.I • cpx wv := by
    conv_lhs => rw [split_w w]
    funext i; simp [xv, wv, cpx]; ring
  have hre : ((1 / 24 : ℂ) * T4c (Lam utt uts uss) (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)
      (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)).re =
      (T4c (Lam utt uts uss) (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)
      (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)).re / 24 := by
    simp [Complex.mul_re]; ring
  rw [hsplit, hre, re_T4c (Lam_sym4 utt uts uss)]
  have hW : Real.sqrt (wv ⬝ᵥ wv) ≤ 1 / Real.sqrt 8 := (nrm_imv_le w).trans hw
  refine cell_re_lower γ (Real.sqrt (xv ⬝ᵥ xv)) (Real.sqrt (wv ⬝ᵥ wv))
    (T4 (Lam utt uts uss) xv xv xv xv / 24) _ hγ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hW ?_ ?_
  · have := chart_lower hγ l0 l1 l2 xv
    rw [QEG.PaperVN.FastSector.Qf_T4] at this; linarith
  · have := re_shift_bound (by linarith : (0 : ℝ) ≤ 2 * γ) h0 h1 h2 xv wv
    have e : (T4 (Lam utt uts uss) xv xv xv xv - 6 * T4 (Lam utt uts uss) xv xv wv wv +
        T4 (Lam utt uts uss) wv wv wv wv) / 24 - T4 (Lam utt uts uss) xv xv xv xv / 24 =
        (-6 * T4 (Lam utt uts uss) xv xv wv wv + T4 (Lam utt uts uss) wv wv wv wv) / 24 := by ring
    rw [e]
    calc _ ≤ 9 / 4 * (2 * γ) * ((Real.sqrt (xv ⬝ᵥ xv) + Real.sqrt (wv ⬝ᵥ wv)) ^ 4 -
          Real.sqrt (xv ⬝ᵥ xv) ^ 4) := this
      _ = _ := by ring

end QEG.PaperVN.FastComplexBound
