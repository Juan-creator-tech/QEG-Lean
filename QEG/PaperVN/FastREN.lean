module

public import QEG.PaperVN.FastBN

/-!
# The free resolvent at the ground energy and the constant `b` (Paper V, Supplement, Lemma S1.44)

The resolvent `R_E = Q(h₀ − E)⁻¹Q` of the free fast block at the complex energy `E` is diagonal in the occupation
basis, with entries `1/(level k − E)` on the excited states. This module constructs it and derives its fields of
`StepRealization`:

* `diagC`, `diagC_numrange`: the bounded diagonal operator of a bounded complex sequence, and its numerical range;
* `RE`, `RE_numrange`, `RE_norm`: for `|E| < m ≤ ω_min`, `(m − |E|)‖R_E y‖² ≤ Re⟨R_E y, y⟩` and
  `‖R_E‖ ≤ 1/(m − |E|)`, hence `‖R_E‖ ≤ 1.64` for `m ≥ 0.86`, `|E| ≤ 1/4`;
* `RE_sub`: the first resolvent identity `R_E − R₀ = E R_E R₀`;
* `RE_deg`: `R_E` does not change the number of quanta.
-/

@[expose] public section

namespace QEG.PaperVN.FastRE

open QEG.PaperVN.FastFock QEG.PaperVN.FastLadder

section Diag

variable {ι : Type*}

theorem diagC_mem (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, ‖d k‖ ≤ C) (y : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun k => d k * y k) 2 := by
  refine Memℓp.mono' ((lp.memℓp y).const_smul (C : ℂ)) fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hd k) (norm_nonneg _)

/-- the diagonal operator of a bounded complex sequence on `ℓ²(ι)` -/
noncomputable def diagC (d : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ k, ‖d k‖ ≤ C) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun k => d k * y k, diagC_mem d hC hd y⟩
      map_add' := fun y z => by ext k; simp [mul_add]; rfl
      map_smul' := fun c y => by ext k; simp; ring } C
    (fun y => by
      show ‖(⟨fun k => d k * y k, diagC_mem d hC hd y⟩ : lp (fun _ : ι => ℂ) 2)‖ ≤ C * ‖y‖
      have hle : ‖(⟨fun k => d k * y k, diagC_mem d hC hd y⟩ : lp (fun _ : ι => ℂ) 2)‖ ≤
          ‖(C : ℂ) • y‖ := by
        refine lp2_norm_mono fun k => ?_
        show ‖d k * y k‖ ≤ ‖(C : ℂ) * y k‖
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hd k) (norm_nonneg _)
      rw [norm_smul, Complex.norm_of_nonneg hC] at hle
      exact hle)

theorem diagC_apply (d : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ k, ‖d k‖ ≤ C) (y : lp (fun _ : ι => ℂ) 2)
    (k : ι) : (diagC d C hC hd y) k = d k * y k := rfl

/-- **Numerical range of a complex diagonal operator.** If `m |d_k|² ≤ Re d_k` for all `k`, then
`m ‖D y‖² ≤ Re⟨D y, y⟩`. -/
theorem diagC_numrange (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, ‖d k‖ ≤ C) {m : ℝ}
    (hm : ∀ k, m * ‖d k‖ ^ 2 ≤ (d k).re) (y : lp (fun _ : ι => ℂ) 2) :
    m * ‖diagC d C hC hd y‖ ^ 2 ≤ (inner ℂ (diagC d C hC hd y) y).re := by
  set D := diagC d C hC hd y
  have hn : ‖D‖ ^ 2 = (inner ℂ D D).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hn, re_inner_eq_tsum, re_inner_eq_tsum, ← tsum_mul_left]
  have pt : ∀ k, (D k * (starRingEnd ℂ) (D k)).re = ‖d k‖ ^ 2 * ‖y k‖ ^ 2 := by
    intro k
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [D, diagC_apply, norm_mul, mul_pow]
    norm_cast
  have pt' : ∀ k, (y k * (starRingEnd ℂ) (D k)).re = (d k).re * ‖y k‖ ^ 2 := by
    intro k
    simp only [D, diagC_apply, map_mul]
    rw [show y k * ((starRingEnd ℂ) (d k) * (starRingEnd ℂ) (y k)) =
        (starRingEnd ℂ) (d k) * (y k * (starRingEnd ℂ) (y k)) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.re_mul_ofReal, Complex.conj_re]
  simp_rw [pt, pt']
  refine Summable.tsum_le_tsum (fun k => ?_) ?_ ?_
  · have := mul_le_mul_of_nonneg_right (hm k) (sq_nonneg ‖y k‖)
    linarith
  · have := (re_summable D D).mul_left m
    simpa [pt] using this
  · simpa [pt'] using re_summable D y

end Diag

/-! ## The free resolvent at `E` -/

section RE

variable {w : Fin 42 → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j) {E : ℂ} (hE : ‖E‖ < m)

/-- the entries of `R_E` -/
noncomputable def reE (w : Fin 42 → ℝ) (E : ℂ) (k : Fin 42 → ℕ) : ℂ :=
  if k = 0 then 0 else 1 / ((level w k : ℂ) - E)

include hm hw in
theorem level_sub_norm {k : Fin 42 → ℕ} (hk : k ≠ 0) : m - ‖E‖ ≤ ‖(level w k : ℂ) - E‖ := by
  have hl := level_ge hm.le hw hk
  have := norm_sub_norm_le (level w k : ℂ) E
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm.le.trans hl)] at this
  linarith

include hm hw hE in
theorem reE_norm (k : Fin 42 → ℕ) : ‖reE w E k‖ ≤ 1 / (m - ‖E‖) := by
  unfold reE; split_ifs with hk
  · rw [norm_zero]; exact div_nonneg zero_le_one (by linarith)
  · rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by linarith) (level_sub_norm hm hw (E := E) hk)

include hm hw hE in
theorem reE_numrange (k : Fin 42 → ℕ) : (m - ‖E‖) * ‖reE w E k‖ ^ 2 ≤ (reE w E k).re := by
  unfold reE; split_ifs with hk
  · simp
  · set z : ℂ := (level w k : ℂ) - E
    have hz := level_sub_norm hm hw (E := E) hk
    have hz0 : 0 < ‖z‖ := by linarith
    have hre : m - ‖E‖ ≤ z.re := by
      have hl := level_ge hm.le hw hk
      have : E.re ≤ ‖E‖ := Complex.re_le_norm E
      simp only [z, Complex.sub_re, Complex.ofReal_re]; linarith
    have hd : (1 / z).re = z.re / ‖z‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hd, norm_div, norm_one, div_pow, one_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right hre (by positivity)

include hm hw hE in
/-- **The free resolvent at `E`**, `R_E = Q(h₀ − E)⁻¹Q`. -/
noncomputable def RE : Fock →L[ℂ] Fock :=
  diagC (reE w E) (1 / (m - ‖E‖)) (one_div_pos.mpr (by linarith)).le (reE_norm hm hw hE)

theorem RE_apply (y : Fock) (k : Fin 42 → ℕ) : (RE hm hw hE y) k = reE w E k * y k := rfl

/-- **Numerical range of `R_E`**: `(m − |E|)‖R_E y‖² ≤ Re⟨R_E y, y⟩`. -/
theorem RE_numrange (y : Fock) : (m - ‖E‖) * ‖RE hm hw hE y‖ ^ 2 ≤ (inner ℂ (RE hm hw hE y) y).re :=
  diagC_numrange _ _ _ (reE_numrange hm hw hE) y

/-- `‖R_E‖ ≤ 1/(m − |E|)`. -/
theorem RE_norm : ‖RE hm hw hE‖ ≤ 1 / (m - ‖E‖) :=
  QEG.PaperVN.EtaRemainder.resolvent_norm_le _ _ (by linarith) (RE_numrange hm hw hE)

/-- **The first resolvent identity** `R_E − R₀ = E R_E R₀`. -/
theorem RE_sub : RE hm hw hE - R0 w hm hw = E • (RE hm hw hE).comp (R0 w hm hw) := by
  ext y k
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, RE_apply, R0_apply, smul_eq_mul]
  unfold reE r0d
  split_ifs with hk
  · simp
  · have hl := level_ge hm.le hw hk
    have hl0 : (level w k : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le hl).ne'
    have hz : (level w k : ℂ) - E ≠ 0 := by
      intro h; have := level_sub_norm hm hw (E := E) hk; rw [h, norm_zero] at this; linarith
    push_cast
    field_simp
    ring

/-- `R_E` does not change the number of quanta. -/
theorem RE_deg {M : ℕ} {c : Fock} (hc : HasDeg M c) : HasDeg M (RE hm hw hE c) := by
  intro k hk; rw [RE_apply, hc k hk, mul_zero]

/-- **On the step**: for masses with `min μτ μS ≥ −1/4` and `|E| ≤ 1/4`, `‖R_E‖ ≤ 1.64`. -/
theorem RE_step_norm {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) {E : ℂ} (hE4 : ‖E‖ ≤ 1 / 4) :
    ‖RE (sqrt_pos_of_mass hμ) (freq_min μτ μS) (show ‖E‖ < Real.sqrt (1 + min μτ μS) by
      have := QEG.UnifN.flow_gap hμ; linarith)‖ ≤ 1.64 := by
  refine (RE_norm _ _ _).trans ?_
  have := QEG.UnifN.flow_gap hμ
  rw [div_le_iff₀ (by linarith)]; nlinarith

end RE

/-! ## The vector `χ` and the constant `b` -/

/-- the projection `Q` off the vacuum -/
noncomputable def Qd (k : Fin 42 → ℕ) : ℝ := if k = 0 then 0 else 1

theorem Qd_abs (k : Fin 42 → ℕ) : |Qd k| ≤ 1 := by unfold Qd; split_ifs <;> simp

/-- `Q`, the projection off the vacuum -/
noncomputable def Qop : Fock →L[ℂ] Fock := diagOp Qd 1 zero_le_one Qd_abs

theorem Qop_norm_le (y : Fock) : ‖Qop y‖ ≤ ‖y‖ := by
  refine lp2_norm_mono fun k => ?_
  show ‖(Qd k : ℂ) * y k‖ ≤ ‖y k‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Qd_abs k)

theorem Qop_vac (y : Fock) : Qop y 0 = 0 := by
  show (Qd 0 : ℂ) * y 0 = 0
  simp [Qd]

theorem Qop_deg {M : ℕ} {c : Fock} (hc : HasDeg M c) : HasDeg M (Qop c) := by
  intro k hk; show (Qd k : ℂ) * c k = 0; rw [hc k hk, mul_zero]

open QEG.PaperVN.FastHermite in
/-- the vertex has real coefficients: `V(s̄) = conj V(s)` -/
theorem vfun_conj (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ) (z : Fin 42 → ℝ) :
    vfun utt uts uss v ((starRingEnd ℂ) s) z = (starRingEnd ℂ) (vfun utt uts uss v s z) := by
  unfold vfun QEG.PaperVN.FastVertex.vert
  simp only [map_sum, map_add, map_mul, map_pow, Complex.conj_ofReal]

open QEG.PaperVN.FastHermite QEG.PaperVN.FastMult QEG.PaperVN.FastB in
/-- **The vector `χ = Q V(s)† R_E† ψ` and the constant `b`.** For a vector `ψ` with at most four quanta, masses
with `min μτ μS ≥ −1/4` and `|E| ≤ 1/4`, the vector `χ` (multiplication by `V(s̄) = V(s)†` of `R_Ē ψ`, then `Q`) has
no vacuum component, at most eight quanta, and
`‖χ‖ ≤ 18g · 8 · ((42·24/1.72)(42·32/1.72) + 1/4) · 1.64 · ‖ψ‖`; with `g = 2γ` and `‖ψ‖ ≤ a`, the bound on `b`. -/
theorem chi_bound {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hr : Rec b)
    (hμ : -(1 / 4) ≤ min μτ μS) {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g)
    (h2 : |uss| ≤ g) {v : Fin 6 → ℝ} (hv : QEG.PaperVN.FastVertex.nrm v ≤ 1 / Real.sqrt 8) {s : ℂ} (hs : ‖s‖ ≤ 1)
    {E : ℂ} (hE4 : ‖E‖ ≤ 1 / 4) {ψ : Fock} (hψ : HasDeg 4 ψ) :
    ∃ c' χ : Fock,
      (∀ᵐ z ∂QEG.PaperVN.FastCell.vac μτ μS, vfun utt uts uss v ((starRingEnd ℂ) s) z *
          (b.repr.symm (RE (sqrt_pos_of_mass hμ) (freq_min μτ μS) (E := (starRingEnd ℂ) E)
            (by rw [Complex.norm_conj]; have := QEG.UnifN.flow_gap hμ; linarith) ψ) : (Fin 42 → ℝ) → ℂ) z =
        (b.repr.symm c' : (Fin 42 → ℝ) → ℂ) z) ∧
      χ = Qop c' ∧ χ 0 = 0 ∧ HasDeg 8 χ ∧
      ‖χ‖ ≤ 18 * g * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 * ‖ψ‖ := by
  have hEc : ‖(starRingEnd ℂ) E‖ < Real.sqrt (1 + min μτ μS) := by
    rw [Complex.norm_conj]; have := QEG.UnifN.flow_gap hμ; linarith
  set R := RE (sqrt_pos_of_mass hμ) (freq_min μτ μS) hEc
  have hRd : HasDeg 4 (R ψ) := RE_deg _ _ hEc hψ
  have hsc : ‖(starRingEnd ℂ) s‖ ≤ 1 := by rwa [Complex.norm_conj]
  obtain ⟨c', hc', he, hn⟩ := vertex_on_four b hr hμ hg h0 h1 h2 hv hsc hRd
  refine ⟨c', Qop c', he, rfl, Qop_vac c', Qop_deg hc', ?_⟩
  have hR : ‖R ψ‖ ≤ 1.64 * ‖ψ‖ := by
    refine (R.le_opNorm ψ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := RE_step_norm hμ (E := (starRingEnd ℂ) E) (by rwa [Complex.norm_conj])
    exact this
  have hK : 0 ≤ 18 * g * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) := by positivity
  calc ‖Qop c'‖ ≤ ‖c'‖ := Qop_norm_le c'
    _ ≤ 18 * g * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * ‖R ψ‖ := hn
    _ ≤ 18 * g * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * (1.64 * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left hR hK
    _ = _ := by ring

end QEG.PaperVN.FastRE
