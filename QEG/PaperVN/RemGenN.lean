module

public import Mathlib
public import QEG.PaperVN.QuarticDataN
public import QEG.UnifN.QGRemainderSources

/-!
# Paper V: the higher-order parts for any cell quartic satisfying `QuarticData`

`remainder_cellsQ`, `remainder_bdQ`, `remainder_dressedQ`: the size bound `|r| ≤ 3.1·10⁻⁹⁰` of
`remainder_cells`, `remainder_bd`, `remainder_dressed` with the cell quartic, its derivatives and their
properties taken from `QuarticData` (the source quartic, or the running quartic of a step).
-/

@[expose] public section

namespace QEG.PaperVN.RemGen

open QEG.Unification.Chain QEG.UnifN QEG.PaperVN.QuarticData
open MeasureTheory Matrix RealInnerProductSpace QEG.PaperVN.FastSector QEG.PaperV.GroundPerturbation
open QEG.PaperV.Partials QEG.PaperV.FastRealization QEG.PaperVN.FastRealization

/-- **The higher-order part, cell by cell** (Paper V, step «Higher-order parts»): with the second-order estimate of a
gapped nondegenerate ground state (cited) and per-cell moments `⟨|y_c|^{2k}⟩ ≤ M_{2k}`,
`|r| ≤ γ(10368 M₆ + 3888 √(M₄ M₈))/Δ`. -/
theorem remainder_cellsQ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (y : Ω → Fin 8 → Fin 6 → ℝ)
    {γ : ℝ} (Qd : QuarticData γ) (hγ : 0 < γ) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    (M₄ M₆ M₈ : ℝ) (h4 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 2) P)
    (h6 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 3) P) (h8 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 4) P)
    (hM4 : ∀ c, ∫ ω, cellSq (y ω c) ^ 2 ∂P ≤ M₄) (hM6 : ∀ c, ∫ ω, cellSq (y ω c) ^ 3 ∂P ≤ M₆)
    (hM8 : ∀ c, ∫ ω, cellSq (y ω c) ^ 4 ∂P ≤ M₈) (Δ : ℝ) (hΔ : 0 < Δ) (r : ℝ)
    (hpert : γ * |r| ≤ (16 * √(∫ ω, Qd.H1 e (y ω) ^ 2 ∂P) ^ 2 +
      8 * √(∫ ω, Qd.H2 e (y ω) ^ 2 ∂P) * √(∫ ω, Qd.V (y ω) ^ 2 ∂P)) / Δ) :
    |r| ≤ γ * (10368 * M₆ + 3888 * √(M₄ * M₈)) / Δ := by
  have hg2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have i1 : ∫ ω, Qd.H1 e (y ω) ^ 2 ∂P ≤ 648 * γ ^ 2 * M₆ := by
    have := integral_le_cells P (fun ω => Qd.H1 e (y ω) ^ 2) (81 * γ ^ 2) (by positivity)
      (fun ω c => cellSq (y ω c) ^ 3) (fun ω => Qd.H1_sq_pt e he (y ω)) (fun ω => sq_nonneg _) h6 M₆ hM6
    linarith
  have i2 : ∫ ω, Qd.H2 e (y ω) ^ 2 ∂P ≤ 729 * γ ^ 2 * M₄ := by
    have := integral_le_cells P (fun ω => Qd.H2 e (y ω) ^ 2) (729 / 8 * γ ^ 2) (by positivity)
      (fun ω c => cellSq (y ω c) ^ 2) (fun ω => Qd.H2_sq_pt e he (y ω)) (fun ω => sq_nonneg _) h4 M₄ hM4
    linarith
  have i3 : ∫ ω, Qd.V (y ω) ^ 2 ∂P ≤ 324 * γ ^ 2 * M₈ := by
    have := integral_le_cells P (fun ω => Qd.V (y ω) ^ 2) (81 / 2 * γ ^ 2) (by positivity)
      (fun ω c => cellSq (y ω c) ^ 4) (fun ω => Qd.V_sq_pt (y ω)) (fun ω => sq_nonneg _) h8 M₈ hM8
    linarith
  have p1 : 0 ≤ ∫ ω, Qd.H1 e (y ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have s1 : √(∫ ω, Qd.H1 e (y ω) ^ 2 ∂P) ^ 2 ≤ 648 * γ ^ 2 * M₆ := by rw [Real.sq_sqrt p1]; exact i1
  have s23 : √(∫ ω, Qd.H2 e (y ω) ^ 2 ∂P) * √(∫ ω, Qd.V (y ω) ^ 2 ∂P) ≤ 486 * γ ^ 2 * √(M₄ * M₈) := by
    rw [← Real.sqrt_mul (integral_nonneg fun ω => sq_nonneg _)]
    calc √((∫ ω, Qd.H2 e (y ω) ^ 2 ∂P) * ∫ ω, Qd.V (y ω) ^ 2 ∂P)
        ≤ √((729 * γ ^ 2 * M₄) * (324 * γ ^ 2 * M₈)) :=
          Real.sqrt_le_sqrt (mul_le_mul i2 i3 (integral_nonneg fun ω => sq_nonneg _)
            (le_trans (integral_nonneg fun ω => sq_nonneg _) i2))
      _ = 486 * γ ^ 2 * √(M₄ * M₈) := by
          rw [show (729 * γ ^ 2 * M₄) * (324 * γ ^ 2 * M₈) = (486 * γ ^ 2) ^ 2 * (M₄ * M₈) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have key : γ * |r| ≤ γ * (γ * (10368 * M₆ + 3888 * √(M₄ * M₈)) / Δ) := by
    refine hpert.trans ?_
    rw [div_le_iff₀ hΔ, mul_div_assoc', div_mul_cancel₀ _ hΔ.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hγ


/-- **The higher-order part on the flow domain, from its sources** (Paper V, step «Higher-order parts»): at the least
mass `m ≥ −1/4` of the block, with fast variances at most `𝔳(m)`, the Gaussian cell moments (Isserlis, cited) and the
second-order estimate (cited) with `Δ₂ = 1`, which applies because the fast gap `√(1+m) ≥ 0.86` is at least `Δ₂/2`
(`flow_gap`), give `|r| ≤ 3.1·10⁻⁹⁰`. -/
theorem remainder_bdQ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (y : Ω → Fin 8 → Fin 6 → ℝ)
    {γ : ℝ} (Qd : QuarticData γ) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    {m v : ℝ} (hm : -(1 / 4) ≤ m) (hv0 : 0 ≤ v) (hv : v ≤ QEG.N.Gravity.CanonicalStep.fastVar m)
    (h4 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 2) P)
    (h6 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 3) P) (h8 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 4) P)
    (hM4 : ∀ c, ∫ ω, cellSq (y ω c) ^ 2 ∂P = 48 * v ^ 2) (hM6 : ∀ c, ∫ ω, cellSq (y ω c) ^ 3 ∂P = 480 * v ^ 3)
    (hM8 : ∀ c, ∫ ω, cellSq (y ω c) ^ 4 ∂P = 5760 * v ^ 4) (r : ℝ)
    (hpert : γ * |r| ≤ (16 * √(∫ ω, Qd.H1 e (y ω) ^ 2 ∂P) ^ 2 +
      8 * √(∫ ω, Qd.H2 e (y ω) ^ 2 ∂P) * √(∫ ω, Qd.V (y ω) ^ 2 ∂P)) / 1) :
    |r| ≤ 3.1e-90 := by
  have _hgap : (1 : ℝ) / 2 ≤ Real.sqrt (1 + m) := le_trans (by norm_num) (flow_gap hm)
  have hc := remainder_cellsQ P y Qd hγ e he _ _ _ h4 h6 h8 (fun c => (hM4 c).le) (fun c => (hM6 c).le)
    (fun c => (hM8 c).le) _ one_pos r hpert
  exact remainder_flow_domain hγ hγ1 hv0 (hv.trans (fastVar_quarter hm)) (by norm_num) hc


/-- the numbers of the dressed second-order estimate, in the linear form `|r| ≤ 139500γ` -/
theorem remainder_dressed_numeric_lin {γ v Δ Δ' p b w r : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (hv0 : 0 ≤ v)
    (hv : v ≤ 0.396) (hΔ : 0.86 ≤ Δ) (hΔ' : 0.86 ≤ Δ') (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hw0 : 0 ≤ w)
    (hb : b ^ 2 ≤ 729 * γ ^ 2 * (48 * v ^ 2)) (hw : w ^ 2 ≤ 324 * γ ^ 2 * (5760 * v ^ 4))
    (hp : (Δ - w) * p ≤ w)
    (hr : γ * |r| ≤ 2 * (648 * γ ^ 2 * (480 * v ^ 3)) / Δ' + (4 + p) * p * b) :
    |r| ≤ 139500 * γ := by
  have hv2 : v ^ 2 ≤ 0.1569 := by nlinarith
  have hv3 : v ^ 3 ≤ 0.0621 := by have := pow_le_pow_left₀ hv0 hv 3; norm_num at this ⊢; linarith
  have hv4 : v ^ 4 ≤ 0.02460 := by have := pow_le_pow_left₀ hv0 hv 4; norm_num at this ⊢; linarith
  have hbγ : b ≤ 75 * γ := by
    have : b ^ 2 ≤ (75 * γ) ^ 2 := by nlinarith [sq_nonneg γ]
    exact (pow_le_pow_iff_left₀ hb0 (by positivity) (by norm_num)).1 this
  have hwγ : w ≤ 215 * γ := by
    have : w ^ 2 ≤ (215 * γ) ^ 2 := by nlinarith [sq_nonneg γ]
    exact (pow_le_pow_iff_left₀ hw0 (by positivity) (by norm_num)).1 this
  have hwsmall : w ≤ 0.01 := by nlinarith
  have hpγ : p ≤ 252 * γ := by
    have h1 : 0.85 * p ≤ w := by nlinarith
    nlinarith
  have hp1 : p ≤ 1 := by nlinarith
  have t1 : 2 * (648 * γ ^ 2 * (480 * v ^ 3)) / Δ' ≤ 45000 * γ ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg γ, mul_nonneg (sq_nonneg γ) (pow_nonneg hv0 3)]
  have t2 : (4 + p) * p * b ≤ 5 * (252 * γ) * (75 * γ) := by
    have := mul_le_mul (mul_le_mul (by linarith : 4 + p ≤ 5) hpγ hp0 (by norm_num)) hbγ hb0 (by positivity)
    linarith
  have hsum : γ * |r| ≤ γ * (139500 * γ) := by nlinarith
  exact le_of_mul_le_mul_left hsum hγ

/-- **The higher-order part in the dressed vacuum, from its sources** (Paper V, step «Higher-order parts»):
`H₀` the free fast block with Gaussian vacuum `Ω₀` and gap `Δ`, `V ≥ 0` the quartic at `X = 0`, `Ω` the dressed vacuum
with gap `Δ′` above it, the Taylor data of the family in the retained coordinate (analyticity: Kato, cited), and the
realization of `A = H′`, `B = H″`, `V` as multiplication by `H₁, H₂, V₀` of the fast components under the Gaussian
law `P` of `Ω₀` and the law `Q` of `Ω`, with the moment comparison of the dressed law (cited) for `Σ_c|y_c|⁶` and
`H₂²`. Then `γ r = E₂ − ⟨Ω₀, BΩ₀⟩` obeys `|r| ≤ 139500γ` on the flow domain. -/
theorem remainder_dressedQ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H₀ V A B : E →ₗ[ℝ] E} {Ω₀ Ω Ω₁ Ω₂ : E} {e₀ Δ Eg E₁ E₂ Δ' : ℝ}
    (G : Gapped H₀ Ω₀ e₀ Δ) (R : Ground H₀ V Ω Eg) (T : Taylor (H₀ + V) A B Ω Eg Ω₁ Ω₂ E₁ E₂)
    (hsymB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hgap : ∀ ψ, ⟪ψ, Ω⟫ = 0 → Δ' * ‖ψ‖ ^ 2 ≤ ⟪ψ, (H₀ + V) ψ - Eg • ψ⟫)
    {S : Type*} [MeasurableSpace S] (P Q : Measure S) (y : S → Fin 8 → Fin 6 → ℝ)
    {γ : ℝ} (Qd : QuarticData γ) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    {m v : ℝ} (hm : -(1 / 4) ≤ m) (hv0 : 0 ≤ v) (hv : v ≤ QEG.N.Gravity.CanonicalStep.fastVar m)
    -- the free gap is the least fast frequency; the dressed gap is at least it (Brascamp–Lieb, cited)
    (hΔm : Real.sqrt (1 + m) ≤ Δ) (hΔm' : Real.sqrt (1 + m) ≤ Δ')
    -- the Gaussian cell moments (Isserlis, cited; upper bounds with the largest component variance `v`)
    (h4 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 2) P) (h6 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 3) P)
    (h8 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 4) P)
    (hM4 : ∀ c, ∫ s, cellSq (y s c) ^ 2 ∂P ≤ 48 * v ^ 2) (hM6 : ∀ c, ∫ s, cellSq (y s c) ^ 3 ∂P ≤ 480 * v ^ 3)
    (hM8 : ∀ c, ∫ s, cellSq (y s c) ^ 4 ∂P ≤ 5760 * v ^ 4)
    -- the realization of the operators as multiplications
    (hAΩ : ‖A Ω‖ ^ 2 = ∫ s, Qd.H1 e (y s) ^ 2 ∂Q) (hBΩ : ‖B Ω‖ ^ 2 = ∫ s, Qd.H2 e (y s) ^ 2 ∂Q)
    (hBΩ₀ : ‖B Ω₀‖ ^ 2 = ∫ s, Qd.H2 e (y s) ^ 2 ∂P) (hVΩ₀ : ‖V Ω₀‖ ^ 2 = ∫ s, Qd.V (y s) ^ 2 ∂P)
    -- the moment comparison of the dressed law (Hargé for a law log-concave relative to the Gaussian one and centred
    -- by symmetry; the log-concavity is the cited Feynman–Kac–Prékopa row), for convex even functions
    (hHarge : ∀ g : (Fin 8 → Fin 6 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ z, g (-z) = g z) →
      Integrable (fun s => g (y s)) Q → Integrable (fun s => g (y s)) P →
      ∫ s, g (y s) ∂Q ≤ ∫ s, g (y s) ∂P)
    (hQ6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) Q)
    (hQB : Integrable (fun s => Qd.H2 e (y s) ^ 2) Q) (hPB : Integrable (fun s => Qd.H2 e (y s) ^ 2) P)
    (r : ℝ) (hr : γ * r = E₂ - ⟪Ω₀, B Ω₀⟫) :
    |r| ≤ 139500 * γ := by
  have hg2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hΔ : (0.86 : ℝ) ≤ Δ := (flow_gap hm).trans hΔm
  have hΔ' : (0.86 : ℝ) ≤ Δ' := (flow_gap hm).trans hΔm'
  have hP6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) P := integrable_finsetSum _ fun c _ => h6 c
  have hHarge6 := hHarge _ sixth_convex sixth_even hQ6 hP6
  have hHargeB := hHarge _ (Qd.H2_sq_convex e) (fun z => by rw [Qd.H2_even]) hQB hPB
  -- `‖AΩ‖² ≤ 648γ²M₆`
  have hA : ‖A Ω‖ ^ 2 ≤ 648 * γ ^ 2 * (480 * v ^ 3) := by
    rw [hAΩ]
    have hint : Integrable (fun s => 81 * γ ^ 2 * ∑ c, cellSq (y s c) ^ 3) Q := hQ6.const_mul _
    calc ∫ s, Qd.H1 e (y s) ^ 2 ∂Q ≤ ∫ s, 81 * γ ^ 2 * ∑ c, cellSq (y s c) ^ 3 ∂Q :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => sq_nonneg _) hint
            (Filter.Eventually.of_forall fun s => Qd.H1_sq_pt e he (y s))
      _ = 81 * γ ^ 2 * ∫ s, ∑ c, cellSq (y s c) ^ 3 ∂Q := integral_const_mul _ _
      _ ≤ 81 * γ ^ 2 * ∫ s, ∑ c, cellSq (y s c) ^ 3 ∂P := by gcongr
      _ = 81 * γ ^ 2 * ∑ c, ∫ s, cellSq (y s c) ^ 3 ∂P := by rw [integral_finsetSum _ fun c _ => h6 c]
      _ ≤ 81 * γ ^ 2 * ∑ _c : Fin 8, 480 * v ^ 3 := by gcongr with c; exact hM6 c
      _ = 648 * γ ^ 2 * (480 * v ^ 3) := by simp; ring
  -- `‖BΩ‖ ≤ ‖BΩ₀‖`
  have hB : ‖B Ω‖ ≤ ‖B Ω₀‖ := by
    have : ‖B Ω‖ ^ 2 ≤ ‖B Ω₀‖ ^ 2 := by rw [hBΩ, hBΩ₀]; exact hHargeB
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this
  -- the Gaussian norms
  have hb : ‖B Ω₀‖ ^ 2 ≤ 729 * γ ^ 2 * (48 * v ^ 2) := by
    rw [hBΩ₀]
    have := integral_le_cells P (fun s => Qd.H2 e (y s) ^ 2) (729 / 8 * γ ^ 2) (by positivity)
      (fun s c => cellSq (y s c) ^ 2) (fun s => Qd.H2_sq_pt e he (y s)) (fun s => sq_nonneg _) h4
      (48 * v ^ 2) hM4
    linarith
  have hw : ‖V Ω₀‖ ^ 2 ≤ 324 * γ ^ 2 * (5760 * v ^ 4) := by
    rw [hVΩ₀]
    have := integral_le_cells P (fun s => Qd.V (y s) ^ 2) (81 / 2 * γ ^ 2) (by positivity)
      (fun s c => cellSq (y s c) ^ 4) (fun s => Qd.V_sq_pt (y s)) (fun s => sq_nonneg _) h8
      (5760 * v ^ 4) hM8
    linarith
  -- the closeness of the vacua
  have hcl := ground_closeness G (by linarith) R
  have hVexp : ⟪Ω₀, V Ω₀⟫ ≤ ‖V Ω₀‖ := by
    have := abs_real_inner_le_norm Ω₀ (V Ω₀); rw [G.unit, one_mul] at this
    exact (le_abs_self _).trans this
  have hp : (Δ - ‖V Ω₀‖) * ‖Ω - ⟪Ω₀, Ω⟫ • Ω₀‖ ≤ ‖V Ω₀‖ :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hcl
  -- the dressed second-order estimate
  have hd := dressed_second_order G R T hsymB (by linarith) hgap hA hB
  rw [← hr] at hd
  have hγr : γ * |r| ≤ 2 * (648 * γ ^ 2 * (480 * v ^ 3)) / Δ' +
      (4 + ‖Ω - ⟪Ω₀, Ω⟫ • Ω₀‖) * ‖Ω - ⟪Ω₀, Ω⟫ • Ω₀‖ * ‖B Ω₀‖ := by
    rw [abs_mul, abs_of_pos hγ] at hd; exact hd
  exact remainder_dressed_numeric_lin hγ hγ1 hv0 (hv.trans (fastVar_quarter hm)) hΔ hΔ' (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hb hw hp hγr


/-- `(H₂ρ)² ≤ γ²(1000 Σ|y_c|⁸ + 6300 Σ|y_c|⁴)` -/
theorem B_rho_ptQ {γ : ℝ} (Qd : QuarticData γ) (hγ : 0 ≤ γ) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    {m : ℝ} (hm : -(1 / 4) ≤ m) {ρ : (Fin 8 → Fin 6 → ℝ) → ℝ}
    (hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m)))
    (y : Fin 8 → Fin 6 → ℝ) :
    (Qd.H2 e y * ρ y) ^ 2 ≤ γ ^ 2 * (1000 * ∑ c, cellSq (y c) ^ 4 + 6300 * ∑ c, cellSq (y c) ^ 2) := by
  have hH := Qd.H2_abs e he y
  rw [ysqS_cells] at hH
  have hr := rho_sq_pt hm hρ y
  set Y := ∑ c, cellSq (y c)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun c _ => cellSq_nonneg _
  have hH2 : Qd.H2 e y ^ 2 ≤ (27 * γ / 8 * Y) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hH 2
  have h4 := cells_four_le (fun c => cellSq (y c))
  have h2 := cells_sq_le (fun c => cellSq (y c))
  rw [mul_pow]
  calc Qd.H2 e y ^ 2 * ρ y ^ 2 ≤ (27 * γ / 8 * Y) ^ 2 * (Y ^ 2 / 6 + 69) :=
        mul_le_mul hH2 hr (sq_nonneg _) (by positivity)
    _ = γ ^ 2 * (729 / 384 * Y ^ 4 + 729 * 69 / 64 * Y ^ 2) := by ring
    _ ≤ γ ^ 2 * (729 / 384 * (512 * ∑ c, cellSq (y c) ^ 4) + 729 * 69 / 64 * (8 * ∑ c, cellSq (y c) ^ 2)) := by
        gcongr
    _ ≤ γ ^ 2 * (1000 * ∑ c, cellSq (y c) ^ 4 + 6300 * ∑ c, cellSq (y c) ^ 2) := by
        have a : 0 ≤ ∑ c, cellSq (y c) ^ 4 := Finset.sum_nonneg fun c _ => by positivity
        have b : 0 ≤ ∑ c, cellSq (y c) ^ 2 := Finset.sum_nonneg fun c _ => by positivity
        nlinarith [mul_nonneg (sq_nonneg γ) a, mul_nonneg (sq_nonneg γ) b]


/-- `V₀ρ² ≤ γ(200 Σ|y_c|⁸ + 1300 Σ|y_c|⁴)` -/
theorem V_rho_ptQ {γ : ℝ} (Qd : QuarticData γ) (hγ : 0 ≤ γ) {m : ℝ} (hm : -(1 / 4) ≤ m)
    {ρ : (Fin 8 → Fin 6 → ℝ) → ℝ}
    (hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m)))
    (y : Fin 8 → Fin 6 → ℝ) :
    Qd.V y * ρ y ^ 2 ≤ γ * (200 * ∑ c, cellSq (y c) ^ 4 + 1300 * ∑ c, cellSq (y c) ^ 2) := by
  have hV := Qd.V_abs y
  rw [ysqS_cells, abs_of_nonneg (Qd.V_nonneg y)] at hV
  have hr := rho_sq_pt hm hρ y
  set Y := ∑ c, cellSq (y c)
  have h4 := cells_four_le (fun c => cellSq (y c))
  have h2 := cells_sq_le (fun c => cellSq (y c))
  calc Qd.V y * ρ y ^ 2 ≤ 9 * γ / 4 * Y ^ 2 * (Y ^ 2 / 6 + 69) :=
        mul_le_mul hV hr (sq_nonneg _) (by positivity)
    _ = γ * (3 / 8 * Y ^ 4 + 621 / 4 * Y ^ 2) := by ring
    _ ≤ γ * (3 / 8 * (512 * ∑ c, cellSq (y c) ^ 4) + 621 / 4 * (8 * ∑ c, cellSq (y c) ^ 2)) := by gcongr
    _ ≤ γ * (200 * ∑ c, cellSq (y c) ^ 4 + 1300 * ∑ c, cellSq (y c) ^ 2) := by
        have a : 0 ≤ ∑ c, cellSq (y c) ^ 4 := Finset.sum_nonneg fun c _ => by positivity
        have b : 0 ≤ ∑ c, cellSq (y c) ^ 2 := Finset.sum_nonneg fun c _ => by positivity
        nlinarith [mul_nonneg hγ a, mul_nonneg hγ b]


/-- **The mass derivative of the higher-order part is at most `γ/10`** (Paper V, route B, at one point of the flow
domain; `m` is the least of the two masses, `v` the cell variance). -/
theorem mass_lip_pointQ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : QEG.PaperV.FastRealization.FormRealization E) {Ω₀ Ω Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ Ω₀μ : E}
    {Δ Eg E₁ Eμ E₂ Exμ E₂μ Nbar Δ' : ℝ}
    {γ : ℝ} (Qd : QuarticData γ) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    (Nf ρ : (Fin 8 → Fin 6 → ℝ) → ℝ)
    (hNdom : ∀ y, |Nf y| ≤ 1 / 2 * QEG.PaperV.FastRealization.Ysq y)
    (hNconv : ConvexOn ℝ Set.univ (fun y => Nf y ^ 2)) (hNeven : ∀ y, Nf (-y) ^ 2 = Nf y ^ 2)
    (G : Gapped R.H₀ Ω₀ R.e₀ Δ) (Gr : Ground R.H₀ (R.mul (Qd.V)) Ω Eg)
    (T : Taylor2 (R.H₀ + R.mul (Qd.V)) (R.mul (Qd.H1 e)) (R.mul (Qd.H2 e)) (R.mul Nf) Ω Eg Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ
      E₁ Eμ E₂ Exμ E₂μ)
    (hgap : ∀ χ, ⟪χ, Ω⟫ = 0 → Δ' * ‖χ‖ ^ 2 ≤ ⟪χ, (R.H₀ + R.mul (Qd.V)) χ - Eg • χ⟫)
    {m v : ℝ} (hm : -(1 / 4) ≤ m) (hv0 : 0 ≤ v) (hv : v ≤ QEG.N.Gravity.CanonicalStep.fastVar m)
    -- the free gap is the least fast frequency; the dressed gap is at least it (Brascamp–Lieb, cited)
    (hΔm : √(1 + m) ≤ Δ) (hΔm' : √(1 + m) ≤ Δ')
    -- the oscillator form bound: 42 fast modes of frequency at least `√(1 + m)` (cited)
    (hcY : R.cY ≤ 2 / (1 + m)) (hsY : R.sY ≤ 42 / √(1 + m))
    -- the ground states are positive (Perron–Frobenius, cited)
    (hpos : 0 ≤ ⟪Ω₀, Ω⟫)
    -- the mass derivative of the free vacuum: `Ω₀μ = ρΩ₀`, the log-derivative of the Gaussian (cited)
    (h0μ : R.H₀ Ω₀μ - R.e₀ • Ω₀μ + (R.mul Nf Ω₀ - Nbar • Ω₀) = 0) (hNbar : Nbar = ⟪Ω₀, R.mul Nf Ω₀⟫)
    (hn0 : ⟪Ω₀, Ω₀μ⟫ = 0) (hΩ₀μ : Ω₀μ = R.mul ρ Ω₀)
    (hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m)))
    {S : Type*} [MeasurableSpace S] (P Q : Measure S) (y : S → Fin 8 → Fin 6 → ℝ)
    -- the Gaussian cell moments (Isserlis, cited; upper bounds with the largest component variance `v`)
    (h4 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 2) P) (h6 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 3) P)
    (h8 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 4) P)
    (hM4 : ∀ c, ∫ s, cellSq (y s c) ^ 2 ∂P ≤ 48 * v ^ 2) (hM6 : ∀ c, ∫ s, cellSq (y s c) ^ 3 ∂P ≤ 480 * v ^ 3)
    (hM8 : ∀ c, ∫ s, cellSq (y s c) ^ 4 ∂P ≤ 5760 * v ^ 4)
    -- the realization of the operators as multiplications
    (hAΩ : ‖R.mul (Qd.H1 e) Ω‖ ^ 2 = ∫ s, Qd.H1 e (y s) ^ 2 ∂Q)
    (hBΩ : ‖R.mul (Qd.H2 e) Ω‖ ^ 2 = ∫ s, Qd.H2 e (y s) ^ 2 ∂Q)
    (hBΩ₀ : ‖R.mul (Qd.H2 e) Ω₀‖ ^ 2 = ∫ s, Qd.H2 e (y s) ^ 2 ∂P)
    (hVΩ₀ : ‖R.mul (Qd.V) Ω₀‖ ^ 2 = ∫ s, Qd.V (y s) ^ 2 ∂P)
    (hNΩ : ‖R.mul Nf Ω‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂Q) (hNΩ₀ : ‖R.mul Nf Ω₀‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂P)
    (hBρ : ‖R.mul (Qd.H2 e) (R.mul ρ Ω₀)‖ ^ 2 = ∫ s, (Qd.H2 e (y s) * ρ (y s)) ^ 2 ∂P)
    (hVρ : ⟪R.mul ρ Ω₀, R.mul (Qd.V) (R.mul ρ Ω₀)⟫ = ∫ s, Qd.V (y s) * ρ (y s) ^ 2 ∂P)
    -- the moment comparison of the dressed law (Hargé, cited row 105)
    (hHarge : ∀ g : (Fin 8 → Fin 6 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ z, g (-z) = g z) →
      Integrable (fun s => g (y s)) Q → Integrable (fun s => g (y s)) P →
      ∫ s, g (y s) ∂Q ≤ ∫ s, g (y s) ∂P)
    (hQ6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) Q)
    (hQB : Integrable (fun s => Qd.H2 e (y s) ^ 2) Q) (hPB : Integrable (fun s => Qd.H2 e (y s) ^ 2) P)
    (hQN : Integrable (fun s => Nf (y s) ^ 2) Q) (hPN : Integrable (fun s => Nf (y s) ^ 2) P) :
    |E₂μ - 2 * ⟪Ω₀μ, R.mul (Qd.H2 e) Ω₀⟫| ≤ γ / 11 := by
  -- the flow domain
  have hω := flow_gap hm
  have h1m : (3 / 4 : ℝ) ≤ 1 + m := by linarith
  have hΔ : (0.86 : ℝ) ≤ Δ := hω.trans hΔm
  have hΔ' : (0.86 : ℝ) ≤ Δ' := hω.trans hΔm'
  have hΔ0 : 0 < Δ := by linarith
  have hΔ'0 : 0 < Δ' := by linarith
  have hv' : v ≤ 0.396 := hv.trans (fastVar_quarter hm)
  have hv2 : v ^ 2 ≤ 0.1569 := (pow_le_pow_left₀ hv0 hv' 2).trans (by norm_num)
  have hv3 : v ^ 3 ≤ 0.0622 := (pow_le_pow_left₀ hv0 hv' 3).trans (by norm_num)
  have hv4 : v ^ 4 ≤ 0.0246 := (pow_le_pow_left₀ hv0 hv' 4).trans (by norm_num)
  have hγ0 := hγ.le
  have hg2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  -- `‖VΩ₀‖ ≤ 220γ`
  have hVb : ‖R.mul (Qd.V) Ω₀‖ ≤ 220 * γ := by
    have hw : ‖R.mul (Qd.V) Ω₀‖ ^ 2 ≤ 324 * γ ^ 2 * (5760 * v ^ 4) := by
      rw [hVΩ₀]
      have := integral_le_cells P (fun s => Qd.V (y s) ^ 2) (81 / 2 * γ ^ 2) (by positivity)
        (fun s c => cellSq (y s c) ^ 4) (fun s => Qd.V_sq_pt (y s)) (fun s => sq_nonneg _) h8
        (5760 * v ^ 4) hM8
      linarith
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 (hw.trans ?_)
    have k := mul_le_mul_of_nonneg_left hv4 hg2
    nlinarith only [k, hg2]
  have hVexp : ⟪Ω₀, R.mul (Qd.V) Ω₀⟫ ≤ ‖R.mul (Qd.V) Ω₀‖ := by
    have := abs_real_inner_le_norm Ω₀ (R.mul (Qd.V) Ω₀); rw [G.unit, one_mul] at this
    exact (le_abs_self _).trans this
  obtain ⟨hδ0, hδ1⟩ := ground_energy_window G hΔ0.le Gr
  have hδ : Eg - R.e₀ ≤ 260 * γ := by linarith
  have hδ0' : 0 ≤ Eg - R.e₀ := by linarith
  -- the closeness of the vacua: `‖Ω − Ω₀‖ ≤ 440γ`
  have hcl := ground_closeness G hΔ0.le Gr
  set c := ⟪Ω₀, Ω⟫ with hc
  have hφ : ‖Ω - c • Ω₀‖ ≤ 300 * γ := by
    have : (0.86 - 220 * γ) * ‖Ω - c • Ω₀‖ ≤ 220 * γ :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (hcl.trans hVb)
    nlinarith only [this, norm_nonneg (Ω - c • Ω₀), hγ1, hγ, mul_pos hγ hγ]
  have hc1 : c ≤ 1 := by
    have := real_inner_le_norm Ω₀ Ω; rw [G.unit, Gr.unit, one_mul] at this; exact this
  have hε : ‖Ω - Ω₀‖ ≤ 440 * γ := by
    have e1 : ‖Ω - Ω₀‖ ^ 2 = 2 - 2 * c := by
      rw [norm_sub_sq_real, Gr.unit, G.unit, real_inner_comm]; ring
    have e2 : ‖Ω - c • Ω₀‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, Gr.unit, norm_smul, G.unit, inner_smul_right, real_inner_comm, Real.norm_eq_abs,
        mul_one, sq_abs, ← hc]; ring
    have : ‖Ω - Ω₀‖ ^ 2 ≤ (440 * γ) ^ 2 := by
      rw [e1]
      have k := pow_le_pow_left₀ (norm_nonneg _) hφ 2
      rw [e2] at k
      have k2 : 0 ≤ c * (1 - c) := mul_nonneg hpos (by linarith)
      have e3 : (300 * γ) ^ 2 = 90000 * γ ^ 2 := by ring
      have e4 : (440 * γ) ^ 2 = 193600 * γ ^ 2 := by ring
      rw [e3] at k; rw [e4]
      nlinarith only [k, k2, hg2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 this
  -- `‖(H − E)(Ω − Ω₀)‖ ≤ 520γ`
  have hη : ‖(R.H₀ + R.mul (Qd.V)) (Ω - Ω₀) - Eg • (Ω - Ω₀)‖ ≤ 520 * γ := by
    have e : (R.H₀ + R.mul (Qd.V)) (Ω - Ω₀) - Eg • (Ω - Ω₀) =
        -(R.mul (Qd.V) Ω₀ - (Eg - R.e₀) • Ω₀) := by
      have hT := T.eigen
      simp only [LinearMap.add_apply] at hT
      simp only [LinearMap.add_apply, map_sub, hT, G.eigen]
      module
    rw [e, norm_neg]
    calc ‖R.mul (Qd.V) Ω₀ - (Eg - R.e₀) • Ω₀‖ ≤ ‖R.mul (Qd.V) Ω₀‖ + ‖(Eg - R.e₀) • Ω₀‖ := norm_sub_le _ _
      _ ≤ 220 * γ + 260 * γ := by
          gcongr
          rw [norm_smul, G.unit, mul_one, Real.norm_eq_abs, abs_of_nonneg hδ0']; exact hδ
      _ ≤ 520 * γ := by linarith
  -- `‖AΩ‖ ≤ 160γ`, `‖BΩ‖ ≤ 81γ`
  have hP6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) P := integrable_finsetSum _ fun c _ => h6 c
  have hsA : ‖R.mul (Qd.H1 e) Ω‖ ≤ 160 * γ := by
    have hA : ‖R.mul (Qd.H1 e) Ω‖ ^ 2 ≤ 648 * γ ^ 2 * (480 * v ^ 3) := by
      rw [hAΩ]
      have hint : Integrable (fun s => 81 * γ ^ 2 * ∑ c, cellSq (y s c) ^ 3) Q := hQ6.const_mul _
      have hH := hHarge _ sixth_convex sixth_even hQ6 hP6
      calc ∫ s, Qd.H1 e (y s) ^ 2 ∂Q ≤ ∫ s, 81 * γ ^ 2 * ∑ c, cellSq (y s c) ^ 3 ∂Q :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => sq_nonneg _) hint
              (Filter.Eventually.of_forall fun s => Qd.H1_sq_pt e he (y s))
        _ = 81 * γ ^ 2 * ∫ s, ∑ c, cellSq (y s c) ^ 3 ∂Q := integral_const_mul _ _
        _ ≤ 81 * γ ^ 2 * ∫ s, ∑ c, cellSq (y s c) ^ 3 ∂P := by gcongr
        _ = 81 * γ ^ 2 * ∑ c, ∫ s, cellSq (y s c) ^ 3 ∂P := by rw [integral_finsetSum _ fun c _ => h6 c]
        _ ≤ 81 * γ ^ 2 * ∑ _c : Fin 8, 480 * v ^ 3 := by gcongr with c; exact hM6 c
        _ = 648 * γ ^ 2 * (480 * v ^ 3) := by simp; ring
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 (hA.trans ?_)
    have k := mul_le_mul_of_nonneg_left hv3 hg2
    nlinarith only [k, hg2]
  have hsB : ‖R.mul (Qd.H2 e) Ω‖ ≤ 81 * γ := by
    have hHB := hHarge _ (Qd.H2_sq_convex e) (fun z => by rw [Qd.H2_even]) hQB hPB
    have hb : ∫ s, Qd.H2 e (y s) ^ 2 ∂P ≤ 729 * γ ^ 2 * (48 * v ^ 2) := by
      have := integral_le_cells P (fun s => Qd.H2 e (y s) ^ 2) (729 / 8 * γ ^ 2) (by positivity)
        (fun s c => cellSq (y s c) ^ 2) (fun s => Qd.H2_sq_pt e he (y s)) (fun s => sq_nonneg _) h4
        (48 * v ^ 2) hM4
      linarith
    have k := mul_le_mul_of_nonneg_left hv2 hg2
    have : ‖R.mul (Qd.H2 e) Ω‖ ^ 2 ≤ (81 * γ) ^ 2 := by rw [hBΩ]; nlinarith only [hHB, hb, k, hg2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 this
  -- the mass operator: `‖NΩ₀‖, ‖NΩ‖ ≤ 12`
  have hNP : ∫ s, Nf (y s) ^ 2 ∂P ≤ 144 := by
    have := integral_le_cells P (fun s => Nf (y s) ^ 2) 2 (by norm_num) (fun s c => cellSq (y s c) ^ 2)
      (fun s => nf_sq_pt hNdom (y s)) (fun s => sq_nonneg _) h4 (48 * v ^ 2) hM4
    linarith only [this, hv2]
  have hNQ : ∫ s, Nf (y s) ^ 2 ∂Q ≤ ∫ s, Nf (y s) ^ 2 ∂P := hHarge _ hNconv hNeven hQN hPN
  have hN0 : ‖R.mul Nf Ω₀‖ ≤ 12 := by
    have hh : ‖R.mul Nf Ω₀‖ ^ 2 ≤ 12 ^ 2 := by rw [hNΩ₀]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 hh
  have hN : ‖R.mul Nf Ω‖ ≤ 12 := by
    have hh : ‖R.mul Nf Ω‖ ^ 2 ≤ 12 ^ 2 := by rw [hNΩ]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 hh
  -- Hellmann–Feynman in the mass
  have hEμ : Eμ = ⟪Ω, R.mul Nf Ω⟫ := by
    have hsym := shift_symm T
    have p := congrArg (fun z => ⟪Ω, z⟫) T.o01
    simp only [inner_zero_right, inner_add_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, T.unit] at p
    have h0' : ⟪Ω, (R.H₀ + R.mul (Qd.V)) Ωμ⟫ - Eg * ⟪Ω, Ωμ⟫ = 0 := by
      rw [← inner_smul_right, ← inner_sub_right, hsym, T.eigen, sub_self, inner_zero_left]
    linarith
  have hm12 : |Eμ| ≤ 12 := by
    rw [hEμ]; exact (abs_real_inner_le_norm _ _).trans (by rw [T.unit, one_mul]; exact hN)
  have hNbar12 : |Nbar| ≤ 12 := by
    rw [hNbar]; exact (abs_real_inner_le_norm _ _).trans (by rw [G.unit, one_mul]; exact hN0)
  have hsN : ‖R.mul Nf Ω - Nbar • Ω‖ ≤ 24 := by
    calc ‖R.mul Nf Ω - Nbar • Ω‖ ≤ ‖R.mul Nf Ω‖ + ‖Nbar • Ω‖ := norm_sub_le _ _
      _ ≤ 12 + 12 := by gcongr; rw [norm_smul, T.unit, mul_one, Real.norm_eq_abs]; exact hNbar12
      _ = 24 := by norm_num
  have hs₀ : ‖R.mul Nf Ω₀ - Nbar • Ω₀‖ ≤ 12 := by
    rw [hNbar]; exact (centred_le_any G.unit 0).trans (by simpa using hN0)
  have hdN : |Eμ - Nbar| ≤ 11000 * γ := by
    have e : Eμ - Nbar = ⟪Ω - Ω₀, R.mul Nf Ω⟫ + ⟪R.mul Nf Ω₀, Ω - Ω₀⟫ := by
      rw [hEμ, hNbar, inner_sub_left, inner_sub_right, ← T.symmN Ω₀ Ω, real_inner_comm (R.mul Nf Ω₀) Ω₀]; ring
    rw [e]
    have a1 := (abs_real_inner_le_norm (Ω - Ω₀) (R.mul Nf Ω)).trans
      (mul_le_mul hε hN (norm_nonneg _) (by positivity))
    have a2 := (abs_real_inner_le_norm (R.mul Nf Ω₀) (Ω - Ω₀)).trans
      (mul_le_mul hN0 hε (norm_nonneg _) (by norm_num))
    have := abs_add_le ⟪Ω - Ω₀, R.mul Nf Ω⟫ ⟪R.mul Nf Ω₀, Ω - Ω₀⟫
    linarith
  -- the free first-order vector: `‖BΩ₀μ‖ ≤ 1500γ`, `⟨Ω₀μ,VΩ₀μ⟩ ≤ 4·10⁵γ`
  have hKB : ‖R.mul (Qd.H2 e) Ω₀μ‖ ≤ 1500 * γ := by
    have hI := integral_le_two_cells P (fun s => (Qd.H2 e (y s) * ρ (y s)) ^ 2) (γ ^ 2 * 1000) (γ ^ 2 * 6300)
      (by positivity) (by positivity) (fun s c => cellSq (y s c) ^ 4) (fun s c => cellSq (y s c) ^ 2)
      (fun s => by have := B_rho_ptQ Qd hγ0 e he hm hρ (y s); linarith) (fun s => sq_nonneg _) h8 h4
      (5760 * v ^ 4) (48 * v ^ 2) hM8 hM4
    have k4 := mul_le_mul_of_nonneg_left hv4 hg2
    have k2 := mul_le_mul_of_nonneg_left hv2 hg2
    have : ‖R.mul (Qd.H2 e) Ω₀μ‖ ^ 2 ≤ (1500 * γ) ^ 2 := by rw [hΩ₀μ, hBρ]; nlinarith only [hI, k4, k2, hg2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 this
  have hKV : ⟪Ω₀μ, R.mul (Qd.V) Ω₀μ⟫ ≤ 400000 * γ := by
    have hI := integral_le_two_cells P (fun s => Qd.V (y s) * ρ (y s) ^ 2) (γ * 200) (γ * 1300)
      (by positivity) (by positivity) (fun s c => cellSq (y s c) ^ 4) (fun s c => cellSq (y s c) ^ 2)
      (fun s => by have := V_rho_ptQ Qd hγ0 hm hρ (y s); linarith)
      (fun s => mul_nonneg (Qd.V_nonneg _) (sq_nonneg _)) h8 h4
      (5760 * v ^ 4) (48 * v ^ 2) hM8 hM4
    have k4 := mul_le_mul_of_nonneg_left hv4 hγ0
    have k2 := mul_le_mul_of_nonneg_left hv2 hγ0
    rw [hΩ₀μ, hVρ]; nlinarith only [hI, k4, k2, hγ0]
  -- the form constants
  have hV0n : ∀ z, 0 ≤ Qd.V z := Qd.V_nonneg
  have hR8 : (2.828 : ℝ) ≤ √8 := by
    rw [show (2.828 : ℝ) = √(2.828 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h8p : 0 < √8 := by linarith
  set g := √γ with hgdef
  have hg0 : 0 < g := Real.sqrt_pos.2 hγ
  have hgg : g ^ 2 = γ := Real.sq_sqrt hγ0
  have hcYb : R.cY ≤ 8 / 3 := hcY.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hcY0 : 0 ≤ R.cY := R.hcY
  have hsYb : R.sY ≤ 49 := hsY.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hsY0 : 0 ≤ R.sY := R.hsY
  set α := 9 * γ / (2 * √8 * (2 * g))
  set β := 2 * (2 * g) * Qd.K / √8
  have hα : α ≤ 0.8 * g := by
    simp only [α]; rw [div_le_iff₀ (by positivity), ← hgg]
    nlinarith only [mul_le_mul_of_nonneg_right hR8 (sq_nonneg g)]
  have hK0 : 0 ≤ Qd.K := le_trans (by norm_num) Qd.hK1
  have hβ : β ≤ 1.84 * g := by
    simp only [β]; rw [div_le_iff₀ h8p]
    have hK := Qd.hK
    nlinarith only [mul_le_mul_of_nonneg_left hR8 hg0.le, hg0.le, mul_le_mul_of_nonneg_left hK hg0.le]
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hfN := R.form_dom G hΔ0.le hV0n hδ0 hδ Nf (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    (fun z => by simpa using hNdom z)
  have hfV := R.form_V G hΔ0.le hV0n hδ0 hδ
  have hfA := R.form_dom G hΔ0.le hV0n hδ0 hδ (Qd.H1 e) hα0 hβ0
    (fun z => Qd.H1_dom e he (2 * g) (by positivity) z)
  have haNb : 1 / 2 * R.cY + 0 ≤ 4 / 3 := by linarith
  have hbNb : (1 / 2 * R.cY + 0) * (260 * γ) + 1 / 2 * R.sY ≤ 26 := by
    have := mul_le_mul_of_nonneg_right haNb (by positivity : (0 : ℝ) ≤ 260 * γ)
    linarith
  have haAb : α * R.cY + β ≤ 5 * g := by
    have := mul_le_mul hα hcYb hcY0 (by positivity); linarith
  have hbAb : (α * R.cY + β) * (260 * γ) + α * R.sY ≤ 80 * g := by
    have k1 := mul_le_mul_of_nonneg_right haAb (by positivity : (0 : ℝ) ≤ 260 * γ)
    have k2 := mul_le_mul hα hsYb hsY0 (by positivity)
    have k3 : g * γ ≤ g * 1e-90 := mul_le_mul_of_nonneg_left (by linarith) hg0.le
    nlinarith only [k1, k2, k3, hg0]
  -- the abstract bound
  have hmd := mass_derivative_form T G hΔ0 hΔ'0 hgap h0μ hn0 (by positivity) (by positivity) (by norm_num)
    (by positivity) (by positivity) (by positivity) hfN hfV hfA hsA hsB hsN hs₀ hKV hKB hε hη
    (by rw [abs_le] at hdN ⊢; exact hdN) hm12 hδ0' hδ
  refine hmd.trans ?_
  -- the numbers
  refine mass_lip_numeric11 hγ hγ1 hg0.le hgg hΔ hΔ' (by positivity) haNb (by positivity)
    hbNb (by norm_num) le_rfl (by positivity) (by linarith) (by positivity) haAb
    (by positivity) hbAb (by positivity) le_rfl (by positivity) le_rfl (by norm_num) le_rfl
    (by norm_num) le_rfl (by positivity) le_rfl (by positivity) le_rfl (by positivity) le_rfl
    (by positivity) le_rfl (by positivity) le_rfl (by norm_num) le_rfl (by positivity) le_rfl


structure FastPointDataQ {γ : ℝ} (Qd : QuarticData γ) (r D : ℝ) where
  E : Type
  [nag : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  R : FormRealization E
  Ω₀ : E
  Ω : E
  Ω₁ : E
  Ωμ : E
  Ω₂ : E
  Ωxμ : E
  Ω₂μ : E
  Ω₀μ : E
  Δ : ℝ
  Eg : ℝ
  E₁ : ℝ
  Eμ : ℝ
  E₂ : ℝ
  Exμ : ℝ
  E₂μ : ℝ
  Nbar : ℝ
  e : Fin 6 → ℝ
  he : e ⬝ᵥ e = 1
  Nf : (Fin 8 → Fin 6 → ℝ) → ℝ
  hNf : Nf = massT ∨ Nf = massS
  ρ : (Fin 8 → Fin 6 → ℝ) → ℝ
  G : Gapped R.H₀ Ω₀ R.e₀ Δ
  Gr : Ground R.H₀ (R.mul Qd.V) Ω Eg
  T : Taylor2 (R.H₀ + R.mul Qd.V) (R.mul (Qd.H1 e)) (R.mul (Qd.H2 e)) (R.mul Nf) Ω Eg Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ
    E₁ Eμ E₂ Exμ E₂μ
  m : ℝ
  mτ : ℝ
  mS : ℝ
  v : ℝ
  hm : -(1 / 4) ≤ m
  hmτ : m ≤ mτ
  hmS : m ≤ mS
  hv0 : 0 ≤ v
  hv : v ≤ QEG.N.Gravity.CanonicalStep.fastVar m
  -- the free fast block: its gap is at least the least frequency, and the oscillator form bound (cited)
  hΔf : ∀ x, (∀ j, x ≤ fastFreq mτ mS j) → x ≤ Δ
  hcY : ∀ x, 0 < x → (∀ j, x ≤ fastFreq mτ mS j) → R.cY ≤ 2 / x ^ 2
  hsY : R.sY ≤ ∑ j, 1 / fastFreq mτ mS j
  -- the dressed gap: ground-state representation, Feynman–Kac–Prékopa, Brascamp–Lieb (cited)
  Ωs : Type
  [msΩ : MeasurableSpace Ωs]
  μg : Measure Ωs
  gr : E → Ωs → Fin 42 → ℝ
  Hv : Ωs → Matrix (Fin 42) (Fin 42) ℝ
  hFKP : ConvexOn ℝ Set.univ Qd.V → ∀ ω w, 0 ≤ w ⬝ᵥ (Hv ω *ᵥ w)
  hdir : ∀ χ, ⟪χ, Ω⟫ = 0 → ⟪χ, (R.H₀ + R.mul Qd.V) χ⟫ - Eg * ‖χ‖ ^ 2 = 1 / 2 * ∫ ω, gr χ ω ⬝ᵥ gr χ ω ∂μg
  hBL : ∀ χ, ⟪χ, Ω⟫ = 0 → ‖χ‖ ^ 2 ≤ ∫ ω, gr χ ω ⬝ᵥ
    ((2 • (Matrix.diagonal (fastFreq mτ mS) + Hv ω))⁻¹ *ᵥ gr χ ω) ∂μg
  hi1 : ∀ χ, Integrable (fun ω => gr χ ω ⬝ᵥ
    ((2 • (Matrix.diagonal (fastFreq mτ mS) + Hv ω))⁻¹ *ᵥ gr χ ω)) μg
  hi2 : ∀ χ, Integrable (fun ω => gr χ ω ⬝ᵥ gr χ ω) μg
  hpos : 0 ≤ ⟪Ω₀, Ω⟫
  h0μ : R.H₀ Ω₀μ - R.e₀ • Ω₀μ + (R.mul Nf Ω₀ - Nbar • Ω₀) = 0
  hNbar : Nbar = ⟪Ω₀, R.mul Nf Ω₀⟫
  hn0 : ⟪Ω₀, Ω₀μ⟫ = 0
  hΩ₀μ : Ω₀μ = R.mul ρ Ω₀
  hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m))
  -- the free law is the Gaussian vacuum; the cell coordinates are linear in the mode coordinates
  P : Measure (Fin 42 → ℝ)
  hP : P = flowVacuum mτ mS
  Q : Measure (Fin 42 → ℝ)
  y : (Fin 42 → ℝ) →ₗ[ℝ] (Fin 8 → Fin 6 → ℝ)
  -- Hargé (cited, for the Gaussian vacuum) and the density of the dressed law (Feynman–Kac–Prékopa for the convex
  -- even quartic, cited)
  harge : HargeComparison (flowVacuum mτ mS)
  hFKPQ : ConvexOn ℝ Set.univ Qd.V → ∃ W : (Fin 42 → ℝ) → ℝ, ConvexOn ℝ Set.univ W ∧ (∀ z, W (-z) = W z) ∧
    ∃ Z : ℝ, 0 < Z ∧ Q = P.withDensity (fun z => ENNReal.ofReal (Real.exp (-W z) / Z))
  h4 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 2) P
  h6 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 3) P
  h8 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 4) P
  hM4 : ∀ c, ∫ s, cellSq (y s c) ^ 2 ∂P ≤ 48 * v ^ 2
  hM6 : ∀ c, ∫ s, cellSq (y s c) ^ 3 ∂P ≤ 480 * v ^ 3
  hM8 : ∀ c, ∫ s, cellSq (y s c) ^ 4 ∂P ≤ 5760 * v ^ 4
  hAΩ : ‖R.mul (Qd.H1 e) Ω‖ ^ 2 = ∫ s, Qd.H1 e (y s) ^ 2 ∂Q
  hBΩ : ‖R.mul (Qd.H2 e) Ω‖ ^ 2 = ∫ s, Qd.H2 e (y s) ^ 2 ∂Q
  hBΩ₀ : ‖R.mul (Qd.H2 e) Ω₀‖ ^ 2 = ∫ s, Qd.H2 e (y s) ^ 2 ∂P
  hVΩ₀ : ‖R.mul Qd.V Ω₀‖ ^ 2 = ∫ s, Qd.V (y s) ^ 2 ∂P
  hNΩ : ‖R.mul Nf Ω‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂Q
  hNΩ₀ : ‖R.mul Nf Ω₀‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂P
  hBρ : ‖R.mul (Qd.H2 e) (R.mul ρ Ω₀)‖ ^ 2 = ∫ s, (Qd.H2 e (y s) * ρ (y s)) ^ 2 ∂P
  hVρ : ⟪R.mul ρ Ω₀, R.mul Qd.V (R.mul ρ Ω₀)⟫ = ∫ s, Qd.V (y s) * ρ (y s) ^ 2 ∂P
  hQ6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) Q
  hQB : Integrable (fun s => Qd.H2 e (y s) ^ 2) Q
  hPB : Integrable (fun s => Qd.H2 e (y s) ^ 2) P
  hQN : Integrable (fun s => Nf (y s) ^ 2) Q
  hPN : Integrable (fun s => Nf (y s) ^ 2) P
  hr : γ * r = E₂ - ⟪Ω₀, R.mul (Qd.H2 e) Ω₀⟫
  hD : γ * D = E₂μ - 2 * ⟪Ω₀μ, R.mul (Qd.H2 e) Ω₀⟫

attribute [instance] FastPointDataQ.nag FastPointDataQ.ips FastPointDataQ.msΩ

/-- Hargé's comparison at the point, derived from the cited theorem, the convexity of the quartic and the density -/
theorem FastPointDataQ.hHarge {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) (hγ : 0 ≤ γ) :
    ∀ g : (Fin 8 → Fin 6 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ z, g (-z) = g z) →
      Integrable (fun s => g (F.y s)) F.Q → Integrable (fun s => g (F.y s)) F.P →
      ∫ s, g (F.y s) ∂F.Q ≤ ∫ s, g (F.y s) ∂F.P := by
  obtain ⟨W, hW, hWe, hQ⟩ := F.hFKPQ (Qd.V_convex)
  intro g hg hge hiQ hiP
  have hH := F.harge
  rw [← F.hP] at hH
  exact harge_cells hH F.y W hW hWe hQ g hg hge hiQ hiP

/-- the dressed gap at the point, derived -/
theorem FastPointDataQ.gap {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) (hγ : 0 ≤ γ) :
    ∀ χ, ⟪χ, F.Ω⟫ = 0 → √(1 + F.m) * ‖χ‖ ^ 2 ≤ ⟪χ, (F.R.H₀ + F.R.mul Qd.V) χ - F.Eg • χ⟫ :=
  flow_dressed_gap _ F.Ω F.Eg F.hm F.hmτ F.hmS F.μg F.gr F.Hv (F.hFKP (Qd.V_convex)) F.hdir F.hBL
    F.hi1 F.hi2

/-- the free gap at the point, derived -/
theorem FastPointDataQ.free_gap {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) : √(1 + F.m) ≤ F.Δ :=
  F.hΔf _ (freq_floor_flow F.hm F.hmτ F.hmS)

/-- the oscillator constants at the point, derived -/
theorem FastPointDataQ.cY_le {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) : F.R.cY ≤ 2 / (1 + F.m) := by
  have h := F.hcY _ (Real.sqrt_pos.2 (by linarith [F.hm])) (freq_floor_flow F.hm F.hmτ F.hmS)
  rwa [Real.sq_sqrt (by linarith [F.hm])] at h

theorem FastPointDataQ.sY_le {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) : F.R.sY ≤ 42 / √(1 + F.m) := by
  refine F.hsY.trans ?_
  have hp : 0 < √(1 + F.m) := Real.sqrt_pos.2 (by linarith [F.hm])
  calc ∑ j, 1 / fastFreq F.mτ F.mS j ≤ ∑ _j : Fin 42, 1 / √(1 + F.m) :=
        Finset.sum_le_sum fun j _ => one_div_le_one_div_of_le hp (freq_floor_flow F.hm F.hmτ F.hmS j)
    _ = 42 / √(1 + F.m) := by simp [div_eq_mul_inv]

/-- **the size of the higher-order part** (`remainder_dressed`) -/
theorem FastPointDataQ.size_lin {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) (hγ : 0 < γ)
    (hγ1 : γ ≤ 5.228e-96) : |r| ≤ 139500 * γ :=
  remainder_dressedQ F.G F.Gr F.T.toTaylorN F.T.symmB (F.gap hγ.le) F.P F.Q F.y Qd hγ hγ1 F.e F.he F.hm
    F.hv0 F.hv F.free_gap le_rfl F.h4 F.h6 F.h8 F.hM4 F.hM6 F.hM8 F.hAΩ F.hBΩ F.hBΩ₀ F.hVΩ₀ (F.hHarge hγ.le) F.hQ6 F.hQB F.hPB r F.hr

/-- **the size of the higher-order part** (`remainder_dressed`) -/
theorem FastPointDataQ.size {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) :
    |r| ≤ 3.1e-90 :=
  (F.size_lin hγ hγ1).trans (by nlinarith)

/-- **the slope of the higher-order part** (`mass_lip_point`) -/
theorem FastPointDataQ.slope11 {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) (hγ : 0 < γ)
    (hγ1 : γ ≤ 5.228e-96) : |D| ≤ 1 / 11 := by
  obtain ⟨hNdom, hNconv, hNeven⟩ := mass_op_facts F.hNf
  have h := mass_lip_pointQ F.R Qd hγ hγ1 F.e F.he F.Nf F.ρ hNdom hNconv hNeven F.G F.Gr F.T
    (F.gap hγ.le) F.hm F.hv0 F.hv F.free_gap le_rfl F.cY_le F.sY_le F.hpos F.h0μ F.hNbar F.hn0 F.hΩ₀μ F.hρ F.P F.Q F.y F.h4 F.h6 F.h8
    F.hM4 F.hM6 F.hM8 F.hAΩ F.hBΩ F.hBΩ₀ F.hVΩ₀ F.hNΩ F.hNΩ₀ F.hBρ F.hVρ (F.hHarge hγ.le) F.hQ6 F.hQB F.hPB F.hQN F.hPN
  rw [← F.hD, abs_mul, abs_of_pos hγ] at h
  have : γ * |D| ≤ γ * (1 / 11) := by linarith
  exact le_of_mul_le_mul_left this hγ

/-- **the slope of the higher-order part** (`mass_lip_point`) -/
theorem FastPointDataQ.slope {γ r D : ℝ} {Qd : QuarticData γ} (F : FastPointDataQ Qd r D) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) :
    |D| ≤ 0.1 :=
  (F.slope11 hγ hγ1).trans (by norm_num)

/-- **The higher-order part along one mass**, for the cell quartic `Qd`. -/
structure LineSourcesQ {γ : ℝ} (Qd : QuarticData γ) (F : ℝ → ℝ) (I : Set ℝ) where
  D : ℝ → ℝ
  deriv : ∀ x ∈ I, HasDerivAt F (D x) x
  pt : ∀ x ∈ I, FastPointDataQ Qd (F x) (D x)

theorem LineSourcesQ.lip {γ : ℝ} {Qd : QuarticData γ} {F : ℝ → ℝ} {I : Set ℝ} (L : LineSourcesQ Qd F I)
    (hI : Convex ℝ I) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) {x x' : ℝ} (hx : x ∈ I) (hx' : x' ∈ I) :
    |F x - F x'| ≤ 0.1 * |x - x'| := by
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := L.D) (C := 0.1)
    (fun z hz => (L.deriv z hz).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs]; exact (L.pt z hz).slope hγ hγ1) hx' hx
  simpa [Real.norm_eq_abs] using h

/-- **The remainders of the cell flow from their sources at the quartic of each step**: with the cell
quartic `Qd n` of step `n` at scale `q n ∈ (0, 5.228·10⁻⁹⁶]`, the higher-order parts satisfy `RemaindersW`. -/
theorem remaindersW_runningQ (q : ℕ → ℝ) (hq : ∀ n, 0 < q n ∧ q n ≤ 5.228e-96)
    (Qd : ∀ n, QuarticData (q n)) (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSourcesQ (Qd n) (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n a, -(1 / 4) ≤ a → LineSourcesQ (Qd n) (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSourcesQ (Qd n) (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n a, -(1 / 4) ≤ a → LineSourcesQ (Qd n) (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    RemaindersW rτ rS := by
  have lip2 : ∀ r : ℕ → ℝ → ℝ → ℝ,
      (∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSourcesQ (Qd n) (fun a => r n a b) (Set.Ici (-(1 / 4)))) →
      (∀ n a, -(1 / 4) ≤ a → LineSourcesQ (Qd n) (fun b => r n a b) (Set.Icc (-(1 / 4)) (1 / 4))) →
      ∀ n a b a' b', InDom a b → InDom a' b' → |r n a b - r n a' b'| ≤ 0.1 * (|a - a'| + |b - b'|) := by
    intro r la lb n a b a' b' h h'
    have e1 := (la n b h.2.1 h.2.2).lip (convex_Ici _) (hq n).1 (hq n).2 (Set.mem_Ici.2 h.1) (Set.mem_Ici.2 h'.1)
    have e2 := (lb n a' h'.1).lip (convex_Icc _ _) (hq n).1 (hq n).2 ⟨h.2.1, h.2.2⟩ ⟨h'.2.1, h'.2.2⟩
    have t := abs_sub_le (r n a b) (r n a' b) (r n a' b')
    linarith
  refine ⟨fun n a b h => ((lτa n b h.2.1 h.2.2).pt a (Set.mem_Ici.2 h.1)).size (hq n).1 (hq n).2,
    fun n a b h => ((lSa n b h.2.1 h.2.2).pt a (Set.mem_Ici.2 h.1)).size (hq n).1 (hq n).2,
    lip2 rτ lτa lτb, lip2 rS lSa lSb⟩

end QEG.PaperVN.RemGen
