module

public import QEG.Unification.Chain.QGRemainderCells
public import QEG.PaperV.GroundPerturbation

/-!
# The higher-order parts of the cell flow in the dressed fast vacuum (Paper V, step «Higher-order parts», derived)

The coefficient map reads `γ r = E₀″ − ⟨0|H″|0⟩`. The exact second-order formula (`second_order`) involves the dressed
fast vacuum `Ω` of `H_f + V`; the norms in `Ω` are compared with the Gaussian ones by the moment comparison of a
log-concave perturbation of a Gaussian (Feynman–Kac, Prékopa, Brascamp–Lieb, Hargé: the cited row of Lemma
S-dressed), applied to the convex functions `Σ_c |y_c|⁶` and `H″²`.

* `remainder_dressed`: `γ|r| ≤ 2·648γ²M₆/Δ′ + (4 + ‖φ‖)‖φ‖‖H″Ω₀‖`, `(Δ − ⟨V⟩₀)‖φ‖ ≤ ‖VΩ₀‖`;
* `remainder_dressed_numeric`: on the flow domain, `|r| ≤ 3.1·10⁻⁹⁰`.

This replaces the cited second-order estimate `hpert` of `remainder_bd`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix RealInnerProductSpace QEG.PaperV.FastSector QEG.PaperV.GroundPerturbation
open QEG.PaperV.Partials


/-! ## Convexity and parity of the two functions compared -/

theorem convexOn_finsum {ι F : Type*} [AddCommGroup F] [Module ℝ F] (t : Finset ι) (g : ι → F → ℝ)
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i)) : ConvexOn ℝ Set.univ (fun x => ∑ i ∈ t, g i x) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (hg i).2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab

/-- the square of a linear functional is convex -/
theorem convexOn_sq_linear {F : Type*} [AddCommGroup F] [Module ℝ F] (ℓ : F →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x => (ℓ x) ^ 2) :=
  (Even.convexOn_pow (𝕜 := ℝ) even_two).comp_linearMap ℓ

/-- the coordinate `y_{c,i}` as a linear functional -/
def coordL (c : Fin 8) (i : Fin 6) : (Fin 8 → Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := y c i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- a weighted linear functional of a cell -/
def cellL (a : Fin 6 → ℝ) (c : Fin 8) : (Fin 8 → Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, a i * y c i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

theorem cellSq_convex (c : Fin 8) : ConvexOn ℝ Set.univ (fun y : Fin 8 → Fin 6 → ℝ => cellSq (y c)) := by
  have : (fun y : Fin 8 → Fin 6 → ℝ => cellSq (y c)) = fun y => ∑ i ∈ Finset.univ, (coordL c i y) ^ 2 := by
    funext y; simp [cellSq, dotProduct, coordL, sq]
  rw [this]; exact convexOn_finsum _ _ fun i => convexOn_sq_linear _

/-- **`Σ_c |y_c|⁶` is convex** -/
theorem sixth_convex : ConvexOn ℝ Set.univ (fun y : Fin 8 → Fin 6 → ℝ => ∑ c, cellSq (y c) ^ 3) :=
  convexOn_finsum _ _ fun c => by
    have := (cellSq_convex c).pow (fun y _ => cellSq_nonneg (y c)) 3
    exact this

/-- the weighted squared norm `y_c·W y_c` of a cell is convex for `κ ≥ 0` -/
theorem weighted_convex (κ : ℝ) (h0 : 0 ≤ κ) (c : Fin 8) :
    ConvexOn ℝ Set.univ (fun y : Fin 8 → Fin 6 → ℝ => y c ⬝ᵥ (weightC κ *ᵥ y c)) := by
  have hw : ∀ i, 0 ≤ (![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i := by intro i; fin_cases i <;> simp [h0]
  have : (fun y : Fin 8 → Fin 6 → ℝ => y c ⬝ᵥ (weightC κ *ᵥ y c)) =
      fun y => ∑ i ∈ Finset.univ, (![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i • (coordL c i y) ^ 2 := by
    funext y; rw [weightC_apply]; simp [coordL, sq]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact convexOn_finsum _ _ fun i => (convexOn_sq_linear _).smul (hw i)

/-- **`H₂ ≥ 0` and `H₂²` is convex** for `κ ∈ [0, 3]`, `γ ≥ 0` -/
theorem H2_nonneg (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    0 ≤ H2 κ γ e y := by
  unfold H2
  have he3 := weightC_diag κ h0 h3 e
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => ?_)
  have h1 := weightC_diag κ h0 h3 (y c)
  have := mul_nonneg he3.1 h1.1
  positivity

theorem H2_convex (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) (e : Fin 6 → ℝ) :
    ConvexOn ℝ Set.univ (fun y => H2 κ γ e y) := by
  have he3 := weightC_diag κ h0 h3 e
  have hlin : ∀ c, (fun y : Fin 8 → Fin 6 → ℝ => e ⬝ᵥ (weightC κ *ᵥ y c)) =
      fun y => cellL (fun i => (![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i * e i) c y := by
    intro c; funext y; rw [weightC_apply]; simp [cellL]
  have hc : ∀ c, ConvexOn ℝ Set.univ (fun y : Fin 8 → Fin 6 → ℝ => (e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 +
      (e ⬝ᵥ (weightC κ *ᵥ e)) * (y c ⬝ᵥ (weightC κ *ᵥ y c)) / 2) := by
    intro c
    have a : ConvexOn ℝ Set.univ (fun y : Fin 8 → Fin 6 → ℝ => (e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2) := by
      have a0 := convexOn_sq_linear (cellL (fun i => (![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i * e i) c)
      refine a0.congr fun y _ => ?_
      exact (congrFun (hlin c) y).symm ▸ rfl
    have b := (weighted_convex κ h0 c).smul (div_nonneg he3.1 (by norm_num) : 0 ≤ (e ⬝ᵥ (weightC κ *ᵥ e)) / 2)
    have := a.add b
    refine this.congr fun y _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have := (convexOn_finsum Finset.univ _ hc).smul (by positivity : 0 ≤ γ / 4)
  refine this.congr fun y _ => ?_
  simp [H2, smul_eq_mul]

theorem H2_sq_convex (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) (e : Fin 6 → ℝ) :
    ConvexOn ℝ Set.univ (fun y => H2 κ γ e y ^ 2) := by
  have := (H2_convex κ γ h0 h3 hγ e).pow (fun y _ => H2_nonneg κ γ h0 h3 hγ e y) 2
  exact this

theorem sixth_even (y : Fin 8 → Fin 6 → ℝ) : ∑ c, cellSq ((-y) c) ^ 3 = ∑ c, cellSq (y c) ^ 3 := by
  simp [cellSq]

theorem H2_even (κ γ : ℝ) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : H2 κ γ e (-y) = H2 κ γ e y := by
  simp only [H2, Pi.neg_apply, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_sq, neg_neg, neg_mul_neg]

/-- **The numerical bound** from the dressed estimate: with `M₄ = 48𝔳²`, `M₆ = 480𝔳³`, `M₈ = 5760𝔳⁴`,
`0 ≤ 𝔳 ≤ 0.396`, gaps `Δ, Δ′ ≥ 0.86` and `γ ≤ 5.228·10⁻⁹⁶`. -/
theorem remainder_dressed_numeric {γ v Δ Δ' p b w r : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (hv0 : 0 ≤ v)
    (hv : v ≤ 0.396) (hΔ : 0.86 ≤ Δ) (hΔ' : 0.86 ≤ Δ') (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hw0 : 0 ≤ w)
    (hb : b ^ 2 ≤ 729 * γ ^ 2 * (48 * v ^ 2)) (hw : w ^ 2 ≤ 324 * γ ^ 2 * (5760 * v ^ 4))
    (hp : (Δ - w) * p ≤ w)
    (hr : γ * |r| ≤ 2 * (648 * γ ^ 2 * (480 * v ^ 3)) / Δ' + (4 + p) * p * b) :
    |r| ≤ 3.1e-90 := by
  have hv2 : v ^ 2 ≤ 0.1569 := by nlinarith
  have hv3 : v ^ 3 ≤ 0.0621 := by have := pow_le_pow_left₀ hv0 hv 3; norm_num at this ⊢; linarith
  have hv4 : v ^ 4 ≤ 0.02460 := by have := pow_le_pow_left₀ hv0 hv 4; norm_num at this ⊢; linarith
  -- `b ≤ 75γ`, `w ≤ 215γ`
  have hbγ : b ≤ 75 * γ := by
    have : b ^ 2 ≤ (75 * γ) ^ 2 := by nlinarith [sq_nonneg γ]
    exact (pow_le_pow_iff_left₀ hb0 (by positivity) (by norm_num)).1 this
  have hwγ : w ≤ 215 * γ := by
    have : w ^ 2 ≤ (215 * γ) ^ 2 := by nlinarith [sq_nonneg γ]
    exact (pow_le_pow_iff_left₀ hw0 (by positivity) (by norm_num)).1 this
  have hwsmall : w ≤ 0.01 := by nlinarith
  -- `p ≤ 252γ ≤ 1`
  have hpγ : p ≤ 252 * γ := by
    have h1 : 0.85 * p ≤ w := by nlinarith
    nlinarith
  have hp1 : p ≤ 1 := by nlinarith
  -- the two terms
  have t1 : 2 * (648 * γ ^ 2 * (480 * v ^ 3)) / Δ' ≤ 45000 * γ ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg γ, mul_nonneg (sq_nonneg γ) (pow_nonneg hv0 3)]
  have t2 : (4 + p) * p * b ≤ 5 * (252 * γ) * (75 * γ) := by
    have := mul_le_mul (mul_le_mul (by linarith : 4 + p ≤ 5) hpγ hp0 (by norm_num)) hbγ hb0 (by positivity)
    linarith
  have hsum : γ * |r| ≤ γ * (139500 * γ) := by nlinarith
  have := le_of_mul_le_mul_left hsum hγ
  nlinarith

/-- **The higher-order part in the dressed vacuum, from its sources** (Paper V, step «Higher-order parts»):
`H₀` the free fast block with Gaussian vacuum `Ω₀` and gap `Δ`, `V ≥ 0` the quartic at `X = 0`, `Ω` the dressed vacuum
with gap `Δ′` above it, the Taylor data of the family in the retained coordinate (analyticity: Kato, cited), and the
realization of `A = H′`, `B = H″`, `V` as multiplication by `H₁, H₂, V₀` of the fast components under the Gaussian
law `P` of `Ω₀` and the law `Q` of `Ω`, with the moment comparison of the dressed law (cited) for `Σ_c|y_c|⁶` and
`H₂²`. Then `γ r = E₂ − ⟨Ω₀, BΩ₀⟩` obeys `|r| ≤ 3.1·10⁻⁹⁰` on the flow domain. -/
theorem remainder_dressed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H₀ V A B : E →ₗ[ℝ] E} {Ω₀ Ω Ω₁ Ω₂ : E} {e₀ Δ Eg E₁ E₂ Δ' : ℝ}
    (G : Gapped H₀ Ω₀ e₀ Δ) (R : Ground H₀ V Ω Eg) (T : Taylor (H₀ + V) A B Ω Eg Ω₁ Ω₂ E₁ E₂)
    (hsymB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hgap : ∀ ψ, ⟪ψ, Ω⟫ = 0 → Δ' * ‖ψ‖ ^ 2 ≤ ⟪ψ, (H₀ + V) ψ - Eg • ψ⟫)
    {S : Type*} [MeasurableSpace S] (P Q : Measure S) (y : S → Fin 8 → Fin 6 → ℝ)
    (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    {m v : ℝ} (hm : -(1 / 4) ≤ m) (hv0 : 0 ≤ v) (hv : v ≤ QEG.Gravity.CanonicalStep.fastVar m)
    -- the free gap is the least fast frequency; the dressed gap is at least it (Brascamp–Lieb, cited)
    (hΔm : Real.sqrt (1 + m) ≤ Δ) (hΔm' : Real.sqrt (1 + m) ≤ Δ')
    -- the Gaussian cell moments (Isserlis, cited; upper bounds with the largest component variance `v`)
    (h4 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 2) P) (h6 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 3) P)
    (h8 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 4) P)
    (hM4 : ∀ c, ∫ s, cellSq (y s c) ^ 2 ∂P ≤ 48 * v ^ 2) (hM6 : ∀ c, ∫ s, cellSq (y s c) ^ 3 ∂P ≤ 480 * v ^ 3)
    (hM8 : ∀ c, ∫ s, cellSq (y s c) ^ 4 ∂P ≤ 5760 * v ^ 4)
    -- the realization of the operators as multiplications
    (hAΩ : ‖A Ω‖ ^ 2 = ∫ s, H1 κ γ e (y s) ^ 2 ∂Q) (hBΩ : ‖B Ω‖ ^ 2 = ∫ s, H2 κ γ e (y s) ^ 2 ∂Q)
    (hBΩ₀ : ‖B Ω₀‖ ^ 2 = ∫ s, H2 κ γ e (y s) ^ 2 ∂P) (hVΩ₀ : ‖V Ω₀‖ ^ 2 = ∫ s, V0 κ γ (y s) ^ 2 ∂P)
    -- the moment comparison of the dressed law (Hargé for a law log-concave relative to the Gaussian one and centred
    -- by symmetry; the log-concavity is the cited Feynman–Kac–Prékopa row), for convex even functions
    (hHarge : ∀ g : (Fin 8 → Fin 6 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ z, g (-z) = g z) →
      Integrable (fun s => g (y s)) Q → Integrable (fun s => g (y s)) P →
      ∫ s, g (y s) ∂Q ≤ ∫ s, g (y s) ∂P)
    (hQ6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) Q)
    (hQB : Integrable (fun s => H2 κ γ e (y s) ^ 2) Q) (hPB : Integrable (fun s => H2 κ γ e (y s) ^ 2) P)
    (r : ℝ) (hr : γ * r = E₂ - ⟪Ω₀, B Ω₀⟫) :
    |r| ≤ 3.1e-90 := by
  have hg2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hΔ : (0.86 : ℝ) ≤ Δ := (flow_gap hm).trans hΔm
  have hΔ' : (0.86 : ℝ) ≤ Δ' := (flow_gap hm).trans hΔm'
  have hP6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) P := integrable_finsetSum _ fun c _ => h6 c
  have hHarge6 := hHarge _ sixth_convex sixth_even hQ6 hP6
  have hHargeB := hHarge _ (H2_sq_convex κ γ h0 h3 hγ.le e) (fun z => by rw [H2_even]) hQB hPB
  -- `‖AΩ‖² ≤ 648γ²M₆`
  have hA : ‖A Ω‖ ^ 2 ≤ 648 * γ ^ 2 * (480 * v ^ 3) := by
    rw [hAΩ]
    have hint : Integrable (fun s => 81 * γ ^ 2 * ∑ c, cellSq (y s c) ^ 3) Q := hQ6.const_mul _
    calc ∫ s, H1 κ γ e (y s) ^ 2 ∂Q ≤ ∫ s, 81 * γ ^ 2 * ∑ c, cellSq (y s c) ^ 3 ∂Q :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => sq_nonneg _) hint
            (Filter.Eventually.of_forall fun s => H1_sq_pt κ γ h0 h3 e he (y s))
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
    have := integral_le_cells P (fun s => H2 κ γ e (y s) ^ 2) (729 / 8 * γ ^ 2) (by positivity)
      (fun s c => cellSq (y s c) ^ 2) (fun s => H2_sq_pt κ γ h0 h3 e he (y s)) (fun s => sq_nonneg _) h4
      (48 * v ^ 2) hM4
    linarith
  have hw : ‖V Ω₀‖ ^ 2 ≤ 324 * γ ^ 2 * (5760 * v ^ 4) := by
    rw [hVΩ₀]
    have := integral_le_cells P (fun s => V0 κ γ (y s) ^ 2) (81 / 2 * γ ^ 2) (by positivity)
      (fun s c => cellSq (y s c) ^ 4) (fun s => V0_sq_pt κ γ h0 h3 (y s)) (fun s => sq_nonneg _) h8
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
  exact remainder_dressed_numeric hγ hγ1 hv0 (hv.trans (fastVar_quarter hm)) hΔ hΔ' (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hb hw hp hγr

end QEG.Unification.Chain
