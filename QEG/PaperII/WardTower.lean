module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Polynomial
public import QEG.PaperI.FreeFallLocal

@[expose] public section

/-!
# Paper II, Lemma 6.5, Propositions 6.9 and 6.11, Corollary 6.12: the Ward–Deser tower

The proofs of the text: the tangent action of `G ↦ Φ*G` on the chart `G = ḡ + κ h` splits as
`δh = δ₀h + κ δ₁h` (Lemma 6.5); inserting the expansion of the action and this transformation into
the exact naturality identity and equating powers of `κ` gives the tower.

* `tangent_split`: Lemma 6.5. With `L` the Lie derivative along `ξ` (linear in the tensor),
  `L_{κξ}(ḡ + κ h) = κ (L ḡ + κ L h)`, so `δ₀h = L ḡ` and `δ₁h = L h`.
* `ward_tower`: Propositions 6.9 and 6.11. `S` is the carrier action as a function of the metric;
  `natural` is its exact naturality in infinitesimal form, `DS(G)[L G] = 0`; `vacuum` says that the
  background is a vacuum solution, `DS(ḡ) = 0`. The vertices enter through the expansion of the
  first variation: `δ_w S_n` is the coefficient of `κ^{n−1}` in `κ ↦ DS(ḡ + κh)[w]` (the derivative
  of the degree-`n` vertex in the direction `w`). Then `δ₀S₂ = 0` and
  `δ₀S_{n+1} + δ₁S_n = 0` for `n ≥ 2`.
* `vertices_unique`: Corollary 6.12. The vertices are the coefficients of one action: two
  expansions of the same action have the same coefficients.
-/

namespace QEG.PaperII.WardTower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 6.5 (linearized carrier naturality).** For a generator `κ ξ`, the tangent action on
`G = ḡ + κ h` is `κ (δ₀h + κ δ₁h)` with `δ₀h = L_ξ ḡ` and `δ₁h = L_ξ h`, where `L_ξ` is linear in
the tensor and `L_{κξ} = κ L_ξ`. -/
theorem tangent_split (L : E →ₗ[ℝ] E) (gbar h : E) (κ : ℝ) :
    κ • L (gbar + κ • h) = κ • (L gbar + κ • L h) := by
  rw [map_add, map_smul]

/-- the first variation along the chart `κ ↦ ḡ + κ h` in a direction `w` -/
noncomputable def variation (S : E → ℝ) (gbar h w : E) (κ : ℝ) : ℝ :=
  fderiv ℝ S (gbar + κ • h) w

/-- `δ_w S_n`: the coefficient of `κ^{n−1}` in the first variation in the direction `w` -/
noncomputable def dS (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) : ℝ := p.coeff (n - 1)

/-- two functions continuous at `0` that agree off `0` near `0` agree near `0` -/
theorem eventuallyEq_of_punctured {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ᶠ κ in nhds 0, κ ≠ 0 → f κ = g κ) : f =ᶠ[nhds 0] g := by
  have h' : f =ᶠ[nhdsWithin 0 {0}ᶜ] g := eventually_nhdsWithin_iff.2 h
  have h0 : f 0 = g 0 := by
    have t1 : Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds (f 0)) := hf.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (t1.congr' h') t2
  filter_upwards [h] with κ hκ
  by_cases hk : κ = 0
  · rw [hk]; exact h0
  · exact hκ hk

/-- the tower in terms of the two directions `u = δ₀h` and `v = δ₁h` of the tangent action -/
theorem ward_tower_uv (S : E → ℝ) (gbar h u v : E)
    (natural : ∀ᶠ κ in nhds (0 : ℝ), fderiv ℝ S (gbar + κ • h) (u + κ • v) = 0)
    (vacuum : fderiv ℝ S gbar = 0)
    (pA pB : FormalMultilinearSeries ℝ ℝ ℝ)
    (hA : HasFPowerSeriesAt (variation S gbar h u) pA 0)
    (hB : HasFPowerSeriesAt (variation S gbar h v) pB 0) :
    dS pA 2 = 0 ∧ ∀ n, 2 ≤ n → dS pA (n + 1) + dS pB n = 0 := by
  set A := variation S gbar h u
  set B := variation S gbar h v
  -- the exact identity along the chart: `A κ + κ B κ = 0`
  have hg : ∀ᶠ κ in nhds (0 : ℝ), A κ + κ * B κ = 0 := by
    filter_upwards [natural] with κ hκ
    have : fderiv ℝ S (gbar + κ • h) (u + κ • v) = A κ + κ * B κ := by
      simp only [A, B, variation, map_add, map_smul, smul_eq_mul]
    rw [← this]; exact hκ
  have hA0 : A 0 = 0 := by simpa using hg.self_of_nhds
  -- the slope of `A` at `0` is `−B`
  have hslope : dslope A 0 =ᶠ[nhds 0] fun κ => -B κ := by
    refine eventuallyEq_of_punctured (hA.dslope_fslope).analyticAt.continuousAt
      hB.analyticAt.continuousAt.neg ?_
    filter_upwards [hg] with κ hκ hk
    rw [dslope_of_ne _ hk, slope_def_field, hA0, sub_zero, sub_zero]
    field_simp
    linarith
  have hser := (hA.dslope_fslope).eq_formalMultilinearSeries_of_eventually (HasFPowerSeriesAt.neg hB) hslope
  have hcoeff : ∀ m, pA.coeff (m + 1) = -pB.coeff m := by
    intro m
    rw [← FormalMultilinearSeries.coeff_fslope, hser]
    rfl
  have hB0 : pB.coeff 0 = 0 := by
    have hb : B 0 = 0 := by
      simp only [B, variation, zero_smul, add_zero, vacuum, ContinuousLinearMap.zero_apply]
    have hc := hB.coeff_zero (fun _ => 1)
    rw [hb] at hc
    exact hc
  refine ⟨?_, fun n hn => ?_⟩
  · simp only [dS]; rw [show 2 - 1 = 0 + 1 from rfl, hcoeff 0, hB0, neg_zero]
  · simp only [dS]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, hcoeff m]
    ring

/-- **Propositions 6.9 and 6.11 (Ward–Deser tower).** -/
theorem ward_tower (S : E → ℝ) (L : E →ₗ[ℝ] E) (gbar h : E)
    (natural : ∀ᶠ κ in nhds (0 : ℝ), fderiv ℝ S (gbar + κ • h) (L (gbar + κ • h)) = 0)
    (vacuum : fderiv ℝ S gbar = 0)
    (pA pB : FormalMultilinearSeries ℝ ℝ ℝ)
    (hA : HasFPowerSeriesAt (variation S gbar h (L gbar)) pA 0)
    (hB : HasFPowerSeriesAt (variation S gbar h (L h)) pB 0) :
    dS pA 2 = 0 ∧ ∀ n, 2 ≤ n → dS pA (n + 1) + dS pB n = 0 :=
  ward_tower_uv S gbar h (L gbar) (L h)
    (by filter_upwards [natural] with κ hκ; rwa [map_add, map_smul] at hκ) vacuum pA pB hA hB

/-- **Exact naturality gives its infinitesimal form** (the step of `coupling_annihilates_relabellings`,
Paper I): if `S` is differentiable at `G` and constant along a curve `γ` through `G` with velocity
`L G` (the flow `Φ_t*G` of the relabelling, whose velocity is the Lie derivative), then
`DS(G)[L G] = 0`. -/
theorem natural_of_flow (S : E → ℝ) (G v : E) (hS : DifferentiableAt ℝ S G) (γ : ℝ → E)
    (hγ0 : γ 0 = G) (hγ : HasDerivAt γ v 0) (hinv : ∀ t, S (γ t) = S G) : fderiv ℝ S G v = 0 := by
  have h1 : HasDerivAt (fun t => S (γ t)) (fderiv ℝ S G v) 0 := by
    rw [← hγ0] at hS ⊢; exact hS.hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun t => S (γ t)) 0 0 := by
    rw [show (fun t => S (γ t)) = fun _ => S G from funext hinv]; exact hasDerivAt_const 0 _
  exact h1.unique h2

/-- **Propositions 6.9 and 6.11 from the exact carrier identity.** The text's starting point,
`S_G[Φ*G] = S_G[G]`, enters as invariance of `S` along the relabelling flow through each
`G = ḡ + κh` near the background, with velocity `L G`. -/
theorem ward_tower_of_flow (S : E → ℝ) (L : E →ₗ[ℝ] E) (gbar h : E)
    (hdiff : ∀ᶠ κ in nhds (0 : ℝ), DifferentiableAt ℝ S (gbar + κ • h))
    (flow : ∀ᶠ κ in nhds (0 : ℝ), ∃ γ : ℝ → E, γ 0 = gbar + κ • h ∧
      HasDerivAt γ (L (gbar + κ • h)) 0 ∧ ∀ t, S (γ t) = S (gbar + κ • h))
    (vacuum : fderiv ℝ S gbar = 0)
    (pA pB : FormalMultilinearSeries ℝ ℝ ℝ)
    (hA : HasFPowerSeriesAt (variation S gbar h (L gbar)) pA 0)
    (hB : HasFPowerSeriesAt (variation S gbar h (L h)) pB 0) :
    dS pA 2 = 0 ∧ ∀ n, 2 ≤ n → dS pA (n + 1) + dS pB n = 0 := by
  refine ward_tower S L gbar h ?_ vacuum pA pB hA hB
  filter_upwards [hdiff, flow] with κ hd ⟨γ, h0, hv, hi⟩
  exact natural_of_flow S _ _ hd γ h0 hv hi

/-- **Corollary 6.12 (coefficient-level closure).** The vertices are the coefficients of one
action: two expansions of the same first variation coincide coefficient by coefficient, so no
vertex is an independent order-by-order coupling. -/
theorem vertices_unique (S : E → ℝ) (gbar h w : E) (p q : FormalMultilinearSeries ℝ ℝ ℝ)
    (hp : HasFPowerSeriesAt (variation S gbar h w) p 0)
    (hq : HasFPowerSeriesAt (variation S gbar h w) q 0) : ∀ n, dS p n = dS q n := by
  intro n; rw [hp.eq_formalMultilinearSeries hq]

/-! ### The tower on the metric fields of `ℝ × ℝ³`

The Lie derivative is `lieMetric` and the relabelling flow is Paper I's `Cited.RelabellingFlow`;
the action is that of a natural density (Paper I `hinv_of_relabelling`: relative locality `hSrel`
and naturality `hnat`), so the exact identity `S_G[Φ*G] = S_G[G]` is proved along each flow
(`region_pull_invariant`), not assumed. -/

open QEG.PaperI QEG.Conservation MeasureTheory in
/-- the Lie derivative of the metric is linear in the metric -/
theorem lieMetric_add_smul (g h : STField 3) (ξ : ℝ × (Fin 3 → ℝ) → Option (Fin 3) → ℝ) (κ : ℝ)
    (hg : ∀ μ ν, Differentiable ℝ (fun y => g y μ ν)) (hh : ∀ μ ν, Differentiable ℝ (fun y => h y μ ν)) :
    lieMetric stDir (g + κ • h) ξ = lieMetric stDir g ξ + κ • lieMetric stDir h ξ := by
  funext x μ ν
  have hd : fderiv ℝ (fun y => g y μ ν + κ * h y μ ν) x =
      fderiv ℝ (fun y => g y μ ν) x + κ • fderiv ℝ (fun y => h y μ ν) x :=
    ((hg μ ν x).hasFDerivAt.add ((hh μ ν x).hasFDerivAt.const_mul κ)).fderiv
  have he : (fun y => (g + κ • h) y μ ν) = fun y => g y μ ν + κ * h y μ ν := by
    funext y; simp
  simp only [lieMetric, he, hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

open QEG.PaperI QEG.Conservation MeasureTheory in
/-- **The exact carrier identity along the relabelling flow.** For an action of a natural density,
`DS(emb G)[emb L_ξ G] = 0` at every metric `G` with a relabelling flow (proof of Paper I
`hinv_of_relabelling`). -/
theorem natural_metric {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (emb : STField 3 →ₗ[ℝ] C) (S : C → ℝ) (dens : STField 3 → ℝ × (Fin 3 → ℝ) → ℝ)
    (hloc : ∀ h (K : Set (ℝ × (Fin 3 → ℝ))), IsCompact K → IntegrableOn (dens h) K)
    (hSrel : ∀ (G : STField 3) (K : Set (ℝ × (Fin 3 → ℝ))) h, IsCompact K →
      (∀ x, x ∉ K → h x = G x) → S (emb h) - S (emb G) = ∫ x in K, (dens h x - dens G x))
    (hnat : ∀ (φ ψ : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ)) (h : STField 3), Differentiable ℝ φ →
      (∀ y, φ (ψ y) = y) → (∀ x, ψ (φ x) = x) → ∀ x,
        dens (pullST φ h) x = |(fderiv ℝ φ x).det| * dens h (φ x))
    (G : STField 3) (hS : DifferentiableAt ℝ S (emb G)) (hflow : Cited.RelabellingFlow emb G)
    (ξ : ℝ × (Fin 3 → ℝ) → Option (Fin 3) → ℝ)
    (hξ : ∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l))
    (hξc : ∀ l, HasCompactSupport (fun p => ξ p l)) :
    fderiv ℝ S (emb G) (emb (lieMetric stDir G ξ)) = 0 := by
  obtain ⟨K, φ, ψ, hK, h0, hd, hφψ, hψφ, hoff, hγ⟩ := hflow ξ hξ hξc
  have hinvS : ∀ t, S (emb (pullST (φ t) G)) = S (emb G) := fun t => by
    have hrel := hSrel G K (pullST (φ t) G) hK fun x hx => pullST_off hK.isClosed (hoff t) G hx
    rw [integral_sub (hloc _ K hK) (hloc G K hK),
      region_pull_invariant dens hK.isClosed (hd t) (hφψ t) (hψφ t) (hoff t) G
        (hnat (φ t) (ψ t) G (hd t) (hφψ t) (hψφ t)), sub_self] at hrel
    linarith
  exact natural_of_flow S (emb G) _ hS (fun t => emb (pullST (φ t) G)) (by simp [h0, pullST_id]) hγ hinvS

open QEG.PaperI QEG.Conservation MeasureTheory in
/-- **Propositions 6.9 and 6.11 on the metric fields of `ℝ × ℝ³`.** The action of a natural
density, a background `ḡ` and a perturbation `h` with differentiable components, a compactly
supported smooth generator `ξ` and the relabelling flow through each `ḡ + κh`: with
`δ₀h = L_ξ ḡ` and `δ₁h = L_ξ h` (`lieMetric`, Lemma 6.5), the tower holds. -/
theorem ward_tower_metric {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (emb : STField 3 →ₗ[ℝ] C) (S : C → ℝ) (dens : STField 3 → ℝ × (Fin 3 → ℝ) → ℝ)
    (hloc : ∀ h (K : Set (ℝ × (Fin 3 → ℝ))), IsCompact K → IntegrableOn (dens h) K)
    (hSrel : ∀ (G : STField 3) (K : Set (ℝ × (Fin 3 → ℝ))) h, IsCompact K →
      (∀ x, x ∉ K → h x = G x) → S (emb h) - S (emb G) = ∫ x in K, (dens h x - dens G x))
    (hnat : ∀ (φ ψ : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ)) (h : STField 3), Differentiable ℝ φ →
      (∀ y, φ (ψ y) = y) → (∀ x, ψ (φ x) = x) → ∀ x,
        dens (pullST φ h) x = |(fderiv ℝ φ x).det| * dens h (φ x))
    (gbar h : STField 3) (hg : ∀ μ ν, Differentiable ℝ (fun y => gbar y μ ν))
    (hh : ∀ μ ν, Differentiable ℝ (fun y => h y μ ν))
    (ξ : ℝ × (Fin 3 → ℝ) → Option (Fin 3) → ℝ)
    (hξ : ∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l))
    (hξc : ∀ l, HasCompactSupport (fun p => ξ p l))
    (hflow : ∀ κ : ℝ, Cited.RelabellingFlow emb (gbar + κ • h))
    (hdiff : ∀ᶠ κ in nhds (0 : ℝ), DifferentiableAt ℝ S (emb gbar + κ • emb h))
    (vacuum : fderiv ℝ S (emb gbar) = 0) (pA pB : FormalMultilinearSeries ℝ ℝ ℝ)
    (hA : HasFPowerSeriesAt (variation S (emb gbar) (emb h) (emb (lieMetric stDir gbar ξ))) pA 0)
    (hB : HasFPowerSeriesAt (variation S (emb gbar) (emb h) (emb (lieMetric stDir h ξ))) pB 0) :
    dS pA 2 = 0 ∧ ∀ n, 2 ≤ n → dS pA (n + 1) + dS pB n = 0 := by
  refine ward_tower_uv S (emb gbar) (emb h) _ _ ?_ vacuum pA pB hA hB
  filter_upwards [hdiff] with κ hκ
  have hG : emb gbar + κ • emb h = emb (gbar + κ • h) := by rw [map_add, map_smul]
  rw [hG] at hκ ⊢
  have := natural_metric emb S dens hloc hSrel hnat (gbar + κ • h) hκ (hflow κ) ξ hξ hξc
  rw [lieMetric_add_smul gbar h ξ κ hg hh] at this
  rwa [show emb (lieMetric stDir gbar ξ + κ • lieMetric stDir h ξ) =
    emb (lieMetric stDir gbar ξ) + κ • emb (lieMetric stDir h ξ) by rw [map_add, map_smul]] at this

/-! ### Proposition 6.10: the cubic vertex is the self-stress vertex of the seed -/

/-- the covariantized seed on a background `g`: `S₂^g[h] = ½ D²S(g)[h, h]` -/
noncomputable def seed (D2 : E → E →L[ℝ] E →L[ℝ] ℝ) (g h : E) : ℝ := (1 / 2) * D2 g h h

/-- **Proposition 6.10 (universal self-stress coupling).** `D2` is the second derivative of the
action `S` (`hD2`) and `T` its derivative at `ḡ` (the third derivative), symmetric by Schwarz's theorem
(`CITED.md`). The Hilbert self-stress of the seed is its background variation
`τ_h = D_g S₂^g[h]` (the text's `−(1/2c) ∫ t_FP δg`), and the cubic vertex is the cubic Taylor
coefficient `S₃(h) = (1/6) D³S(ḡ)[h, h, h]`. Then `S₃(h) = (1/3) τ_h(h)` (the text's
`−(1/6c) ∫ h t_FP`) and `DS₃(h) = τ_h` (the text's `δS₃/δh = −(1/2c) t_FP`). -/
theorem self_stress (S : E → ℝ) (D2 : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hD2 : ∀ g, HasFDerivAt (fderiv ℝ S) (D2 g) g) (gbar : E)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (hT : HasFDerivAt D2 T gbar)
    (hs1 : ∀ a b c, T a b c = T b a c) (hs2 : ∀ a b c, T a b c = T a c b) (h : E) :
    (1 / 6) * T h h h = (1 / 3) * fderiv ℝ (fun g => seed D2 g h) gbar h ∧
    ∀ ψ, fderiv ℝ (fun x => (1 / 6) * T x x x) h ψ = fderiv ℝ (fun g => seed D2 g h) gbar ψ := by
  -- the background variation of the seed: `τ_h(ψ) = ½ T(ψ, h, h)`
  have hτ : ∀ ψ, fderiv ℝ (fun g => seed D2 g h) gbar ψ = (1 / 2) * T ψ h h := by
    intro ψ
    have hd : HasFDerivAt (fun g => seed D2 g h) ((1 / 2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ h).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) h).comp T))) gbar := by
      have := (((ContinuousLinearMap.apply ℝ ℝ h).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) h)).hasFDerivAt.comp gbar hT).const_mul (1 / 2 : ℝ)
      convert this using 1
      · funext g; simp [seed]
      · ext v; simp
    rw [hd.fderiv]; simp
  -- the derivative of the cubic form: `D(⅙ T(x,x,x))(h)[ψ] = ½ T(ψ, h, h)`
  have hC : ∀ ψ, fderiv ℝ (fun x => (1 / 6) * T x x x) h ψ = (1 / 2) * T ψ h h := by
    intro ψ
    have hx := hasFDerivAt_id (𝕜 := ℝ) h
    have b := (((T.hasFDerivAt (x := h)).clm_apply hx).clm_apply hx).const_mul (1 / 6 : ℝ)
    have e : (fun x => (1 / 6 : ℝ) * T x x x) = fun y => (1 / 6 : ℝ) * T y (id y) (id y) := rfl
    rw [e, b.fderiv]
    simp [ContinuousLinearMap.flip_apply]
    have e1 := hs1 h ψ h
    have e2 := hs2 h h ψ
    have e3 := hs1 h h ψ
    linarith
  refine ⟨?_, fun ψ => by rw [hC, hτ]⟩
  rw [hτ]; ring

/-! ### Nonvacuity -/

/-- the action `S(z) = (‖z‖² − 1)²` on `ℂ` as a real space -/
noncomputable def wS (z : ℂ) : ℝ := (‖z‖ ^ 2 - 1) ^ 2

theorem wS_fderiv (z w : ℂ) : fderiv ℝ wS z w = 4 * (‖z‖ ^ 2 - 1) * inner ℝ z w := by
  have h1 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ z) z := by
    simpa using (hasFDerivAt_id z).norm_sq
  have h2 := (h1.sub_const 1).pow 2
  rw [show wS = fun z => (‖z‖ ^ 2 - 1) ^ 2 from rfl, h2.fderiv]
  simp [innerSL_apply_apply]; ring

/-- the rotation generator `z ↦ i z`, linear over `ℝ` -/
noncomputable def wL : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ Complex.I

theorem wL_apply (z : ℂ) : wL z = Complex.I * z := rfl

theorem inner_I_mul (z : ℂ) : inner ℝ z (Complex.I * z) = 0 := by
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]; ring

/-- **The hypotheses of `ward_tower` are not vacuous, and the tower is not trivial**: for
`S(z) = (‖z‖² − 1)²`, the generator `z ↦ i z`, the vacuum `ḡ = 1` and `h = i`, the action is
natural, `DS(ḡ) = 0`, and the two variations are `4κ³` and `−4κ²`. -/
theorem ward_nonvacuous :
    (∀ G : ℂ, fderiv ℝ wS G (wL G) = 0) ∧ fderiv ℝ wS 1 = 0 ∧
    variation wS 1 Complex.I (wL 1) = (fun κ => 4 * κ ^ 3) ∧
    variation wS 1 Complex.I (wL Complex.I) = (fun κ => -4 * κ ^ 2) := by
  have hn : ∀ κ : ℝ, ‖(1 : ℂ) + κ • Complex.I‖ ^ 2 = 1 + κ ^ 2 := by
    intro κ
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  refine ⟨fun G => by rw [wS_fderiv, wL_apply, inner_I_mul, mul_zero], ?_, ?_, ?_⟩
  · ext w; simp [wS_fderiv]
  · funext κ
    rw [variation, wS_fderiv, hn, wL_apply]
    simp [Complex.inner, Complex.mul_re, Complex.mul_im]; ring
  · funext κ
    rw [variation, wS_fderiv, hn, wL_apply]
    simp [Complex.inner, Complex.mul_re]

/-- **The hypotheses of `self_stress` are not vacuous**: for `S(x) = x³` on `ℝ`, the second
derivative is `D²S(g)[h, k] = 6ghk` and its derivative `T(a, b, c) = 6abc` is symmetric and
nonzero. -/
theorem self_stress_nonvacuous :
    ∃ (S : ℝ → ℝ) (D2 : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (T : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ),
      (∀ g, HasFDerivAt (fderiv ℝ S) (D2 g) g) ∧ HasFDerivAt D2 T 0 ∧
      (∀ a b c, T a b c = T b a c) ∧ (∀ a b c, T a b c = T a c b) ∧ T 1 1 1 ≠ 0 := by
  let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (6 : ℝ) • ContinuousLinearMap.mul ℝ ℝ
  have hS1 : fderiv ℝ (fun x : ℝ => x ^ 3) = fun x => (3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
    funext x
    rw [(hasDerivAt_pow 3 x).hasFDerivAt.fderiv]
    ext; simp
  refine ⟨fun x => x ^ 3, fun g => g • M, (ContinuousLinearMap.id ℝ ℝ).smulRight M,
    fun g => ?_, (hasFDerivAt_id (0 : ℝ)).smul_const M, fun a b c => ?_, fun a b c => ?_, ?_⟩
  · rw [hS1]
    have h := HasFDerivAt.smul_const (HasDerivAt.hasFDerivAt (HasDerivAt.const_mul (3 : ℝ) (hasDerivAt_pow 2 g))) (ContinuousLinearMap.id ℝ ℝ)
    refine h.congr_fderiv ?_
    ext a
    simp [M]
    ring
  · simp only [M, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]; ring
  · simp only [M, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]; ring
  · simp [M]

end QEG.PaperII.WardTower
