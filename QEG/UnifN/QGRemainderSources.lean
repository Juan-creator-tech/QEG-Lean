module

public import QEG.UnifN.QGRemainderMass
public import QEG.UnifN.QGPoleExistW
public import QEG.UnifN.QGMoments

/-!
# The remainders of the cell flow from their sources, with the slope derived (Paper V, route B)

`FastPointData γ r D` collects, at one point of the flow domain and for one of the two masses, the realization of the
dressed and free fast vacua (exactly the inputs of `remainder_dressed` and `mass_lip_point`), the higher-order part
`γ r = E₂ − ⟨Ω₀,BΩ₀⟩` and its mass derivative `γ D = ∂_μE₂ − 2⟨Ω₀μ,BΩ₀⟩`. From it:
`|r| ≤ 3.1·10⁻⁹⁰` (`FastPointData.size`, by `remainder_dressed`) and `|D| ≤ 1/10` (`FastPointData.slope`, by
`mass_lip_point`).

`LineSources γ F I`: along one mass (the other held fixed) the higher-order part `F` has the mass derivative `D`
(analytic perturbation theory of the isolated ground energy and of the Gaussian vacuum, Kato, cited) and point data
at every point. With the mean value theorem on the convex flow domain, `remaindersW_of_sources` gives `RemaindersW`
(size `3.1·10⁻⁹⁰`, Lipschitz `1/10`): no estimate enters as a premise.
-/

@[expose] public section

namespace QEG.UnifN

open QEG.Unification.Chain

open MeasureTheory Matrix RealInnerProductSpace QEG.PaperVN.FastSector QEG.PaperV.GroundPerturbation
open QEG.PaperV.Partials QEG.PaperV.FastRealization QEG.PaperVN.FastRealization

/-! ## The mass operators: convexity and parity of their squares -/

theorem massT_convex : ConvexOn ℝ Set.univ massT := by
  have h : massT = fun y => (1 / 2 : ℝ) • ∑ c ∈ Finset.univ, (coordL c 0 y) ^ 2 := by
    funext y; simp [massT, coordL]
  rw [h]
  exact (convexOn_finsum _ _ fun c => convexOn_sq_linear _).smul (by norm_num)

theorem massS_convex : ConvexOn ℝ Set.univ massS := by
  have h : massS = fun y => (1 / 2 : ℝ) • ∑ c ∈ Finset.univ,
      ∑ i ∈ Finset.univ.erase (0 : Fin 6), (coordL c i y) ^ 2 := by
    funext y; simp [massS, coordL]
  rw [h]
  exact (convexOn_finsum _ _ fun c => convexOn_finsum _ _ fun i => convexOn_sq_linear _).smul (by norm_num)

theorem massT_nonneg (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ massT y := by
  unfold massT; have : 0 ≤ ∑ c, y c 0 ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _; positivity

theorem massS_nonneg (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ massS y := by
  unfold massS
  have : 0 ≤ ∑ c, ∑ i ∈ Finset.univ.erase (0 : Fin 6), y c i ^ 2 :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  positivity

theorem massT_even (y : Fin 8 → Fin 6 → ℝ) : massT (-y) = massT y := by simp [massT]
theorem massS_even (y : Fin 8 → Fin 6 → ℝ) : massS (-y) = massS y := by simp [massS]

/-- the inputs of `mass_lip_point` on the mass operator, for either mass -/
theorem mass_op_facts {Nf : (Fin 8 → Fin 6 → ℝ) → ℝ} (hNf : Nf = massT ∨ Nf = massS) :
    (∀ y, |Nf y| ≤ 1 / 2 * QEG.PaperV.FastRealization.Ysq y) ∧ ConvexOn ℝ Set.univ (fun y => Nf y ^ 2) ∧
      ∀ y, Nf (-y) ^ 2 = Nf y ^ 2 := by
  rcases hNf with rfl | rfl
  · exact ⟨fun y => by simpa using massT_dom y, massT_convex.pow (fun y _ => massT_nonneg y) 2,
      fun y => by rw [massT_even]⟩
  · exact ⟨fun y => by simpa using massS_dom y, massS_convex.pow (fun y _ => massS_nonneg y) 2,
      fun y => by rw [massS_even]⟩

/-- the second-order Taylor data are part of the mixed ones -/
theorem _root_.QEG.PaperV.GroundPerturbation.Taylor2.toTaylorN {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H A B N : E →ₗ[ℝ] E}
    {Ω Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ : E} {Eg E₁ Eμ E₂ Exμ E₂μ : ℝ}
    (T : Taylor2 H A B N Ω Eg Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ E₁ Eμ E₂ Exμ E₂μ) : Taylor H A B Ω Eg Ω₁ Ω₂ E₁ E₂ where
  symmH := T.symmH
  symmA := T.symmA
  unit := T.unit
  eigen := T.eigen
  order1 := by
    have h := T.o10; rw [← sub_eq_zero, ← h]; module
  order2 := by
    have h := T.o20; rw [← sub_eq_zero, ← h]; module
  norm1 := T.n10

/-! ## Frequencies and gaps on the flow domain -/

/-- **The frequency floor on the flow domain**: with both masses at least `m ≥ −1/4`, every fast frequency is at
least `√(1 + m)`, since every nonzero character has `|σ| ≥ 1`. -/
theorem freq_floor_flow {m mτ mS : ℝ} (hm : -(1 / 4) ≤ m) (hτ : m ≤ mτ) (hS : m ≤ mS) (j : Fin 42) :
    √(1 + m) ≤ fastFreq mτ mS j := by
  have hs := (fast_char_range (fastIndex j).1.succ (Fin.succ_ne_zero _)).1
  have hM : m ≤ fastM mτ mS j := by unfold fastM; split_ifs <;> assumption
  unfold fastFreq fastS at *
  exact Real.sqrt_le_sqrt (by linarith)

/-- **The cell quartic is convex** (`κ ≥ 0`, `γ ≥ 0`): a sum of squares of nonnegative convex quadratics. -/
theorem V0_convex (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) : ConvexOn ℝ Set.univ (V0 κ γ) := by
  have hc : ∀ c : Fin 8, ConvexOn ℝ Set.univ (fun y : Fin 8 → Fin 6 → ℝ => (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2) :=
    fun c => (weighted_convex κ h0 c).pow (fun y _ => (weightC_diag κ h0 h3 (y c)).1) 2
  have := (convexOn_finsum Finset.univ _ hc).smul (by positivity : 0 ≤ γ / 4)
  refine this.congr fun y _ => ?_
  simp [V0, smul_eq_mul]

/-- **The dressed gap is at least the least fast frequency** (CJP Supplement, Lemma S-dressed (b), on the flow
domain): ground-state representation (`hdir`), Feynman–Kac–Prékopa for the convex quartic (`hFKP`) and
Brascamp–Lieb (`hBL`), all cited, with the frequency floor `√(1 + m)`. -/
theorem flow_dressed_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H : E →ₗ[ℝ] E) (Ω : E)
    (Eg : ℝ) {m mτ mS : ℝ} (hm : -(1 / 4) ≤ m) (hτ : m ≤ mτ) (hS : m ≤ mS)
    {Ωs : Type*} [MeasurableSpace Ωs] (μ : Measure Ωs) (g : E → Ωs → Fin 42 → ℝ)
    (Hv : Ωs → Matrix (Fin 42) (Fin 42) ℝ) (hHv : ∀ ω v, 0 ≤ v ⬝ᵥ (Hv ω *ᵥ v))
    (hdir : ∀ χ, ⟪χ, Ω⟫ = 0 → ⟪χ, H χ⟫ - Eg * ‖χ‖ ^ 2 = 1 / 2 * ∫ ω, g χ ω ⬝ᵥ g χ ω ∂μ)
    (hBL : ∀ χ, ⟪χ, Ω⟫ = 0 → ‖χ‖ ^ 2 ≤ ∫ ω, g χ ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ mS) + Hv ω))⁻¹ *ᵥ g χ ω) ∂μ)
    (hi1 : ∀ χ, Integrable (fun ω => g χ ω ⬝ᵥ ((2 • (Matrix.diagonal (fastFreq mτ mS) + Hv ω))⁻¹ *ᵥ g χ ω)) μ)
    (hi2 : ∀ χ, Integrable (fun ω => g χ ω ⬝ᵥ g χ ω) μ) :
    ∀ χ, ⟪χ, Ω⟫ = 0 → √(1 + m) * ‖χ‖ ^ 2 ≤ ⟪χ, H χ - Eg • χ⟫ := by
  let Hp : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun x y => ⟪x, H y⟫)
    (fun x x' y => by simp [inner_add_left]) (fun c x y => by simp [inner_smul_left])
    (fun x y y' => by simp [inner_add_right]) (fun c x y => by simp [inner_smul_right])
  let Nf : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun x y => ⟪x, y⟫)
    (fun x x' y => by simp [inner_add_left]) (fun c x y => by simp [inner_smul_left])
    (fun x y y' => by simp [inner_add_right]) (fun c x y => by simp [inner_smul_right])
  have eH : ∀ x, Hp x x = ⟪x, H x⟫ := fun x => rfl
  have eN : ∀ x, Nf x x = ‖x‖ ^ 2 := fun x => real_inner_self_eq_norm_sq x
  have h0 : 0 < √(1 + m) := Real.sqrt_pos.2 (by linarith)
  have hgap := QEG.N.Gravity.FastGapBL.fast_gap Hp Nf {χ | ⟪χ, Ω⟫ = 0} Eg h0 μ g (Matrix.diagonal (fastFreq mτ mS))
    (QEG.N.Gravity.FastGapBL.diag_lower _ (freq_floor_flow hm hτ hS)) Hv hHv
    (fun χ hχ => by rw [eH, eN]; exact hdir χ hχ) (fun χ hχ => by rw [eN]; exact hBL χ hχ) hi1 hi2
  intro χ hχ
  have := hgap χ hχ
  rw [eH, eN] at this
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-! ## The Gaussian vacuum on the flow domain and Hargé's comparison -/

/-- **The Gaussian fast vacuum at masses `(μ_τ, μ_S)`**: the product of the ground-state laws of the 42 fast
oscillators, centred Gaussians of variances `1/(2ω_j)`, `ω_j = fastFreq μ_τ μ_S j` (as `fastVacuum` on the carrier). -/
noncomputable def flowVacuum (mτ mS : ℝ) : Measure (Fin 42 → ℝ) :=
  Measure.pi fun j => ProbabilityTheory.gaussianReal 0 (oscVar (fastFreq mτ mS j)).toNNReal

/-- **Hargé's moment comparison** for a centred Gaussian law `P` (cited: Hargé, PTRF 130 (2004), Thm. 1.1, with the
centring by symmetry): a law with density `e^{−W}/Z` relative to `P`, `W` convex and even, has smaller expectations
of every convex even function. -/
def HargeComparison (P : Measure (Fin 42 → ℝ)) : Prop :=
  ∀ (W : (Fin 42 → ℝ) → ℝ) (Q : Measure (Fin 42 → ℝ)), ConvexOn ℝ Set.univ W → (∀ z, W (-z) = W z) →
    (∃ Z : ℝ, 0 < Z ∧ Q = P.withDensity (fun z => ENNReal.ofReal (Real.exp (-W z) / Z))) →
    ∀ g : (Fin 42 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ z, g (-z) = g z) →
      Integrable g Q → Integrable g P → ∫ z, g z ∂Q ≤ ∫ z, g z ∂P

/-- **Hargé's comparison in the cell coordinates**: the cell coordinates are a linear image of the mode coordinates,
so convexity and parity pass to the mode coordinates. -/
theorem harge_cells {P Q : Measure (Fin 42 → ℝ)} (hH : HargeComparison P)
    (y : (Fin 42 → ℝ) →ₗ[ℝ] (Fin 8 → Fin 6 → ℝ)) (W : (Fin 42 → ℝ) → ℝ) (hW : ConvexOn ℝ Set.univ W)
    (hWe : ∀ z, W (-z) = W z) (hQ : ∃ Z : ℝ, 0 < Z ∧ Q = P.withDensity (fun z => ENNReal.ofReal (Real.exp (-W z) / Z)))
    (g : (Fin 8 → Fin 6 → ℝ) → ℝ) (hg : ConvexOn ℝ Set.univ g) (hge : ∀ z, g (-z) = g z)
    (hiQ : Integrable (fun s => g (y s)) Q) (hiP : Integrable (fun s => g (y s)) P) :
    ∫ s, g (y s) ∂Q ≤ ∫ s, g (y s) ∂P :=
  hH W Q hW hWe hQ (fun s => g (y s)) (hg.comp_linearMap y) (fun z => by rw [map_neg, hge]) hiQ hiP

/-! ## The data at one point -/

/-- **The fast vacua at one point of the flow domain, along one mass** (inputs of `remainder_dressed` and
`mass_lip_point`; all cited rows are listed there), with the higher-order part `r` and its mass derivative `D`. -/
structure FastPointData (γ r D : ℝ) where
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
  κ : ℝ
  h0 : 0 ≤ κ
  h3 : κ ≤ 3
  e : Fin 6 → ℝ
  he : e ⬝ᵥ e = 1
  Nf : (Fin 8 → Fin 6 → ℝ) → ℝ
  hNf : Nf = massT ∨ Nf = massS
  ρ : (Fin 8 → Fin 6 → ℝ) → ℝ
  G : Gapped R.H₀ Ω₀ R.e₀ Δ
  Gr : Ground R.H₀ (R.mul (V0 κ γ)) Ω Eg
  T : Taylor2 (R.H₀ + R.mul (V0 κ γ)) (R.mul (H1 κ γ e)) (R.mul (H2 κ γ e)) (R.mul Nf) Ω Eg Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ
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
  hFKP : ConvexOn ℝ Set.univ (V0 κ γ) → ∀ ω w, 0 ≤ w ⬝ᵥ (Hv ω *ᵥ w)
  hdir : ∀ χ, ⟪χ, Ω⟫ = 0 → ⟪χ, (R.H₀ + R.mul (V0 κ γ)) χ⟫ - Eg * ‖χ‖ ^ 2 = 1 / 2 * ∫ ω, gr χ ω ⬝ᵥ gr χ ω ∂μg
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
  hFKPQ : ConvexOn ℝ Set.univ (V0 κ γ) → ∃ W : (Fin 42 → ℝ) → ℝ, ConvexOn ℝ Set.univ W ∧ (∀ z, W (-z) = W z) ∧
    ∃ Z : ℝ, 0 < Z ∧ Q = P.withDensity (fun z => ENNReal.ofReal (Real.exp (-W z) / Z))
  h4 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 2) P
  h6 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 3) P
  h8 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 4) P
  hM4 : ∀ c, ∫ s, cellSq (y s c) ^ 2 ∂P ≤ 48 * v ^ 2
  hM6 : ∀ c, ∫ s, cellSq (y s c) ^ 3 ∂P ≤ 480 * v ^ 3
  hM8 : ∀ c, ∫ s, cellSq (y s c) ^ 4 ∂P ≤ 5760 * v ^ 4
  hAΩ : ‖R.mul (H1 κ γ e) Ω‖ ^ 2 = ∫ s, H1 κ γ e (y s) ^ 2 ∂Q
  hBΩ : ‖R.mul (H2 κ γ e) Ω‖ ^ 2 = ∫ s, H2 κ γ e (y s) ^ 2 ∂Q
  hBΩ₀ : ‖R.mul (H2 κ γ e) Ω₀‖ ^ 2 = ∫ s, H2 κ γ e (y s) ^ 2 ∂P
  hVΩ₀ : ‖R.mul (V0 κ γ) Ω₀‖ ^ 2 = ∫ s, V0 κ γ (y s) ^ 2 ∂P
  hNΩ : ‖R.mul Nf Ω‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂Q
  hNΩ₀ : ‖R.mul Nf Ω₀‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂P
  hBρ : ‖R.mul (H2 κ γ e) (R.mul ρ Ω₀)‖ ^ 2 = ∫ s, (H2 κ γ e (y s) * ρ (y s)) ^ 2 ∂P
  hVρ : ⟪R.mul ρ Ω₀, R.mul (V0 κ γ) (R.mul ρ Ω₀)⟫ = ∫ s, V0 κ γ (y s) * ρ (y s) ^ 2 ∂P
  hQ6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) Q
  hQB : Integrable (fun s => H2 κ γ e (y s) ^ 2) Q
  hPB : Integrable (fun s => H2 κ γ e (y s) ^ 2) P
  hQN : Integrable (fun s => Nf (y s) ^ 2) Q
  hPN : Integrable (fun s => Nf (y s) ^ 2) P
  hr : γ * r = E₂ - ⟪Ω₀, R.mul (H2 κ γ e) Ω₀⟫
  hD : γ * D = E₂μ - 2 * ⟪Ω₀μ, R.mul (H2 κ γ e) Ω₀⟫

attribute [instance] FastPointData.nag FastPointData.ips FastPointData.msΩ

/-- Hargé's comparison at the point, derived from the cited theorem, the convexity of the quartic and the density -/
theorem FastPointData.hHarge {γ r D : ℝ} (F : FastPointData γ r D) (hγ : 0 ≤ γ) :
    ∀ g : (Fin 8 → Fin 6 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ z, g (-z) = g z) →
      Integrable (fun s => g (F.y s)) F.Q → Integrable (fun s => g (F.y s)) F.P →
      ∫ s, g (F.y s) ∂F.Q ≤ ∫ s, g (F.y s) ∂F.P := by
  obtain ⟨W, hW, hWe, hQ⟩ := F.hFKPQ (V0_convex F.κ γ F.h0 F.h3 hγ)
  intro g hg hge hiQ hiP
  have hH := F.harge
  rw [← F.hP] at hH
  exact harge_cells hH F.y W hW hWe hQ g hg hge hiQ hiP

/-- the dressed gap at the point, derived -/
theorem FastPointData.gap {γ r D : ℝ} (F : FastPointData γ r D) (hγ : 0 ≤ γ) :
    ∀ χ, ⟪χ, F.Ω⟫ = 0 → √(1 + F.m) * ‖χ‖ ^ 2 ≤ ⟪χ, (F.R.H₀ + F.R.mul (V0 F.κ γ)) χ - F.Eg • χ⟫ :=
  flow_dressed_gap _ F.Ω F.Eg F.hm F.hmτ F.hmS F.μg F.gr F.Hv (F.hFKP (V0_convex F.κ γ F.h0 F.h3 hγ)) F.hdir F.hBL
    F.hi1 F.hi2

/-- the free gap at the point, derived -/
theorem FastPointData.free_gap {γ r D : ℝ} (F : FastPointData γ r D) : √(1 + F.m) ≤ F.Δ :=
  F.hΔf _ (freq_floor_flow F.hm F.hmτ F.hmS)

/-- the oscillator constants at the point, derived -/
theorem FastPointData.cY_le {γ r D : ℝ} (F : FastPointData γ r D) : F.R.cY ≤ 2 / (1 + F.m) := by
  have h := F.hcY _ (Real.sqrt_pos.2 (by linarith [F.hm])) (freq_floor_flow F.hm F.hmτ F.hmS)
  rwa [Real.sq_sqrt (by linarith [F.hm])] at h

theorem FastPointData.sY_le {γ r D : ℝ} (F : FastPointData γ r D) : F.R.sY ≤ 42 / √(1 + F.m) := by
  refine F.hsY.trans ?_
  have hp : 0 < √(1 + F.m) := Real.sqrt_pos.2 (by linarith [F.hm])
  calc ∑ j, 1 / fastFreq F.mτ F.mS j ≤ ∑ _j : Fin 42, 1 / √(1 + F.m) :=
        Finset.sum_le_sum fun j _ => one_div_le_one_div_of_le hp (freq_floor_flow F.hm F.hmτ F.hmS j)
    _ = 42 / √(1 + F.m) := by simp [div_eq_mul_inv]

/-- **the size of the higher-order part** (`remainder_dressed`) -/
theorem FastPointData.size {γ r D : ℝ} (F : FastPointData γ r D) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) :
    |r| ≤ 3.1e-90 :=
  remainder_dressed F.G F.Gr F.T.toTaylorN F.T.symmB (F.gap hγ.le) F.P F.Q F.y F.κ γ F.h0 F.h3 hγ hγ1 F.e F.he F.hm
    F.hv0 F.hv F.free_gap le_rfl F.h4 F.h6 F.h8 F.hM4 F.hM6 F.hM8 F.hAΩ F.hBΩ F.hBΩ₀ F.hVΩ₀ (F.hHarge hγ.le) F.hQ6 F.hQB F.hPB r F.hr

/-- **the slope of the higher-order part** (`mass_lip_point`) -/
theorem FastPointData.slope {γ r D : ℝ} (F : FastPointData γ r D) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) :
    |D| ≤ 0.1 := by
  obtain ⟨hNdom, hNconv, hNeven⟩ := mass_op_facts F.hNf
  have h := mass_lip_point F.R F.κ γ F.h0 F.h3 hγ hγ1 F.e F.he F.Nf F.ρ hNdom hNconv hNeven F.G F.Gr F.T
    (F.gap hγ.le) F.hm F.hv0 F.hv F.free_gap le_rfl F.cY_le F.sY_le F.hpos F.h0μ F.hNbar F.hn0 F.hΩ₀μ F.hρ F.P F.Q F.y F.h4 F.h6 F.h8
    F.hM4 F.hM6 F.hM8 F.hAΩ F.hBΩ F.hBΩ₀ F.hVΩ₀ F.hNΩ F.hNΩ₀ F.hBρ F.hVρ (F.hHarge hγ.le) F.hQ6 F.hQB F.hPB F.hQN F.hPN
  rw [← F.hD, abs_mul, abs_of_pos hγ] at h
  have : γ * |D| ≤ γ * 0.1 := by linarith
  exact le_of_mul_le_mul_left this hγ

/-! ## Along one mass -/

/-- **The higher-order part along one mass**: its mass derivative (analytic perturbation theory of the isolated
ground energy and of the Gaussian vacuum: Kato, cited) and the point data. -/
structure LineSources (γ : ℝ) (F : ℝ → ℝ) (I : Set ℝ) where
  D : ℝ → ℝ
  deriv : ∀ x ∈ I, HasDerivAt F (D x) x
  pt : ∀ x ∈ I, FastPointData γ (F x) (D x)

/-- the mean value theorem along one mass -/
theorem LineSources.lip {γ : ℝ} {F : ℝ → ℝ} {I : Set ℝ} (L : LineSources γ F I) (hI : Convex ℝ I)
    (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) {x x' : ℝ} (hx : x ∈ I) (hx' : x' ∈ I) :
    |F x - F x'| ≤ 0.1 * |x - x'| := by
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := L.D) (C := 0.1)
    (fun z hz => (L.deriv z hz).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs]; exact (L.pt z hz).slope hγ hγ1) hx' hx
  simpa [Real.norm_eq_abs] using h

/-- **The remainders of the cell flow from their sources, slope derived** (Paper V, step «Higher-order parts»):
along each mass, the other held in the flow domain, the higher-order parts have derivatives and point data; then
they satisfy `RemaindersW`. -/
theorem remaindersW_of_sources {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    RemaindersW rτ rS := by
  have lip2 : ∀ r : ℕ → ℝ → ℝ → ℝ,
      (∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => r n a b) (Set.Ici (-(1 / 4)))) →
      (∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => r n a b) (Set.Icc (-(1 / 4)) (1 / 4))) →
      ∀ n a b a' b', InDom a b → InDom a' b' → |r n a b - r n a' b'| ≤ 0.1 * (|a - a'| + |b - b'|) := by
    intro r la lb n a b a' b' h h'
    have e1 := (la n b h.2.1 h.2.2).lip (convex_Ici _) hγ hγ1 (Set.mem_Ici.2 h.1) (Set.mem_Ici.2 h'.1)
    have e2 := (lb n a' h'.1).lip (convex_Icc _ _) hγ hγ1 ⟨h.2.1, h.2.2⟩ ⟨h'.2.1, h'.2.2⟩
    have t := abs_sub_le (r n a b) (r n a' b) (r n a' b')
    linarith
  refine ⟨fun n a b h => ((lτa n b h.2.1 h.2.2).pt a (Set.mem_Ici.2 h.1)).size hγ hγ1,
    fun n a b h => ((lSa n b h.2.1 h.2.2).pt a (Set.mem_Ici.2 h.1)).size hγ hγ1,
    lip2 rτ lτa lτb, lip2 rS lSa lSb⟩

/-- **Exactly one pair of cell orbits obeys the two pole conditions, from the sources of the remainders** (Paper V,
Proposition «Pole conditions» (i), (ii)): the conclusion of `pole_orbit_exists_unique_W`, with the remainders given
by their sources along each mass (size and slope derived). -/
theorem pole_orbit_from_sources {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96)
    (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    ∃ μτ μS : ℕ → ℝ,
      CellFlow γ μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μS 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS (fun n => rS n (μτ n) (μS n)) k = 0 ∧
      μτ 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS (fun n => rτ n (μτ n) (μS n)) k = 3 * ν ∧
      ∀ μτ' μS' : ℕ → ℝ,
        CellFlow γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)) →
        μS' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k = 0 →
        μτ' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k = 3 * ν →
        μτ' = μτ ∧ μS' = μS :=
  pole_orbit_exists_unique_W hν hγ0 hγ rτ rS (remaindersW_of_sources hγ0 hγ rτ rS lτa lτb lSa lSb)

end QEG.UnifN
