module

public import QEG.Unification.Chain.FieldEquations
public import QEG.Unification.Chain.HilbertVariation

/-!
# The Einstein equations of the joint action (Theorem 5.1)

**Starting points**: the selected density (`Selected`, the conclusion of `einstein_maxwell`), `phase_source` (`FieldEquations`) and
`hilbert_variation` (`HilbertVariation`).

`einstein_iff`: the metric `G` is stationary for the joint action of the carrier, at the connection `a`, exactly when
`c √|G| (R^{μν} − ½ G^{μν} R) = T^{μν}`, with `T` the phase stress density (`phaseSource`, stiffness `Z = −4z`). The equations are the full nonlinear
ones; nothing is linearized.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.Connection QEG.PaperII QEG.PaperI.EH QEG.Unification.Grading Filter Topology

local notation "X" => (Fin 4 → ℝ)

variable {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ}

/-- **The change of the joint action along a variation of the metric.** -/
noncomputable def totalVar (𝓛 : JPt N → ℝ) (G δ : X → M4) (a : Fin 4 → X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (𝓛 (jpt N (fun y => G y + t • δ y) a x) * Real.sqrt |(G x + t • δ x).det| - 𝓛 (jpt N G a x) * Real.sqrt |(G x).det|)

/-! ### the Ricci tensor is symmetric -/

theorem algCurv_pair {R : T4} (h : AlgCurv R) (a b c d : Fin 4) : R a b c d = R c d a b := by
  have b1 := h.bianchi a b c d
  have b2 := h.bianchi b c d a
  have b3 := h.bianchi c d a b
  have b4 := h.bianchi d a b c
  have := h.anti₁ a b c d; have := h.anti₁ a c d b; have := h.anti₁ a d b c
  have := h.anti₁ b c d a; have := h.anti₁ b d a c; have := h.anti₁ b a c d
  have := h.anti₁ c d a b; have := h.anti₁ c a b d; have := h.anti₁ c b d a
  have := h.anti₁ d a b c; have := h.anti₁ d b c a; have := h.anti₁ d c a b
  have := h.anti₂ a b c d; have := h.anti₂ a c d b; have := h.anti₂ a d b c
  have := h.anti₂ b c d a; have := h.anti₂ b d a c; have := h.anti₂ b a c d
  have := h.anti₂ c d a b; have := h.anti₂ c a b d; have := h.anti₂ c b d a
  have := h.anti₂ d a b c; have := h.anti₂ d b c a; have := h.anti₂ d c a b
  linarith

theorem ricci_symm {G : X → M4} (hG : ∀ i j, ContDiff ℝ 2 fun y => G y i j) (hs : ∀ y, (G y)ᵀ = G y) (hd : ∀ y, (G y).det ≠ 0) (x : X) (σ ν : Fin 4) :
    ricci G x σ ν = ricci G x ν σ := by
  have hu : IsUnit (G x).det := (hd x).isUnit
  have hsi : ∀ a c, (G x)⁻¹ a c = (G x)⁻¹ c a := fun a c => by
    have h : ((G x)⁻¹)ᵀ = (G x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
    exact congrFun (congrFun h c) a
  have h1 : ∀ σ ν, ricci G x σ ν = ∑ ρ, ∑ e, (G x)⁻¹ ρ e * cur4 (lowR G x) e σ ρ ν := fun σ ν => by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    show _ = ∑ e, (G x)⁻¹ ρ e * ∑ α, G x e α * riemann G x α σ ρ ν
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hu, Matrix.one_apply]
    simp
  rw [h1, h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun e _ => by rw [hsi, algCurv_pair (lowR_algCurv hG hs hd x)]

theorem einU_symm {G : X → M4} (hG : ∀ i j, ContDiff ℝ 2 fun y => G y i j) (hs : ∀ y, (G y)ᵀ = G y) (hd : ∀ y, (G y).det ≠ 0) (x : X) (a b : Fin 4) :
    einU G x a b = einU G x b a := by
  have hi : ((G x)⁻¹)ᵀ = (G x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
  have hr : (Matrix.of (ricci G x))ᵀ = Matrix.of (ricci G x) := by ext i j; exact ricci_symm hG hs hd x j i
  have h1 : ((G x)⁻¹ * Matrix.of (ricci G x) * (G x)⁻¹)ᵀ = (G x)⁻¹ * Matrix.of (ricci G x) * (G x)⁻¹ := by
    rw [transpose_mul, transpose_mul, hi, hr, Matrix.mul_assoc]
  unfold einU
  rw [← congrFun (congrFun h1 a) b, transpose_apply, congrFun (congrFun hi b) a |>.symm, transpose_apply]

theorem phaseSource_symm (Z : ℝ) {G F : M4} (hG : Gᵀ = G) (hF : Fᵀ = -F) (i j : Fin 4) : phaseSource Z G F (i, j) = phaseSource Z G F (j, i) := by
  have hi : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG]
  have h1 : (G⁻¹ * F * G⁻¹ * F * G⁻¹)ᵀ = G⁻¹ * F * G⁻¹ * F * G⁻¹ := by
    simp only [transpose_mul, hi, hF, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  unfold phaseSource
  rw [show (G⁻¹ * F * G⁻¹ * F * G⁻¹) j i = (G⁻¹ * F * G⁻¹ * F * G⁻¹) i j from congrFun (congrFun h1 i) j, show G⁻¹ j i = G⁻¹ i j from congrFun (congrFun hi i) j]

/-! ### regularity -/

theorem ehD_cont {G : X → M4} (hG : ∀ i j, ContDiff ℝ 2 fun y => G y i j) (hd : ∀ y, (G y).det ≠ 0) : Continuous (ehD G) := by
  have hr : ∀ a b, Continuous fun y => ricci G y a b := fun a b => continuous_iff_continuousAt.2 fun x => by
    have h := line_ricci (G := G) (δ := G) hG hG (t := 0) (x := x) (by rw [lineG_zero]; exact hd x) a b
    have h2 := ContinuousAt.comp (f := fun y : X => ((0 : ℝ), y)) (x := x) h (by fun_prop)
    have h3 : (fun p : ℝ × X => ricci (lineG G G p.1) p.2 a b) ∘ (fun y : X => ((0 : ℝ), y)) = fun y => ricci G y a b := by
      funext y; simp only [Function.comp, lineG_zero]
    rwa [h3] at h2
  have : ehD G = fun x => ∑ σ, ∑ ν, Wd (G x) σ ν * ricci G x σ ν := funext (ehD_eq G)
  rw [this]
  exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun ν _ =>
    (contDiff_iff_contDiffAt.2 fun x => cd_Wd (k := 2) (fun i j => (hG i j).contDiffAt) (hd x) σ ν).continuous.mul (hr σ ν)

theorem einU_cont {G : X → M4} (hG : ∀ i j, ContDiff ℝ 2 fun y => G y i j) (hd : ∀ y, (G y).det ≠ 0) (a b : Fin 4) : Continuous fun x => einU G x a b := by
  have hr : ∀ a b, Continuous fun y => ricci G y a b := fun a b => continuous_iff_continuousAt.2 fun x => by
    have h := line_ricci (G := G) (δ := G) hG hG (t := 0) (x := x) (by rw [lineG_zero]; exact hd x) a b
    have h2 := ContinuousAt.comp (f := fun y : X => ((0 : ℝ), y)) (x := x) h (by fun_prop)
    have h3 : (fun p : ℝ × X => ricci (lineG G G p.1) p.2 a b) ∘ (fun y : X => ((0 : ℝ), y)) = fun y => ricci G y a b := by
      funext y; simp only [Function.comp, lineG_zero]
    rwa [h3] at h2
  have hi : ∀ i j, Continuous fun x => (G x)⁻¹ i j := fun i j => (cd_invE hG hd i j).continuous
  unfold einU QEG.Connection.scalar
  simp only [Matrix.mul_apply, Matrix.of_apply]
  refine (continuous_finsetSum _ fun j _ => (continuous_finsetSum _ fun k _ => (hi _ _).mul (hr _ _)).mul (hi _ _)).sub ((continuous_const.mul ?_).mul (hi _ _))
  exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun ν _ => (hi _ _).mul (hr _ _)

theorem fSq_cont {G : X → M4} (hG : ∀ i j, ContDiff ℝ 2 fun y => G y i j) (hd : ∀ y, (G y).det ≠ 0) {a : Fin 4 → X → ℝ} (ha : ∀ ν, ContDiff ℝ 2 (a ν)) :
    Continuous (fSq G a) := by
  have hi : ∀ i j, Continuous fun x => (G x)⁻¹ i j := fun i j => (cd_invE hG hd i j).continuous
  have hf : ∀ i j, Continuous fun x => curv a i j x := fun i j => (diff_curv ha i j).continuous
  exact continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ =>
    ((hi _ _).mul (hi _ _)).mul ((hf _ _).mul (hf _ _))

theorem source_cont (Z : ℝ) {G : X → M4} (hG : ∀ i j, ContDiff ℝ 2 fun y => G y i j) (hd : ∀ y, (G y).det ≠ 0) {a : Fin 4 → X → ℝ} (ha : ∀ ν, ContDiff ℝ 2 (a ν))
    (b : Fin 4 × Fin 4) : Continuous fun x => phaseSource Z (G x) (fMat a x) b := by
  have hi : ∀ i j, Continuous fun x => (G x)⁻¹ i j := fun i j => (cd_invE hG hd i j).continuous
  have hf : ∀ i j, Continuous fun x => fMat a x i j := fun i j => (diff_curv ha i j).continuous
  have hv : Continuous fun x => Real.sqrt |(G x).det| := (cd_vol hG hd).continuous
  have hm : ∀ {A B : X → M4}, (∀ i j, Continuous fun x => A x i j) → (∀ i j, Continuous fun x => B x i j) → ∀ i j, Continuous fun x => (A x * B x) i j := by
    intro A B hA hB i j
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ => (hA _ _).mul (hB _ _)
  unfold phaseSource ffG
  exact (continuous_const.mul hv).mul ((hm (hm (hm (hm hi hf) hi) hf) hi _ _).add ((continuous_const.mul (continuous_finsetSum _ fun μ _ =>
    continuous_finsetSum _ fun ν _ => continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ => (((hi _ _).mul (hi _ _)).mul (hf _ _)).mul (hf _ _))).mul (hi _ _)))

theorem chr_local {G G' : X → M4} {x : X} (h : G' =ᶠ[𝓝 x] G) (ρ μ ν : Fin 4) :
    (fun y => christoffel G' y ρ μ ν) =ᶠ[𝓝 x] fun y => christoffel G y ρ μ ν := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have h1 : ∀ i j κ, pd (fun y => G' y i j) κ y = pd (fun y => G y i j) κ y := fun i j κ => by
    unfold pd
    rw [Filter.EventuallyEq.fderiv_eq (hy.mono fun w hw => by show G' w i j = G w i j; rw [hw])]
  unfold christoffel
  simp only [h1, hy.eq_of_nhds]

/-- the density is local -/
theorem ehD_local {G G' : X → M4} {x : X} (h : G' =ᶠ[𝓝 x] G) : ehD G' x = ehD G x := by
  have h1 : ∀ ρ μ ν κ, pd (fun y => christoffel G' y ρ μ ν) κ x = pd (fun y => christoffel G y ρ μ ν) κ x := fun ρ μ ν κ => by
    unfold pd; rw [(chr_local h ρ μ ν).fderiv_eq]
  have h2 : ∀ ρ μ ν, christoffel G' x ρ μ ν = christoffel G x ρ μ ν := fun ρ μ ν => (chr_local h ρ μ ν).eq_of_nhds
  unfold ehD QEG.Connection.scalar ricci riemann
  simp only [h1, h2, h.eq_of_nhds]

/-! ### the variation -/

/-- **The first variation of the joint action with respect to the metric.** -/
theorem total_variation (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {G δ : X → M4} (hG : SheetField s G) {a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hδ : ∀ i j, ContDiff ℝ 2 fun x => δ x i j) (hδs : ∀ x, (δ x)ᵀ = δ x) (hδc : HasCompactSupport δ) :
    HasDerivAt (totalVar 𝓛 G δ a)
      (∫ x, ∑ b : Fin 4 × Fin 4, δ x b.1 b.2 * (phaseSource (-4 * z) (G x) (fMat a x) b - c * (Real.sqrt |(G x).det| * einU G x b.1 b.2))) 0 := by
  have hd : ∀ x, (G x).det ≠ 0 := fun x => (hG.sheet x).det_ne hs
  have hsy : ∀ x, (G x)ᵀ = G x := fun x => (hG.sheet x).symm
  have h1 := (hilbert_variation hG.smooth hsy hd hδ hδc).const_mul c
  have h2 := phase_source h hs hG ha hδ hδs hδc
  have hδ0 : ∀ x, x ∉ tsupport δ → δ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have key : totalVar 𝓛 G δ a =ᶠ[𝓝 0] (fun t => c * ∫ x, (ehD (lineG G δ t) x - ehD G x)) + metricVar 𝓛 G δ a := by
    filter_upwards [sheet_vary hs hG hδ hδs hδc] with t ht
    have hdt : ∀ x, (G x + t • δ x).det ≠ 0 := fun x => (ht.sheet x).det_ne hs
    have p1 : ∀ x, ehD (lineG G δ t) x - ehD G x = 0 ∨ x ∈ tsupport δ := fun x => by
      by_cases hx : x ∈ tsupport δ
      · exact Or.inr hx
      · left
        have e : (fun y => G y + t • δ y) =ᶠ[𝓝 x] G := by
          filter_upwards [(isClosed_tsupport δ).isOpen_compl.mem_nhds hx] with y hy
          rw [hδ0 y hy, smul_zero, add_zero]
        rw [show lineG G δ t = fun y => G y + t • δ y from rfl, ehD_local e, sub_self]
    have i1 : Integrable fun x => ehD (lineG G δ t) x - ehD G x :=
      ((ehD_cont ht.smooth hdt).sub (ehD_cont hG.smooth hd)).integrable_of_hasCompactSupport (HasCompactSupport.intro hδc.isCompact fun x hx => (p1 x).resolve_right hx)
    have p2 : ∀ x, (𝓛 (jpt N (fun y => G y + t • δ y) a x) - 𝓛 (jpt N (fun y => G y + t • δ y) 0 x)) * Real.sqrt |(G x + t • δ x).det| -
        (𝓛 (jpt N G a x) - 𝓛 (jpt N G 0 x)) * Real.sqrt |(G x).det| =
        z * fSq (fun y => G y + t • δ y) a x * Real.sqrt |(G x + t • δ x).det| - z * fSq G a x * Real.sqrt |(G x).det| := fun x => by
      rw [sub_mul, sub_mul, h _ a ht x, h _ 0 ht x, h _ a hG x, h _ 0 hG x, fSq_zero, fSq_zero, fDual_zero]; ring
    have i2 : Integrable fun x => (𝓛 (jpt N (fun y => G y + t • δ y) a x) - 𝓛 (jpt N (fun y => G y + t • δ y) 0 x)) * Real.sqrt |(G x + t • δ x).det| -
        (𝓛 (jpt N G a x) - 𝓛 (jpt N G 0 x)) * Real.sqrt |(G x).det| := by
      simp only [p2]
      refine (((continuous_const.mul (fSq_cont ht.smooth hdt ha)).mul (cd_vol ht.smooth hdt).continuous).sub
        ((continuous_const.mul (fSq_cont hG.smooth hd ha)).mul (cd_vol hG.smooth hd).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hδc.isCompact fun x hx => ?_)
      show z * fSq (fun y => G y + t • δ y) a x * Real.sqrt |(G x + t • δ x).det| - z * fSq G a x * Real.sqrt |(G x).det| = 0
      unfold fSq
      simp [hδ0 x hx]
    show totalVar 𝓛 G δ a t = c * (∫ x, (ehD (lineG G δ t) x - ehD G x)) + metricVar 𝓛 G δ a t
    unfold totalVar metricVar
    rw [← integral_const_mul, ← integral_add (i1.const_mul c) i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = c * (ehD (lineG G δ t) x - ehD G x) + (_ - _)
    rw [p2]
    have q1 := h _ a ht x
    have q2 := h _ a hG x
    show 𝓛 (jpt N (fun y => G y + t • δ y) a x) * Real.sqrt |(G x + t • δ x).det| - 𝓛 (jpt N G a x) * Real.sqrt |(G x).det| = _
    rw [q1, q2]
    show _ = c * (Real.sqrt |(G x + t • δ x).det| * QEG.Connection.scalar (fun y => G y + t • δ y) x - Real.sqrt |(G x).det| * QEG.Connection.scalar G x) + _
    ring
  have h3 := (h1.add h2).congr_of_eventuallyEq key
  refine h3.congr_deriv ?_
  have cδ : ∀ i j, Continuous fun x => δ x i j := fun i j => (hδ i j).continuous
  have cv : Continuous fun x => Real.sqrt |(G x).det| := (cd_vol hG.smooth hd).continuous
  have j1 : Integrable fun x => -(Real.sqrt |(G x).det| * ∑ i, ∑ j, einU G x i j * δ x i j) :=
    (cv.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (einU_cont hG.smooth hd i j).mul (cδ i j))).neg.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hδc.isCompact fun x hx => by simp [hδ0 x hx])
  have j2 : Integrable fun x => ∑ b : Fin 4 × Fin 4, δ x b.1 b.2 * phaseSource (-4 * z) (G x) (fMat a x) b :=
    (continuous_finsetSum _ fun b _ => (cδ _ _).mul (source_cont _ hG.smooth hd ha b)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hδc.isCompact fun x hx => by simp [hδ0 x hx])
  rw [← integral_const_mul, ← integral_add (j1.const_mul c) j2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show c * -(Real.sqrt |(G x).det| * ∑ i, ∑ j, einU G x i j * δ x i j) + ∑ b : Fin 4 × Fin 4, δ x b.1 b.2 * phaseSource (-4 * z) (G x) (fMat a x) b = _
  simp only [mul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  have : ∑ i, ∑ j, δ x i j * (c * (Real.sqrt |(G x).det| * einU G x i j)) = c * (Real.sqrt |(G x).det| * ∑ i, ∑ j, einU G x i j * δ x i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; ring

/-- **The Einstein equations of the joint action of the carrier**, with the phase stress as source (Theorem 5.1). -/
theorem einstein_iff (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {G : X → M4} (hG : SheetField s G) {a : Fin 4 → X → ℝ} (ha : ∀ ν, ContDiff ℝ 2 (a ν)) :
    (∀ δ : X → M4, (∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun x => δ x i j) → (∀ x, (δ x)ᵀ = δ x) → HasCompactSupport δ → deriv (totalVar 𝓛 G δ a) 0 = 0) ↔
      ∀ x (b : Fin 4 × Fin 4), c * (Real.sqrt |(G x).det| * einU G x b.1 b.2) = phaseSource (-4 * z) (G x) (fMat a x) b := by
  have hd : ∀ x, (G x).det ≠ 0 := fun x => (hG.sheet x).det_ne hs
  have hsy : ∀ x, (G x)ᵀ = G x := fun x => (hG.sheet x).symm
  have cv : Continuous fun x => Real.sqrt |(G x).det| := (cd_vol hG.smooth hd).continuous
  let S : Fin 4 → Fin 4 → X → ℝ := fun i j x => phaseSource (-4 * z) (G x) (fMat a x) (i, j) - c * (Real.sqrt |(G x).det| * einU G x i j)
  have cS : ∀ i j, Continuous (S i j) := fun i j => (source_cont _ hG.smooth hd ha (i, j)).sub (continuous_const.mul (cv.mul (einU_cont hG.smooth hd i j)))
  have sS : ∀ i j x, S i j x = S j i x := fun i j x => by
    simp only [S]
    rw [phaseSource_symm _ (hsy x) (fMat_antisymm a x), einU_symm hG.smooth hsy hd]
  constructor
  · intro hst x b
    obtain ⟨i, j⟩ := b
    have h1 : ∀ φ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∫ x, φ x • S i j x = 0 := by
      intro φ hφ hφc
      let δ : X → M4 := fun x => φ x • (Matrix.single i j 1 + Matrix.single j i 1)
      have d1 : ∀ p q, ContDiff ℝ (⊤ : ℕ∞) fun x => δ x p q := fun p q => hφ.mul contDiff_const
      have d2 : ∀ x, (δ x)ᵀ = δ x := fun x => by
        show (φ x • _)ᵀ = _
        rw [transpose_smul, transpose_add, transpose_single, transpose_single, add_comm]
      have d3 : HasCompactSupport δ := hφc.smul_right
      have h2 := hst δ d1 d2 d3
      rw [(total_variation h hs hG ha (fun p q => contDiff_infty.1 (d1 p q) 2) d2 d3).deriv] at h2
      have h3 : ∀ x, ∑ b : Fin 4 × Fin 4, δ x b.1 b.2 * (phaseSource (-4 * z) (G x) (fMat a x) b - c * (Real.sqrt |(G x).det| * einU G x b.1 b.2)) = 2 * (φ x • S i j x) := fun x => by
        have : ∀ b : Fin 4 × Fin 4, δ x b.1 b.2 * (phaseSource (-4 * z) (G x) (fMat a x) b - c * (Real.sqrt |(G x).det| * einU G x b.1 b.2)) =
            φ x * ((if i = b.1 ∧ j = b.2 then 1 else 0) * S b.1 b.2 x) + φ x * ((if j = b.1 ∧ i = b.2 then 1 else 0) * S b.1 b.2 x) := fun b => by
          show φ x * ((Matrix.single i j (1 : ℝ) + Matrix.single j i 1 : M4) b.1 b.2) * S b.1 b.2 x = _
          rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]; ring
        simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_prod_type]
        have e : ∀ i j, ∑ p, ∑ q, (if i = p ∧ j = q then (1 : ℝ) else 0) * S p q x = S i j x := fun i j => by
          simp [ite_and]
        rw [e, e, sS j i, smul_eq_mul]; ring
      simp only [h3] at h2
      rw [integral_const_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    have h4 : ∀ᵐ y ∂(volume : Measure X), S i j y = 0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero (cS i j).locallyIntegrable h1
    have h5 : S i j = fun _ => 0 := (Continuous.ae_eq_iff_eq volume (cS i j) continuous_const).mp h4
    have h6 := congrFun h5 x
    simp only [S] at h6
    show c * (Real.sqrt |(G x).det| * einU G x i j) = _
    linarith
  · intro heq δ d1 d2 d3
    rw [(total_variation h hs hG ha (fun p q => contDiff_infty.1 (d1 p q) 2) d2 d3).deriv]
    simp [heq]

end QEG.Unification.Chain
