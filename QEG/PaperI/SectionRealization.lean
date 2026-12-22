module

public import QEG.PaperI.RelabellingFlow

/-!
# Paper I: the realization on sections, and the flat realization derived from it

Lemma «Configuration space»: (i) a configuration is the section `x ↦ G_x` of symmetric tensors;
(ii) a relabelling `φ` of the chart acts on fields by pullback (field `pullDiff`, a theorem in `ChartCarrier`), and smooth families of
fields are differentiable curves of configurations (field `smooth`, the calculus of the configuration
space). `SectionRealization` records this on the unmarked carrier `Ḡ`, with no statement about the form of
`Ḡ`. That the first-order action of the flow of a compactly supported field on `Ḡ` is the Lie derivative is
a theorem (`Hann.flow_deriv`).

`SectionRealization.toFlat`: given a global chart in which `Ḡ` is constant (a flat chart, derived
from the model in `FlatFromModel`), the flat realization is obtained by composing the embedding with
the pullback to that chart. Its fields `Gbar_flat`, `pullAff` and `flow` are theorems: the
constancy of `Ḡ` is the chart, the affine relabellings of the chart are relabellings of the
original chart, and the Lie derivative of the constant comparison is `∂_aζ_b + ∂_bζ_a`.
-/

@[expose] public section

open Matrix QEG.TT QEG.PaperI.Symbol

namespace QEG.PaperI

open Hann QEG.FPGeneral

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- A global flat chart of a section: a diffeomorphism `ψ` (inverse `φ`) in whose coordinates the
section is the constant nondegenerate symmetric matrix `G₀`. -/
structure GlobalFlatChart (Gf : (W n) → Matrix (Idx n) (Idx n) ℝ) where
  φ : (W n) → (W n)
  ψ : (W n) → (W n)
  diffeo : IsDiffeo φ ψ
  G₀ : Matrix (Idx n) (Idx n) ℝ
  G₀_symm : G₀ᵀ = G₀
  G₀_unit : IsUnit G₀.det
  flat : pullT ψ (vecF Gf) = constField G₀

/-- **The regular sections of the configuration space** (l. 1646-1649, 1675-1680), as a space of fields: it contains the
carrier, the compactly supported variations, and the constant tensors of the flat charts. -/
structure RegularSections (Gf : (W n) → Matrix (Idx n) (Idx n) ℝ)
    (Sec : Submodule ℝ ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ)) : Prop where
  carrier : vecF Gf ∈ Sec
  test : ∀ t ∈ Test (W n) (Fintype.card (Idx n × Idx n)), t ∈ Sec
  flat : ∀ (C : GlobalFlatChart Gf) (v : Fin (Fintype.card (Idx n × Idx n)) → ℂ), pullT C.φ (fun _ => v) ∈ Sec

/-- The regular sections of a flat chart are regular sections. -/
theorem RegularSections.chart {Gf : (W n) → Matrix (Idx n) (Idx n) ℝ}
    {Sec : Submodule ℝ ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ)} (hS : RegularSections Gf Sec)
    (C : GlobalFlatChart Gf) {h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ} (hh : h ∈ ChartField n) :
    pullT C.φ h ∈ Sec := by
  obtain ⟨v, hv⟩ := hh
  have e : h = (fun _ => v) + fun x => h x - v := by funext x; simp
  rw [e, pullT_add]
  exact Sec.add_mem (hS.flat C v) (hS.test _ (test_pullT C.diffeo hv))

/-- **The relabellings used in the text**: those «equal to the identity near the boundary» of a region
(l. 1688-1689), and the affine maps of a global flat chart (the isometries, translations and dilations of
the flat carrier). -/
def Admissible (Gf : (W n) → Matrix (Idx n) (Idx n) ℝ) (φ : (W n) → (W n)) : Prop :=
  (∃ K, IsCompact K ∧ ∀ x ∉ K, φ x = x) ∨
    ∃ (C : GlobalFlatChart Gf) (B : Matrix (Idx n) (Idx n) ℝ) (c : W n), B.det ≠ 0 ∧
      φ = C.ψ ∘ (fun x => lin B x + c) ∘ C.φ

/-- A relabelling with compact support, read in another chart, has compact support. -/
theorem conj_off {φ ψ f : (W n) → (W n)} (hd : IsDiffeo φ ψ) {K : Set (W n)} (hK : IsCompact K)
    (hf : ∀ x ∉ K, f x = x) : ∃ K', IsCompact K' ∧ ∀ x ∉ K', (ψ ∘ f ∘ φ) x = x :=
  ⟨ψ '' K, hK.image hd.2.1.continuous, fun x hx => by
    have : φ x ∉ K := fun h => hx ⟨φ x, h, hd.2.2.2 x⟩
    simp [hf _ this, hd.2.2.2 x]⟩

/-- **The realization of the unmarked stationary carrier on sections.** -/
structure SectionRealization (M : CarrierModel) (n : ℕ) where
  emb : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →ₗ[ℝ] M.Cfg
  Gbar : M.Cfg
  E' : M.Cfg →L[ℝ] M.Cfg →L[ℝ] ℝ
  /-- `R_reg` at second order. -/
  resp_diff : HasFDerivAt M.resp E' Gbar
  /-- No source is recorded: the law of the unforced regime holds at the carrier (Lemma «Configuration
  space», (iii)); that `Ḡ` is stationary is the theorem `stat`. -/
  law : ResponseLaw M Gbar
  /-- `R_resp` applies at the carrier. -/
  Gbar_reg : Gbar ∈ M.Reg
  /-- Lemma «Configuration space», (i): the carrier is the section `x ↦ G_x`. -/
  Gf : (W n) → Matrix (Idx n) (Idx n) ℝ
  Gf_smooth : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => Gf y a b
  Gf_symm : ∀ y, (Gf y)ᵀ = Gf y
  Gf_det : ∀ y, (Gf y).det ≠ 0
  sec : Gbar = emb (vecF Gf)
  /-- The space of the regular sections. -/
  Sec : Submodule ℝ ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ)
  sections : RegularSections Gf Sec
  /-- Lemma «Configuration space», (ii): the relabellings of the chart act on the regular sections by pullback. That they
  are primitive congruences is `FlatRealization.mem_aut`. On the carrier whose relabellings are the
  diffeomorphisms of the chart acting by pullback this is a theorem (`ChartSection.pullDiff`). -/
  pullDiff : ∀ φ ψ : (W n) → (W n), IsDiffeo φ ψ → Admissible Gf φ → ∃ g : M.G,
    ∀ h ∈ Sec, M.relab g (emb h) = emb (pullT φ h)
  /-- `R_resp`: the calculus of the configuration space. -/
  smooth : SmoothFamilies emb

theorem lowerM_mul (A B : Matrix (Idx n) (Idx n) ℝ) : lowerM (A * B) = lowerM A * lowerM B := by
  ext i j
  simp only [lowerM, Matrix.mul_apply]
  push_cast
  rw [← Equiv.sum_comp eι.symm]

theorem lowerM_one : lowerM (1 : Matrix (Idx n) (Idx n) ℝ) = 1 := by
  ext i j
  simp only [lowerM, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp

theorem test_mulVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) {X : (W n) → Fin m → ℂ}
    (hX : X ∈ Test (W n) m) : (fun x => P *ᵥ X x) ∈ Test (W n) m := by
  obtain ⟨hs, hc⟩ := hX
  refine ⟨(((Matrix.mulVecLin P).restrictScalars ℝ).toContinuousLinearMap.contDiff).comp hs, ?_⟩
  exact hc.comp_left (Matrix.mulVec_zero P)

theorem lowerM_real (A : Matrix (Idx n) (Idx n) ℝ) {X : (W n) → Fin (Fintype.card (Idx n)) → ℂ}
    (hX : ∀ x i, (X x i).im = 0) : ∀ x i, ((lowerM A *ᵥ X x) i).im = 0 := by
  intro x i
  simp only [Matrix.mulVec, dotProduct, lowerM, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hX, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

theorem isDiffeo_comp {φ₁ ψ₁ φ₂ ψ₂ : (W n) → (W n)} (h₁ : IsDiffeo φ₁ ψ₁) (h₂ : IsDiffeo φ₂ ψ₂) :
    IsDiffeo (φ₂ ∘ φ₁) (ψ₁ ∘ ψ₂) :=
  ⟨h₂.1.comp h₁.1, h₁.2.1.comp h₂.2.1, fun x => by simp [h₁.2.2.1, h₂.2.2.1],
    fun x => by simp [h₁.2.2.2, h₂.2.2.2]⟩

theorem isDiffeo_affine (B Binv : Matrix (Idx n) (Idx n) ℝ) (hBi : Binv * B = 1) (c : W n) :
    IsDiffeo (fun x => lin B x + c) (fun x => lin Binv (x - c)) := by
  have hBi' : B * Binv = 1 := Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _) |>.1 hBi
  refine ⟨(lin B).toContinuousLinearMap.contDiff.add contDiff_const,
    (lin Binv).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const), fun x => ?_,
    fun x => ?_⟩
  · simp only [lin_comp, hBi', lin_one, sub_add_cancel]
  · simp only [add_sub_cancel_right, lin_comp, hBi, lin_one]

namespace SectionRealization

variable {M : CarrierModel} (S : SectionRealization M n) (C : GlobalFlatChart S.Gf)

/-- **The flat realization derived from the realization on sections and a global flat chart.** -/
noncomputable def toFlat (hCF : Cited.CompactFlow) : FlatRealization M n where
  emb := S.emb ∘ₗ pullTL C.φ
  Gbar := S.Gbar
  E' := S.E'
  resp_diff := S.resp_diff
  law := S.law
  Gbar_reg := S.Gbar_reg
  G := C.G₀
  G_symm := C.G₀_symm
  G_unit := C.G₀_unit
  Gbar_flat := by
    obtain ⟨hφ, hψ, hφψ, hψφ⟩ := C.diffeo
    show S.Gbar = S.emb (pullT C.φ (constField C.G₀))
    rw [← C.flat, ← pullT_comp (hψ.differentiable (by simp)) (hφ.differentiable (by simp))]
    have : C.ψ ∘ C.φ = fun y => y := funext hψφ
    rw [this, pullT_id, S.sec]
  pullAff := by
    intro B c hB
    obtain ⟨hφ, hψ, hφψ, hψφ⟩ := C.diffeo
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    set Binv := B⁻¹
    have hBi : Binv * B = 1 := Matrix.nonsing_inv_mul B hBu
    have hA := isDiffeo_affine B Binv hBi c
    -- the relabelling `χ = ψ ∘ a ∘ φ` of the original chart
    have hχ := isDiffeo_comp (isDiffeo_comp C.diffeo hA) (⟨hψ, hφ, hψφ, hφψ⟩ : IsDiffeo C.ψ C.φ)
    obtain ⟨g, hpull⟩ := S.pullDiff _ _ hχ (Or.inr ⟨C, B, c, hB, rfl⟩)
    refine ⟨g, fun h hh => ?_⟩
    show M.relab g (S.emb (pullT C.φ h)) = S.emb (pullT C.φ (pull (Pt B) B fun x => h (x + c)))
    have hdφ : Differentiable ℝ C.φ := hφ.differentiable (by simp)
    have hdψ : Differentiable ℝ C.ψ := hψ.differentiable (by simp)
    have hda : Differentiable ℝ (fun x : W n => lin B x + c) :=
      hA.1.differentiable (by simp)
    rw [hpull _ (S.sections.chart C hh), ← pullT_comp hdφ (hdψ.comp (hda.comp hdφ)), ← pullT_affine,
      ← pullT_comp hda hdφ]
    congr 2
    funext x
    simp only [Function.comp_apply, hφψ]
  flow := by
    intro ζ hζ hr
    obtain ⟨hφ, hψ, hφψ, hψφ⟩ := C.diffeo
    set Ginv := C.G₀⁻¹
    have hGi : C.G₀ * Ginv = 1 := Matrix.mul_nonsing_inv _ C.G₀_unit
    set X : (W n) → Fin (Fintype.card (Idx n)) → ℂ := fun x => lowerM Ginv *ᵥ ζ x
    have hX : X ∈ Test (W n) _ := test_mulVec _ hζ
    have hXr : ∀ x i, (X x i).im = 0 := lowerM_real _ hr
    -- the real vector field and its flow
    let ξ : (W n) → (W n) := fun x => WithLp.toLp 2 fun i => (X x (eι i)).re
    have hξX : vecComp ξ = X := by
      funext x i
      refine Complex.ext ?_ ?_
      · simp [vecComp, ξ]
      · simp [vecComp, hXr]
    have hξs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ :=
      (EuclideanSpace.equiv (Idx n) ℝ).symm.contDiff.comp
        (contDiff_pi.2 fun i => Complex.reCLM.contDiff.comp (contDiff_pi.1 hX.1 (eι i)))
    have hξc : HasCompactSupport ξ := hX.2.mono fun x hx h0 => hx (by
      ext i; simp [ξ, h0])
    obtain ⟨Φ, hΦ, hΦ0, hΦd, hΦa, hoff⟩ := hCF n ξ hξs hξc
    have hrel : ∀ t, IsDiffeo (C.ψ ∘ (fun y => Φ (t, y)) ∘ C.φ) (C.ψ ∘ (fun y => Φ (-t, y)) ∘ C.φ) :=
      fun t => by
        have h1 := isDiffeo_comp C.diffeo (flow_isDiffeo Φ hΦ hΦ0 hΦa t)
        have h2 := isDiffeo_comp h1 (⟨hψ, hφ, hψφ, hφψ⟩ : IsDiffeo C.ψ C.φ)
        exact h2
    choose g hg using fun t => S.pullDiff _ _ (hrel t) (Or.inl (conj_off C.diffeo hξc fun x hx => hoff t x hx))
    have hdφ : Differentiable ℝ C.φ := hφ.differentiable (by simp)
    have hdψ : Differentiable ℝ C.ψ := hψ.differentiable (by simp)
    -- the relabelled carrier, in the flat chart, is the pullback of the constant comparison by the flow
    have hcurve : ∀ t, M.relab (g t) S.Gbar =
        (S.emb ∘ₗ pullTL C.φ) (pullT (fun y => Φ (t, y)) (vecF fun _ => C.G₀)) := by
      intro t
      have hdΦ : Differentiable ℝ fun y => Φ (t, y) :=
        (flow_isDiffeo Φ hΦ hΦ0 hΦa t).1.differentiable (by simp)
      have hc : (vecF fun _ => C.G₀ : (W n) → _) = pullT C.ψ (vecF S.Gf) := C.flat.symm
      rw [S.sec, hg _ _ S.sections.carrier, hc]
      change _ = S.emb (pullT C.φ (pullT (fun y => Φ (t, y)) (pullT C.ψ (vecF S.Gf))))
      rw [← pullT_comp hdψ hdΦ, ← pullT_comp (hdψ.comp hdΦ) hdφ]
      rfl
    have hd := flow_deriv (S.emb ∘ₗ pullTL C.φ) (smoothFamilies_chart S.emb S.smooth C.diffeo) Φ hΦ hΦ0 ξ
      (hξs.differentiable (by simp)) (fun x => by simpa [hΦ0] using hΦd 0 x) (tsupport ξ) hξc hoff
      (fun _ => C.G₀) (fun a b => contDiff_const)
    refine ⟨g, ?_, ?_⟩
    · rw [hcurve, show (fun y => Φ (0, y)) = fun y => y from funext hΦ0, pullT_id]
      change S.emb (pullT C.φ (vecF fun _ => C.G₀)) = S.Gbar
      have hc : (vecF fun _ => C.G₀ : (W n) → _) = pullT C.ψ (vecF S.Gf) := C.flat.symm
      rw [hc, ← pullT_comp hdψ hdφ, show C.ψ ∘ C.φ = fun y => y from funext hψφ, pullT_id, S.sec]
    · have hXd : Differentiable ℝ X := hX.1.differentiable (by simp)
      have hlow : (fun x => lowerM C.G₀ *ᵥ X x) = ζ := by
        funext x
        simp only [X, Matrix.mulVec_mulVec, ← lowerM_mul, hGi, lowerM_one, Matrix.one_mulVec]
      rw [hξX, show (vecF fun _ => C.G₀ : (W n) → _) = constField C.G₀ from rfl,
        lieT_const C.G₀ C.G₀_symm hXd, hlow] at hd
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hcurve)

end SectionRealization

end QEG.PaperI
