module

public import QEG.PaperI.DiffeoPullback

/-!
# Paper I: the realization on sections, and the flat realization derived from it

Lemma «Configuration space»: (i) a configuration is the section `x ↦ G_x` of symmetric tensors;
(ii) a relabelling `φ` of the chart is a primitive congruence acting on fields by pullback; the
flow of a compactly supported vector field acts differentiably, and its first-order action on `Ḡ`
is the Lie derivative. `SectionRealization` records these readings on the unmarked stationary
carrier `Ḡ`, with no statement about the form of `Ḡ`.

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

/-- A smooth relabelling of the chart with smooth inverse. -/
def IsDiffeo (φ ψ : (W n) → (W n)) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
    (∀ x, φ (ψ x) = x) ∧ ∀ x, ψ (φ x) = x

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
  /-- Lemma «Configuration space», (ii): every relabelling of the chart is a primitive congruence
  acting on fields by pullback. -/
  pullDiff : ∀ φ ψ : (W n) → (W n), IsDiffeo φ ψ → ∃ g : M.G,
    ∀ h, M.relab g (emb h) = emb (pullT φ h)
  /-- The flow of a compactly supported real vector field `X` (components in a chart `ψ`) acts
  differentiably, and on `Ḡ` its first-order action is the Lie derivative computed in that chart. -/
  flow : ∀ φ ψ : (W n) → (W n), IsDiffeo φ ψ →
    ∀ X ∈ Test (W n) (Fintype.card (Idx n)), (∀ x i, (X x i).im = 0) →
    ∃ g : ℝ → M.G, M.relab (g 0) = ContinuousLinearMap.id ℝ M.Cfg ∧
      HasDerivAt (fun t => M.relab (g t) Gbar) (emb (pullT φ (lieT X (pullT ψ (vecF Gf))))) 0 ∧
      ∀ x, ∃ v, HasDerivAt (fun t => M.relab (g t) x) v 0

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
noncomputable def toFlat : FlatRealization M n where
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
    obtain ⟨g, hpull⟩ := S.pullDiff _ _ hχ
    refine ⟨g, fun h => ?_⟩
    show M.relab g (S.emb (pullT C.φ h)) = S.emb (pullT C.φ (pull (Pt B) B fun x => h (x + c)))
    have hdφ : Differentiable ℝ C.φ := hφ.differentiable (by simp)
    have hdψ : Differentiable ℝ C.ψ := hψ.differentiable (by simp)
    have hda : Differentiable ℝ (fun x : W n => lin B x + c) :=
      hA.1.differentiable (by simp)
    rw [hpull, ← pullT_comp hdφ (hdψ.comp (hda.comp hdφ)), ← pullT_affine,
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
    obtain ⟨g, h0, hd, hY⟩ := S.flow C.φ C.ψ C.diffeo X hX (lowerM_real _ hr)
    refine ⟨g, h0, ?_, hY⟩
    have hXd : Differentiable ℝ X := hX.1.differentiable (by simp)
    have hlow : (fun x => lowerM C.G₀ *ᵥ X x) = ζ := by
      funext x
      simp only [X, Matrix.mulVec_mulVec, ← lowerM_mul, hGi, lowerM_one, Matrix.one_mulVec]
    rw [C.flat, lieT_const C.G₀ C.G₀_symm hXd, hlow] at hd
    exact hd

end SectionRealization

end QEG.PaperI
