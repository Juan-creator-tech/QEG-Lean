module

public import QEG.PaperI.FlatFromModel

/-!
# Paper I, Lemma «Configuration space, relabelling action and response type» (l. 1640), (i)-(ii)

(i) The configurations of the carrier are the sections `x ↦ G_x`. (ii) Its relabellings are the diffeomorphisms
of the chart, and a relabelling acts on a configuration by pullback, `F^{φ^*G}_x(v) = F^G_{φ(x)}(dφ_x v)`
(`pull_comparison`, l. 1689-1691). `Relab Sec emb` is the group of these relabellings with their action on the
configuration space of the regular sections `Sec`, and `ChartCarrier` a carrier whose relabellings are this group. That `φ^*G` and `G` are
the same physical configuration is the postulate for this group (`CarrierModel.single`): «points of `M` carry
no label, […] so the two presentations differ only by this isomorphism and Principle [..] gives `φ^*G ∼ G`»
(`relabelled_same`).

`ChartSection` is the unmarked section on such a carrier. That the relabellings act by pullback is then the
definition of the group (`ChartSection.pullDiff`); what is assumed is `R_resp`, the continuity of the pullback
on the configuration space for the relabellings that the text uses (`cont`).
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.TT QEG.PaperI.Symbol Hann QEG.FPGeneral

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- The tensor fields of the chart, in components. -/
abbrev Fld (n : ℕ) := (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ

/-- `F^{φ^*G}_x(v) = F^G_{φ(x)}(dφ_x v)` (l. 1689-1691): the comparison of the relabelled configuration. -/
theorem pull_comparison (φ : (W n) → (W n)) (G : (W n) → Matrix (Idx n) (Idx n) ℝ) (x : W n) (v : Idx n → ℝ) :
    v ⬝ᵥ (((jacW φ x)ᵀ * G (φ x) * jacW φ x) *ᵥ v) = (jacW φ x *ᵥ v) ⬝ᵥ (G (φ x) *ᵥ (jacW φ x *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **A relabelling of the chart, with its action on configurations: the pullback of the regular sections.** The
regular sections are stable under it. -/
@[ext] structure Relab {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] (Sec : Submodule ℝ (Fld n))
    (emb : Fld n →ₗ[ℝ] C) where
  φ : (W n) → (W n)
  ψ : (W n) → (W n)
  diffeo : IsDiffeo φ ψ
  T : C ≃L[ℝ] C
  stable : ∀ h ∈ Sec, pullT φ h ∈ Sec
  stable' : ∀ h ∈ Sec, pullT ψ h ∈ Sec
  pull : ∀ h ∈ Sec, T (emb h) = emb (pullT φ h)

namespace Relab

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] {Sec : Submodule ℝ (Fld n)} {emb : Fld n →ₗ[ℝ] C}

/-- Relabellings compose, and each is invertible. -/
noncomputable instance : Group (Relab Sec emb) where
  one := ⟨fun x => x, fun x => x, ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, 1,
    fun h hh => by rwa [pullT_id], fun h hh => by rwa [pullT_id], fun h _ => by rw [pullT_id]; rfl⟩
  mul g k := ⟨k.φ ∘ g.φ, g.ψ ∘ k.ψ, isDiffeo_comp g.diffeo k.diffeo, g.T * k.T,
    fun h hh => by
      rw [pullT_comp (k.diffeo.1.differentiable (by simp)) (g.diffeo.1.differentiable (by simp))]
      exact g.stable _ (k.stable _ hh),
    fun h hh => by
      rw [pullT_comp (g.diffeo.2.1.differentiable (by simp)) (k.diffeo.2.1.differentiable (by simp))]
      exact k.stable' _ (g.stable' _ hh), fun h hh => by
    show g.T (k.T (emb h)) = _
    rw [k.pull _ hh, g.pull _ (k.stable _ hh), pullT_comp (k.diffeo.1.differentiable (by simp)) (g.diffeo.1.differentiable (by simp))]⟩
  inv g := ⟨g.ψ, g.φ, ⟨g.diffeo.2.1, g.diffeo.1, g.diffeo.2.2.2, g.diffeo.2.2.1⟩, g.T⁻¹, g.stable', g.stable, fun h hh => by
    show g.T.symm (emb h) = _
    rw [ContinuousLinearEquiv.symm_apply_eq, g.pull _ (g.stable' _ hh),
      ← pullT_comp (g.diffeo.2.1.differentiable (by simp)) (g.diffeo.1.differentiable (by simp)),
      show g.ψ ∘ g.φ = fun y => y from funext g.diffeo.2.2.2, pullT_id]⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel g := by
    refine Relab.ext ?_ ?_ ?_
    · exact funext g.diffeo.2.2.1
    · exact funext g.diffeo.2.2.1
    · exact inv_mul_cancel g.T

noncomputable instance : MulAction (Relab Sec emb) C where
  smul g x := g.T x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action on configurations. -/
noncomputable def act : Relab Sec emb →* (C →L[ℝ] C) where
  toFun g := (g.T : C →L[ℝ] C)
  map_one' := rfl
  map_mul' _ _ := rfl

end Relab

/-- **A carrier whose relabellings are the diffeomorphisms of its chart, acting by pullback.** The other fields
are those of `CarrierModel`. -/
structure ChartCarrier (n : ℕ) where
  /-- The configuration space. -/
  C : Type
  [cg : NormedAddCommGroup C]
  [cs : NormedSpace ℝ C]
  /-- The regular sections of the chart. -/
  Sec : Submodule ℝ (Fld n)
  /-- The configurations of the tensor fields of the chart. -/
  emb : Fld n →ₗ[ℝ] C
  Dist : Type
  [da : MulAction (Relab Sec emb) Dist]
  chg : ℕ → Dist
  Bearer : Type
  V : Type
  [ng : NormedAddCommGroup V]
  [ns : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [nt : Nontrivial V]
  F : V → ℝ
  F_cont : Continuous F
  F_null : F 0 = 0
  F_ne : F ≠ 0
  F_grade : ∃ k, GradeLE k F ∧ ∀ k' (F' : V → ℝ), Reversible F' → GradeLE k' F' → F' ≠ 0 → k ≤ k'
  resp : C → C →L[ℝ] ℝ
  Reg : Set C
  Reg_open : IsOpen Reg
  Reg_cone : ∀ t : ℝ, 0 < t → ∀ G ∈ Reg, t • G ∈ Reg
  zero_not_reg : (0 : C) ∉ Reg
  resp_cont : ContinuousOn resp Reg
  /-- **The postulate**, for the carrier with these relabellings. -/
  single : (carrierWorld Bearer
    (({ G := Relab Sec emb, Pres := C, Dist := Dist, chg := chg } : Carrier).Aut 0) F resp Reg).SingleSubstrate

attribute [instance] ChartCarrier.cg ChartCarrier.cs ChartCarrier.da ChartCarrier.ng ChartCarrier.ns
  ChartCarrier.fd ChartCarrier.nt

/-- The carrier model. -/
noncomputable def ChartCarrier.model (K : ChartCarrier n) : CarrierModel where
  toCarrier := { G := Relab K.Sec K.emb, Pres := K.C, Dist := K.Dist, chg := K.chg }
  Bearer := K.Bearer
  V := K.V
  F := K.F
  F_cont := K.F_cont
  F_null := K.F_null
  F_ne := K.F_ne
  F_grade := K.F_grade
  cg := K.cg
  cs := K.cs
  relab := Relab.act
  relab_smul := fun _ _ => rfl
  resp := K.resp
  Reg := K.Reg
  Reg_open := K.Reg_open
  Reg_cone := K.Reg_cone
  zero_not_reg := K.zero_not_reg
  resp_cont := K.resp_cont
  single := K.single

/-- **`φ^*G ∼ G`** (l. 1690-1694), from the postulate: the response reads the same on a configuration and on its
relabelling. -/
theorem ChartCarrier.relabelled_same (K : ChartCarrier n) (g : Relab K.Sec K.emb) {H h : Fld n} (hH : H ∈ K.Sec) (hh : h ∈ K.Sec) :
    K.resp (K.emb (pullT g.φ H)) (K.emb (pullT g.φ h)) = K.resp (K.emb H) (K.emb h) := by
  have h1 := K.model.resp_natural g (by rw [K.model.toCarrier.aut_zero]; trivial) (K.emb H) (K.emb h)
  rw [← g.pull _ hH, ← g.pull _ hh]
  exact h1

/-- **The unmarked section on a carrier whose relabellings are those of its chart.** The fields are those of
`UnmarkedSection`, with `cont` in the place of the action by pullback. -/
structure ChartSection (K : ChartCarrier n) where
  Gbar : K.C
  E' : K.C →L[ℝ] K.C →L[ℝ] ℝ
  resp_diff : HasFDerivAt K.resp E' Gbar
  law : ResponseLaw K.model Gbar
  Gbar_reg : Gbar ∈ K.Reg
  Gf : (W n) → Matrix (Idx n) (Idx n) ℝ
  Gf_smooth : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => Gf y a b
  Gf_symm : ∀ y, (Gf y)ᵀ = Gf y
  Gf_det : ∀ y, (Gf y).det ≠ 0
  sec : Gbar = K.emb (vecF Gf)
  sections : RegularSections Gf K.Sec
  /-- The regular sections are stable under the relabellings of the text. -/
  stable : ∀ φ ψ : (W n) → (W n), IsDiffeo φ ψ → Admissible Gf φ → ∀ h ∈ K.Sec, pullT φ h ∈ K.Sec ∧ pullT ψ h ∈ K.Sec
  /-- `R_resp`: the pullback by the relabellings of the text is continuous on the configuration space. -/
  cont : ∀ φ ψ : (W n) → (W n), IsDiffeo φ ψ → Admissible Gf φ →
    ∃ T : K.C ≃L[ℝ] K.C, ∀ h ∈ K.Sec, T (K.emb h) = K.emb (pullT φ h)
  smooth : SmoothFamilies K.emb
  single_frames : (ratioWorld K.Bearer (frameKind Gf)).SingleSubstrate
  single_scale : (numberWorld K.Bearer (fun t (lam μ : {s : ℝ // 0 < s}) => μ.1 = t * lam.1)
    (isometricNumber Gf)).SingleSubstrate

namespace ChartSection

variable {K : ChartCarrier n} (S : ChartSection K)

/-- **The relabellings act on configurations by pullback**: the definition of the group. -/
theorem pullDiff (φ ψ : (W n) → (W n)) (hd : IsDiffeo φ ψ) (ha : Admissible S.Gf φ) :
    ∃ g : K.model.G, ∀ h ∈ K.Sec, K.model.relab g (K.emb h) = K.emb (pullT φ h) := by
  obtain ⟨T, hT⟩ := S.cont φ ψ hd ha
  exact ⟨(⟨φ, ψ, hd, T, fun h hh => (S.stable φ ψ hd ha h hh).1, fun h hh => (S.stable φ ψ hd ha h hh).2, hT⟩ : Relab K.Sec K.emb), hT⟩

/-- The unmarked section of the carrier model. -/
noncomputable def toUnmarked : UnmarkedSection K.model n where
  emb := K.emb
  Gbar := S.Gbar
  E' := S.E'
  resp_diff := S.resp_diff
  law := S.law
  Gbar_reg := S.Gbar_reg
  Gf := S.Gf
  Gf_smooth := S.Gf_smooth
  Gf_symm := S.Gf_symm
  Gf_det := S.Gf_det
  sec := S.sec
  Sec := K.Sec
  sections := S.sections
  pullDiff := S.pullDiff
  smooth := S.smooth
  single_frames := S.single_frames
  single_scale := S.single_scale

end ChartSection

end QEG.PaperI
