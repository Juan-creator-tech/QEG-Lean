module

public import QEG.PaperI.OnePostulate

/-!
# Paper I: the chain over one world exists

* `OneWorld.world`: the world whose quantities are all the readings of a given chain;
* `OneWorld.single`: it satisfies the postulate;
* `OneWorld.one`: the given chain is a chain over that one world, so nothing is lost with respect to `ChainData`, and nothing is gained in strength;
* `one_chain_nonempty`: with the cited theorems there is a world that satisfies the postulate and a chain over it with a response that is not identically zero.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral Block Density Hist FieldBlock
open scoped Matrix.Norms.Operator MatrixOrder

variable {n : ℕ}

theorem symmetry_single {B S D : Type} {data : S → D} {same : S → Prop} (hB : ∃ b : B, ∀ a, a = b) (h : ∀ g, same g) : (symmetryWorld B data same).SingleSubstrate :=
  World.singleSubstrate_iff.2 ⟨hB, fun _ x y _ => (if_pos (h x)).trans (if_pos (h y)).symm⟩

/-- the reading of a vacuum through linear maps satisfies the postulate: it depends only on `RᵀR` -/
theorem vacuum_returned {Br m : Type} [Fintype m] [DecidableEq m] {B : Matrix m m ℝ} {ħ : ℝ} (hB : ∃ b : Br, ∀ a, a = b) :
    (returnedStateWorld Br B (FieldFock.gaussFn 1 ħ)).SingleSubstrate := by
  have key : ∀ (x y : Matrix m m ℝ) (v : m → ℝ), xᵀ * x = yᵀ * y → FieldFock.gaussFn 1 ħ (x *ᵥ v) = FieldFock.gaussFn 1 ħ (y *ᵥ v) := fun x y v h => by
    have e : ∀ z : Matrix m m ℝ, (z *ᵥ v) ⬝ᵥ (z *ᵥ v) = v ⬝ᵥ ((zᵀ * z) *ᵥ v) := fun z => by
      rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
    simp only [FieldFock.gaussFn, one_mulVec, e, h]
  refine World.singleSubstrate_iff.2 ⟨hB, fun i x y hd => ?_⟩
  have h := key x.1 y.1 i.1 (congrArg Prod.snd hd)
  exact congrArg (fun c : ℂ => if i.2 then c.re else c.im) h

namespace OneWorld

/-- the readings of a chain -/
inductive Reading (X St Bk Pk Hk Ck Rk : Type) : Type
  | hist (k : Hk)
  | block (k : Bk)
  | poleBlock (k : Pk)
  | order (p q : ℕ)
  | carrier | source | frames | scale | continuation | positions | translations
  | rotation (ξ : X)
  | form (ξ : X)
  | realRet
  | contProg (k : Ck)
  | respProg (k : Rk)
  | symProg (p q : ℕ) (b : Bool)
  | progF
  | relation
  | contents (ω : St)
  | returned (ω : St)

variable {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen} {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates}
  {hCF : Hann.Cited.CompactFlow} {K : ChartCarrier n} (C : ChainData hODE hI hCN hGF hCF K)

attribute [local instance] FieldReturn.ng FieldReturn.ns

/-- the transverse covectors -/
abbrev Cov : Type := {ξ // Transverse C.pole.real.G C.ds ξ}
/-- the represented states of the two-dimensional blocks: the vacua (`FieldState.is_vacuum` shows that there are no others on an invertible skew block) -/
abbrev States (K : ChartCarrier n) : Type := {p : Σ p : Matrix (Fin 2) (Fin 2) ℝ × ℝ, FieldFock.FieldState K.model p.1 p.2 // p.2.φ = FieldFock.gaussFn 1 p.1.2}

/-- the complete reductions of the transverse blocks -/
structure BlockKey {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen} {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates}
    {hCF : Hann.Cited.CompactFlow} {K : ChartCarrier n} (C : ChainData hODE hI hCN hGF hCF K) where
  h : n = 2
  ξ : Idx n → ℝ
  hξ : Transverse C.pole.real.G C.ds ξ
  f : FieldBlock.Frame C.pole.real.G C.ds ξ
  A : Fin n
  B : Fin n
  hAB : A ≠ B
  N : ℕ
  hN : 0 < N
  E : Fin N → Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)
  hE : PrimitiveRealization.CompletelyReduced !![f.σ (.inr A), 0; 0, f.σ (.inr B)] E

/-- the data count of a reduction: one simple pole pair -/
theorem BlockKey.count (k : BlockKey C) : k.N * PoleContent.histDim PoleContent.simplePole.1 = 2 :=
  ((C.unmarked k.h k.ξ k.hξ k.f k.A k.B k.hAB) k.N k.hN k.E k.hE).2.2

/-- the description of a reduction: its data, relabelled as the two generated terms -/
noncomputable def BlockKey.desc (k : BlockKey C) : (Fin (k.N * PoleContent.histDim PoleContent.simplePole.1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr k.count.symm)).toLinearMap

/-- the symbols representing the block -/
def PoleKey : Type := {Φ : PoleContent.Sym // ∀ a b, blockSym (frameK C.pole.Finv C.an.K) C.pole.A C.pole.B a b =
    ((Φ.1.eval (C.pole.σ (.inl 0) * a ^ 2 + C.pole.σ (.inl 1) * b ^ 2) : ℝ) : ℂ)}

/-- the Cauchy data of a representing symbol, placed among the two generated terms -/
noncomputable def PoleKey.desc (k : PoleKey C) : (Fin (PoleContent.histDim k.1.1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x j := if h : j.val < PoleContent.histDim k.1.1 then x ⟨j.val, h⟩ else 0
  map_add' x y := by funext j; by_cases h : j.val < PoleContent.histDim k.1.1 <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j.val < PoleContent.histDim k.1.1 <;> simp [h]

theorem PoleKey.desc_injective (k : PoleKey C) : Function.Injective (k.desc) := by
  intro x y hxy
  have hle := C.pole.block_count k.1 k.2
  funext i
  have := congrFun hxy ⟨i.val, by omega⟩
  simpa [PoleKey.desc, i.isLt] using this

/-- the polynomials representing the block, for the reading of its histories -/
def HistKey : Type := {Φ : Polynomial ℝ // ∀ a b, blockSym (frameK C.pole.Finv C.an.K) C.pole.A C.pole.B a b =
    ((Φ.eval (C.pole.σ (.inl 0) * a ^ 2 + C.pole.σ (.inl 1) * b ^ 2) : ℝ) : ℂ)}

theorem HistKey.ne_zero (k : HistKey C) : k.1 ≠ 0 := by
  intro h0
  obtain ⟨a, b, hne⟩ := C.pole.block_ne
  exact hne (by rw [k.2 a b, h0]; simp)

theorem HistKey.deg_le (k : HistKey C) : k.1.natDegree ≤ 1 := by
  have h := C.pole.block_count ⟨k.1, k.ne_zero⟩ k.2
  rw [PoleContent.histDim_eq hODE] at h
  simp only at h
  omega

/-- each reading, as a world -/
noncomputable def read : Reading (Cov C) (States K) (BlockKey C) (PoleKey C) (HistKey C) (C.field.E × (C.field.E →L[ℝ] ℝ)) K.Reg → World
  | .block k => blockWorld K.Bearer _ 2 k.desc
  | .poleBlock k => blockWorld K.Bearer _ 2 k.desc
  | .hist k => histWorld K.Bearer k.1 1
  | .order p q => if h : p < Fintype.card (Idx n × Idx n) ∧ q < Fintype.card (Idx n × Idx n) then
      orderWorld K.Bearer (fun k => C.an.K k ⟨p, h.1⟩ ⟨q, h.2⟩) else blockWorld K.Bearer 0 0 0
  | .carrier => carrierWorld K.Bearer (({ G := Relab K.Sec K.emb, Pres := K.C, Dist := K.Dist, chg := K.chg } : Carrier).Aut 0) K.F K.resp K.Reg
  | .source => sourceWorld K.Bearer C.S.law.J
  | .frames => ratioWorld K.Bearer (frameKind C.S.Gf)
  | .scale => numberWorld K.Bearer (fun t (lam μ : {s : ℝ // 0 < s}) => μ.1 = t * lam.1) (isometricNumber C.S.Gf)
  | .continuation => continuationWorld K.Bearer C.field.BR.hist
  | .positions => histPositionWorld K.Bearer C.field.BR.hist
  | .symProg p q b => if h : p < Fintype.card (Idx n × Idx n) ∧ q < Fintype.card (Idx n × Idx n) then
      progressiveWorld K.Bearer (fun k : EuclideanSpace ℝ (Idx n) => if b then (C.an.K k ⟨p, h.1⟩ ⟨q, h.2⟩).re
        else (C.an.K k ⟨p, h.1⟩ ⟨q, h.2⟩).im) else blockWorld K.Bearer 0 0 0
  | .respProg G₀ => progressiveWorld K.Bearer fun G : K.Reg => ‖K.resp G - K.resp G₀‖
  | .contProg k => progressiveWorld K.Bearer fun p : ℝ × ℝ => k.2 (C.field.BR.hist p.1 k.1 p.2)
  | .translations => symmetryWorld K.Bearer (fun (y : slice C.ds) (x : slice C.ds) => (C.pole.real.G, C.ds ⬝ᵥ ((x : Idx n → ℝ) + y))) fun y : slice C.ds => (∀ a b u, C.field.BR.hist a (C.field.T y u) b = C.field.T y (C.field.BR.hist a u b)) ∨
      ∀ a b u, C.field.BR.hist a (C.field.T y u) b = C.field.T y (C.field.BR.hist b u a)
  | .rotation ξ => symmetryWorld K.Bearer (fun Λ : {Λ : Matrix (Idx n) (Idx n) ℝ // Λᵀ * C.pole.real.G * Λ = C.pole.real.G ∧ Λᵀ *ᵥ C.ds = C.ds ∧ Λᵀ *ᵥ ξ.1 = ξ.1} =>
      (Λ.1ᵀ * C.pole.real.G * Λ.1, Λ.1ᵀ *ᵥ C.ds, Λ.1ᵀ *ᵥ ξ.1)) fun Λ =>
      (∀ a b w u w₁ u', IsMode ξ.1 w (C.field.ev u) → IsMode ξ.1 (act Λ.1 w) (C.field.ev u') → IsMode ξ.1 w₁ (C.field.ev (C.field.BR.hist a u b)) →
        IsMode ξ.1 (act Λ.1 w₁) (C.field.ev (C.field.BR.hist a u' b))) ∨
      ∀ a b w u w₁ u', IsMode ξ.1 w (C.field.ev u) → IsMode ξ.1 (act Λ.1 w) (C.field.ev u') → IsMode ξ.1 w₁ (C.field.ev (C.field.BR.hist b u a)) →
        IsMode ξ.1 (act Λ.1 w₁) (C.field.ev (C.field.BR.hist a u' b))
  | .progF => progressiveWorld K.Bearer K.F
  | .relation => relationWorld K.Bearer C.field.BR.hist
  | .realRet => returnedImWorld K.Bearer C.pole.real.G C.ds (fun u => C.field.ev u) C.field.BR.hist
  | .form ξ => recordedFormWorld K.model.Bearer (fun v w : polT C.pole.real.G⁻¹ C.ds ξ.1 => symB C.pole.real C.ds v w) fun a b w => (C.field.retBlock ξ.1 ξ.2).H.Ret a b w
  | .contents ω => FieldFock.stateWorld K.Bearer ω.1.1.2 ω.1.2.φ (Fintype.equivFin (Fin 2))
  | .returned ω => returnedStateWorld K.Bearer ω.1.1.1 ω.1.2.φ

/-- the one world of the chain -/
noncomputable def world : World := World.bundle K.Bearer (read C)

theorem bearer : ∃ b : K.Bearer, ∀ a, a = b := (World.singleSubstrate_iff.1 K.single).1

/-- **it satisfies the postulate** -/
theorem single : (world C).SingleSubstrate := by
  have hB := bearer (K := K)
  refine World.bundle_single _ hB fun k => ?_
  cases k with
  | order p q =>
    simp only [read]
    split_ifs with h
    · exact World.singleSubstrate_iff.2 ⟨hB, C.an.K_order _ _⟩
    · exact World.singleSubstrate_iff.2 ⟨hB, fun i => Fin.elim0 i⟩
  | hist k =>
    exact World.singleSubstrate_iff.2 ⟨hB, fun s x y hd =>
      hist_determined_of_deg_le_one (HistKey.ne_zero C k) (HistKey.deg_le C k) s x y hd⟩
  | poleBlock k =>
    refine World.singleSubstrate_iff.2 ⟨hB, fun i x y hd => ?_⟩
    have hxy : x = y := PoleKey.desc_injective C k hd
    rw [hxy]
  | block k =>
    refine World.singleSubstrate_iff.2 ⟨hB, fun i x y hd => ?_⟩
    have hxy : x = y := (LinearEquiv.funCongrLeft ℝ ℝ (finCongr k.count.symm)).injective hd
    rw [hxy]
  | carrier => exact K.single
  | source => exact C.S.law.single
  | frames => exact C.S.single_frames
  | scale => exact C.S.single_scale
  | continuation =>
    refine World.singleSubstrate_iff.2 ⟨hB, fun i x y hd => ?_⟩
    have hd' : C.field.BR.hist x.1 x.2 i.1.1 = C.field.BR.hist y.1 y.2 i.1.1 := hd
    show i.2 (C.field.BR.hist x.1 x.2 i.1.2) = i.2 (C.field.BR.hist y.1 y.2 i.1.2)
    rw [← C.field.BR.junction x.1 i.1.1, ← C.field.BR.junction y.1 i.1.1, hd']
  | positions => exact C.field.BR.single
  | symProg p q b =>
    by_cases h : p < Fintype.card (Idx n × Idx n) ∧ q < Fintype.card (Idx n × Idx n)
    · simp only [read, dif_pos h]
      refine progressive_single hB ?_
      have hK := (continuous_apply (⟨q, h.2⟩ : Fin _)).comp ((continuous_apply (⟨p, h.1⟩ : Fin _)).comp C.an.K_cont)
      cases b
      · exact Complex.continuous_im.comp hK
      · exact Complex.continuous_re.comp hK
    · simp only [read, dif_neg h]
      exact World.singleSubstrate_iff.2 ⟨hB, fun i => Fin.elim0 i⟩
  | respProg G₀ => exact progressive_single_resp hB K.resp_cont G₀
  | contProg k => exact progressive_single hB (C.field.BR.cont k.1 k.2)
  | translations => exact symmetry_single hB C.field.nat_T
  | rotation ξ => exact symmetry_single hB fun Λ => C.field.nat_rot ξ.1 ξ.2 Λ.1 Λ.2.1 Λ.2.2.1 Λ.2.2.2
  | form ξ => exact C.clause.form ξ.1 ξ.2
  | progF => exact progressive_single hB K.F_cont
  | relation =>
    refine World.singleSubstrate_iff.2 ⟨hB, fun i x y _ => ?_⟩
    obtain ⟨⟨a, b⟩, ⟨u, v, c⟩, g⟩ := i
    have e1 : C.field.BR.hist a (c • u + v) b = C.field.BR.hist a (c • u) b + C.field.BR.hist a v b :=
      (C.field.BR.linA a b).map_add _ _
    have e2 : C.field.BR.hist a (c • u) b = c • C.field.BR.hist a u b := (C.field.BR.linA a b).map_smul _ _
    have h0 : ∀ r : Bool, (relationWorld K.Bearer C.field.BR.hist).O ⟨⟨a, b⟩, ⟨u, v, c⟩, g⟩ r =
        g (c • C.field.BR.hist a u b + C.field.BR.hist a v b) := fun r => by
      cases r
      · rfl
      · simp only [relationWorld, if_true]; rw [e1, e2]
    exact (h0 x).trans (h0 y).symm
  | realRet =>
    refine World.singleSubstrate_iff.2 ⟨hB, fun i x y _ => ?_⟩
    obtain ⟨⟨u, ξ, w, hξ, hu⟩, ⟨a, b⟩, p⟩ := i
    have h0 : ∀ r : Bool, (returnedImWorld K.Bearer C.pole.real.G C.ds (fun u => C.field.ev u) C.field.BR.hist).O
        (⟨u, ξ, w, hξ, hu⟩, ⟨a, b⟩, p) r = 0 := fun r => by
      cases r
      · simp only [returnedImWorld, Bool.false_eq_true, if_false]; rw [show C.field.ev u 0 p = _ from hu 0 p]; simp [chr]
      · simp only [returnedImWorld, if_true]; exact C.field.real ξ hξ w u hu a b p
    exact (h0 x).trans (h0 y).symm
  | contents ω => exact ω.1.2.single
  | returned ω =>
    have h := vacuum_returned (ħ := ω.1.1.2) (B := ω.1.1.1) hB
    rw [← ω.2] at h
    exact h

/-- the carrier of the chain, read in its world -/
noncomputable def rawK : RawCarrier (world C) n where
  C := K.C
  Sec := K.Sec
  emb := K.emb
  Dist := K.Dist
  chg := K.chg
  V := K.V
  F := K.F
  progRead := World.bundlePart (read C) .progF (Equiv.refl _)
  F_null := K.F_null
  F_ne := K.F_ne
  F_grade := K.F_grade
  resp := K.resp
  Reg := K.Reg
  Reg_open := K.Reg_open
  Reg_cone := K.Reg_cone
  zero_not_reg := K.zero_not_reg
  respRead := fun G₀ => World.bundlePart (read C) (.respProg G₀) (Equiv.refl _)
  part := World.bundlePart (read C) .carrier (Equiv.refl _)

theorem rawK_carrier : (rawK C).carrier (single C) = K := rfl

/-- **every chain is a chain over one world** -/
noncomputable def one : OneChain (world C) (single C) hODE hI hCN hGF hCF (rawK C) where
  S := { Gbar := C.S.Gbar, E' := C.S.E', resp_diff := C.S.resp_diff, J := C.S.law.J, law := C.S.law.law, Gbar_reg := C.S.Gbar_reg, Gf := C.S.Gf
         Gf_smooth := C.S.Gf_smooth, Gf_symm := C.S.Gf_symm, Gf_det := C.S.Gf_det, sec := C.S.sec, sections := C.S.sections, stable := C.S.stable
         cont := C.S.cont, smooth := C.S.smooth
         source := World.bundlePart (read C) .source (Equiv.refl _)
         frames := World.bundlePart (read C) .frames (Equiv.refl _)
         scale := World.bundlePart (read C) .scale (Equiv.refl _) }
  comparison := C.comparison
  an := ⟨C.an.K, C.an.K_symbol_of_trans⟩
  orders := fun p q => by
    have h : p.val < Fintype.card (Idx n × Idx n) ∧ q.val < Fintype.card (Idx n × Idx n) := ⟨p.isLt, q.isLt⟩
    have e : read C (.order p.val q.val) = orderWorld K.Bearer (fun k => C.an.K k p q) := by
      simp only [read, dif_pos h]
    have eB : (read C (.order p.val q.val)).B = K.Bearer := by rw [e]; rfl
    exact e ▸ World.bundlePart (read C) (.order p.val q.val) (Equiv.cast eB)
  symRead := fun p q b => by
    have e : read C (.symProg p.val q.val b) = progressiveWorld K.Bearer
        (fun k => if b then (C.an.K k p q).re else (C.an.K k p q).im) := by
      simp only [read, dif_pos (And.intro p.isLt q.isLt)]
    have eB : (read C (.symProg p.val q.val b)).B = K.Bearer := by rw [e]; rfl
    exact e ▸ World.bundlePart (read C) (.symProg p.val q.val b) (Equiv.cast eB)
  pole := ⟨C.pole.F, C.pole.Finv, C.pole.F_inv, C.pole.σ, C.pole.σ_sign, C.pole.frame, C.pole.A, C.pole.B,
    C.pole.hAB, C.pole.σ_AB⟩
  histRead := fun Φ h => ⟨1, World.bundlePart (read C) (.hist ⟨Φ, h⟩) (Equiv.refl _)⟩
  poleRead := fun Φ h => ⟨_, World.bundlePart (read C) (.poleBlock ⟨Φ, h⟩) (Equiv.refl _)⟩
  ds := C.ds
  ds_nc := C.ds_nc
  field := { E := C.field.E, ev := C.field.ev, ev_inj := C.field.ev_inj, T := C.field.T, ev_T := C.field.ev_T, mode := C.field.mode, tt := C.field.tt
             hist := C.field.BR.hist, start := C.field.BR.start, linC := C.field.linC
             contRead := fun u ℓ => World.bundlePart (read C) (.contProg (u, ℓ)) (Equiv.refl _)
             relRead := World.bundlePart (read C) .relation (Equiv.refl _)
             junction := World.bundlePart (read C) .continuation (Equiv.refl _)
             positions := World.bundlePart (read C) .positions (Equiv.refl _)
             translations := World.bundlePart (read C) .translations (Equiv.refl _)
             rotations := fun ξ hξ => World.bundlePart (read C) (.rotation ⟨ξ, hξ⟩) (Equiv.refl _)
             realRead := World.bundlePart (read C) .realRet (Equiv.refl _) }
  changes := C.changes
  clause := { form := fun ξ hξ => World.bundlePart (read C) (.form ⟨ξ, hξ⟩) (Equiv.refl _), hist := fun ξ hξ t ht => additive_hist (C.clause.hist ξ hξ) ht }
  blocks := fun h ξ hξ f A B hAB N hN E hE => ⟨_, World.bundlePart (read C) (.block ⟨h, ξ, hξ, f, A, B, hAB, N, hN, E, hE⟩) (Equiv.refl _)⟩

/-- every represented vacuum is a state of the same world -/
noncomputable def state {B : Matrix (Fin 2) (Fin 2) ℝ} {ħ : ℝ} (ω : FieldFock.FieldState K.model B ħ) (hω : ω.φ = FieldFock.gaussFn 1 ħ) :
    RawState (world C) B ħ where
  φ := ω.φ
  state := ω.state
  contents := World.bundlePart (read C) (.contents ⟨⟨(B, ħ), ω⟩, hω⟩) (Equiv.refl _)
  returned := World.bundlePart (read C) (.returned ⟨⟨(B, ħ), ω⟩, hω⟩) (Equiv.refl _)

end OneWorld

/-- **There is a world that satisfies the postulate and a complete chain over it, with a nonzero response.** -/
theorem one_chain_nonempty (hODE : Cited.ConstantCoefficientDimension) (hCN : Cited.CurvatureNatural)
    (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : QEG.PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) :
    ∃ (W : World) (hW : W.SingleSubstrate) (K : RawCarrier W 2), K.resp ≠ 0 ∧ Nonempty (OneChain W hW hODE inertia_open hCN hGF hCF K) := by
  obtain ⟨C⟩ := EH.chain_nonempty inertia_open hCN hGF hCF hODE hFFT hU
  exact ⟨OneWorld.world C, OneWorld.single C, OneWorld.rawK C, EH.resp_ne hU C, ⟨OneWorld.one C⟩⟩

end QEG.PaperI
