module

public import QEG.Unification.Chain.ExampleMetric
public import QEG.Unification.Chain.Master
public import QEG.PaperI.OnePostulateWitness

/-!
# The hypotheses of `gravity_electromagnetism` can be fulfilled together

`World.join`: the world with the readings of two worlds on one bearer. `OneChain.join`: a chain of Paper I in `W` is a chain in the joined world.
`example_exists`: with the cited theorems there is one world that satisfies the postulate, a chain of Paper I over it, and, for every numbering of the coordinates, a joint response of
its carrier that reads the phase. The theorem is not vacuous.
-/

@[expose] public section

namespace QEG.PaperI

open QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann Density FieldBlock

/-- a part of a part is a part -/
def World.Part.trans {A B C : World} (P : A.Part B) (Q : B.Part C) : A.Part C where
  b := P.b.trans Q.b
  i j := Q.i (P.i j)
  x j p := Q.x _ (P.x j p)
  d j p q h := Q.d _ _ _ (P.d j p q h)
  o j p := (Q.o _ _).trans (P.o j p)

/-- the readings of two worlds, on the bearers of the first -/
def World.join (W E : World) : World where
  B := W.B
  ι := W.ι ⊕ E.ι
  X := Sum.elim W.X E.X
  D := Sum.elim W.D E.D
  desc := fun | .inl i => W.desc i | .inr i => E.desc i
  O := fun | .inl i => W.O i | .inr i => E.O i

theorem World.join_single {W E : World} (hW : W.SingleSubstrate) (hE : E.SingleSubstrate) : (W.join E).SingleSubstrate :=
  World.singleSubstrate_iff.2 ⟨(World.singleSubstrate_iff.1 hW).1, fun
    | .inl i => (World.singleSubstrate_iff.1 hW).2 i
    | .inr i => (World.singleSubstrate_iff.1 hE).2 i⟩

/-- the first world is a part -/
def World.joinL (W E : World) : W.Part (W.join E) where
  b := Equiv.refl _
  i := Sum.inl
  x _ p := p
  d _ _ _ h := h
  o _ _ := rfl

/-- the second world is a part -/
def World.joinR (W E : World) (e : E.B ≃ W.B) : E.Part (W.join E) where
  b := e
  i := Sum.inr
  x _ p := p
  d _ _ _ h := h
  o _ _ := rfl

variable {n : ℕ} {W : World} (E : World)

/-- the carrier in the joined world -/
noncomputable def RawCarrier.join (K : RawCarrier W n) : RawCarrier (W.join E) n :=
  { C := K.C, Sec := K.Sec, emb := K.emb, Dist := K.Dist, chg := K.chg, V := K.V, F := K.F, progRead := K.progRead.trans (W.joinL E), F_null := K.F_null, F_ne := K.F_ne, F_grade := K.F_grade
    resp := K.resp, Reg := K.Reg, Reg_open := K.Reg_open, Reg_cone := K.Reg_cone, zero_not_reg := K.zero_not_reg, resp_cont := K.resp_cont, part := K.part.trans (W.joinL E) }

variable {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen} {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates}
  {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n}

attribute [local instance] RawReturn.ng RawReturn.ns

/-- **A chain in `W` is a chain in the joined world.** -/
noncomputable def OneChain.join (C : OneChain W hW hODE hI hCN hGF hCF K) (hE : E.SingleSubstrate) :
    OneChain (W.join E) (World.join_single hW hE) hODE hI hCN hGF hCF (K.join E) where
  S := { Gbar := C.S.Gbar, E' := C.S.E', resp_diff := C.S.resp_diff, J := C.S.J, law := C.S.law, Gbar_reg := C.S.Gbar_reg, Gf := C.S.Gf
         Gf_smooth := C.S.Gf_smooth, Gf_symm := C.S.Gf_symm, Gf_det := C.S.Gf_det, sec := C.S.sec, sections := C.S.sections, stable := C.S.stable
         cont := C.S.cont, smooth := C.S.smooth
         source := C.S.source.trans (W.joinL E)
         frames := C.S.frames.trans (W.joinL E)
         scale := C.S.scale.trans (W.joinL E) }
  comparison := C.comparison
  an := ⟨C.an.K, C.an.K_symbol_of_trans, C.an.K_cont⟩
  orders := fun p q => (C.orders p q).trans (W.joinL E)
  pole := ⟨C.pole.F, C.pole.Finv, C.pole.F_inv, C.pole.σ, C.pole.σ_sign, C.pole.frame, C.pole.A, C.pole.B, C.pole.hAB, C.pole.σ_AB⟩
  poleRead := fun Φ h => ⟨(C.poleRead Φ h).1, (C.poleRead Φ h).2.trans (W.joinL E)⟩
  histRead := fun Φ h => ⟨(C.histRead Φ h).1, (C.histRead Φ h).2.trans (W.joinL E)⟩
  ds := C.ds
  ds_nc := C.ds_nc
  field := { E := C.field.E, ev := C.field.ev, ev_inj := C.field.ev_inj, T := C.field.T, ev_T := C.field.ev_T, mode := C.field.mode, tt := C.field.tt
             hist := C.field.hist, start := C.field.start, linC := C.field.linC
             contRead := fun u ℓ => (C.field.contRead u ℓ).trans (W.joinL E)
             relRead := C.field.relRead.trans (W.joinL E)
             junction := C.field.junction.trans (W.joinL E)
             positions := C.field.positions.trans (W.joinL E)
             translations := C.field.translations.trans (W.joinL E)
             rotations := fun ξ hξ => (C.field.rotations ξ hξ).trans (W.joinL E)
             realRead := C.field.realRead.trans (W.joinL E) }
  changes := C.changes
  clause := { form := fun ξ hξ => (C.clause.form ξ hξ).trans (W.joinL E), hist := C.clause.hist }
  blocks := fun h ξ hξ f A B hAB N hN E' hE' => ⟨(C.blocks h ξ hξ f A B hAB N hN E' hE').1, (C.blocks h ξ hξ f A B hAB N hN E' hE').2.trans (W.joinL E)⟩

end QEG.PaperI

namespace QEG.Unification.Chain.Example

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.EH

/-- **The hypotheses of the theorem can be fulfilled together.** -/
theorem example_exists (hODE : PaperI.Cited.ConstantCoefficientDimension) (hCN : PaperI.Cited.CurvatureNatural) (hGF : PaperI.Cited.GlobalFlatCoordinates)
    (hCF : Hann.Cited.CompactFlow) (hH : PaperI.Cited.HoelderLine) (hO : PaperI.Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hSF : PaperI.Cited.SchurFrobenius)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) :
    ∃ (W : World) (hW : W.SingleSubstrate) (K : RawCarrier W 2) (C : OneChain W hW hODE inertia_open hCN hGF hCF K),
      ∀ e : Idx 2 ≃ Fin 4, ∃ J : JointCarrier W C.prim.toFlatRealization e, PhaseRead J := by
  obtain ⟨C, hC⟩ := chain_exists inertia_open hCN hGF hCF hODE hFFT hU
  let W := (OneWorld.world C).join (jointWorld Unit L₀)
  let C' := (OneWorld.one C).join (jointWorld Unit L₀) world_single
  refine ⟨W, _, _, C', fun e => ?_⟩
  have hmet : ∀ H : (Fin 4 → ℝ) → M4, (∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => H x i j) → HasCompactSupport H → (∀ x, (H x)ᵀ = H x) →
      secVar (fun t => jointAction L₀ (fun x => flatG C'.prim.toFlatRealization e + t • H x) 0) = C'.prim.toFlatRealization.D (chF e H) (chF e H) := by
    intro H h1 h2 h3
    have h := metric_ex inertia_open hCN hGF hCF e H h1 h2 h3
    unfold Fl at h
    rw [← hC] at h
    exact h
  let J : JointCarrier W C'.prim.toFlatRealization e :=
    { N := 0, dens := fun _ => L₀, read := fun _ => World.joinR _ _ (Equiv.refl Unit), regular := fun _ g _ => L₀_regular g, bG := (), bA := (), metric := hmet }
  refine ⟨J, ?_⟩
  obtain ⟨s, hs, hflat⟩ := exists_sheet (historyOf C' hH hO) hSF hFFT hU e
  exact read_ex (by rcases hs with h | h <;> rw [h] <;> norm_num) hflat

end QEG.Unification.Chain.Example
