module

public import QEG.Unification.Chain.ExampleMetric
public import QEG.Unification.Chain.Master
public import QEG.Unification.Chain.PhaseExample
public import QEG.PaperI.OnePostulateWitness

/-!
# The hypotheses of `gravity_electromagnetism` can be fulfilled together

`World.join`: the world with the readings of two worlds on one bearer. `OneChain.join`: a chain of Paper I in `W` is a chain in the joined world.
`example_exists`: with the cited theorems there is one world that satisfies the postulate, a chain of Paper I over it, a phase carrier, a homogeneous cell and, for every numbering of the coordinates, a joint
response of its carrier with its two static blocks; and, for one `ħ > 0`, a Maxwell chart of the phase line. The theorem is not vacuous.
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
    resp := K.resp, Reg := K.Reg, Reg_open := K.Reg_open, Reg_cone := K.Reg_cone, zero_not_reg := K.zero_not_reg, respRead := fun G₀ => (K.respRead G₀).trans (W.joinL E), part := K.part.trans (W.joinL E) }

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
  an := ⟨C.an.K, C.an.K_symbol_of_trans⟩
  orders := fun p q => (C.orders p q).trans (W.joinL E)
  symRead := fun p q b => (C.symRead p q b).trans (W.joinL E)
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

open MeasureTheory Matrix QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.EH

section
variable {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel} (R : PrimitiveRealization hODE M 2) (ds k : Idx 2 → ℝ) (z : ℝ)

/-- the square of the unit of the phase in the example is `8` -/
noncomputable def ell₀ : ℝ := Real.sqrt 8

/-- the source of a datum of the example: stiffness times datum -/
noncomputable def ratioEx (e : Idx 2 ≃ Fin 4) (v : StaticData R.G⁻¹ ds k) : ℝ :=
  Sum.elim (fun H => strainStiff R k H.1 H.1 / strainCmp (spaceM R.G⁻¹ ds) k H.1)
    (fun a => phaseStiff (L₀ z) (flatG R.toFlatRealization e) (fun i => k (e.symm i)) (fun i => a.1 (e.symm i)) (fun i => a.1 (e.symm i)) / phaseCmp (spaceM R.G⁻¹ ds) k (ell₀ • a.1)) v

/-- the readings of the example -/
inductive Key
  | joint
  | order (g : M4)
  | prepT | prepA
  | factor (e : Idx 2 ≃ Fin 4)
  | phase (k : PhaseKey)

/-- the reading of each key -/
noncomputable def keyRead : Key → World
  | .joint => jointWorld Unit (L₀ z)
  | .order g => orderWorld Unit (remainder fun j : Jets 0 => L₀ z ⟨g, 0, 0, j⟩)
  | .prepT => preparedWorld Unit (fun (p : Idx 2 × Idx 2) (v : StrainBlock R.G⁻¹ ds k) => v.1 p.1 p.2) id
  | .prepA => preparedWorld Unit (fun (i : Idx 2) (v : PhaseBlock R.G⁻¹ ds k) => v.1 i) id
  | .factor e => factorWorld Unit (ratioEx R ds k z e)
  | .phase k => phaseRead Unit k

theorem unit_bearer : ∃ b : Unit, ∀ a, a = b := ⟨(), fun _ => rfl⟩

theorem keyRead_single (h : ∀ e v w, ratioEx R ds k z e v = ratioEx R ds k z e w) (q : Key) : (keyRead R ds k z q).SingleSubstrate := by
  cases q with
  | joint => exact world_single z
  | order g => exact order_single z g
  | prepT => exact World.singleSubstrate_iff.2 ⟨unit_bearer, fun i (x y : Bool) _ => by cases x <;> cases y <;> rfl⟩
  | prepA => exact World.singleSubstrate_iff.2 ⟨unit_bearer, fun i (x y : Bool) _ => by cases x <;> cases y <;> rfl⟩
  | factor e => exact factor_single unit_bearer (h e)
  | phase k => exact read_single unit_bearer k

theorem keyRead_bearer (q : Key) : (keyRead R ds k z q).B = Unit := by cases q with
  | phase k => cases k <;> rfl
  | _ => rfl

end

/-- **The hypotheses of the theorem can be fulfilled together.** -/
theorem example_exists (hODE : PaperI.Cited.ConstantCoefficientDimension) (hCN : PaperI.Cited.CurvatureNatural) (hGF : PaperI.Cited.GlobalFlatCoordinates)
    (hCF : Hann.Cited.CompactFlow) (hH : PaperI.Cited.HoelderLine) (hO : PaperI.Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hSF : PaperI.Cited.SchurFrobenius)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) :
    ∃ (W : World) (hW : W.SingleSubstrate) (K : RawCarrier W 2) (C : OneChain W hW hODE inertia_open hCN hGF hCF K) (A : PhaseCarrier W) (_ : StaticCell W),
      ∀ e : Idx 2 ≃ Fin 4, ∃ (J : JointCarrier W C.prim.toFlatRealization e) (_ : StaticPorts W C.prim e J.𝓛 C.ds),
        ∀ z < 0, ∃ ħ > 0, Nonempty (MaxwellChart W A (-4 * z) ħ) := by
  obtain ⟨C, hC⟩ := chain_exists inertia_open hCN hGF hCF hODE hFFT hU
  let C₁ := OneWorld.one C
  let H := historyOf C₁ hH hO
  let R := C₁.prim
  obtain ⟨k, hk1, hk2⟩ := C₁.exists_ξ₀
  have hk0 : k ≠ 0 := by rintro rfl; exact hk2 (by simp)
  -- the coefficient of the phase has the sign of the history direction
  let z₀ : ℝ := SignType.sign (k2 R.G⁻¹ C₁.ds)
  have hmet : ∀ (e : Idx 2 ≃ Fin 4) (H : (Fin 4 → ℝ) → M4), (∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => H x i j) → HasCompactSupport H → (∀ x, (H x)ᵀ = H x) →
      secVar (fun t => jointAction (L₀ z₀) (fun x => flatG R.toFlatRealization e + t • H x) 0) = R.toFlatRealization.D (chF e H) (chF e H) := by
    intro e H h1 h2 h3
    have h := metric_ex inertia_open hCN hGF hCF z₀ e H h1 h2 h3
    unfold Fl at h
    rw [← hC] at h
    exact h
  -- the ratios of the static blocks are one number
  have hratio : ∀ e v w, ratioEx R C₁.ds k z₀ e v = ratioEx R C₁.ds k z₀ e w := by
    intro e
    let w₁ : Option M4 → World := fun o => keyRead R C₁.ds k z₀ (o.elim .joint .order)
    have h₁ : ∀ o, (w₁ o).SingleSubstrate := fun o => by
      rcases o with _ | g
      · exact world_single z₀
      · exact order_single z₀ g
    let W₁ := World.bundle Unit w₁
    have hW₁ : W₁.SingleSubstrate := World.bundle_single w₁ unit_bearer h₁
    let J₁ : JointCarrier W₁ R.toFlatRealization e :=
      { N := 0, dens := fun _ => L₀ z₀, read := fun _ => World.bundlePart w₁ none (Equiv.refl Unit), order := fun _ g _ => World.bundlePart w₁ (some g) (Equiv.refl Unit), bG := (), bA := (), metric := hmet e }
    obtain ⟨s, hs, hflat⟩ := exists_sheet H hSF hFFT hU e
    have hsgn : 0 < s * k2 R.G⁻¹ C₁.ds := history_sign H hSF hFFT hU e hs hflat
    have hz : z₀ = s := by
      show ((SignType.sign (k2 R.G⁻¹ C₁.ds) : SignType) : ℝ) = s
      rcases hs with rfl | rfl
      · rw [sign_pos (by linarith)]; simp
      · rw [sign_neg (by linarith)]; simp
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    obtain ⟨hT, hA⟩ := block_stiffness hW₁ H e J₁ hSF hFFT hU hs hflat (selected_ex z₀ hs2) k
    have h8 : ell₀ ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have key : ∀ v, ratioEx R C₁.ds k z₀ e v = 2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-s * 1) := by
      rintro (⟨h, h1, h2⟩ | ⟨a, h1, h2⟩)
      · have := hT h h1
        show strainStiff R k h h / strainCmp (spaceM R.G⁻¹ C₁.ds) k h = _
        rw [div_eq_iff h2]; exact this
      · have := hA a h1
        have e1 : phaseCmp (spaceM R.G⁻¹ C₁.ds) k (ell₀ • a) = 8 * phaseCmp (spaceM R.G⁻¹ C₁.ds) k a := by
          rw [← h8]; unfold phaseCmp k2; rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
        show phaseStiff (L₀ z₀) (flatG R.toFlatRealization e) (fun i => k (e.symm i)) (fun i => a (e.symm i)) (fun i => a (e.symm i)) / phaseCmp (spaceM R.G⁻¹ C₁.ds) k (ell₀ • a) = _
        rw [e1, div_eq_iff (mul_ne_zero (by norm_num) h2)]
        refine this.trans ?_
        rw [hz]
        show 4 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-4 * s) * phaseCmp (spaceM R.G⁻¹ C₁.ds) k a = _
        ring
    exact fun v w => (key v).trans (key w).symm
  -- the world
  let E := World.bundle Unit (keyRead R C₁.ds k z₀)
  have hE : E.SingleSubstrate := World.bundle_single _ unit_bearer (keyRead_single R C₁.ds k z₀ hratio)
  let W := (OneWorld.world C).join E
  have hW : W.SingleSubstrate := World.join_single (OneWorld.single C) hE
  let C' := C₁.join E hE
  let part : ∀ q (h : (keyRead R C₁.ds k z₀ q).B = Unit), (keyRead R C₁.ds k z₀ q).Part W := fun q h => (World.bundlePart (keyRead R C₁.ds k z₀) q (Equiv.cast h)).trans (World.joinR _ _ (Equiv.refl Unit))
  have pp : ∀ q, Nonempty ((phaseRead W.B q).Part W) := fun q => ⟨part (.phase q) (keyRead_bearer R C₁.ds k z₀ (.phase q))⟩
  let P : ∀ q, (phaseRead W.B q).Part W := fun q => (pp q).some
  let A : PhaseCarrier W := phaseEx P hW
  refine ⟨W, hW, _, C', A, staticEx P, fun e => ?_⟩
  let J : JointCarrier W C'.prim.toFlatRealization e :=
    { N := 0, dens := fun _ => L₀ z₀, read := fun _ => part .joint rfl, order := fun _ g _ => part (.order g) rfl, bG := (), bA := (), metric := hmet e }
  let S : StaticPorts W C'.prim e J.𝓛 C'.ds :=
    { k := k, k_static := hk1, k_ne := hk0, ell := ell₀, ell_ne := by unfold ell₀; positivity
      srcT := fun v w => strainStiff R k v w
      srcA := fun v w => phaseStiff (L₀ z₀) (flatG R.toFlatRealization e) (fun i => k (e.symm i)) (fun i => v (e.symm i)) (fun i => w (e.symm i))
      stateT := id, stateA := id, equilT := fun _ _ => rfl, equilA := fun _ _ => rfl
      readT := part .prepT rfl, readA := part .prepA rfl, factor := part (.factor e) rfl }
  refine ⟨J, S, fun z hz => ?_⟩
  have hA := (A.return_window hW).2.2
  have hπ := Real.pi_pos
  refine ⟨-(16 * Real.pi * z) * A.returned, mul_pos (by nlinarith) hA, ?_⟩
  set ħ := -(16 * Real.pi * z) * A.returned with hħ
  have hz0 := (A.z_bounds hW).1
  have hh : ħ ≠ 0 := (mul_pos (by nlinarith) hA).ne'
  have h1 : 4 * Real.pi * (-4 * z) / ħ = 1 / A.returned := by
    rw [hħ]; have := hz.ne; field_simp; ring
  have h2 : 4 * Real.pi * (ħ / (4 * Real.pi * A.z)) / ħ = 1 / A.z := by field_simp
  exact ⟨{ V := RetSp, Q := A.block, reduced := fun a => by rw [h1]; exact A.block_least hW a, s := 1, toRet := fun _ => Equiv.refl _, chart := fun a q => by rw [one_mul]; rfl
           Z₀ := ħ / (4 * Real.pi * A.z), chart₀ := fun a => by rw [h2, one_mul]
           onePass := by rw [h2]; exact P (.line (1 / A.z)) }⟩

end QEG.Unification.Chain.Example
