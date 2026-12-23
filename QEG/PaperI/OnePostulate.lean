module

public import QEG.PaperI.PaperIChain
public import QEG.PaperI.ChainExample
public import QEG.PaperI.InternalReturn
public import QEG.PaperI.HistoryReading
public import QEG.PaperI.CovectorChoice
public import QEG.PaperI.RealReturn
public import QEG.PaperI.FrameChoice
public import QEG.PaperI.ProgressiveChange
public import QEG.PaperI.ReturnDatum
public import QEG.PaperI.HistoryClause
public import QEG.PaperI.InertiaTheorem

/-!
# Paper I on one postulate

There is one world `W`, and the postulate is stated once, for it: `W.SingleSubstrate`. The quantities that the text reads along the chain are parts of that world (`World.Part`):
the comparison and the response of the carrier, the source covector, the frames and the scale of the section, the continuation of a history at a junction, its positions, the
return under the automorphisms of the stage, the recorded inertia form, the contents of a represented state and its value after a return. The instance of the postulate for each
reading is then a theorem (`Part.single`): `RawCarrier.carrier`, `RawSection.toSection`, `RawReturn.toReturn`, `RawClause.toClause`, `RawState.toState`, `OneChain.toChain`.

**What a `Part` contains.** Being a part of a world that satisfies the postulate is equivalent to satisfying the postulate for that reading (`World.part_iff`). So the change
is one statement of the postulate, not fewer premises: the premises are the descriptions, that is, which data are recorded with each quantity. They are
* the datum recorded at the junction (`continuationWorld`, l. 603-627), the stage data `(G, ds, ξ)` (`symmetryWorld`, l. 683-686), the generator and the metric of the block
  (`returnedStateWorld`, l. 4516-4521);
* the stage data of the carrier (`carrierWorld`), the comparison values of a frame (`frameKind`) and the scale of increments (`numberWorld`);
* no recorded datum: a source (`sourceWorld`), a position (`positionWorld`, l. 629-634), a form delivered in place of the recorded one (`recordedFormWorld`, l. 686-689), a returned datum of a mode delivered in place of its real recorded datum (`returnedImWorld`, l. 463-467, 3008-3010), a relation not carried with what it relates (`relationWorld`, l. 465-466, 600-603), a jump of the comparison (`progressiveWorld`, l. 452-453, 1015-1020), additional
  content of a state (`stateWorld`, l. 4534-4540).

**Premises that are not readings.** The grade `F_grade`, which is the definition of the primitive comparison (l. 1234); `comparison`; `law`; regularity of the response (`resp_diff`) and of the section (`Gf_smooth`), items of Definition l. 987-1012
(the continuity of the comparison, of the response and of the histories is derived, `progressiveWorld`); `an` (the symbol, item of Definition R_resp; its continuity and polynomiality are derived); `pole`, a choice of sign frame whose existence is a theorem (`OneChain.exists_frame`, from `OneChain.two_le`); `mode`, `tt` (definition of the chart, l. 2990-2993; Theorem l. 2916 is `TT.tt_quotient`); `start` (definition of the history map, l. 620-622, 667-668), `linC` (complexified return, l. 3014-3023); the orbit clause `RawClause.hist` (the orbits are histories in every additive coordinate up to its unit, l. 2649-2650, 2664-2666); `WeylState`.

**Supposition of the statements.** `changes`: the substrate changes along a history (Paper I, after Principle «Single
substrate»). It gives `n ≥ 2` (Lemma «The primitive block is nonzero», `OneChain.two_le`), through `tt`.

`internal_return_of_world` and `adjoined_copy` use the same postulate but are not steps of `OneChain`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral Block Density Hist Heisenberg
open scoped Matrix.Norms.Operator MatrixOrder

/-! ### parts of a world -/

/-- **A part of the world**: quantities of `W'` that are quantities of `W`, with presentations that have one description in `W` when they have one in `W'`. -/
structure World.Part (W' W : World) where
  b : W'.B ≃ W.B
  i : W'.ι → W.ι
  x : ∀ j, W'.X j → W.X (i j)
  d : ∀ j p q, W'.desc j p = W'.desc j q → W.desc (i j) (x j p) = W.desc (i j) (x j q)
  o : ∀ j p, W.O (i j) (x j p) = W'.O j p

/-- **The postulate of the world gives that of each part.** -/
theorem World.Part.single {W' W : World} (P : W'.Part W) (hW : W.SingleSubstrate) : W'.SingleSubstrate := by
  obtain ⟨⟨b, hb⟩, h⟩ := World.singleSubstrate_iff.1 hW
  refine World.singleSubstrate_iff.2 ⟨⟨P.b.symm b, fun a => by rw [Equiv.eq_symm_apply]; exact hb _⟩, fun j p q hd => ?_⟩
  rw [← P.o, ← P.o]
  exact h _ _ _ (P.d j p q hd)

/-- **A `Part` is the postulate of that reading**: a world with the postulate that has `W'` as a part exists exactly when `W'` satisfies the postulate. -/
theorem World.part_iff (W' : World) : (∃ W : World, W.SingleSubstrate ∧ Nonempty (W'.Part W)) ↔ W'.SingleSubstrate :=
  ⟨fun ⟨_, hW, ⟨P⟩⟩ => P.single hW, fun h => ⟨W', h, ⟨⟨Equiv.refl _, id, fun _ => id, fun _ _ _ => id, fun _ _ => rfl⟩⟩⟩⟩

/-- the world of a family of readings on one bearer type -/
def World.bundle (B : Type) {κ : Type} (w : κ → World) : World where
  B := B
  ι := Σ k, (w k).ι
  X j := (w j.1).X j.2
  D j := (w j.1).D j.2
  desc j := (w j.1).desc j.2
  O j := (w j.1).O j.2

theorem World.bundle_single {B : Type} {κ : Type} (w : κ → World) (hB : ∃ b : B, ∀ a, a = b) (h : ∀ k, (w k).SingleSubstrate) :
    (World.bundle B w).SingleSubstrate :=
  World.singleSubstrate_iff.2 ⟨hB, fun j x y hd => (World.singleSubstrate_iff.1 (h j.1)).2 j.2 x y hd⟩

/-- each member is a part of the bundle -/
def World.bundlePart {B : Type} {κ : Type} (w : κ → World) (k : κ) (e : (w k).B ≃ B) : (w k).Part (World.bundle B w) where
  b := e
  i j := ⟨k, j⟩
  x _ p := p
  d _ _ _ h := h
  o _ _ := rfl

/-! ### the readings that were fields -/

/-- **Histories described by the datum recorded at a point.** A presentation is a history, given by a position and the datum there; its description at `b` is the datum
recorded at `b`, and what is read is the datum at a later point (through the continuous functionals of the block). -/
def continuationWorld (Bearer : Type) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hist : ℝ → E → ℝ → E) : World where
  B := Bearer
  ι := (ℝ × ℝ) × (E →L[ℝ] ℝ)
  X _ := ℝ × E
  D _ := E
  desc i h := hist h.1 h.2 i.1.1
  O i h := i.2 (hist h.1 h.2 i.1.2)

/-- **At a junction the history goes on** (l. 622-627): the history that starts at `b` from the datum recorded there and the given history have one description at `b`,
because the first one takes that value at its own origin; hence they are one history. -/
theorem junction_of {Bearer E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {hist : ℝ → E → ℝ → E} (start : ∀ a w, hist a w a = w)
    (h : (continuationWorld Bearer hist).SingleSubstrate) (a b : ℝ) (w : E) : hist b (hist a w b) = hist a w := by
  funext c
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun f =>
    World.no_uncaused_difference h ((b, c), f) (x := (b, hist a w b)) (y := (a, w)) (start b _)

open Classical in
/-- **A primitive operation seen through the automorphisms of the stage** (clause (b)). The presentations are the automorphisms `g` of the recorded data; the description of `g` is
the recorded data transported by `g`; what is read is whether the operation transported by `g` is the given one. -/
noncomputable def symmetryWorld (Bearer : Type) {S D : Type} (data : S → D) (same : S → Prop) : World where
  B := Bearer
  ι := Unit
  X _ := S
  D _ := D
  desc _ := data
  O _ g := if same g then 1 else 0

/-- **naturality** (l. 683-686). The content is in `data`: these are all the recorded data of the stage. An automorphism that preserves the recorded data preserves the operation -/
theorem symmetry_all {Bearer S D : Type} {data : S → D} {same : S → Prop} (h : (symmetryWorld Bearer data same).SingleSubstrate) {e : S} (he : same e) (g : S)
    (hg : data g = data e) : same g := by
  classical
  by_contra hn
  have := World.no_uncaused_difference h () (x := g) (y := e) hg
  simp [symmetryWorld, he, hn] at this

open Classical in
/-- **A state read through linear automorphisms of the block.** The presentation by an invertible `R` has as description the recorded data of the block transported by `R`: its generator `B`
(hence the symplectic form and `J`) and its metric. What is read is the generating functional. -/
noncomputable def returnedStateWorld (Bearer : Type) {m : Type} [Fintype m] [DecidableEq m] (B : Matrix m m ℝ) (φ : (m → ℝ) → ℂ) : World where
  B := Bearer
  ι := (m → ℝ) × Bool
  X _ := (Matrix m m ℝ)ˣ
  D _ := Matrix m m ℝ × Matrix m m ℝ
  desc _ R := (R.1ᵀ * B * R.1, R.1ᵀ * R.1)
  O i R := if i.2 then (φ (R.1 *ᵥ i.1)).re else (φ (R.1 *ᵥ i.1)).im

theorem exp_isometry {m : Type} [Fintype m] [DecidableEq m] {B : Matrix m m ℝ} (hB : Bᵀ = -B) (t : ℝ) :
    (NormedSpace.exp (t • B))ᵀ * NormedSpace.exp (t • B) = 1 ∧ (NormedSpace.exp (t • B))ᵀ * B * NormedSpace.exp (t • B) = B := by
  have h1 : (t • B)ᵀ = -(t • B) := by rw [transpose_smul, hB, smul_neg]
  have h2 : Commute (-(t • B)) (t • B) := (Commute.refl (t • B)).neg_left
  have h3 : (NormedSpace.exp (t • B))ᵀ * NormedSpace.exp (t • B) = 1 := by
    rw [← Matrix.exp_transpose, h1, ← Matrix.exp_add_of_commute _ _ h2, neg_add_cancel, NormedSpace.exp_zero]
  have h4 : Commute B (NormedSpace.exp (t • B)) := ((Commute.refl B).smul_right t).exp_right
  exact ⟨h3, by rw [mul_assoc, h4.eq, ← mul_assoc, h3, one_mul]⟩

/-- **The returns return the state** (l. 4516-4521): a return preserves the recorded data of the block, so the state read after it has the description of the state itself. -/
theorem state_returned {Bearer m : Type} [Fintype m] [DecidableEq m] {B : Matrix m m ℝ} {φ : (m → ℝ) → ℂ} (h : (returnedStateWorld Bearer B φ).SingleSubstrate) (hB : Bᵀ = -B)
    (t : ℝ) (x : m → ℝ) : φ (NormedSpace.exp (t • B) *ᵥ x) = φ x := by
  obtain ⟨h1, h2⟩ := exp_isometry hB t
  let E : (Matrix m m ℝ)ˣ := ⟨NormedSpace.exp (t • B), (NormedSpace.exp (t • B))ᵀ, mul_eq_one_comm.1 h1, h1⟩
  have hd : ((NormedSpace.exp (t • B))ᵀ * B * NormedSpace.exp (t • B), (NormedSpace.exp (t • B))ᵀ * NormedSpace.exp (t • B))
      = ((1 : Matrix m m ℝ)ᵀ * B * 1, (1 : Matrix m m ℝ)ᵀ * 1) := by rw [h1, h2]; simp
  refine Complex.ext ?_ ?_
  · simpa [returnedStateWorld, E] using World.no_uncaused_difference h (x, true) (x := E) (y := (1 : (Matrix m m ℝ)ˣ)) hd
  · simpa [returnedStateWorld, E] using World.no_uncaused_difference h (x, false) (x := E) (y := (1 : (Matrix m m ℝ)ˣ)) hd

/-- a copy of the polarization space inside the carrier block `Sym²(T*M)`: symmetric values, natural under the transverse rotations -/
def InCarrier (T : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Prop :=
  (∀ H, Datum.IsW H → (T H)ᵀ = T H) ∧ ∀ H, Datum.IsW H → T (Datum.dRot H) = Datum.dRot (T H)

/-- **A copy of the polarization space takes its values in `W_k`** (l. 3027-3031). `copy` is the bearer of the copy, and
`block` is the definition of the carrier block: what the carrier bears lies in its block (clause (a); l. 2990-2993), so
that «a copy not contained in the carrier block is a second bearer of the datum». The postulate excludes the second
bearer (`bearer_unique`), and inside the carrier block `W_k` occurs once (`intertwiner_range`). -/
theorem adjoined_copy {W : World} (hW : W.SingleSubstrate) (carrier copy : W.B)
    (T : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (block : copy = carrier → InCarrier T) (H) (hH : Datum.IsW H) : Datum.IsW (T H) := by
  have h : InCarrier T := block (World.bearer_unique hW _ _)
  exact Datum.intertwiner_range T h.1 h.2 H hH

/-- **The internal return acts by a nontrivial central character** (Theorem l. 4219), from the postulate of a world of which the reading `formWorld` is a part. A separate corollary, not a step of `OneChain`. -/
theorem internal_return_of_world {W : World} (hW : W.SingleSubstrate) {Z H : Type} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ} (hRC : Cited.RealCharacters) (ρ : Rep Ω H)
    (hanti : ∀ x y, Ω y x = -Ω x y) (hΩ : ∃ x y, Ω x y ≠ 0) (hχc : Continuous ρ.χ) (P : (formWorld W.B ρ).Part W) :
    ∃ ħ : ℝ, ħ ≠ 0 ∧ ∀ A, ρ.χ A = Complex.exp (Complex.I * (A / ħ : ℝ)) :=
  internal_return_nontrivial hRC ρ hanti hΩ hχc (P.single hW)

/-! ### the carrier -/
variable {n : ℕ}

/-- **A carrier of the world `W`**: a `ChartCarrier` without its postulate; its comparison and its response are read in `W`. -/
structure RawCarrier (W : World) (n : ℕ) where
  C : Type
  [cg : NormedAddCommGroup C]
  [cs : NormedSpace ℝ C]
  Sec : Submodule ℝ (Fld n)
  emb : Fld n →ₗ[ℝ] C
  Dist : Type
  [da : MulAction (Relab Sec emb) Dist]
  chg : ℕ → Dist
  V : Type
  [ng : NormedAddCommGroup V]
  [ns : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [nt : Nontrivial V]
  F : V → ℝ
  /-- change is progressive: the comparison at an increment and the same comparison composed of the differences that
  reach it are one description (clause (c), l. 452-453, 1015-1020) -/
  progRead : (progressiveWorld W.B F).Part W
  F_null : F 0 = 0
  F_ne : F ≠ 0
  F_grade : ∃ k, GradeLE k F ∧ ∀ k' (F' : V → ℝ), Reversible F' → GradeLE k' F' → F' ≠ 0 → k ≤ k'
  resp : C → C →L[ℝ] ℝ
  Reg : Set C
  Reg_open : IsOpen Reg
  Reg_cone : ∀ t : ℝ, 0 < t → ∀ G ∈ Reg, t • G ∈ Reg
  zero_not_reg : (0 : C) ∉ Reg
  /-- the response is read, at each regular configuration, by its distance to the response there, and change is
  progressive (clause (c), l. 1015-1020: «comparisons and responses are continuous»); the distance is measured in the
  norm of the regular configuration chart (R_resp, l. 1002-1003) -/
  respRead : ∀ G₀ : Reg, (progressiveWorld W.B fun G : Reg => ‖resp G - resp G₀‖).Part W
  part : (carrierWorld W.B (({ G := Relab Sec emb, Pres := C, Dist := Dist, chg := chg } : Carrier).Aut 0) F resp Reg).Part W

attribute [instance] RawCarrier.cg RawCarrier.cs RawCarrier.da RawCarrier.ng RawCarrier.ns RawCarrier.fd RawCarrier.nt

/-- the carrier, with its postulate derived from that of the world -/
noncomputable def RawCarrier.carrier {W : World} (K : RawCarrier W n) (hW : W.SingleSubstrate) : ChartCarrier n where
  C := K.C
  Sec := K.Sec
  emb := K.emb
  Dist := K.Dist
  chg := K.chg
  Bearer := W.B
  V := K.V
  F := K.F
  F_cont := continuous_of_progressive (K.progRead.single hW)
  F_null := K.F_null
  F_ne := K.F_ne
  F_grade := K.F_grade
  resp := K.resp
  Reg := K.Reg
  Reg_open := K.Reg_open
  Reg_cone := K.Reg_cone
  zero_not_reg := K.zero_not_reg
  resp_cont := continuousOn_of_progressive fun G₀ => (K.respRead G₀).single hW
  single := K.part.single hW

/-! ### the section -/

/-- **An unmarked section of the carrier, in the world `W`**: the source covector, the frames and the scale of the section are read in `W`. -/
structure RawSection (W : World) (K : ChartCarrier n) where
  Gbar : K.C
  E' : K.C →L[ℝ] K.C →L[ℝ] ℝ
  resp_diff : HasFDerivAt K.resp E' Gbar
  J : K.model.Cfg →L[ℝ] ℝ
  law : K.model.resp Gbar = -J
  Gbar_reg : Gbar ∈ K.Reg
  Gf : EuclideanSpace ℝ (Idx n) → Matrix (Idx n) (Idx n) ℝ
  Gf_smooth : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => Gf y a b
  Gf_symm : ∀ y, (Gf y)ᵀ = Gf y
  Gf_det : ∀ y, (Gf y).det ≠ 0
  sec : Gbar = K.emb (vecF Gf)
  sections : RegularSections Gf K.Sec
  stable : ∀ φ ψ : EuclideanSpace ℝ (Idx n) → EuclideanSpace ℝ (Idx n), IsDiffeo φ ψ → Admissible Gf φ → ∀ h ∈ K.Sec, pullT φ h ∈ K.Sec ∧ pullT ψ h ∈ K.Sec
  cont : ∀ φ ψ : EuclideanSpace ℝ (Idx n) → EuclideanSpace ℝ (Idx n), IsDiffeo φ ψ → Admissible Gf φ →
    ∃ T : K.C ≃L[ℝ] K.C, ∀ h ∈ K.Sec, T (K.emb h) = K.emb (pullT φ h)
  smooth : SmoothFamilies K.emb
  source : (sourceWorld K.Bearer J).Part W
  frames : (ratioWorld K.Bearer (frameKind Gf)).Part W
  scale : (numberWorld K.Bearer (fun t (lam μ : {s : ℝ // 0 < s}) => μ.1 = t * lam.1) (isometricNumber Gf)).Part W

def RawSection.toSection {W : World} {K : ChartCarrier n} (S : RawSection W K) (hW : W.SingleSubstrate) : ChartSection K where
  Gbar := S.Gbar
  E' := S.E'
  resp_diff := S.resp_diff
  law := ⟨S.J, S.law, S.source.single hW⟩
  Gbar_reg := S.Gbar_reg
  Gf := S.Gf
  Gf_smooth := S.Gf_smooth
  Gf_symm := S.Gf_symm
  Gf_det := S.Gf_det
  sec := S.sec
  sections := S.sections
  stable := S.stable
  cont := S.cont
  smooth := S.smooth
  single_frames := S.frames.single hW
  single_scale := S.scale.single hW

/-! ### the return -/

open FieldBlock in
/-- **A return of the field block, in the world `W`**: a `FieldReturn` in which the junctions, the positions of the history, and the naturality under the automorphisms of
the stage are read in `W`. -/
structure RawReturn (W : World) (G : Matrix (Idx n) (Idx n) ℝ) (ds : Idx n → ℝ) where
  E : Type
  [ng : NormedAddCommGroup E]
  [ns : NormedSpace ℂ E]
  ev : E →ₗ[ℂ] (slice ds → Idx n × Idx n → ℂ)
  ev_inj : Function.Injective ev
  T : slice ds → E → E
  ev_T : ∀ y u x, ev (T y u) x = ev u (x + y)
  /-- definition of the chart: the block left by the primitive pole, the relabelling quotient and the constraints, in TT
  representatives, `W_k = Sym²₀(W_⊥*)` (l. 2990-2993); at `k = ω ds + ξ`, `W_⊥ = span{ds, ξ}^⊥`, so `W_k = W_ξ`. Every
  polarization of the block occurs (`mode`) and only those (`tt`). That this block is the whole on-shell content
  modulo relabellings is Theorem l. 2916 (`TT.tt_quotient`, TTKernel.lean). -/
  mode : ∀ ξ, Transverse G ds ξ → ∀ w ∈ polT G⁻¹ ds ξ, ∃ u, IsMode ξ w (ev u)
  tt : ∀ ξ, Transverse G ds ξ → ∀ (w : TI n) u, IsMode ξ w (ev u) → w ∈ polT G⁻¹ ds ξ
  /-- `hist a u` is the history of the datum that is `u` at `a` -/
  hist : ℝ → E → ℝ → E
  /-- definition of the history map: `q(b) = R_{[a,b]} q(a)` and `R_{[a,a]} = I_W` (l. 620-622, 667-668) -/
  start : ∀ a u, hist a u a = u
  /-- a regular history is a continuous curve: change is progressive along it, read through each continuous functional
  of the block (clause (c), l. 452-453, 1009, 1015-1020) -/
  contRead : ∀ u (ℓ : E →L[ℝ] ℝ), (progressiveWorld W.B fun p : ℝ × ℝ => ℓ (hist p.1 u p.2)).Part W
  /-- the return carries a relation with what it relates (clause (e), l. 465-466; l. 600-603): linearity -/
  relRead : (relationWorld W.B hist).Part W
  /-- the chart is the real chart read on complex amplitudes, `W ⊗ ℝ²` (l. 3014-3023); the return on them is the
  complexified return -/
  linC : ∀ a b (c : ℂ) u, hist a (c • u) b = c • hist a u b
  junction : (continuationWorld W.B hist).Part W
  positions : (FieldBlock.histPositionWorld W.B hist).Part W
  translations : (symmetryWorld W.B (fun (y : slice ds) (x : slice ds) => (G, ds ⬝ᵥ ((x : Idx n → ℝ) + y))) fun y : slice ds => (∀ a b u, hist a (T y u) b = T y (hist a u b)) ∨ ∀ a b u, hist a (T y u) b = T y (hist b u a)).Part W
  rotations : ∀ ξ, Transverse G ds ξ → (symmetryWorld W.B (fun Λ : {Λ : Matrix (Idx n) (Idx n) ℝ // Λᵀ * G * Λ = G ∧ Λᵀ *ᵥ ds = ds ∧ Λᵀ *ᵥ ξ = ξ} => (Λ.1ᵀ * G * Λ.1, Λ.1ᵀ *ᵥ ds, Λ.1ᵀ *ᵥ ξ)) fun Λ =>
    (∀ a b w u w₁ u', IsMode ξ w (ev u) → IsMode ξ (act Λ.1 w) (ev u') → IsMode ξ w₁ (ev (hist a u b)) → IsMode ξ (act Λ.1 w₁) (ev (hist a u' b))) ∨
    ∀ a b w u w₁ u', IsMode ξ w (ev u) → IsMode ξ (act Λ.1 w) (ev u') → IsMode ξ w₁ (ev (hist b u a)) → IsMode ξ (act Λ.1 w₁) (ev (hist a u' b))).Part W
  /-- the returned datum of a mode, read before and after the return with no recorded datum distinguishing them (clause (e), l. 463-467; l. 3008-3010) -/
  realRead : (returnedImWorld W.B G ds (fun u => ev u) hist).Part W

attribute [local instance] RawReturn.ng RawReturn.ns

open FieldBlock in
noncomputable def RawReturn.toReturn {W : World} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ} (R : RawReturn W G ds) (hW : W.SingleSubstrate) : FieldReturn W.B G ds :=
  have hj := junction_of R.start (R.junction.single hW)
  { E := R.E
    ev := R.ev
    ev_inj := R.ev_inj
    T := R.T
    ev_T := R.ev_T
    mode := R.mode
    tt := R.tt
    BR := { hist := R.hist, start := R.start, junction := hj, cont := fun u ℓ => continuous_of_progressive ((R.contRead u ℓ).single hW), linA := FieldBlock.relation_linear (R.relRead.single hW), single := R.positions.single hW }
    linC := R.linC
    nat_T := fun y => symmetry_all (R.translations.single hW) (e := (0 : slice ds)) (Or.inl fun a b u => by
      have h0 : ∀ v, R.T 0 v = v := fun v => R.ev_inj (funext fun x => by rw [R.ev_T, add_zero])
      rw [h0, h0]) y (funext fun x => by
      have h1 : ds ⬝ᵥ (y : Idx n → ℝ) = 0 := y.2
      simp [dotProduct_add, h1])
    real := fun ξ hξ w u hu a b p => returned_im_zero (R.realRead.single hW) ξ hξ w u hu a b p
    nat_rot := fun ξ hξ Λ h1 h2 h3 => symmetry_all ((R.rotations ξ hξ).single hW) (e := ⟨1, by simp, by simp, by simp⟩)
      (Or.inl fun a b w u w₁ u' hu hu' hw => by
        have ha : ∀ v : TI n, act (1 : Matrix (Idx n) (Idx n) ℝ) v = v := fun v => by ext p; simp [act, mI]
        rw [ha] at hu' ⊢
        have : u' = u := R.ev_inj (funext fun x => funext fun p => by rw [hu', hu])
        rw [this]; exact hw) ⟨Λ, h1, h2, h3⟩ (by simp [h1, h2, h3]) }

/-- a coordinate of the history in which the return depends only on the difference of positions -/
def HistoryReturn.Additive {W : Type*} [TopologicalSpace W] (H : HistoryReturn W) (t : ℝ ≃o ℝ) : Prop :=
  ∀ a b c d, t b - t a = t d - t c → H.Ret a b = H.Ret c d

/-- translation in a coordinate -/
def shift (t : ℝ ≃o ℝ) (c : ℝ) : ℝ ≃o ℝ := (t.trans (OrderIso.addRight c)).trans t.symm

theorem shift_apply (t : ℝ ≃o ℝ) (c x : ℝ) : t (shift t c x) = t x + c := by simp [shift]

theorem shift_mem {W : Type*} [TopologicalSpace W] {H : HistoryReturn W} {t : ℝ ≃o ℝ} (h : H.Additive t) (c : ℝ) : shift t c ∈ H.preserving := fun a b =>
  h _ _ _ _ (by rw [shift_apply, shift_apply]; ring)

/-- **An additive coordinate exists** (l. 629-672), from the postulate for the positions. -/
theorem exists_additive {Bearer W : Type} [TopologicalSpace W] [T2Space W] {H : HistoryReturn W} (hH : Cited.HoelderLine) (h : (positionWorld Bearer H).SingleSubstrate) :
    ∃ t, H.Additive t := by
  obtain ⟨t, R, hR, -⟩ := H.one_parameter_group H.preserving hH (positions_transitive h) fun σ hσ => hσ
  exact ⟨t, fun a b c d e => by rw [hR, hR, e]⟩

/-- **It is unique up to `λt + c`, `λ > 0`**, if the return is not trivial (l. 664-667). -/
theorem additive_unique {W : Type*} [TopologicalSpace W] [T2Space W] {H : HistoryReturn W} {t ψ : ℝ ≃o ℝ} (ht : H.Additive t) (hψ : H.Additive ψ) :
    (∀ a b, H.Ret a b = 1) ∨ ∃ l : ℝ, 0 < l ∧ ∃ c, ∀ x, ψ (t.symm x) = l * x + c := by
  have htr : ∀ a b, ∃ σ ∈ H.preserving, σ a = b := fun a b => ⟨shift t (t b - t a), shift_mem ht _, t.injective (by rw [shift_apply]; ring)⟩
  rcases H.trivial_or_free H.preserving htr fun σ hσ => hσ with h | hfree
  · exact Or.inl h
  refine Or.inr ?_
  let A : ℝ → ℝ := fun c => ψ (shift t c 0) - ψ 0
  have key : ∀ c x, ψ (shift t c x) = ψ x + A c := fun c x => by
    have h1 : (shift ψ (A c))⁻¹ * shift t c = 1 := hfree _ (mul_mem (inv_mem (shift_mem hψ _)) (shift_mem ht c)) 0 (by
      show (shift ψ (A c)).symm (shift t c 0) = 0
      rw [OrderIso.symm_apply_eq]
      exact ψ.injective (by rw [shift_apply]; simp only [A]; ring))
    rw [← inv_mul_eq_one.1 h1, shift_apply]
  have hs : ∀ x c, t.symm (x + c) = shift t c (t.symm x) := fun x c => by simp [shift]
  have hf := coordinate_affine_unique (fun x => ψ (t.symm x)) (fun x y h => ψ.monotone (t.symm.monotone h)) A fun x c => by
    show ψ (t.symm (x + c)) = _
    rw [hs, key]
  refine ⟨A 1, ?_, _, hf⟩
  have h1 : ψ (t.symm 0) < ψ (t.symm 1) := ψ.strictMono (t.symm.strictMono one_pos)
  have h2 : ψ (t.symm 1) = A 1 * 1 + ψ (t.symm 0) := hf 1
  linarith

open FieldBlock PrimitiveRealization in
/-- **The two sentences of the text on the return, in the world `W`**: the recorded inertia form is read in `W`; and in every additive coordinate, up to its unit, the orbits are
histories of the block (l. 2659-2664). That there is an additive coordinate is derived (`exists_additive`). -/
structure RawClause (W : World) {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel} (P : PrimitiveRealization hODE M n) {ds : Idx n → ℝ}
    (R : FieldReturn M.Bearer P.G ds) where
  form : ∀ ξ hξ, (recordedFormWorld M.Bearer (fun v w : polT P.G⁻¹ ds ξ => symB P ds v w) fun a b w => (R.retBlock ξ hξ).H.Ret a b w).Part W
  /-- «Let `s` be the regular primitive history parameter» (l. 2649-2650): `s ↦ R(s)u` is a history of the block for
  every configuration `u` (l. 2664-2666). Stated for every additive coordinate of the return, up to its unit, so
  that it asserts no existence: that an additive coordinate exists is derived (`exists_additive`, l. 661-667). -/
  hist : ∀ ξ hξ (t : ℝ ≃o ℝ), (R.retBlock ξ hξ).H.Additive t →
    ∃ κ : ℝ, 0 < κ ∧ ∀ w, FieldBlock.IsHist P ds ξ fun s => ((R.retBlock ξ hξ).H.Ret (t.symm 0) (t.symm (κ * s)) w : TI n)

theorem RawClause.toClause {W : World} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel} {P : PrimitiveRealization hODE M n} {ds : Idx n → ℝ}
    {R : FieldBlock.FieldReturn M.Bearer P.G ds} (C : RawClause W P R) (hW : W.SingleSubstrate) (hH : Cited.HoelderLine) : FieldBlock.FieldClause P R :=
  ⟨fun ξ hξ => (C.form ξ hξ).single hW, fun ξ hξ => by
    obtain ⟨t, ht⟩ := exists_additive hH (R.retBlock ξ hξ).single
    obtain ⟨κ, hκ, h⟩ := C.hist ξ hξ t ht
    have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
    have hs : ∀ s, (t.trans (OrderIso.mulLeft₀ κ⁻¹ hκ')).symm s = t.symm (κ * s) := fun s => by
      rw [OrderIso.symm_apply_eq]; simp [hκ.ne']
    refine ⟨t.trans (OrderIso.mulLeft₀ κ⁻¹ hκ'), fun a b c d w e => ?_, fun w => ?_⟩
    · have e' : κ⁻¹ * t b - κ⁻¹ * t a = κ⁻¹ * t d - κ⁻¹ * t c := e
      rw [← mul_sub, ← mul_sub] at e'
      exact congrArg (fun f : Equiv.Perm _ => f w) (ht a b c d (mul_left_cancel₀ hκ'.ne' e'))
    · simpa only [hs, mul_zero] using h w⟩

open FieldBlock in
/-- if the orbits are histories in one additive coordinate, they are in every one, up to the unit -/
theorem additive_hist {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel} {P : PrimitiveRealization hODE M n} {ds ξ : Idx n → ℝ}
    {H : HistoryReturn (polT P.G⁻¹ ds ξ)}
    (h : ∃ t : ℝ ≃o ℝ, (∀ a b c d w, t b - t a = t d - t c → H.Ret a b w = H.Ret c d w) ∧ ∀ w, FieldBlock.IsHist P ds ξ fun s => (H.Ret (t.symm 0) (t.symm s) w : TI n))
    {ψ : ℝ ≃o ℝ} (hψ : H.Additive ψ) : ∃ κ : ℝ, 0 < κ ∧ ∀ w, FieldBlock.IsHist P ds ξ fun s => (H.Ret (ψ.symm 0) (ψ.symm (κ * s)) w : TI n) := by
  obtain ⟨t, ht, hh⟩ := h
  have ht' : H.Additive t := fun a b c d e => Equiv.ext fun w => ht a b c d w e
  rcases additive_unique ht' hψ with h1 | ⟨l, hl, c, hc⟩
  · refine ⟨1, one_pos, fun w => ?_⟩
    simpa only [h1] using hh w
  · refine ⟨l, hl, fun w => ?_⟩
    have e : ∀ s, H.Ret (ψ.symm 0) (ψ.symm (l * s)) = H.Ret (t.symm 0) (t.symm s) := fun s => hψ _ _ _ _ (by
      rw [hc, hc, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]; ring)
    simpa only [e] using hh w

/-! ### the represented state -/

/-- **A represented state of the block, in the world `W`**: its contents and its value after a return are read in `W`. -/
structure RawState {m : Type} [Fintype m] [DecidableEq m] (W : World) (B : Matrix m m ℝ) (ħ : ℝ) where
  φ : (m → ℝ) → ℂ
  state : FieldFock.WeylState (B * (CFC.sqrt (Bᵀ * B))⁻¹) ħ φ
  contents : (FieldFock.stateWorld W.B ħ φ (Fintype.equivFin m)).Part W
  returned : (returnedStateWorld W.B B φ).Part W

/-- the state, invariant under the returns and with no additional content, from the postulate -/
def RawState.toState {m : Type} [Fintype m] [DecidableEq m] {W : World} {B : Matrix m m ℝ} {ħ : ℝ} (ω : RawState W B ħ) (hW : W.SingleSubstrate) (hB : Bᵀ = -B) (M : CarrierModel)
    (hM : M.Bearer = W.B) : FieldFock.FieldState M B ħ where
  φ := ω.φ
  inv := state_returned (ω.returned.single hW) hB
  state := ω.state
  single := by rw [hM]; exact ω.contents.single hW

/-! ### the chain -/

/-! ### the propagating block (l. 2178): no Cauchy datum besides the generated terms -/

/-- **The reading of a linear block.** Its quantities are the `m` free coordinates of its histories; its
description is the linear map `d` to the `g` generated terms. -/
noncomputable def blockWorld (Bearer : Type) (m g : ℕ) (d : (Fin m → ℝ) →ₗ[ℝ] (Fin g → ℝ)) : World where
  B := Bearer
  ι := Fin m
  X _ := Fin m → ℝ
  D _ := Fin g → ℝ
  desc _ x := d x
  O i x := x i

/-- **Free data beyond the generated terms are excluded.** Every free coordinate is fixed by the generated
terms, so the description is injective and the data are at most as many as the generated terms. -/
theorem free_le_generated {Bearer : Type} {m g : ℕ} {d : (Fin m → ℝ) →ₗ[ℝ] (Fin g → ℝ)}
    (h : (blockWorld Bearer m g d).SingleSubstrate) : m ≤ g := by
  have hinj : Function.Injective d := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    funext i
    have := World.no_uncaused_difference h i (x := x) (y := (0 : Fin m → ℝ)) (by simp [blockWorld, LinearMap.mem_ker.mp hx])
    simpa [blockWorld] using this
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- **A completely reduced transverse block, read in `W`**: for every complete reduction into `N` summands
carrying the simple pole, the free Cauchy data of the summands are described by the generated terms. -/
def BlockReading (W : World) (Bearer : Type) (η : Matrix (Fin 2) (Fin 2) ℝ) : Type :=
  ∀ (N : ℕ) (_ : 0 < N) (E : Fin N → Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
    PrimitiveRealization.CompletelyReduced η E →
      (d : (Fin (N * PoleContent.histDim PoleContent.simplePole.1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ×
        (blockWorld Bearer _ 2 d).Part W

/-- **The block is primitive unmarked** (premise of Theorem «Minimal spectral closure», l. 2178), from
the postulate: one simple pole pair realizes the generated terms, and the postulate leaves no
coordinate besides them. -/
theorem unmarkedBlock_of_postulate (hODE : Cited.ConstantCoefficientDimension) {W : World} (hW : W.SingleSubstrate)
    {Bearer : Type} {η : Matrix (Fin 2) (Fin 2) ℝ} (hR : BlockReading W Bearer η) :
    PrimitiveRealization.UnmarkedBlock hODE η := by
  intro N hN E hE
  have hle := free_le_generated ((hR N hN E hE).2.single hW)
  obtain ⟨⟨u, hu, hh⟩, -, h2⟩ := FieldBlock.RetWitness.linear_primitive hODE 1 one_ne_zero PoleContent.simplePole (by simp [PoleContent.simplePole])
  have h2' : PoleContent.histDim PoleContent.simplePole.1 = 2 := h2
  refine ⟨⟨fun _ => u, fun h => hu (congrFun h ⟨0, hN⟩), fun _ => hh⟩, ?_, ?_⟩
  · show 0 < N * (Polynomial.X : Polynomial ℝ).natDegree
    simpa using hN
  · show N * PoleContent.histDim _ = 2
    rw [h2'] at hle ⊢
    omega

/-- The symbol of the Hessian, before the order of changes is read: `AnalyticData` without `K_order`. -/
structure RawAnalytic {M : CarrierModel} (F : FlatRealization M n) where
  K : (EuclideanSpace ℝ (Idx n)) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ
  /-- item of Definition R_resp (l. 1004-1008): the homogeneous linearized block has a cotangent symbol, whose form
  converges (`Tame`). Its continuity (`symRead`) and its polynomiality (`orders`, `K_poly`) are derived. -/
  K_symbol_of_trans : (∀ c : EuclideanSpace ℝ (Idx n), ∀ h ∈ Symbol.Test (EuclideanSpace ℝ (Idx n)) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Symbol.Test (EuclideanSpace ℝ (Idx n)) (Fintype.card (Idx n × Idx n)), Hann.cplx F.D (fun x => h (x + c))
      (fun x => g (x + c)) = Hann.cplx F.D h g) → Symbol.HasSymbol (Hann.cplx F.D) K ∧ Symbol.Tame K

/-- the symbol, with the order of changes -/
noncomputable def RawAnalytic.toData {M : CarrierModel} {F : FlatRealization M n} (A : RawAnalytic F)
    (h : ∀ p q, OrderDetermined (fun k => A.K k p q)) (hc : Continuous A.K) : AnalyticData F where
  K := A.K
  K_symbol_of_trans := A.K_symbol_of_trans
  K_cont := hc
  K_order := h

/-- the symbol is continuous when each real and imaginary part of each entry is -/
theorem continuous_of_parts {X : Type} [TopologicalSpace X] {N : ℕ} {K : X → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ p q (b : Bool), Continuous fun k => if b then (K k p q).re else (K k p q).im) : Continuous K := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  have h1 := h p q true
  have h2 := h p q false
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  have : (fun k => K k p q) = fun k => Complex.equivRealProdCLM.symm ((K k p q).re, (K k p q).im) := funext fun k =>
    (Complex.equivRealProdCLM.symm_apply_apply (K k p q)).symm
  rw [this]
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

/-- The primitive block of a symbol in a sign frame, before its Cauchy data are read: `PoleData` without
`block_count`. -/
structure RawPole {M : CarrierModel} {Fl : FlatRealization M n} (An : AnalyticData Fl) where
  F : Matrix (Idx n) (Idx n) ℝ
  Finv : Matrix (Idx n) (Idx n) ℝ
  F_inv : Finv * F = 1
  σ : Idx n → ℝ
  σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1
  frame : Fᵀ * Fl.G * F = Matrix.diagonal σ
  A : Fin n
  B : Fin n
  hAB : A ≠ B
  σ_AB : σ (.inr A) = σ (.inr B)

/-- `Φ` represents the block symbol on the plane of `A, B`. -/
def RawPole.Rep {M : CarrierModel} {Fl : FlatRealization M n} {An : AnalyticData Fl} (P : RawPole An)
    (Φ : PoleContent.Sym) : Prop :=
  ∀ a b, blockSym (frameK P.Finv An.K) P.A P.B a b =
    ((Φ.1.eval (P.σ (.inl 0) * a ^ 2 + P.σ (.inl 1) * b ^ 2) : ℝ) : ℂ)

/-- A real polynomial, possibly zero, represents the block symbol on the plane of `A, B`. -/
def RawPole.RepPoly {M : CarrierModel} {Fl : FlatRealization M n} {An : AnalyticData Fl} (P : RawPole An)
    (Φ : Polynomial ℝ) : Prop :=
  ∀ a b, blockSym (frameK P.Finv An.K) P.A P.B a b =
    ((Φ.eval (P.σ (.inl 0) * a ^ 2 + P.σ (.inl 1) * b ^ 2) : ℝ) : ℂ)

/-- **The propagating block is nontrivial**, from the postulate on the reading of its histories: a
block symbol vanishing on the plane would leave every smooth curve a history (`no_free_history`). -/
theorem RawPole.block_ne_of {M : CarrierModel} {Fl : FlatRealization M n} {An : AnalyticData Fl}
    (P : RawPole An) (hR : ∀ Φ : Polynomial ℝ, P.RepPoly Φ → ∃ (Bearer : Type) (N : ℕ), (histWorld Bearer Φ N).SingleSubstrate) :
    ∃ a b, blockSym (frameK P.Finv An.K) P.A P.B a b ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨Bearer, N, hs⟩ := hR 0 fun a b => by simp [h a b]
  exact no_free_history hs

/-- the block, with its Cauchy-data count -/
noncomputable def RawPole.toData (hODE : Cited.ConstantCoefficientDimension) {M : CarrierModel}
    {Fl : FlatRealization M n} {An : AnalyticData Fl} (P : RawPole An)
    (hne : ∃ a b, blockSym (frameK P.Finv An.K) P.A P.B a b ≠ 0)
    (h : ∀ Φ, P.Rep Φ → PoleContent.histDim Φ.1 ≤ 2) : PoleData hODE An where
  F := P.F
  Finv := P.Finv
  F_inv := P.F_inv
  σ := P.σ
  σ_sign := P.σ_sign
  frame := P.frame
  A := P.A
  B := P.B
  hAB := P.hAB
  σ_AB := P.σ_AB
  block_ne := hne
  block_count := h

/-- the block in the world `W`: its nontriviality and its Cauchy-data count, from the postulate on the
readings of its histories and of its Cauchy data -/
noncomputable def RawPole.withReads (hODE : Cited.ConstantCoefficientDimension) {W : World} (hW : W.SingleSubstrate)
    {Bearer : Type} {M : CarrierModel} {Fl : FlatRealization M n} {An : AnalyticData Fl} (P : RawPole An)
    (pr : ∀ Φ, P.Rep Φ → (d : (Fin (PoleContent.histDim Φ.1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) × (blockWorld Bearer _ 2 d).Part W)
    (hr : ∀ Φ : Polynomial ℝ, P.RepPoly Φ → (N : ℕ) × (histWorld Bearer Φ N).Part W) : PoleData hODE An :=
  P.toData hODE (P.block_ne_of fun Φ h => ⟨_, (hr Φ h).1, (hr Φ h).2.single hW⟩)
    fun Φ h => free_le_generated ((pr Φ h).2.single hW)

set_option maxHeartbeats 800000 in
/-- **The chain in the world `W`**: the fields of `ChainData`, with every reading taken in `W`. -/
structure OneChain (W : World) (hW : W.SingleSubstrate) (hODE : Cited.ConstantCoefficientDimension) (hI : Cited.InertiaOpen)
    (hCN : Cited.CurvatureNatural) (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow) (K : RawCarrier W n) where
  S : RawSection W (K.carrier hW)
  /-- Definition of a configuration of this carrier (l. 1478-1481, `F_x(v) = G_x(v, v)`): the section, read in
  a linear frame at each point, is the comparison. One comparison for every point is the uniform single
  comparison; that its signature is fixed is also Theorem l. 1472 (ii). -/
  comparison : ∀ y, ∃ L : (Idx n → ℝ) ≃ₗ[ℝ] K.V, ∀ v, K.F (L v) = v ⬝ᵥ (S.Gf y *ᵥ v)
  an : RawAnalytic ((S.toSection hW).toUnmarked.toFlatRealization hI hCN hGF hCF)
  /-- Clause (c) on the symbol: each entry is read by the order of changes in `W`. -/
  orders : ∀ p q, (orderWorld (K.carrier hW).Bearer (fun k => an.K k p q)).Part W
  /-- the symbol of the response is continuous: change is progressive (clause (c), l. 1015-1020), read on the real and
  imaginary parts of each entry -/
  symRead : ∀ p q (b : Bool), (progressiveWorld (K.carrier hW).Bearer fun k => if b then (an.K k p q).re else (an.K k p q).im).Part W
  pole : RawPole (an.toData (fun p q => order_determined ((orders p q).single hW))
    (continuous_of_parts fun p q b => continuous_of_progressive ((symRead p q b).single hW)))
  /-- The block read in `W`: for every symbol representing it, the free Cauchy data of its histories,
  described by the two generated terms. -/
  poleRead : ∀ Φ, pole.Rep Φ → (d : (Fin (PoleContent.histDim Φ.1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ×
    (blockWorld (K.carrier hW).Bearer _ 2 d).Part W
  /-- The histories of the block read in `W`: for every polynomial representing the block symbol, its
  histories by what is recorded of them at a stage. -/
  histRead : ∀ Φ : Polynomial ℝ, pole.RepPoly Φ → (N : ℕ) × (histWorld (K.carrier hW).Bearer Φ N).Part W
  /-- The covector of the regular primitive history along which the history return `field` is read; it is
  non-characteristic for the primitive pole (supposition of Theorem «Lorentzian signature», l. 2649-2651). -/
  ds : Idx n → ℝ
  ds_nc : (pole.withReads (Bearer := (K.carrier hW).Bearer) hODE hW poleRead histRead).real.Gb ds ds ≠ 0
  field : RawReturn W (pole.withReads (Bearer := (K.carrier hW).Bearer) hODE hW poleRead histRead).real.G ds
  /-- The substrate changes: the statements concern the substrate that changes (supposition of the statements,
  after Principle «Single substrate»; without a change along a history nothing physical is derived). Some mode is not
  returned to itself along a segment of its history. -/
  changes : (field.toReturn hW).Changes
  clause : RawClause W (pole.withReads (Bearer := (K.carrier hW).Bearer) hODE hW poleRead histRead).real (field.toReturn hW)
  blocks : n = 2 → ∀ ξ, FieldBlock.Transverse (pole.withReads (Bearer := (K.carrier hW).Bearer) hODE hW poleRead histRead).real.G ds ξ → ∀ (f : FieldBlock.Frame (pole.withReads (Bearer := (K.carrier hW).Bearer) hODE hW poleRead histRead).real.G ds ξ) (A B : Fin n), A ≠ B →
    BlockReading W (K.carrier hW).Bearer !![f.σ (.inr A), 0; 0, f.σ (.inr B)]

/-- The inverse comparison of a primitive realization is a nondegenerate symmetric form. -/
theorem Gb_symm_nondeg {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel} (P : PrimitiveRealization hODE M n) :
    P.Gb.IsSymm ∧ P.Gb.Nondegenerate := by
  have hs : (P.G⁻¹)ᵀ = P.G⁻¹ := by rw [Matrix.transpose_nonsing_inv, P.G_symm]
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · simp only [PrimitiveRealization.Gb_apply, RingHom.id_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  · have hu : IsUnit (P.G⁻¹).det := by
      rw [Matrix.det_nonsing_inv]; exact P.G_unit.ringInverse
    exact LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 hu.ne_zero

/-- the primitive realization of the chain, with the block read in `W` -/
noncomputable def OneChain.prim {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen}
    {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n}
    (C : OneChain W hW hODE hI hCN hGF hCF K) : PrimitiveRealization hODE (K.carrier hW).model n :=
  (C.pole.withReads (Bearer := (K.carrier hW).Bearer) hODE hW C.poleRead C.histRead).real

/-- **A covector orthogonal to the history covector and non-characteristic exists**
(`exists_perp_nonnull`): the conclusions stated for every such covector are not vacuous. -/
theorem OneChain.exists_ξ₀ {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen}
    {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n}
    (C : OneChain W hW hODE hI hCN hGF hCF K) : ∃ ξ₀, C.prim.Gb C.ds ξ₀ = 0 ∧ C.prim.Gb ξ₀ ξ₀ ≠ 0 :=
  exists_perp_nonnull _ (Gb_symm_nondeg C.prim).1 (Gb_symm_nondeg C.prim).2
    (by simp [Module.finrank_fintype_fun_eq_card]) C.ds_nc

/-- **Lemma «The primitive block is nonzero»** in the chain: the substrate changes, so there are two
transverse directions (`FieldReturn.two_le_of_changes`). -/
theorem OneChain.two_le {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen}
    {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n}
    (C : OneChain W hW hODE hI hCN hGF hCF K) : 2 ≤ n :=
  (C.field.toReturn hW).two_le_of_changes C.prim.G_symm C.prim.G_unit.ne_zero
    (fun h => C.ds_nc ((C.prim.Gb_apply _ _).trans h)) C.changes

/-- **The sign frame of the block is a choice, not a datum**: in every chain a frame of the comparison with two
equal transverse signs exists (`exists_pole_frame`, from `OneChain.two_le`); `pole` is one of them. The readings
`poleRead`, `histRead` and `blocks` are taken in that frame; another frame gives the same block up to isometry
(`frame_iso`). -/
theorem OneChain.exists_frame {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen}
    {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n}
    (C : OneChain W hW hODE hI hCN hGF hCF K) :
    ∃ (F Finv : Matrix (Idx n) (Idx n) ℝ) (σ : Idx n → ℝ), Finv * F = 1 ∧ (∀ μ, σ μ = 1 ∨ σ μ = -1) ∧
      Fᵀ * C.prim.G * F = Matrix.diagonal σ ∧ ∃ A B : Fin n, A ≠ B ∧ σ (.inr A) = σ (.inr B) :=
  exists_pole_frame C.two_le _ C.prim.G_symm C.prim.G_unit.ne_zero

/-- the chain data, every instance of the postulate being that of `W` -/
noncomputable def OneChain.toChain {W : World} {hW : W.SingleSubstrate} {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen}
    {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n}
    (C : OneChain W hW hODE hI hCN hGF hCF K) (hH : Cited.HoelderLine) (ξ₀ : Idx n → ℝ)
    (h₁ : C.prim.Gb C.ds ξ₀ = 0) (h₂ : C.prim.Gb ξ₀ ξ₀ ≠ 0) : ChainData hODE hI hCN hGF hCF (K.carrier hW) where
  S := C.S.toSection hW
  comparison := C.comparison
  an := C.an.toData (fun p q => order_determined ((C.orders p q).single hW))
    (continuous_of_parts fun p q b => continuous_of_progressive ((C.symRead p q b).single hW))
  pole := C.pole.withReads hODE hW C.poleRead C.histRead
  ds := C.ds
  ds_nc := C.ds_nc
  field := C.field.toReturn hW
  changes := C.changes
  clause := C.clause.toClause hW hH
  unmarked := fun h ξ hξ f A B hAB => unmarkedBlock_of_postulate hODE hW (C.blocks h ξ hξ f A B hAB)
  ξ₀ := ξ₀
  ξ₀_perp := h₁
  ξ₀_nc := h₂

theorem skew (β : ℝ) : (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, -β; β, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **The conclusions of `paperI_chain` over one world**: flat and constant section, quadratic comparison and its polarization, exact response, signs, dimension four, the generator of the
return at every non-characteristic `ξ₀` orthogonal to `ds` (one exists, `OneChain.exists_ξ₀`), and the vacuum of every represented state of that generator. The postulate enters once (`hW`); the premises are those listed at the head of the file. -/
theorem paperI_one_postulate (W : World) (hW : W.SingleSubstrate) (hODE : Cited.ConstantCoefficientDimension)
    (hCN : Cited.CurvatureNatural) (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow)
    (K : RawCarrier W n) (C : OneChain W hW hODE inertia_open hCN hGF hCF K)
    (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2)))
    (hOT : Cited.FiniteDimOneParameter (ttS n)) (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (hQF : FieldFock.Cited.QuasiFreeCriterion) :
    ((∀ x, QEG.Connection.riemann (toPi C.S.Gf) x = 0) ∧
      C.S.Gbar = ((C.S.toSection hW).toUnmarked.toFlatRealization inertia_open hCN hGF hCF).emb
        (constField ((C.S.toSection hW).toUnmarked.toFlatRealization inertia_open hCN hGF hCF).G)) ∧
    ((∃ B : K.V →ₗ[ℝ] K.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, K.F v = B v v) ∧
      (∀ t v, K.F (t • v) = t ^ 2 * K.F v) ∧
      ∀ y, ∃ L : (Idx n → ℝ) ≃ₗ[ℝ] K.V, ∀ u v, u ⬝ᵥ (C.S.Gf y *ᵥ v) = (K.F (L (u + v)) - K.F (L (u - v))) / 4) ∧
    (∀ a b c, segment ℝ a b ⊆ K.Reg → segment ℝ b c ⊆ K.Reg → segment ℝ c a ⊆ K.Reg → triCirc K.resp (a, b, c) = 0) ∧
    (∀ ξ, C.prim.Gb C.ds ξ = 0 → ξ ≠ 0 → C.prim.Gb ξ ξ / C.prim.Gb C.ds C.ds < 0) ∧
    n + 2 = 4 ∧
    ∀ ξ₀ (h₁ : C.prim.Gb C.ds ξ₀ = 0) (h₂ : C.prim.Gb ξ₀ ξ₀ ≠ 0), ∃ β : ℝ,
      β ^ 2 = -(C.prim.Gb ξ₀ ξ₀ / C.prim.Gb C.ds C.ds) ∧ β ≠ 0 ∧
      (∀ v, (C.toChain hH ξ₀ h₁ h₂).gen₀ hH hO v 0 = -β * v 1 ∧ (C.toChain hH ξ₀ h₁ h₂).gen₀ hH hO v 1 = β * v 0) ∧
      ∀ ħ : ℝ, 0 < ħ → ∀ ω : RawState W (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ) ħ,
        (ω.toState hW (skew β) (K.carrier hW).model rfl).ℓ = 0 ∧ (ω.toState hW (skew β) (K.carrier hW).model rfl).T = 1 := by
  obtain ⟨ξ, hξ₁, hξ₂⟩ := C.exists_ξ₀
  obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
    paperI_chain hODE inertia_open hCN hGF hCF (K.carrier hW) (C.toChain hH ξ hξ₁ hξ₂) hH hO hOT hSF hSO hFFT hU hQF
  refine ⟨h1, h2, h3, h4, h5, fun ξ₀ e₁ e₂ => ?_⟩
  obtain ⟨-, -, -, -, -, β, h6, h7, h8, h9⟩ :=
    paperI_chain hODE inertia_open hCN hGF hCF (K.carrier hW) (C.toChain hH ξ₀ e₁ e₂) hH hO hOT hSF hSO hFFT hU hQF
  exact ⟨β, h6, h7, h8, fun ħ hħ ω => h9 ħ hħ _⟩

end QEG.PaperI
