module

public import QEG.PaperI.ReturnRealization
public import QEG.PaperI.HelicityBlock
public import QEG.PaperI.FieldClause
public import QEG.PaperI.ChartCarrier
public import QEG.PaperI.BlockNonzero

/-!
# Paper I: the master theorem composed on one chain

`paperI_master_sections` derives the flat carrier from the realization on sections, and
`paperI_master_return` derives the mode data from the history return. Here both are composed: every
structure is built on the previous one, starting from the unmarked section `S` on a carrier `K` whose
relabellings are the diffeomorphisms of its chart (`ChartCarrier`), with the postulate `ChartCarrier.single`.

* `AnalyticData F`: the symbol of the response Hessian of the flat realization `F` (`R_resp`);
* `PoleData A`: the sign frame and the primitive propagating block of that symbol;
* `ChainData`: an unmarked section, the analytic data of **its** flat realization, the pole data of that
  symbol, the return of the field block, and what is read on its transverse blocks (the return of each block is
  the restriction of that of the field block, l. 2658-2674);
* `paperI_chain`: the carrier is flat, the comparison quadratic, the response reciprocal, the signature
  Lorentzian with the history direction timelike, `D = 4`, and the represented state of the field block
  is the Fock vacuum.

The main fields of these structures are listed in `CHAINS.md`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral Block Density Hist
  QEG.Connection

variable {n : ℕ} {M : CarrierModel}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- `R_resp` on the Hessian of a given flat realization: its symbol. -/
structure AnalyticData (F : FlatRealization M n) where
  K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ
  K_symbol_of_trans : (∀ c : W n, ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)), cplx F.D (fun x => h (x + c))
      (fun x => g (x + c)) = cplx F.D h g) → HasSymbol (cplx F.D) K ∧ Tame K
  K_cont : Continuous K
  K_order : ∀ p q, OrderDetermined (fun k => K k p q)

/-- The analytic realization on `F`. -/
noncomputable def AnalyticData.real {F : FlatRealization M n} (A : AnalyticData F) :
    AnalyticRealization M n where
  toFlatRealization := F
  K := A.K
  K_symbol_of_trans := A.K_symbol_of_trans
  K_cont := A.K_cont
  K_order := A.K_order

/-- The primitive propagating block of a given symbol, in a sign frame of the comparison. -/
structure PoleData (hODE : Cited.ConstantCoefficientDimension) {Fl : FlatRealization M n}
    (An : AnalyticData Fl) where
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
  block_ne : ∃ a b, blockSym (frameK Finv An.K) A B a b ≠ 0
  /-- No Cauchy datum of the block besides the two generated terms (clause (f); in the chain, from
  the postulate on the reading of the block, `OneChain.poleRead`). -/
  block_count : ∀ Φ : PoleContent.Sym,
    (∀ a b, blockSym (frameK Finv An.K) A B a b =
      ((Φ.1.eval (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2) : ℝ) : ℂ)) →
      PoleContent.histDim Φ.1 ≤ 2

/-- The primitive realization on the given symbol. -/
noncomputable def PoleData.real {hODE : Cited.ConstantCoefficientDimension} {Fl : FlatRealization M n}
    {An : AnalyticData Fl} (P : PoleData hODE An) : PrimitiveRealization hODE M n where
  toAnalyticRealization := An.real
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
  block_ne := P.block_ne
  block_count := P.block_count

/-- **The chain of Paper I on a carrier.** Each entry is built on the previous one: the unmarked
section, the symbol of the Hessian of its flat realization, the primitive block of that symbol, the return of
the field block, and the two sentences of the text on it. What is read on the transverse blocks is derived (`ChainData.ret`). -/
structure ChainData (hODE : Cited.ConstantCoefficientDimension) (hI : Cited.InertiaOpen)
    (hCN : Cited.CurvatureNatural) (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow)
    (K : ChartCarrier n) where
  S : ChartSection K
  /-- `Ḡ_x` is the polarization of the primitive comparison (l. 1477-1481: `F_x(v) = G_x(v, v)`): at every point the section is the
  comparison `F` of the carrier in a linear frame of the chart. -/
  comparison : ∀ y, ∃ L : (Idx n → ℝ) ≃ₗ[ℝ] K.V, ∀ v, K.F (L v) = v ⬝ᵥ (S.Gf y *ᵥ v)
  an : AnalyticData (S.toUnmarked.toFlatRealization hI hCN hGF hCF)
  pole : PoleData hODE an
  /-- The history covector, non-characteristic for the pole. -/
  ds : Idx n → ℝ
  ds_nc : pole.real.Gb ds ds ≠ 0
  /-- The history return of the field block, one for all its modes (Prop. «Formal content of the reflexive
  clause»). -/
  field : FieldBlock.FieldReturn K.Bearer pole.real.G ds
  /-- The substrate changes (supposition of the statements, after Principle «Single substrate»): some mode is
  not returned to itself along a segment of its history. -/
  changes : field.Changes
  /-- The two sentences of the text on that return, for the block as a whole: it preserves the recorded inertia form (l. 2592-2593) and
  `s ↦ R(s)u` is a history of the block for every configuration `u` (l. 2659-2664). -/
  clause : FieldBlock.FieldClause pole.real field
  /-- For `n = 2` the transverse plane is an unmarked block (premise of Theorem «Minimal spectral closure»). -/
  unmarked : n = 2 → ∀ ξ, FieldBlock.Transverse pole.real.G ds ξ → ∀ (f : FieldBlock.Frame pole.real.G ds ξ) (A B : Fin n), A ≠ B →
    PrimitiveRealization.UnmarkedBlock hODE !![f.σ (.inr A), 0; 0, f.σ (.inr B)]
  ξ₀ : Idx n → ℝ
  ξ₀_perp : pole.real.Gb ds ξ₀ = 0
  ξ₀_nc : pole.real.Gb ξ₀ ξ₀ ≠ 0

namespace ChainData

variable {K : ChartCarrier n} {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen}
  {hCN : Cited.CurvatureNatural} {hGF : Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow}

/-- **The section is the polarization of the comparison**: the polarization identity unfolded from the
definition `comparison`; the derived part of Theorem «Bilinear reconstruction», l. 1472, is that `F` is quadratic. -/
theorem section_polarization (C : ChainData hODE hI hCN hGF hCF K) (y : EuclideanSpace ℝ (Idx n)) :
    ∃ L : (Idx n → ℝ) ≃ₗ[ℝ] K.V, ∀ u v, u ⬝ᵥ (C.S.Gf y *ᵥ v) = (K.F (L (u + v)) - K.F (L (u - v))) / 4 := by
  obtain ⟨L, hL⟩ := C.comparison y
  refine ⟨L, fun u v => ?_⟩
  have hs : v ⬝ᵥ (C.S.Gf y *ᵥ u) = u ⬝ᵥ (C.S.Gf y *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, C.S.Gf_symm, dotProduct_comm]
  rw [hL, hL, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_sub, dotProduct_sub, hs]
  ring

theorem transverse (C : ChainData hODE hI hCN hGF hCF K) {ξ : Idx n → ℝ} (h1 : C.pole.real.Gb C.ds ξ = 0)
    (h2 : C.pole.real.Gb ξ ξ ≠ 0) : FieldBlock.Transverse C.pole.real.G C.ds ξ :=
  ⟨(C.pole.real.Gb_apply _ _).symm.trans h1, fun h => h2 ((C.pole.real.Gb_apply _ _).trans h)⟩

/-- **What is read on each transverse block is derived**: the adapted frame, the plane, and the restrictions to it of the inertia form and of the
history (`FieldClause.exists_plane`). -/
noncomputable def ret (C : ChainData hODE hI hCN hGF hCF K) (ξ : Idx n → ℝ) (h : FieldBlock.Transverse C.pole.real.G C.ds ξ) :
    FieldBlock.PlaneData C.pole.real C.field ξ h :=
  (C.clause.exists_plane (fun h0 => C.ds_nc ((C.pole.real.Gb_apply _ _).trans h0)) h fun hn => C.unmarked hn ξ h).some

/-- What is read on the block at `ξ₀`. -/
noncomputable def plane₀ (C : ChainData hODE hI hCN hGF hCF K) :
    FieldBlock.PlaneData C.pole.real C.field C.ξ₀ (C.transverse C.ξ₀_perp C.ξ₀_nc) := C.ret C.ξ₀ _

/-- The realization with its returns. -/
noncomputable def toReturn (C : ChainData hODE hI hCN hGF hCF K) : ReturnRealization hODE K.model n where
  toPrimitiveRealization := C.pole.real
  ds := C.ds
  ds_nc := C.ds_nc
  ret := fun ξ h1 h2 => (C.ret ξ (C.transverse h1 h2)).toReturn

/-- **The return data of the transverse traceless block at `ξ₀`.** Its return is the restriction of the return of the
field block (`ReadsIn … rd.BR`), with the transverse signs from the signature and the history clause from that of the plane. -/
theorem exists_tt (C : ChainData hODE hI hCN hGF hCF K) (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hSF : Cited.SchurFrobenius)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ rd : C.pole.real.TTReturnData C.ds C.ξ₀,
      FieldBlock.FieldReturn.ReadsIn (C.field.retBlock C.ξ₀ (C.transverse C.ξ₀_perp C.ξ₀_nc))
        (fun v => C.plane₀.f.lift (FieldBlock.ttL n v)) rd.BR := by
  let d := C.plane₀
  have hsg := fun i => FieldBlock.transverse_signs (C.toReturn.toHistory hH hO) hSF hFFT hU d.f i d.A
  have hs2 : d.f.σ (.inr d.A) ^ 2 = 1 := by
    rcases d.f.σ_sign (.inr d.A) with h | h <;> rw [h] <;> norm_num
  have hs0 : d.f.s0 ≠ 0 := fun h0 => C.ds_nc (by
    have h1 : C.ds = 0 := d.f.hds.trans (by rw [h0, show kv (n := n) 0 0 = 0 from ?_, mulVec_zero]; funext i; rcases i with i | i <;> [fin_cases i <;> simp [kv]; simp [kv]])
    rw [h1]; simp)
  have ht0 : d.f.t0 ≠ 0 := fun h0 => C.ξ₀_nc (by
    have h1 : C.ξ₀ = 0 := d.f.hξ.trans (by rw [h0, show kv (n := n) 0 0 = 0 from ?_, mulVec_zero]; funext i; rcases i with i | i <;> [fin_cases i <;> simp [kv]; simp [kv]])
    rw [h1]; simp)
  exact d.exists_tt hFFT hU _ hs2 hsg hs0 ht0

/-- The joint realization of the chain. -/
noncomputable def toReturnJoint (C : ChainData hODE hI hCN hGF hCF K) (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hSF : Cited.SchurFrobenius)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ReturnJoint hODE K.model n where
  toReturnRealization := C.toReturn
  ξ₀ := C.ξ₀
  ξ₀_perp := C.ξ₀_perp
  ξ₀_nc := C.ξ₀_nc
  tt := (C.exists_tt hH hO hSF hFFT hU).choose

/-- **The generator of the return of the block at `ξ₀`**, in the normalization of the history. -/
noncomputable def gen₀ (C : ChainData hODE hI hCN hGF hCF K) (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((C.toReturn.toHistory hH hO).mode C.ξ₀ C.ξ₀_perp C.ξ₀_nc).Bg

end ChainData

/-- **Paper I, master theorem on one chain.** On a carrier that satisfies the postulate, with the chain
of realizations `C` built on its unmarked section:
1. the unmarked carrier is flat, and in its flat chart it is a constant comparison;
2. the comparison is the diagonal of a symmetric bilinear form, with character `t²`, and the section is its polarization;
3. the response has no circulation around closed regular triangles;
4. the signature is Lorentzian and the history direction timelike: `c(ξ)/a < 0` on every `ξ ⊥ ds`, `ξ ≠ 0`;
5. `D = 4`;
6. the generator of the return of the block at `ξ₀` is `!![0, −β; β, 0]` with `β² = −c(ξ₀)/a`, `β ≠ 0`, and every
   represented state of the block with this generator has no linear term and is the Fock vacuum. -/
theorem paperI_chain (hODE : Cited.ConstantCoefficientDimension) (hI : Cited.InertiaOpen)
    (hCN : Cited.CurvatureNatural) (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow)
    (K : ChartCarrier n) (C : ChainData hODE hI hCN hGF hCF K)
    (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2)))
    (hOT : Cited.FiniteDimOneParameter (ttS n)) (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (hQF : FieldFock.Cited.QuasiFreeCriterion) :
    ((∀ x, riemann (toPi C.S.Gf) x = 0) ∧
      C.S.Gbar = (C.S.toUnmarked.toFlatRealization hI hCN hGF hCF).emb
        (constField (C.S.toUnmarked.toFlatRealization hI hCN hGF hCF).G)) ∧
    ((∃ B : K.V →ₗ[ℝ] K.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, K.F v = B v v) ∧
      (∀ t v, K.F (t • v) = t ^ 2 * K.F v) ∧
      ∀ y, ∃ L : (Idx n → ℝ) ≃ₗ[ℝ] K.V, ∀ u v, u ⬝ᵥ (C.S.Gf y *ᵥ v) = (K.F (L (u + v)) - K.F (L (u - v))) / 4) ∧
    (∀ a b c, segment ℝ a b ⊆ K.Reg → segment ℝ b c ⊆ K.Reg → segment ℝ c a ⊆ K.Reg →
      triCirc K.resp (a, b, c) = 0) ∧
    (∀ ξ, C.pole.real.Gb C.ds ξ = 0 → ξ ≠ 0 →
      C.pole.real.Gb ξ ξ / C.pole.real.Gb C.ds C.ds < 0) ∧
    n + 2 = 4 ∧
    ∃ β : ℝ, β ^ 2 = -(C.pole.real.Gb C.ξ₀ C.ξ₀ / C.pole.real.Gb C.ds C.ds) ∧ β ≠ 0 ∧
      (∀ v, C.gen₀ hH hO v 0 = -β * v 1 ∧ C.gen₀ hH hO v 1 = β * v 0) ∧
      ∀ ħ : ℝ, 0 < ħ → ∀ ω : FieldFock.FieldState K.model (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ) ħ,
        ω.ℓ = 0 ∧ ω.T = 1 := by
  let J := (C.toReturnJoint hH hO hSF hFFT hU).toJoint hH hO hOT
  obtain ⟨h1, h2, -, h5, h6⟩ := paperI_master hODE K.model J hSF hSO hFFT hU
  refine ⟨⟨C.S.toUnmarked.riemann_zero hI hCN, (C.S.toUnmarked.toFlatRealization hI hCN hGF hCF).Gbar_flat⟩, ⟨h1.1, h1.2, C.section_polarization⟩, h2, h5, h6,
    ?_⟩
  have hξ0 : C.ξ₀ ≠ 0 := fun h0 => C.ξ₀_nc (by rw [h0]; simp)
  obtain ⟨β, hβ, hβ0, hgen⟩ := FieldBlock.mode_generator
    ((C.toReturn.toHistory hH hO).mode C.ξ₀ C.ξ₀_perp C.ξ₀_nc) hFFT hU C.ds_nc (h5 C.ξ₀ C.ξ₀_perp hξ0)
  refine ⟨β, hβ, hβ0, hgen, fun ħ hħ ω => ?_⟩
  have hB : (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, -β; β, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hu : IsUnit (!![0, -β; β, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simpa using (mul_self_ne_zero.2 hβ0).isUnit
  obtain ⟨hl, -, hT⟩ := ω.is_vacuum hQF hB hu hħ
  exact ⟨hl, hT⟩

end QEG.PaperI
