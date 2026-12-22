module

public import QEG.PaperI.ReturnToMode
public import QEG.PaperI.ReturnToTT
public import QEG.PaperI.PaperIMaster

/-!
# Paper I, Proposition «Formal content of the reflexive clause»: the mode data come from the return

`HistoryRealization` carries the mode data of every transverse block as a field. Here the
realization is built instead from the history return of each block (`ReturnData`: the sign frame of
the block, its primitive pole content, and the history return `R_{[a,b]}`, natural under the
transverse rotations up to the orientation of the history, with the block form recorded and a returned datum whose orbit solves
the block equation in some normalization of the additive coordinate). The mode data are then
obtained from the return (`ModeData.ofReturn`: the generator of the return, by Hölder's theorem and
the finite-dimensional one-parameter theorem), and the master theorems hold on the realization so
constructed (`paperI_master_return`).
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral Block Density Hist

namespace PrimitiveRealization

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : PrimitiveRealization hODE M n)

/-- The history return of a transverse block, with its sign frame and pole content. -/
structure ReturnData (ds ξ : Idx n → ℝ) where
  F : Matrix (Idx n) (Idx n) ℝ
  Finv : Matrix (Idx n) (Idx n) ℝ
  F_inv : Finv * F = 1
  σ : Idx n → ℝ
  σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1
  frame : Fᵀ * R.G * F = diagonal σ
  A : Fin n
  B : Fin n
  hAB : A ≠ B
  pair : 3 ≤ n → σ (.inr A) = σ (.inr B)
  unmarked : n = 2 → UnmarkedBlock hODE !![σ (.inr A), 0; 0, σ (.inr B)]
  s0 : ℝ
  t0 : ℝ
  hds : ds = Finvᵀ *ᵥ kv s0 0
  hξ : ξ = Finvᵀ *ᵥ kv 0 t0
  BR : BlockReturn M.Bearer (EuclideanSpace ℝ (Fin 2))
  /-- Primitive congruence applied to the evolution: the return is natural under the transverse rotations, up
  to the orientation of the history, which is unmarked. -/
  nat_R : ∀ θ, (∀ a b w, BR.H.Ret a b (rotW θ w) = rotW θ (BR.H.Ret a b w)) ∨
    ∀ a b w, BR.H.Ret a b (rotW θ w) = rotW θ (BR.H.Ret b a w)
  /-- The postulate for the recorded inertia form of the block. -/
  single_form : (recordedFormWorld M.Bearer (fun v w => R.blockB Finv A B s0 0 v w)
    fun a b w => BR.H.Ret a b w).SingleSubstrate
  hhist : ∀ (t : ℝ ≃o ℝ) (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
    (∀ a b w, BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w) →
    ∃ κ : ℝ, 0 < κ ∧ ∃ u₀, u₀ ≠ 0 ∧
      R.IsBlockHistory Finv A B s0 t0 fun s => NormedSpace.exp (s • (κ • Gen)) u₀

variable {R}

/-- **The mode data obtained from the return.** -/
noncomputable def ReturnData.toMode (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) {ds ξ : Idx n → ℝ}
    (rd : R.ReturnData ds ξ) : R.ModeData ds ξ :=
  (PrimitiveRealization.ModeData.ofReturn R hH hO rd.F rd.Finv rd.F_inv rd.σ rd.σ_sign rd.frame rd.A rd.B rd.hAB
    rd.pair rd.unmarked rd.s0 rd.t0 rd.hds rd.hξ rd.BR rd.nat_R rd.single_form rd.hhist).choose

end PrimitiveRealization

/-- **A realization whose transverse blocks carry their history return.** -/
structure ReturnRealization (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (n : ℕ) extends PrimitiveRealization hODE M n where
  ds : Idx n → ℝ
  ds_nc : toPrimitiveRealization.Gb ds ds ≠ 0
  ret : ∀ ξ, toPrimitiveRealization.Gb ds ξ = 0 → toPrimitiveRealization.Gb ξ ξ ≠ 0 →
    toPrimitiveRealization.ReturnData ds ξ

/-- The history realization constructed from the returns. -/
noncomputable def ReturnRealization.toHistory {hODE : Cited.ConstantCoefficientDimension}
    {M : CarrierModel} (R : ReturnRealization hODE M n) (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) : HistoryRealization hODE M n where
  toPrimitiveRealization := R.toPrimitiveRealization
  ds := R.ds
  ds_nc := R.ds_nc
  mode := fun ξ h1 h2 => (R.ret ξ h1 h2).toMode hH hO

/-- **A return realization with its history clause on a transverse traceless block.** -/
structure ReturnJoint (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (n : ℕ) extends ReturnRealization hODE M n where
  ξ₀ : Idx n → ℝ
  ξ₀_perp : toPrimitiveRealization.Gb ds ξ₀ = 0
  ξ₀_nc : toPrimitiveRealization.Gb ξ₀ ξ₀ ≠ 0
  tt : toPrimitiveRealization.TTReturnData ds ξ₀

/-- The joint realization constructed from the returns. -/
noncomputable def ReturnJoint.toJoint {hODE : Cited.ConstantCoefficientDimension}
    {M : CarrierModel} (R : ReturnJoint hODE M n) (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2)))
    (hOT : Cited.FiniteDimOneParameter (ttS n)) : JointRealization hODE M n where
  toHistoryRealization := R.toReturnRealization.toHistory hH hO
  ξ₀ := R.ξ₀
  ξ₀_perp := R.ξ₀_perp
  ξ₀_nc := R.ξ₀_nc
  tt := R.tt.toMode hH hOT

/-- **The master theorems on the realization whose mode data come from the returns.** -/
theorem paperI_master_return (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (R : ReturnJoint hODE M n) (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2)))
    (hOT : Cited.FiniteDimOneParameter (ttS n))
    (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ((∃ B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, M.F v = B v v) ∧
      (∀ t v, M.F (t • v) = t ^ 2 * M.F v)) ∧
    (∀ a b c, segment ℝ a b ⊆ M.Reg → segment ℝ b c ⊆ M.Reg → segment ℝ c a ⊆ M.Reg →
      triCirc M.resp (a, b, c) = 0) ∧
    (∀ ξ, R.toPrimitiveRealization.Gb R.ds ξ = 0 → ξ ≠ 0 →
      R.toPrimitiveRealization.Gb ξ ξ / R.toPrimitiveRealization.Gb R.ds R.ds < 0) ∧
    n + 2 = 4 := by
  obtain ⟨h1, h2, -, h5, h6⟩ := paperI_master hODE M (R.toJoint hH hO hOT) hSF hSO hFFT hU
  exact ⟨h1, h2, h5, h6⟩

end QEG.PaperI
