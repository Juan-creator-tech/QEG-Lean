module

public import QEG.PaperI.HistoryRealization
public import QEG.PaperI.HistoryClause

/-!
# Paper I, Prop. «Formal content of the reflexive clause» ⇒ the mode data of a block

The history return of Proposition «Formal content of the reflexive clause» (`HistoryReturn`) is
the source of the return data that `ModeData` uses (`Bg`, `nat`, `pres`, `hist`). Here the passage
is made:

* `Cited.FiniteDimOneParameter`: a strongly continuous one-parameter group of linear maps of a
  finite-dimensional space is `exp(sB)` (Engel–Nagel, *One-Parameter Semigroups for Linear
  Evolution Equations*, Thm. I.2.9 with Thm. I.3.7; Hille–Phillips). Cited.
* `BlockReturn`: the history return of the block `W`, by linear maps (`R_{[a,b]} ∈ GL(W)`, l. 620),
  with the unmarked translations `𝒯` of the history (transitive, preserving the returns, l. 632–638).
* `BlockReturn.exists_generator`: an additive coordinate `t` and a generator `B` with
  `R_{[a,b]} = exp((t_b − t_a) B)`.
* `BlockReturn.exp_eq_ret`: every `exp(rB)` is one of the returns.
* `generator_comm`: if every `exp(rB)` commutes with `g`, then `B` commutes with `g`.
* `PrimitiveRealization.ModeData.ofReturn`: the mode data of a block, with `Bg`, `nat`, `pres` and
  `hist` obtained from the return: naturality of the return under the transverse rotations
  (primitive congruence, l. 690–692), preservation of the recorded block form (l. 693–696), and a
  returned datum whose orbit solves the block equation in some normalization of the additive
  coordinate.
-/

@[expose] public section

namespace QEG.PaperI

open scoped Matrix.Norms.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- **Strongly continuous one-parameter groups in finite dimension are exponentials** (Engel–Nagel,
Thm. I.2.9 and Thm. I.3.7; Hille–Phillips). Cited. -/
def Cited.FiniteDimOneParameter (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ R : ℝ → (E →L[ℝ] E), R 0 = 1 → (∀ s u, R (s + u) = R s * R u) →
    (∀ w, Continuous fun s => R s w) → ∃ B : E →L[ℝ] E, ∀ s, R s = NormedSpace.exp (s • B)

/-- **The history return of a block** (Proposition «Formal content of the reflexive clause»): the
return `R_{[a,b]}` along the history segment, by linear maps of the block, with the group `𝒯` of
unmarked orientation-preserving relabellings of the history, transitive and preserving the
returns. -/
structure BlockReturn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  H : HistoryReturn E
  T : Subgroup (ℝ ≃o ℝ)
  htrans : ∀ a b, ∃ σ ∈ T, σ a = b
  hinv : ∀ σ ∈ T, ∀ a b, H.Ret (σ a) (σ b) = H.Ret a b
  lin : ∀ a b, ∃ L : E →L[ℝ] E, ∀ w, H.Ret a b w = L w

namespace BlockReturn

variable (BR : BlockReturn E)

/-- **The generator of the return.** With Hölder's theorem and the finite-dimensional
one-parameter theorem, there are an additive coordinate `t` of the history and a generator `B`
with `R_{[a,b]} = exp((t_b − t_a) B)`. -/
theorem exists_generator [T2Space E] (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter E) :
    ∃ (t : ℝ ≃o ℝ) (B : E →L[ℝ] E), ∀ a b w,
      BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • B) w := by
  obtain ⟨t, R, hret, hR0, hadd, -, hcont⟩ := BR.H.one_parameter_group BR.T hH BR.htrans BR.hinv
  have hR : ∀ s, R s = BR.H.Ret (t.symm 0) (t.symm s) := fun s => by
    rw [hret]; simp
  choose L hL using fun s => BR.lin (t.symm 0) (t.symm s)
  have hLR : ∀ s w, R s w = L s w := fun s w => by rw [hR]; exact hL s w
  have hL0 : L 0 = 1 := by
    ext w; rw [← hLR, hR0]; rfl
  have hLadd : ∀ s u, L (s + u) = L s * L u := fun s u => by
    ext w; rw [← hLR, hadd, Equiv.Perm.mul_apply, ContinuousLinearMap.mul_apply, hLR, hLR]
  have hLc : ∀ w, Continuous fun s => L s w := fun w => by
    simpa only [← hLR] using hcont w
  obtain ⟨B, hB⟩ := hO L hL0 hLadd hLc
  exact ⟨t, B, fun a b w => by rw [hret, hLR, hB]⟩

/-- Every `exp(rB)` of a representation `R_{[a,b]} = exp((t_b − t_a)B)` is one of the returns. -/
theorem exp_eq_ret (t : ℝ ≃o ℝ) (B : E →L[ℝ] E)
    (hrep : ∀ a b w, BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • B) w) (r : ℝ) (w : E) :
    NormedSpace.exp (r • B) w = BR.H.Ret (t.symm 0) (t.symm r) w := by
  rw [hrep]; simp

end BlockReturn

/-- **A generator commutes with whatever commutes with its whole group.** -/
theorem generator_comm (B g : E →L[ℝ] E) (h : ∀ r : ℝ, g * NormedSpace.exp (r • B) =
    NormedSpace.exp (r • B) * g) : g * B = B * g := by
  have hE : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • B)) B 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
  have h1 : HasDerivAt (fun r : ℝ => g * NormedSpace.exp (r • B)) (g * B) 0 := hE.const_mul g
  have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • B) * g) (B * g) 0 := hE.mul_const g
  have : (fun r : ℝ => g * NormedSpace.exp (r • B)) = fun r => NormedSpace.exp (r • B) * g :=
    funext h
  rw [this] at h1
  exact h1.unique h2

namespace PrimitiveRealization

open Matrix Block Density Hist QEG.TT

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : PrimitiveRealization hODE M n)

/-- **The mode data from the history return.** Given the sign frame of the block (`ds = s₀e⁰`,
`ξ = t₀e¹`, helicity plane `A, B`, irreducible block) and the history return of the block,
natural under the transverse rotations and preserving the recorded block form, with a returned
datum whose orbit solves the block equation in some normalization of the additive coordinate, the
return data of `ModeData` (`Bg`, `nat`, `pres`, `u₀`, `hist`) are obtained from the return:
`Bg` is a generator of the return (`exists_generator`). -/
theorem ModeData.ofReturn (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) {ds ξ : Idx n → ℝ}
    (F Finv : Matrix (Idx n) (Idx n) ℝ) (F_inv : Finv * F = 1) (σ : Idx n → ℝ)
    (σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1) (frame : Fᵀ * R.G * F = diagonal σ) (A B : Fin n)
    (hAB : A ≠ B)
    (irr : ∀ U : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
      (∀ h ∈ U, hᵀ = h ∧ (!![σ (.inr A), 0; 0, σ (.inr B)] * h).trace = 0) →
      (∀ Λ : Matrix (Fin 2) (Fin 2) ℝ,
        Λᵀ * !![σ (.inr A), 0; 0, σ (.inr B)] * Λ = !![σ (.inr A), 0; 0, σ (.inr B)] →
        Λ.det = 1 → ∀ h ∈ U, Λ * h * Λᵀ ∈ U) →
      U = ⊥ ∨ ∀ h : Matrix (Fin 2) (Fin 2) ℝ, hᵀ = h →
        (!![σ (.inr A), 0; 0, σ (.inr B)] * h).trace = 0 → h ∈ U)
    (s0 t0 : ℝ) (hds : ds = Finvᵀ *ᵥ kv s0 0) (hξ : ξ = Finvᵀ *ᵥ kv 0 t0)
    (BR : BlockReturn (EuclideanSpace ℝ (Fin 2)))
    (nat_R : ∀ a b θ w, BR.H.Ret a b (rotW θ w) = rotW θ (BR.H.Ret a b w))
    (pres_R : ∀ a b v w, R.blockB Finv A B s0 0 (BR.H.Ret a b v) (BR.H.Ret a b w) =
      R.blockB Finv A B s0 0 v w)
    (hhist : ∀ (t : ℝ ≃o ℝ) (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ a b w, BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w) →
      ∃ κ : ℝ, ∃ u₀, u₀ ≠ 0 ∧
        R.IsBlockHistory Finv A B s0 t0 fun s => NormedSpace.exp (s • (κ • Gen)) u₀) :
    ∃ md : R.ModeData ds ξ, md.F = F ∧ md.σ = σ ∧ md.A = A ∧ md.B = B ∧
      ∃ (t : ℝ ≃o ℝ) (κ : ℝ) (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
        md.Bg = κ • Gen ∧ ∀ a b w, BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w := by
  obtain ⟨t, Gen, hrep⟩ := BR.exists_generator hH hO
  obtain ⟨κ, u₀, hu₀, hh⟩ := hhist t Gen hrep
  have hexp : ∀ (s : ℝ) w, NormedSpace.exp (s • (κ • Gen)) w =
      BR.H.Ret (t.symm 0) (t.symm (s * κ)) w := fun s w => by
    rw [smul_smul, BR.exp_eq_ret t Gen hrep]
  refine ⟨{
    F := F
    Finv := Finv
    F_inv := F_inv
    σ := σ
    σ_sign := σ_sign
    frame := frame
    A := A
    B := B
    hAB := hAB
    irr := irr
    s0 := s0
    t0 := t0
    hds := hds
    hξ := hξ
    Bg := κ • Gen
    nat := fun θ => ?_
    pres := fun s v w => ?_
    u₀ := u₀
    u₀_ne := hu₀
    hist := hh }, rfl, rfl, rfl, rfl, t, κ, Gen, rfl, hrep⟩
  · refine generator_comm _ _ fun r => ?_
    ext w : 1
    simp only [ContinuousLinearMap.mul_apply]
    rw [hexp, hexp, nat_R]
  · rw [hexp, hexp, pres_R]

end PrimitiveRealization

end QEG.PaperI
