module

public import QEG.PaperI.HistoryRealization
public import QEG.PaperI.HistoryClause
public import QEG.PaperI.ReturnGenerator

/-!
# Paper I, Prop. «Formal content of the reflexive clause» ⇒ the mode data of a block

The history return of Proposition «Formal content of the reflexive clause» (`HistoryReturn`) is
the source of the return data that `ModeData` uses (`Bg`, `nat`, `pres`, `hist`). Here the passage
is made:

* `Cited.FiniteDimOneParameter`: a strongly continuous one-parameter group of linear maps of a
  finite-dimensional space is `exp(sB)` (Engel–Nagel, *One-Parameter Semigroups for Linear
  Evolution Equations*, Thm. I.2.9 with Thm. I.3.7; Hille–Phillips). Cited.
* `BlockReturn`: the history return of the block `W`, by linear maps (`R_{[a,b]} ∈ GL(W)`, l. 620),
  built from the histories of the datum; the composite law comes from the junction sentence (l. 622–627),
  `𝒯` is the group of automorphisms of the returns (`HistoryReturn.preserving`), and its transitivity comes
  from the postulate for the positions of the history (`positions_transitive`, l. 629–634).
* `BlockReturn.exists_generator`: an additive coordinate `t` and a generator `B` with
  `R_{[a,b]} = exp((t_b − t_a) B)`.
* `BlockReturn.exp_eq_ret`: every `exp(rB)` is one of the returns.
* `generator_comm`: if every `exp(rB)` commutes with `g`, then `B` commutes with `g`.
* `PrimitiveRealization.ModeData.ofReturn`: the mode data of a block, with `Bg`, `nat`, `pres` and
  `hist` obtained from the return: naturality of the return under the transverse rotations
  (primitive congruence, l. 683–686) up to orientation, from which exact commutation is derived (l. 2587–2590),
  preservation of the recorded block form (`recorded_form_preserved`, l. 686–688), and a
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

/-- The group `𝒯` of the orientation-preserving homeomorphisms of the history that are automorphisms of its
complete data, the returns. -/
def HistoryReturn.preserving {W : Type*} [TopologicalSpace W] (H : HistoryReturn W) :
    Subgroup (ℝ ≃o ℝ) where
  carrier := {σ | ∀ a b, H.Ret (σ a) (σ b) = H.Ret a b}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {s t} hs ht a b => (hs (t a) (t b)).trans (ht a b)
  inv_mem' := fun {s} hs a b => by
    have := hs (s⁻¹ a) (s⁻¹ b)
    rw [show s (s⁻¹ a) = a from s.apply_symm_apply a, show s (s⁻¹ b) = b from s.apply_symm_apply b]
      at this
    exact this.symm

open Classical in
/-- The positions along the unmarked history. No clock, source or boundary mark distinguishes one from
another, so they have one description; the quantities are «carried from `r` by an automorphism of the
history data». -/
noncomputable def positionWorld (Bearer : Type) {W : Type} [TopologicalSpace W] (H : HistoryReturn W) :
    World where
  B := Bearer
  ι := ℝ
  X _ := ℝ
  D _ := Unit
  desc _ _ := ()
  O r p := if ∃ σ ∈ H.preserving, σ r = p then 1 else 0

/-- **`𝒯` acts transitively on the history**, from the postulate. -/
theorem positions_transitive {Bearer W : Type} [TopologicalSpace W] {H : HistoryReturn W}
    (h : (positionWorld Bearer H).SingleSubstrate) (a b : ℝ) : ∃ σ ∈ H.preserving, σ a = b := by
  classical
  have h1 := World.no_uncaused_difference h a (x := a) (y := b) rfl
  by_contra hno
  have h0 : ∃ σ ∈ H.preserving, σ a = a := ⟨1, one_mem _, rfl⟩
  simp only [positionWorld, if_pos h0, if_neg hno] at h1
  exact one_ne_zero h1

/-- A form recorded on the block, before and after a return. A return that delivered another form would
replace the recorded one by an unrecorded datum; the two readings have one description. -/
noncomputable def recordedFormWorld (Bearer : Type) {W : Type} (Q : W → W → ℝ) (Ret : ℝ → ℝ → W → W) :
    World where
  B := Bearer
  ι := (ℝ × ℝ) × (W × W)
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O i returned := if returned then Q (Ret i.1.1 i.1.2 i.2.1) (Ret i.1.1 i.1.2 i.2.2) else Q i.2.1 i.2.2

/-- **A return preserves a recorded form**: `T*H = H`, from the postulate. -/
theorem recorded_form_preserved {Bearer W : Type} {Q : W → W → ℝ} {Ret : ℝ → ℝ → W → W}
    (h : (recordedFormWorld Bearer Q Ret).SingleSubstrate) (a b : ℝ) (v w : W) :
    Q (Ret a b v) (Ret a b w) = Q v w := by
  simpa [recordedFormWorld] using
    World.no_uncaused_difference h ((a, b), (v, w)) (x := true) (y := false) rfl

/-- **The history return of a block** (Proposition «Formal content of the reflexive clause», history
clause). `hist a w` is the history of the retained datum that is `w` at the point `a`.
* `junction`: at the junction of two segments the datum is the recorded datum of the same bearer, not a
  replacement, so the history continued from it is the same history;
* `cont`: a regular history is a continuous curve (`R_resp`);
* `lin`: `R_{[a,b]} ∈ GL(W)`;
* `single`: the postulate for the positions of the history (`positionWorld`).
The composite law, the group `𝒯` and its transitivity are derived. -/
structure BlockReturn (Bearer : Type) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  hist : ℝ → E → ℝ → E
  start : ∀ a w, hist a w a = w
  junction : ∀ a b w, hist b (hist a w b) = hist a w
  cont : ∀ w, Continuous fun p : ℝ × ℝ => hist p.1 w p.2
  lin : ∀ a b, ∃ L : E →L[ℝ] E, ∀ w, hist a w b = L w
  single : (positionWorld Bearer (HistoryReturn.ofHistories hist start junction cont)).SingleSubstrate

/-- The return `R_{[a,b]}` of the block, with the composite law. -/
def BlockReturn.H {Bearer E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (BR : BlockReturn Bearer E) : HistoryReturn E :=
  HistoryReturn.ofHistories BR.hist BR.start BR.junction BR.cont

namespace BlockReturn

variable {Bearer E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (BR : BlockReturn Bearer E)

/-- **The generator of the return.** With Hölder's theorem and the finite-dimensional
one-parameter theorem, there are an additive coordinate `t` of the history and a generator `B`
with `R_{[a,b]} = exp((t_b − t_a) B)`. -/
theorem exists_generator [T2Space E] (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter E) :
    ∃ (t : ℝ ≃o ℝ) (B : E →L[ℝ] E), ∀ a b w,
      BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • B) w := by
  obtain ⟨t, R, hret, hR0, hadd, -, hcont⟩ := 
    BR.H.one_parameter_group BR.H.preserving hH (positions_transitive BR.single) fun _ h => h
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

theorem rotW_norm (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ‖rotW θ w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, (rotW_apply θ w).1, (rotW_apply θ w).2]
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem rotW_continuous (w : EuclideanSpace ℝ (Fin 2)) : Continuous fun θ => rotW θ w := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.continuous_iff.mpr
    (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun θ => rotW θ w 0
    simp only [(rotW_apply _ w).1]; fun_prop
  · change Continuous fun θ => rotW θ w 1
    simp only [(rotW_apply _ w).2]; fun_prop

/-- **The mode data from the history return.** Given the sign frame of the block (`ds = s₀e⁰`,
`ξ = t₀e¹`, helicity plane `A, B`, primitive pole content of the block) and the history return of the block,
natural under the transverse rotations up to the unmarked orientation of the history, with the block form as
a recorded datum, and with a returned
datum whose orbit solves the block equation in some normalization of the additive coordinate, the
return data of `ModeData` (`Bg`, `nat`, `pres`, `u₀`, `hist`) are obtained from the return:
`Bg` is a generator of the return (`exists_generator`). -/
theorem ModeData.ofReturn (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) {ds ξ : Idx n → ℝ}
    (F Finv : Matrix (Idx n) (Idx n) ℝ) (F_inv : Finv * F = 1) (σ : Idx n → ℝ)
    (σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1) (frame : Fᵀ * R.G * F = diagonal σ) (A B : Fin n)
    (hAB : A ≠ B)
    (pair : 3 ≤ n → σ (.inr A) = σ (.inr B))
    (unmarked : n = 2 → UnmarkedBlock hODE !![σ (.inr A), 0; 0, σ (.inr B)])
    (s0 t0 : ℝ) (hds : ds = Finvᵀ *ᵥ kv s0 0) (hξ : ξ = Finvᵀ *ᵥ kv 0 t0)
    (BR : BlockReturn M.Bearer (EuclideanSpace ℝ (Fin 2)))
    (nat_R : ∀ θ, (∀ a b w, BR.H.Ret a b (rotW θ w) = rotW θ (BR.H.Ret a b w)) ∨
      ∀ a b w, BR.H.Ret a b (rotW θ w) = rotW θ (BR.H.Ret b a w))
    (single_form : (recordedFormWorld M.Bearer (fun v w => R.blockB Finv A B s0 0 v w)
      fun a b w => BR.H.Ret a b w).SingleSubstrate)
    (hhist : ∀ (t : ℝ ≃o ℝ) (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ a b w, BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w) →
      ∃ κ : ℝ, 0 < κ ∧ ∃ u₀, u₀ ≠ 0 ∧
        R.IsBlockHistory Finv A B s0 t0 fun s => NormedSpace.exp (s • (κ • Gen)) u₀) :
    ∃ md : R.ModeData ds ξ, md.F = F ∧ md.σ = σ ∧ md.A = A ∧ md.B = B ∧
      ∃ (t : ℝ ≃o ℝ) (κ : ℝ) (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
        md.Bg = κ • Gen ∧ ∀ a b w, BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w := by
  obtain ⟨t, Gen, hrep⟩ := BR.exists_generator hH hO
  obtain ⟨κ, -, u₀, hu₀, hh⟩ := hhist t Gen hrep
  have hexp : ∀ (s : ℝ) w, NormedSpace.exp (s • (κ • Gen)) w =
      BR.H.Ret (t.symm 0) (t.symm (s * κ)) w := fun s w => by
    rw [smul_smul, BR.exp_eq_ret t Gen hrep]
  have hexp' : ∀ (s : ℝ) w, NormedSpace.exp ((-s) • (κ • Gen)) w =
      BR.H.Ret (t.symm (s * κ)) (t.symm 0) w := fun s w => by
    rw [hrep, smul_smul]; simp
  -- the return commutes with the rotations: the character is continuous and `1` at the identity
  have hsign : ∀ θ ∈ (Set.univ : Set ℝ),
      (∀ w ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))), (κ • Gen) (rotW θ w) =
        rotW θ ((κ • Gen) w)) ∨
      ∀ w ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))), (κ • Gen) (rotW θ w) =
        -rotW θ ((κ • Gen) w) := by
    intro θ _
    refine generator_sign (κ • Gen) (rotW θ) ⊤ ?_
    rcases nat_R θ with h | h
    · exact Or.inl fun r w _ => by rw [hexp, hexp, h]
    · exact Or.inr fun r w _ => by rw [hexp, hexp', h]
  obtain ⟨χ, hc, hv, h1, hχ⟩ := character_continuous (κ • Gen) ⊤ (fun θ w => rotW θ w)
    rotW_continuous (fun θ => map_zero _) Set.univ (fun θ _ w => rotW_norm θ w) 0
    (fun w => by ext i; fin_cases i <;> simp [rotW_apply]) hsign
  have hcomm : ∀ θ, rotW θ * (κ • Gen) = (κ • Gen) * rotW θ := fun θ => by
    ext w : 1
    have := hχ θ (Set.mem_univ _) w Submodule.mem_top
    rw [character_connected hc (fun x => hv x (Set.mem_univ _)) h1 θ, one_smul] at this
    exact this.symm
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
    pair := pair
    unmarked := unmarked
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
  · exact hcomm θ
  · rw [hexp, hexp]; exact recorded_form_preserved single_form _ _ v w

end PrimitiveRealization

end QEG.PaperI
