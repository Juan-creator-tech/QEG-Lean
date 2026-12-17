module

public import QEG.Principle.GlobalSubstrate
public import QEG.Unmarked
public import QEG.Gravity.AtlasDerivation
public import QEG.Gravity.StorageDomain

/-!
# Further results of Papers I–III at the stages of the one substrate

The principle hypotheses of these results (a stage containing the reversal, unit-free records, no
recorded labels) are discharged by the sectors of `qegSubstrate`.

* `qeg_history_action` (Thm. 5.1 of Paper I): on the closed histories, where the reversal of
  histories is the reversal of the substrate, a physical accumulated response of an odd elementary
  response vanishes (`qeg_circulation`), so the response is the difference of a history action.
  The accumulated response of the reversed history is minus the original (`accumulated_reverse`).
* `qeg_scalar_zero`, `qeg_stationary_flat` (Prop. 3.7, unit-free records): a scalar curvature
  physical in the sector of the zeros vanishes, and a stationary undirected comparison field is
  flat.
* `qeg_atlas_generator`, `qeg_ultralocal_storage` (Paper III): weights physical in the sector of
  labels are constant.
* `qeg_scalar_principal`, `qeg_no_linear_invariant`, `qeg_phase_quadratic` (Paper II): frame
  invariance in the sector of spacetime frames.
* `qeg_isotropic_directions`, `qeg_storage_domain` (Paper III): isotropy of directions and the
  ball domain in the sectors of directions and of regions of space.
-/

@[expose] public section

open QEG.Readings QEG.Connection Matrix

namespace QEG.Principle

/-! ## Accumulated response along reversed histories -/

section Histories

variable {C : Type*}

theorem accumulated_cons (a : C → C → ℝ) (x : C) (l : List C) :
    QEG.accumulated a (x :: l) = (match l.head? with | some y => a x y | none => 0) +
      QEG.accumulated a l := by
  cases l with
  | nil => simp [QEG.accumulated]
  | cons y rest => simp [QEG.accumulated]

theorem accumulated_append_single (a : C → C → ℝ) (l : List C) (z : C) :
    QEG.accumulated a (l ++ [z]) = QEG.accumulated a l +
      (match l.getLast? with | some y => a y z | none => 0) := by
  induction l with
  | nil => simp [QEG.accumulated]
  | cons x l ih =>
    rw [List.cons_append, accumulated_cons, accumulated_cons, ih]
    cases l with
    | nil => simp [QEG.accumulated]
    | cons y rest => simp; ring

theorem accumulated_reverse (a : C → C → ℝ) (hodd : ∀ x y, a y x = -a x y) (l : List C) :
    QEG.accumulated a l.reverse = -QEG.accumulated a l := by
  induction l with
  | nil => simp [QEG.accumulated]
  | cons x l ih =>
    rw [List.reverse_cons, accumulated_append_single, ih, accumulated_cons,
      List.getLast?_reverse]
    cases l.head? with
    | none => simp
    | some y => simp only; rw [hodd x y]; ring

/-- Closed histories: polygonal histories that end where they begin. -/
def ClosedHist (C : Type*) := {l : List C // l.head? = l.getLast?}

/-- The reversal of closed histories. -/
def revHist (C : Type*) : Equiv.Perm (ClosedHist C) where
  toFun l := ⟨l.val.reverse, by rw [List.head?_reverse, List.getLast?_reverse, l.property]⟩
  invFun l := ⟨l.val.reverse, by rw [List.head?_reverse, List.getLast?_reverse, l.property]⟩
  left_inv l := Subtype.ext (List.reverse_reverse _)
  right_inv l := Subtype.ext (List.reverse_reverse _)

end Histories

/-- The stages of the labels of `m` slots are the initial stage: nothing is recorded about which
label is which. -/
theorem label_stage (m k : ℕ) : (regionSubstrate (Fin m)).stage k = QEG.initialStage (Fin m) :=
  stage_ext (region_stage_top (Fin m) k)

section OnSubstrate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W]
  {k : ℝ} {ρ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E}
  {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

/-- **Theorem 5.1 of Paper I at the stages of the one substrate.** If the response accumulated
along closed histories is physical in the sector of closed histories and the elementary response
is odd under reversal of a step, the response is the difference of a scalar history action. -/
theorem qeg_history_action {C : Type} (a : C → C → ℝ) (hodd : ∀ x y, a y x = -a x y) (n : ℕ)
    (hphys : InvariantFun (stageMap (sHist ι W k ρ ψ (revHist C) Hp).proj
      ((qegSubstrate ι W k ρ ψ (revHist C) Hp).stage n))
      (fun γ : ClosedHist C => QEG.accumulated a γ.val)) (x₀ : C) :
    ∃ 𝒮 : C → ℝ, ∀ x y, a x y = 𝒮 y - 𝒮 x := by
  have hz : ∀ γ : ClosedHist C, QEG.accumulated a γ.val = 0 :=
    qeg_circulation n _ (fun γ => by exact accumulated_reverse a hodd γ.val) hphys
  exact QEG.history_action a hodd (fun l hl => hz ⟨l, hl⟩) x₀

variable {Γ : Type} {rev : Equiv.Perm Γ}

/-- **No scalar curvature at the stages of the one substrate.** A scalar curvature field physical
in the sector of the zeros, where every scale is a relabelling, vanishes. -/
theorem qeg_scalar_zero {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (G : (κ → ℝ) → Matrix κ κ ℝ)
    (hs : Physical (stageMap (sPole ι W k ρ ψ rev Hp).proj ((qegSubstrate ι W k ρ ψ rev Hp).stage n))
      (⟨scalar G⟩ : CurvField κ)) (x : κ → ℝ) : scalar G x = 0 := by
  rw [(sPole ι W k ρ ψ rev Hp).stage_eq] at hs
  exact scalar_zero_of_unitfree (r := poleSubstrate.record n) (fun _ _ => rfl) G
    ((physical_iff_generated _ _).mp hs) x

/-- **Flatness of the stationary substrate at the stages of the one substrate.** A stationary
comparison field with no direction relative to the local comparison and whose scalar curvature is
physical in the sector of the zeros is flat. -/
theorem qeg_stationary_flat {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (G : (κ → ℝ) → Matrix κ κ ℝ) (hG : ∀ a b, ContDiff ℝ 2 (fun y => G y a b))
    (hsym : ∀ y, (G y)ᵀ = G y) (hdet : ∀ y, (G y).det ≠ 0)
    (hdir : ∀ x, Generated (Matrix κ κ ℝ)ˣ (⟨G x⟩ : Cmp κ)
      (⟨fun a b c d => ∑ α, G x a α * riemann G x α b c d⟩ : T4 κ))
    (hs : Physical (stageMap (sPole ι W k ρ ψ rev Hp).proj ((qegSubstrate ι W k ρ ψ rev Hp).stage n))
      (⟨scalar G⟩ : CurvField κ))
    (hn : 2 ≤ Fintype.card κ) (x : κ → ℝ) : riemann G x = 0 := by
  rw [(sPole ι W k ρ ψ rev Hp).stage_eq] at hs
  exact stationary_flat_generated G hG hsym hdet hdir (r := poleSubstrate.record n)
    (fun _ _ => rfl) ((physical_iff_generated _ _).mp hs) hn x

/-- **Uniform atlas weights at the stages of the one substrate.** A weight on the three
incidence directions that is physical in the sector of three labels is constant, so the Haar
compressed incidence generator acts on each character by twice its weight. -/
theorem qeg_atlas_generator (n : ℕ) (κ : Fin 3 → ℝ)
    (hphys : Physical (stageMap (sLabels ι W k ρ ψ rev Hp 3).proj
      ((qegSubstrate ι W k ρ ψ rev Hp).stage n)) κ) (σ c : Fin 3 → Bool) :
    ∑ i, κ i * (QEG.Gravity.Alpha.walsh σ c - QEG.Gravity.Alpha.walsh σ
      (QEG.Gravity.Alpha.flipAt c i)) = 2 * κ 0 * (QEG.Gravity.Alpha.wt σ : ℝ) *
        QEG.Gravity.Alpha.walsh σ c := by
  rw [(sLabels ι W k ρ ψ rev Hp 3).stage_eq, label_stage] at hphys
  exact QEG.Gravity.Atlas.atlas_generator κ hphys σ c

/-- **Ultralocal storage at the stages of the one substrate.** A diagonal storage whose diagonal
is physical in the sector of `m` labels is a common multiple of the sum of squares. -/
theorem qeg_ultralocal_storage (n m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ)
    (hdiag : ∀ i j, i ≠ j → M i j = 0)
    (hphys : Physical (stageMap (sLabels ι W k ρ ψ rev Hp m).proj
      ((qegSubstrate ι W k ρ ψ rev Hp).stage n)) (fun i => M i i)) (i₀ : Fin m) (f : Fin m → ℝ) :
    ∑ i, ∑ j, f i * M i j * f j = M i₀ i₀ * ∑ i, f i ^ 2 := by
  rw [(sLabels ι W k ρ ψ rev Hp m).stage_eq, label_stage] at hphys
  exact QEG.Gravity.StorageDomain.ultralocal_storage m M hdiag hphys i₀ f

/-- **The principal tensor at the stages of the one substrate.** A symmetric tensor physical in
the sector of spacetime frames is a multiple of `η`. -/
theorem qeg_scalar_principal {n : ℕ} (hn : 1 ≤ n) (A : QEG.Readings.M4) (hs : ∀ i j, A i j = A j i)
    (hA : Physical (stageMap (sFrame ι W k ρ ψ rev Hp).proj ((qegSubstrate ι W k ρ ψ rev Hp).stage n))
      (⟨A⟩ : Tensor2)) : A = A 0 0 • QEG.PaperII.gmat := by
  rw [(sFrame ι W k ρ ψ rev Hp).stage_eq] at hA
  exact frame_scalar_principal hn A hs hA

/-- **No linear invariant of the phase two-form at the stages of the one substrate.** -/
theorem qeg_no_linear_invariant {n : ℕ} (hn : 1 ≤ n) (L : QEG.Readings.M4 →ₗ[ℝ] ℝ)
    (hinv : InvariantFun (stageMap (sFrame ι W k ρ ψ rev Hp).proj
      ((qegSubstrate ι W k ρ ψ rev Hp).stage n)) (fun t : Tensor2 => L t.A))
    (f : QEG.Readings.M4) (hf : fᵀ = -f) : L f = 0 := by
  rw [(sFrame ι W k ρ ψ rev Hp).stage_eq] at hinv
  exact frame_no_linear_invariant hn L hinv f hf

/-- **The quadratic invariants of the phase two-form at the stages of the one substrate.** -/
theorem qeg_phase_quadratic {n : ℕ} (hn : 1 ≤ n) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : ∀ a b, q a b = q b a)
    (hinv : InvariantFun (stageMap (sFrame ι W k ρ ψ rev Hp).proj
      ((qegSubstrate ι W k ρ ψ rev Hp).stage n))
      (fun t : Tensor2 => QEG.PaperII.quad q (QEG.PaperII.coords t.A)))
    (f : QEG.Readings.M4) (hf : fᵀ = -f) :
    QEG.PaperII.quad q (QEG.PaperII.coords f) = q 3 3 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 -
      f 0 1 ^ 2 - f 0 2 ^ 2 - f 0 3 ^ 2) + 2 * q 0 3 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 +
        f 0 3 * f 1 2) := by
  rw [(sFrame ι W k ρ ψ rev Hp).stage_eq] at hinv
  exact frame_phase_quadratic hn q hs hinv f hf

/-- **Isotropy of directions at the stages of the one substrate.** -/
theorem qeg_isotropic_directions (n : ℕ) (μ : MeasureTheory.Measure (Fin 3 → ℝ))
    (hprob : MeasureTheory.IsProbabilityMeasure μ) (hsph : ∀ᵐ v ∂μ, ∑ i, v i ^ 2 = 1)
    (hphys : Physical (stageMap (sDir ι W k ρ ψ rev Hp).proj ((qegSubstrate ι W k ρ ψ rev Hp).stage n))
      (⟨μ⟩ : DirMeasure)) : QEG.PaperIII.IsotropicDirections μ := by
  rw [(sDir ι W k ρ ψ rev Hp).stage_eq] at hphys
  exact direction_isotropic n μ hprob hsph hphys

/-- **The storage domain at the stages of the one substrate.** -/
theorem qeg_storage_domain (n : ℕ) (D : Set QEG.Green.E3) (hopen : IsOpen D)
    (hbdd : Bornology.IsBounded D) (hconn : IsPreconnected D) (h0 : (0 : QEG.Green.E3) ∈ D)
    (hphys : Physical (stageMap (sSpace ι W k ρ ψ rev Hp).proj
      ((qegSubstrate ι W k ρ ψ rev Hp).stage n)) (⟨D⟩ : Domain)) :
    ∃ R : ℝ, 0 < R ∧ D = Metric.ball 0 R := by
  rw [(sSpace ι W k ρ ψ rev Hp).stage_eq] at hphys
  exact storage_domain_stage n D hopen hbdd hconn h0 hphys

end OnSubstrate

end QEG.Principle
