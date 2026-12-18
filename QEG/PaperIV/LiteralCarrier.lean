module

public import Mathlib
public import QEG.PaperIV.Volumetric
public import QEG.PaperIV.Carrier
public import QEG.Principle.SelectedInstances

/-!
# Paper IV: the primitive potential of the literal carrier, forced by the principle

Proposition `cor:linearconsistency` and Corollary `cor:volumetric`, read on the single-substrate
principle of Paper I.

* The candidates for the bare on-site quadratic term are the quadratic functions of the
  symmetric strain (`OnSite`), on which the rotations of the literal spatial carrier act. At every
  stage of the rotation substrate (`QEG.Principle.transverseSubstrate 3`, no direction marked) a
  physical candidate is rotation invariant (`physical_invariant`).
* `onsite_forced`: the only physical candidate that is a quadratic form, gives no mass to the TT
  plane (the massless primitive tensor pole) and carries the generated vacuum-cell trace weight
  `c₂` is `c₂ I₁²`: a `Forced` identification in the sense of `QEG.Principle`, proved by
  contradiction through the classification of invariant quadratic forms
  (`QEG.PaperIV.Volumetric.so3_invariant_volumetric`).
* `TraceData`, `TraceCandidate`, `trace_weight_selected`, `onsite_weight_forced`: the trace weight
  is itself selected: among the generated candidates `c_Q/3` (comparison, read on site), `0`
  (primitive law) and `c₂` (vacuum cell), only `c₂` is nonzero with the vacuum cell present and below
  the fast window, so `c₂I₁²` is `Forced` with no input weight.
* `Vlit`, `pure_trace`, `ray`, `hessian_origin`, `hessian_traceless`: the literal potential
  `V₀ + c₂I₁² + c₄Q_src²` restricts on pure-trace strains to `V₀ + c₂I₁² + c₄I₁⁴`, and its Hessian
  at the homogeneous origin is `2c₂I₁²`, zero on every traceless direction.
-/

@[expose] public section

namespace QEG.PaperIV.LiteralCarrier

open Matrix QEG.Principle QEG.Readings QEG.PaperIV.Volumetric

/-- Symmetric strains of the spatial carrier. -/
abbrev Sym3 := {E : Volumetric.M3 // Eᵀ = E}

/-- A rotation acts on strains by `E ↦ R E Rᵀ`. -/
def rotSym (R : SO 3) (E : Sym3) : Sym3 :=
  ⟨(R : Volumetric.M3) * E.1 * (R : Volumetric.M3)ᵀ, by rw [transpose_mul, transpose_mul, transpose_transpose, E.2,
    Matrix.mul_assoc]⟩

theorem rotSym_mul (R S : SO 3) (E : Sym3) : rotSym (R * S) E = rotSym R (rotSym S E) := by
  apply Subtype.ext; simp [rotSym, transpose_mul, Matrix.mul_assoc]

theorem rotSym_one (E : Sym3) : rotSym 1 E = E := by
  apply Subtype.ext; simp [rotSym]

/-- On-site quadratic functions of the strain: the candidates for the bare algebraic potential. -/
@[ext] structure OnSite where
  /-- The value on each symmetric strain. -/
  q : Sym3 → ℝ

noncomputable instance : SMul (SO 3) OnSite := ⟨fun R Q => ⟨fun E => Q.q (rotSym R⁻¹ E)⟩⟩

noncomputable instance : MulAction (SO 3) OnSite where
  one_smul Q := by ext E; show Q.q (rotSym 1⁻¹ E) = Q.q E; rw [inv_one, rotSym_one]
  mul_smul R S Q := by
    ext E; show Q.q (rotSym (R * S)⁻¹ E) = Q.q (rotSym S⁻¹ (rotSym R⁻¹ E))
    rw [_root_.mul_inv_rev, rotSym_mul]

/-- A physical on-site form at a stage of the rotation substrate is rotation invariant. -/
theorem physical_invariant {k : ℕ} {Q : OnSite} (hQ : Physical ((transverseSubstrate 3).stage k) Q)
    (R : SO 3) (E : Sym3) : Q.q (rotSym R E) = Q.q E := by
  have hR : R⁻¹ ∈ ((transverseSubstrate 3).stage k).Aut := by
    rw [transverse_stage_top]; trivial
  have e := congrArg (fun P : OnSite => P.q E) (hQ R⁻¹ hR)
  change Q.q (rotSym R⁻¹⁻¹ E) = Q.q E at e
  rwa [inv_inv] at e

/-- The TT strain `diag(1, -1, 0)` (transverse to `e₃`, traceless) and the unit strain. -/
def ttStrain : Sym3 := ⟨diagonal ![1, -1, 0], diagonal_transpose _⟩
def unitStrain : Sym3 := ⟨1, transpose_one⟩

/-- The conditions on the bare on-site quadratic term, besides physicality: it is a quadratic
form; it gives no mass to the TT plane (the massless primitive tensor pole of a previous
manuscript); and its trace weight is the generated vacuum-cell weight `c₂ = ρ_vac/2`, the only
value an available construction produces on site. -/
def OnSiteCompat (c₂ : ℝ) (Q : OnSite) : Prop :=
  (∃ B : LinearMap.BilinForm ℝ Volumetric.M3, (∀ E F, B E F = B F E) ∧ ∀ E : Sym3, Q.q E = B E.1 E.1) ∧
    Q.q ttStrain = 0 ∧ Q.q unitStrain = 9 * c₂

/-- The volumetric on-site form `c₂ I₁²`. -/
noncomputable def volForm (c₂ : ℝ) : OnSite := ⟨fun E => c₂ * E.1.trace ^ 2⟩

theorem trace_rot (R : SO 3) (E : Volumetric.M3) : ((R : Volumetric.M3) * E * (R : Volumetric.M3)ᵀ).trace = E.trace := by
  rw [trace_mul_cycle, SO_transpose_mul, Matrix.one_mul]

/-- **The bare algebraic quadratic term of the literal carrier is forced** (Prop.
`cor:linearconsistency`(ii), Cor. `cor:volumetric`): at every stage of the rotation substrate the
only physical on-site quadratic term compatible with the massless TT pole and with the generated
vacuum-cell weight is `c₂ I₁²`. -/
theorem onsite_forced (c₂ : ℝ) (k : ℕ) :
    Forced ((transverseSubstrate 3).stage k) (OnSiteCompat c₂) (volForm c₂) := by
  refine forced_of_contradiction ?_ ?_ ?_
  · intro R _; ext E
    show c₂ * (rotSym R⁻¹ E).1.trace ^ 2 = c₂ * E.1.trace ^ 2
    simp only [rotSym, trace_rot]
  · refine ⟨⟨c₂ • (LinearMap.mk₂ ℝ (fun E F : Volumetric.M3 => E.trace * F.trace) (fun _ _ _ => by
        simp [trace_add, add_mul]) (fun _ _ _ => by simp [trace_smul, mul_assoc])
        (fun _ _ _ => by simp [trace_add, mul_add]) (fun _ _ _ => by
        simp [trace_smul]; ring)), fun E F => by
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul]; ring, fun E => by
        simp only [volForm, LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul]; ring⟩, ?_, ?_⟩
    · simp [volForm, ttStrain, Matrix.trace, Fin.sum_univ_three]
    · simp [volForm, unitStrain]; ring
  · rintro Q hQ ⟨⟨B, hB, hQB⟩, hTT, hone⟩ hne
    apply hne
    have hinv : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ E : Volumetric.M3, Eᵀ = E →
        B (R * E * Rᵀ) (R * E * Rᵀ) = B E E := by
      intro R hR E hE
      have := physical_invariant hQ ⟨R, hR⟩ ⟨E, hE⟩
      rw [hQB, hQB] at this; exact this
    have hfd : fd B 1 (-1) 0 = 0 := by have := hTT; rw [hQB] at this; exact this
    obtain ⟨qv, hqv⟩ := so3_invariant_volumetric B hB hinv hfd
    have hval : ∀ E : Sym3, Q.q E = qv * E.1.trace ^ 2 := fun E => by
      rw [hQB]; exact hqv E.1 (by
        rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact E.2)
    have hq : qv = c₂ := by
      have := hval unitStrain
      rw [hone] at this
      simp [unitStrain] at this; linarith
    ext E; rw [hval, hq]; rfl

/-- The literal potential `V_lit = V₀ + c₂I₁² + c₄Q_src²`, `Q_src = I₁² + I₂`. -/
noncomputable def Qsrc (E : Volumetric.M3) : ℝ := inv1 E ^ 2 + inv2 E
noncomputable def Vlit (V₀ c₂ c₄ : ℝ) (E : Volumetric.M3) : ℝ := V₀ + c₂ * inv1 E ^ 2 + c₄ * Qsrc E ^ 2

/-- On pure-trace strains `E = (x/3)·1` the literal potential is the scalar-port polynomial
`f(I₁) = V₀ + c₂I₁² + c₄I₁⁴` (eq. `volumetricpotential`). -/
theorem pure_trace (V₀ c₂ c₄ x : ℝ) :
    Vlit V₀ c₂ c₄ ((x / 3) • (1 : Volumetric.M3)) = V₀ + c₂ * x ^ 2 + c₄ * x ^ 4 := by
  have h1 : inv1 ((x / 3) • (1 : Volumetric.M3)) = x := by
    simp [inv1, trace_smul, Matrix.trace_one]
  have h2 : inv2 ((x / 3) • (1 : Volumetric.M3)) = 0 := by
    simp [inv2, tracefree, trace_smul, Matrix.trace_one]
  simp only [Vlit, Qsrc, h1, h2]; ring

/-- Along a ray `t h` the literal potential is `V₀ + c₂t²I₁(h)² + c₄t⁴Q_src(h)²`. -/
theorem ray (V₀ c₂ c₄ t : ℝ) (h : Volumetric.M3) :
    Vlit V₀ c₂ c₄ (t • h) = V₀ + c₂ * inv1 h ^ 2 * t ^ 2 + c₄ * Qsrc h ^ 2 * t ^ 4 := by
  have h1 : inv1 (t • h) = t * inv1 h := by simp [inv1, trace_smul]
  have h2 : inv2 (t • h) = t ^ 2 * inv2 h := by
    have := invariants_scaling t h
    exact this.2.1
  simp only [Vlit, Qsrc, h1, h2]; ring

/-- **The Hessian at the homogeneous origin** (Prop. `cor:linearconsistency`): along every
direction `h` the second derivative of `V_lit(t h)` at `t = 0` is `2c₂ I₁(h)²`; it vanishes on
every traceless direction, the TT planes included, and the quartic adds no mass. -/
theorem hessian_origin (V₀ c₂ c₄ : ℝ) (h : Volumetric.M3) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => Vlit V₀ c₂ c₄ (s • h)) t)
      (2 * c₂ * inv1 h ^ 2) (0 : ℝ) := by
  have hd : (fun t : ℝ => deriv (fun s : ℝ => Vlit V₀ c₂ c₄ (s • h)) t) =
      fun t => 2 * c₂ * inv1 h ^ 2 * t + 4 * c₄ * Qsrc h ^ 2 * t ^ 3 := by
    funext t
    simp_rw [ray]
    have h2 := hasDerivAt_pow 2 t
    have h4 := hasDerivAt_pow 4 t
    have : HasDerivAt (fun s : ℝ => V₀ + c₂ * inv1 h ^ 2 * s ^ 2 + c₄ * Qsrc h ^ 2 * s ^ 4)
        (2 * c₂ * inv1 h ^ 2 * t + 4 * c₄ * Qsrc h ^ 2 * t ^ 3) t := by
      have := ((h2.const_mul (c₂ * inv1 h ^ 2)).const_add V₀).add (h4.const_mul (c₄ * Qsrc h ^ 2))
      convert this using 1; push_cast; ring
    exact this.deriv
  rw [hd]
  have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂ * inv1 h ^ 2)).add
    ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * c₄ * Qsrc h ^ 2))
  convert this using 1
  · funext y; simp
  · simp

theorem hessian_traceless (V₀ c₂ c₄ : ℝ) (h : Volumetric.M3) (hh : h.trace = 0) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => Vlit V₀ c₂ c₄ (s • h)) t) 0 (0 : ℝ) := by
  have := hessian_origin V₀ c₂ c₄ h
  rwa [show inv1 h = 0 from hh, sq, mul_zero, mul_zero] at this

/-! ### The trace weight selected among the generated candidates -/

/-- The generated data that fix the on-site trace weight (Prop. `cor:linearconsistency`(ii)):
the comparison stiffness `c_Q`, the vacuum-cell weight `c₂ = ρ_vac/2 > 0` and the fast edge gap
`E_*`. The homogeneous trace is a retained zero character, below the fast window (`c₂ < E_*`),
while the trace restriction `c_Q/3` of the comparison, read on site, is at the fast edge
(`E_* ≤ c_Q/3`). -/
structure TraceData where
  cQ : ℝ
  c₂ : ℝ
  Estar : ℝ
  hvac : 0 < c₂
  hwindow : c₂ < Estar
  hfast : Estar ≤ cQ / 3

/-- The candidates for the trace weight are the values of the available constructions: the trace
restriction `c_Q/3` of the comparison, the primitive law (no on-site value, `0`) and the vacuum
cell `c₂`. -/
def TraceCandidate (D : TraceData) (a : ℝ) : Prop := a = D.cQ / 3 ∨ a = 0 ∨ a = D.c₂

/-- The conditions on the on-site term with an unspecified generated trace weight `a`: a quadratic
form with no TT mass, whose trace weight is a generated candidate, nonzero in the presence of the
vacuum cell, and below the fast window (the homogeneous trace is a retained zero character). -/
def OnSiteCompatGen (D : TraceData) (Q : OnSite) : Prop :=
  ∃ a, TraceCandidate D a ∧ 0 < a ∧ a < D.Estar ∧ OnSiteCompat a Q

/-- Only the vacuum-cell value survives among the generated candidates. -/
theorem trace_weight_selected (D : TraceData) {a : ℝ} (hc : TraceCandidate D a) (hpos : 0 < a)
    (hwin : a < D.Estar) : a = D.c₂ := by
  have := D.hfast
  rcases hc with h | h | h
  · exfalso; linarith
  · exfalso; linarith
  · exact h

/-- **The on-site term with its trace weight selected** (Prop. `cor:linearconsistency`(ii), the
weight `c₂` no longer an input): at every stage of the rotation substrate the only physical on-site
quadratic term with no TT mass whose trace weight is a generated candidate, nonzero in the presence
of the vacuum cell and below the fast window, is `c₂I₁²` with the vacuum-cell weight. The
alternatives `c_Q/3` (a fast trace gap, against the retained zero character) and `0` (against the
vacuum-cell value) are excluded by contradiction. -/
theorem onsite_weight_forced (D : TraceData) (k : ℕ) :
    Forced ((transverseSubstrate 3).stage k) (OnSiteCompatGen D) (volForm D.c₂) := by
  have h₀ := onsite_forced D.c₂ k
  refine forced_of_contradiction h₀.1 ⟨D.c₂, Or.inr (Or.inr rfl), D.hvac, D.hwindow, h₀.2.1⟩ ?_
  rintro Q hQ ⟨a, hc, hpos, hwin, hcomp⟩ hne
  have ha := trace_weight_selected D hc hpos hwin
  subst ha
  exact hne (h₀.2.2 Q hQ hcomp)

end QEG.PaperIV.LiteralCarrier
