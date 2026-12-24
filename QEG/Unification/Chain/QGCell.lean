module

public import QEG.Unification.Chain.QGMoments
public import QEG.Unification.Chain.QGPoleCells
public import QEG.PaperIII.ActionResponse
public import QEG.PaperIII.MetricContact

/-!
# The vacuum action cell (Paper III, Supplement Prop. «Vacuum action-cell relations», Lemma «Haar zero-character
projection»; Paper V, Prop. «Vacuum action-cell syzygies»: `ν = 1/(2πc⁶)`, `λ_vac = 1/(4πc⁵)`)

**Starting points**: the torsional block of the cell, a real inner-product fibre with the quarter turn `I₊` and the
modulus `κ_tor` (Paper III, Prop. 4.8 `response_radius`: the inverse response of the unit source has norm `κ⁻¹ = ℓ_ap`;
Thm. 4.10 `hbar_eq_area`: the action of the primitive circular orbit is `ℓ_ap²`); the common cone slope `c`; the
postulate (`one_factor`).

* `haar_mean`: the phase-invariant mean of a phase-resolved density is `(1/2π) ∫ e`, at every phase.
* `ActionCell`: the torsional block, the cone slope and the traversal speed of the primitive orbit, read with the cone
  slope (one cone).
* `cell_relations`: `ħ = ℓ_ap²`, `L_cell = c²ℓ_ap`, `ω_* = c/ℓ_ap`, `E_* = cℓ_ap`.
* `cell_syzygies`: with the Haar vacuum, `E_* = 2πρ_vac L_cell³`, `E_*²ρ_vac = 1/(2πc³)`, `ρ_vac = 1/(2πcL_cell²)`,
  `ν = 1/(2πc⁶)`, `λ_vac = 1/(4πc⁵)`; the aperture and the cell length cancel.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Real QEG.PaperI MeasureTheory

/-- **The Haar mean of a phase-resolved density** (Paper III, Supplement Lemma «Haar zero-character projection»): the
average over the compact phase group of the translates of a `2π`-periodic density is the constant `(1/2π) ∫₀^{2π} e`,
at every phase `ϑ`. -/
theorem haar_mean (e : ℝ → ℝ) (hp : Function.Periodic e (2 * π)) (ϑ : ℝ) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, e (ϑ - θ) = (1 / (2 * π)) * ∫ x in (0 : ℝ)..2 * π, e x := by
  congr 1
  rw [intervalIntegral.integral_comp_sub_left (fun x => e x) ϑ, sub_zero]
  have := hp.intervalIntegral_add_eq (ϑ - 2 * π) 0
  simpa only [sub_add_cancel, zero_add] using this

/-- **The vacuum action cell of the world.** The torsional block: a real inner-product fibre `E` with the quarter turn
`I₊` (an isometry), the torsional modulus `κ_tor > 0` and a unit vector `e₀` of the orthonormal frame circle; the
common cone slope `c > 0`; and the traversal speed of the primitive response orbit. The orbit is the return of a
positive null transverse mode and the cone is common to every retained block (Paper I, Cor. 5.14), so the speed is read
with the cone slope: a speed `λc` with `λ > 0`, `λ ≠ 1`, marks a second characteristic cone on the one carrier, and
`λ = 0` has no return and contradicts the unit-rate primitive return that defines carrier time (Paper I, Lemma 6.1)
(Paper III, Supplement, proof of the vacuum action-cell relations). This is a declared exclusion; `c` is the speed `c_l`
of the joint action (G&E). -/
structure ActionCell (𝒲 : World) where
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℝ E]
  I : E →ₗ[ℝ] E
  iso : ∀ x y, inner ℝ (I x) (I y) = inner ℝ x y
  κ : ℝ
  hκ : 0 < κ
  e₀ : E
  he₀ : ‖e₀‖ = 1
  c : ℝ
  hc : 0 < c
  speed : ℝ
  oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲

attribute [local instance] ActionCell.ng ActionCell.ip

namespace ActionCell

variable {𝒲 : World} (A : ActionCell 𝒲)

/-- the primitive response `a_* = κ⁻¹ I₊ e₀` of the unit source (Paper III, Prop. 4.8) -/
noncomputable def resp : A.E := A.κ⁻¹ • A.I A.e₀

/-- the aperture, the norm of the primitive response -/
noncomputable def ell : ℝ := ‖A.resp‖

/-- the action of the primitive circular orbit `q(θ) = a_* cos θ + I₊a_* sin θ` (Paper III, Thm. 4.10) -/
noncomputable def hbar : ℝ := (‖A.resp‖ ^ 2 + ‖A.I A.resp‖ ^ 2) / 2

/-- the angular frequency of one traversal of the orbit of arc length `2πℓ_ap` at the traversal speed -/
noncomputable def omega : ℝ := 2 * π / (2 * π * A.ell / A.speed)

/-- the one-orbit energy `E_* = ħ ω_*` (Paper III, Supplement Def. «Bulk action-cell chart» (ii)) -/
noncomputable def Estar : ℝ := A.hbar * A.omega

/-- the torsional cell length: the length of the homogeneous segment whose endpoint stiffness `c²/L` (Paper III, Lemma
«Torsional cell length» (i), the Dirichlet minimum of `½∫ c² g_J(u′, u′)`) is the torsional modulus (Paper III,
Def. «torsional cell length») -/
noncomputable def Lcell : ℝ := A.c ^ 2 / A.κ

theorem cell_stiffness : A.c ^ 2 / A.Lcell = A.κ := by
  unfold Lcell; have := A.hκ.ne'; have := A.hc.ne'; field_simp

/-- **The cell segment stores the torsional modulus** (Paper III, Lemma «Torsional cell length» (i), (ii), with
`PaperIII.segment_stiffness`): every `C¹` twist of the cell segment with `u(0) = 0`, `u(L_cell) = u_L` stores at least
`½ κ_tor u_L²`, with equality on the linear profile. -/
theorem cell_segment (u u' : ℝ → ℝ) (hu : ∀ s, HasDerivAt u (u' s) s) (hcont : Continuous u') (h0 : u 0 = 0)
    (uL : ℝ) (hend : u A.Lcell = uL) :
    A.κ * uL ^ 2 ≤ ∫ s in (0 : ℝ)..A.Lcell, A.c ^ 2 * u' s ^ 2 ∧
      ∫ _s in (0 : ℝ)..A.Lcell, A.c ^ 2 * (uL / A.Lcell) ^ 2 = A.κ * uL ^ 2 := by
  have hL : 0 < A.Lcell := by unfold Lcell; have := A.hκ; have := A.hc; positivity
  have h := PaperIII.segment_stiffness A.c A.Lcell uL hL u u' hu hcont h0 hend
  rw [A.cell_stiffness] at h
  exact h

theorem ell_eq : A.ell = A.κ⁻¹ := PaperIII.response_radius A.I A.iso A.κ A.hκ A.e₀ A.he₀

theorem ell_pos : 0 < A.ell := by rw [A.ell_eq]; exact inv_pos.2 A.hκ

/-- **The speed is the cone slope**, from the postulate. -/
theorem speed_eq (h𝒲 : 𝒲.SingleSubstrate) : A.speed = A.c := by
  have h := one_factor (A.oneCone.single h𝒲) true false
  simpa only [if_true, Bool.false_eq_true, if_false] using h

/-- **The cell scale** (Paper III, Supplement Prop. «Vacuum action-cell relations», Eq. `CellScale`), from the
postulate: `ħ = ℓ_ap²`, `L_cell = c²ℓ_ap`, `ω_* = c/ℓ_ap`, `E_* = cℓ_ap = L_cell/c`. -/
theorem cell_relations (h𝒲 : 𝒲.SingleSubstrate) :
    A.hbar = A.ell ^ 2 ∧ A.Lcell = A.c ^ 2 * A.ell ∧ A.omega = A.c / A.ell ∧ A.Estar = A.c * A.ell ∧
      A.Estar = A.Lcell / A.c := by
  have hl := A.ell_pos
  have hc := A.hc
  have hκ := A.hκ
  have hħ : A.hbar = A.ell ^ 2 := (PaperIII.hbar_eq_area A.I A.iso A.resp A.ell rfl).1
  have hL : A.Lcell = A.c ^ 2 * A.ell := by rw [Lcell, A.ell_eq, div_eq_mul_inv]
  have hω : A.omega = A.c / A.ell := by
    unfold omega; rw [A.speed_eq h𝒲]; field_simp
  have hE : A.Estar = A.c * A.ell := by
    unfold Estar; rw [hħ, hω]; field_simp
  refine ⟨hħ, hL, hω, hE, ?_⟩
  rw [hE, hL]; field_simp

/-- **The vacuum action-cell syzygies** (Paper III, Supplement Prop. «Vacuum action-cell relations»; Paper V,
Prop. «Vacuum action-cell syzygies»), from the postulate. The homogeneous vacuum carries no phase label, so its energy
in the reference volume `L_cell³` is the Haar mean of the phase-resolved cell energy `e`, whose one-orbit integral is
`E_*` (Def. «Bulk action-cell chart» (iii)); the cell coordinates are `ν = ρ_vac ℓ_ap³/E_*` and
`λ_vac = ½ ħ ρ_vac` (Def. (iv)). Then `E_* = 2πρ_vac L_cell³`, `E_*² ρ_vac = 1/(2πc³)`, `ρ_vac = 1/(2πc L_cell²)`,
`ν = 1/(2πc⁶)` and `λ_vac = 1/(4πc⁵)`. -/
theorem cell_syzygies (h𝒲 : 𝒲.SingleSubstrate) (e : ℝ → ℝ) (hp : Function.Periodic e (2 * π))
    (hE : ∫ x in (0 : ℝ)..2 * π, e x = A.Estar) (ρ : ℝ)
    (hρ : ρ * A.Lcell ^ 3 = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, e (0 - θ)) :
    A.Estar = 2 * π * ρ * A.Lcell ^ 3 ∧ A.Estar ^ 2 * ρ = 1 / (2 * π * A.c ^ 3) ∧
      ρ = 1 / (2 * π * A.c * A.Lcell ^ 2) ∧ ρ * A.ell ^ 3 / A.Estar = 1 / (2 * π * A.c ^ 6) ∧
      1 / 2 * A.hbar * ρ = 1 / (4 * π * A.c ^ 5) := by
  obtain ⟨hħ, hL, hω, hEs, hEL⟩ := A.cell_relations h𝒲
  rw [haar_mean e hp 0, hE] at hρ
  have hl := A.ell_pos
  have hc := A.hc
  have hπ := Real.pi_pos
  have hLp : 0 < A.Lcell := by rw [hL]; positivity
  have hρ' : ρ = 1 / (2 * π * A.c * A.Lcell ^ 2) := by
    rw [hEL] at hρ
    field_simp at hρ ⊢
    nlinarith [hρ, hLp, hc]
  refine ⟨?_, ?_, hρ', ?_, ?_⟩
  · rw [hρ', hEL]; field_simp
  · rw [hρ', hEL]; field_simp
  · rw [hρ', hEs, hL]; field_simp
  · rw [hρ', hħ, hL]; field_simp; norm_num

end ActionCell

end QEG.Unification.Chain
