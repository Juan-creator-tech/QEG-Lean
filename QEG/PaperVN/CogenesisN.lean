module

public import Mathlib

/-!
# Paper V, cogenesis equilibrium and decoupling: the analytic core of the certificate

* `occupation_antitone`: the integrands `u²/(4 sinh²(E/2))` (bosons) and `u²/(4 cosh²(E/2))`
  (fermions) of the asymmetry coefficients `χ_∓` decrease with `E = (u² + x²)^{1/2}`, so `χ_∓` decrease
  with `x`; on a cell `[x_a, x_b]` their range is `[χ(x_b), χ(x_a)]`.
* `linear_enclosure_upper`, `linear_enclosure_lower`: for the decoupling equation
  `D' = −A(x)(D − G(x))` with `A ≥ 0` and `G ≤ G⁺` (resp. `G ≥ G⁻`) on a step, with `Φ' = A`,
  `D(b) − G⁺ ≤ (D(a) − G⁺) e^{−(Φ(b) − Φ(a))}` (resp. `≥` with `G⁻`). These are the steps of the
  interval integration of the transfer kinetics (CITED: computer certificate).
-/

@[expose] public section

namespace QEG.PaperVN.Cogenesis

open Real Set

theorem sinh_sq_antitone : StrictMonoOn (fun E : ℝ => Real.sinh (E / 2) ^ 2) (Ici 0) := by
  intro a ha b hb hab
  have h1 : Real.sinh (a / 2) < Real.sinh (b / 2) := Real.sinh_strictMono (by linarith)
  have h0 : 0 ≤ Real.sinh (a / 2) := Real.sinh_nonneg_iff.mpr (by simp at ha; linarith)
  simp only; nlinarith

theorem cosh_sq_mono : StrictMonoOn (fun E : ℝ => Real.cosh (E / 2) ^ 2) (Ici 0) := by
  intro a ha b hb hab
  have h1 : Real.cosh (a / 2) < Real.cosh (b / 2) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg (by simp at ha; linarith), abs_of_nonneg (by simp at hb; linarith)]
    linarith
  have h0 : 0 ≤ Real.cosh (a / 2) := (Real.cosh_pos _).le
  simp only; nlinarith

/-- The occupation weights decrease with `x` at fixed `u`. -/
theorem occupation_antitone (u x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hu : u ≠ 0) :
    u ^ 2 / (4 * Real.sinh (Real.sqrt (u ^ 2 + y ^ 2) / 2) ^ 2) ≤
        u ^ 2 / (4 * Real.sinh (Real.sqrt (u ^ 2 + x ^ 2) / 2) ^ 2) ∧
      u ^ 2 / (4 * Real.cosh (Real.sqrt (u ^ 2 + y ^ 2) / 2) ^ 2) ≤
        u ^ 2 / (4 * Real.cosh (Real.sqrt (u ^ 2 + x ^ 2) / 2) ^ 2) := by
  have hE : Real.sqrt (u ^ 2 + x ^ 2) ≤ Real.sqrt (u ^ 2 + y ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hp : 0 < Real.sqrt (u ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < Real.sinh (Real.sqrt (u ^ 2 + x ^ 2) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have := sinh_sq_antitone.monotoneOn (show (0:ℝ) ≤ _ from hp.le) (show (0:ℝ) ≤ _ from hp.le.trans hE) hE
    linarith
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have := cosh_sq_mono.monotoneOn (show (0:ℝ) ≤ _ from hp.le) (show (0:ℝ) ≤ _ from hp.le.trans hE) hE
    linarith

/-- **Upper enclosure of one step** of `D' = −A(D − G)`. -/
theorem linear_enclosure_upper {D A G Φ : ℝ → ℝ} {a b Gp : ℝ} (hab : a ≤ b)
    (hD : ∀ x ∈ Icc a b, HasDerivAt D (-(A x) * (D x - G x)) x)
    (hΦ : ∀ x ∈ Icc a b, HasDerivAt Φ (A x) x)
    (hA : ∀ x ∈ Icc a b, 0 ≤ A x) (hG : ∀ x ∈ Icc a b, G x ≤ Gp) :
    D b - Gp ≤ (D a - Gp) * Real.exp (-(Φ b - Φ a)) := by
  set F := fun x => (D x - Gp) * Real.exp (Φ x)
  have hF : ∀ x ∈ Icc a b, HasDerivAt F (A x * (G x - Gp) * Real.exp (Φ x)) x := by
    intro x hx
    have := ((hD x hx).sub_const Gp).mul ((hΦ x hx).exp)
    convert this using 1; ring
  have hmono : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun x hx => (hF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hF x (interior_subset hx)).deriv]
      have := hA x (interior_subset hx); have := hG x (interior_subset hx)
      have := Real.exp_pos (Φ x)
      nlinarith [mul_nonneg (hA x (interior_subset hx)) (Real.exp_pos (Φ x)).le]
  have h := hmono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  simp only [F] at h
  have he : Real.exp (-(Φ b - Φ a)) = Real.exp (Φ a) / Real.exp (Φ b) := by
    rw [neg_sub, Real.exp_sub]
  rw [he, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  exact h

/-- **Lower enclosure of one step**. -/
theorem linear_enclosure_lower {D A G Φ : ℝ → ℝ} {a b Gm : ℝ} (hab : a ≤ b)
    (hD : ∀ x ∈ Icc a b, HasDerivAt D (-(A x) * (D x - G x)) x)
    (hΦ : ∀ x ∈ Icc a b, HasDerivAt Φ (A x) x)
    (hA : ∀ x ∈ Icc a b, 0 ≤ A x) (hG : ∀ x ∈ Icc a b, Gm ≤ G x) :
    (D a - Gm) * Real.exp (-(Φ b - Φ a)) ≤ D b - Gm := by
  have := linear_enclosure_upper (D := fun x => -D x) (G := fun x => -G x) (Gp := -Gm) hab
    (fun x hx => by have := (hD x hx).neg; convert this using 1; ring) hΦ hA
    (fun x hx => by have := hG x hx; linarith)
  linarith

/-- **Relativistic value of the equilibrium ratio** (remark after Prop 12.14): with every species
massless (`χ_+(0) = 1/6`, `χ_-(0) = 1/3`), six quark flavours (`g = 6`), three charged leptons
(`g = 2`), three neutrinos, the `W^±` (`g = 3`) and the six charged characters, neutrality and
`L/(B + q) = −2/5` give `μ_Q = −47/139`, `B = 77/139` and `R = 278/77`. -/
theorem relativistic_ratio :
    let μQ : ℚ := -47 / 139
    let μL : ℚ := 11 / 3 * μQ + 1 / 3
    11 / 3 * μQ - μL = -1 / 3 ∧
      (-1 + 2 / 5 * (1 / 3)) * μQ + 3 / 2 * μL = -(2 / 5) * (2 / 3 + 2) ∧
      2 / (2 / 3 + 1 / 3 * μQ) = 278 / 77 := by
  norm_num

end QEG.PaperVN.Cogenesis
