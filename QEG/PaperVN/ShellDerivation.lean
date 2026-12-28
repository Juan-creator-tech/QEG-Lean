module

public import Mathlib
public import QEG.N.Gravity.ShellFactors

/-!
# Paper V: the shell factor as a second-order zero-point shift

Supp. Prop. `prop:qeguvquarticbeta`, proof: the shell factor attached to two internal legs is the
energy denominator of the second Feshbach term.

* `E2`, `zero_point_eq`: the zero-point energy `½(Ω₊ + Ω₋)` of two oscillators of frequencies
  `a, b` coupled by `g q₁q₂`, through the trace and determinant of `K = [[a², g], [g, b²]]`
  (normal modes: the ground energy of a positive quadratic Hamiltonian is half the sum of its
  normal frequencies, standard);
* `E2'`, `hasDerivAt_E2`, `hasDerivAt_E2'`: `E''(0) = -1/(2ab(a+b))`;
* `shell_term_second_order`: the shell term `1/(ab(a+b))` of `Gravity.Shell.term` is
  `-2E''(0)` at the frequencies `√(|σ| + μ)` of the two fast modes.
-/

open Real

@[expose] public section

namespace QEG.PaperVN.ShellDerivation

/-- Ground energy of two oscillators of frequencies `a, b` coupled by `g q₁q₂`, written through the
trace and determinant of the frequency matrix `K = [[a², g], [g, b²]]`. -/
noncomputable def E2 (a b g : ℝ) : ℝ := 1 / 2 * √(a ^ 2 + b ^ 2 + 2 * √(a ^ 2 * b ^ 2 - g ^ 2))

/-- **Normal modes**: if `Ω₊, Ω₋ ≥ 0` are the normal frequencies (`Ω₊² + Ω₋² = tr K`,
`Ω₊²Ω₋² = det K`), the zero-point energy `½(Ω₊ + Ω₋)` is `E2 a b g`. -/
theorem zero_point_eq (a b g Ωp Ωm : ℝ) (hp : 0 ≤ Ωp) (hm : 0 ≤ Ωm)
    (htr : Ωp ^ 2 + Ωm ^ 2 = a ^ 2 + b ^ 2) (hdet : Ωp ^ 2 * Ωm ^ 2 = a ^ 2 * b ^ 2 - g ^ 2) :
    1 / 2 * (Ωp + Ωm) = E2 a b g := by
  unfold E2
  have h1 : √(a ^ 2 * b ^ 2 - g ^ 2) = Ωp * Ωm := by
    rw [← hdet, show Ωp ^ 2 * Ωm ^ 2 = (Ωp * Ωm) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h1, ← htr, show Ωp ^ 2 + Ωm ^ 2 + 2 * (Ωp * Ωm) = (Ωp + Ωm) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- The first derivative of the zero-point energy in the coupling. -/
noncomputable def E2' (a b g : ℝ) : ℝ :=
  -g / (2 * √(a ^ 2 * b ^ 2 - g ^ 2) * √(a ^ 2 + b ^ 2 + 2 * √(a ^ 2 * b ^ 2 - g ^ 2)))

theorem hasDerivAt_E2 (a b g : ℝ) (hg : g ^ 2 < a ^ 2 * b ^ 2) :
    HasDerivAt (E2 a b) (E2' a b g) g := by
  have hD : 0 < a ^ 2 * b ^ 2 - g ^ 2 := by linarith
  have hsD : 0 < √(a ^ 2 * b ^ 2 - g ^ 2) := Real.sqrt_pos.mpr hD
  have hS : 0 < a ^ 2 + b ^ 2 + 2 * √(a ^ 2 * b ^ 2 - g ^ 2) := by positivity
  have h1 : HasDerivAt (fun x => a ^ 2 * b ^ 2 - x ^ 2) (-(2 * g)) g := by
    simpa using (hasDerivAt_pow 2 g).const_sub (a ^ 2 * b ^ 2)
  have h2 := h1.sqrt hD.ne'
  have h3 := (h2.const_mul 2).const_add (a ^ 2 + b ^ 2)
  have h4 := (h3.sqrt hS.ne').const_mul (1 / 2)
  unfold E2 E2'
  convert h4 using 1
  field_simp

theorem hasDerivAt_E2' (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (E2' a b) (-(1 / (2 * a * b * (a + b)))) 0 := by
  have hab : 0 < a ^ 2 * b ^ 2 := by positivity
  -- E2' g = -g * F g with F continuous at 0, F 0 = 1/(2ab(a+b))
  set F : ℝ → ℝ := fun g =>
    1 / (2 * √(a ^ 2 * b ^ 2 - g ^ 2) * √(a ^ 2 + b ^ 2 + 2 * √(a ^ 2 * b ^ 2 - g ^ 2))) with hF
  have hEq : E2' a b = fun g => -g * F g := by
    funext g; simp only [E2', hF]; ring
  have hF0 : F 0 = 1 / (2 * a * b * (a + b)) := by
    simp only [hF]
    have e1 : √(a ^ 2 * b ^ 2 - 0 ^ 2) = a * b := by
      rw [show a ^ 2 * b ^ 2 - 0 ^ 2 = (a * b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [e1, show a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hFc : ContinuousAt F 0 := by
    have hc : Continuous (fun g : ℝ =>
        2 * √(a ^ 2 * b ^ 2 - g ^ 2) * √(a ^ 2 + b ^ 2 + 2 * √(a ^ 2 * b ^ 2 - g ^ 2))) := by
      fun_prop
    have hne : 2 * √(a ^ 2 * b ^ 2 - (0:ℝ) ^ 2) *
        √(a ^ 2 + b ^ 2 + 2 * √(a ^ 2 * b ^ 2 - (0:ℝ) ^ 2)) ≠ 0 := by
      have e1 : √(a ^ 2 * b ^ 2 - (0:ℝ) ^ 2) = a * b := by
        rw [show a ^ 2 * b ^ 2 - (0:ℝ) ^ 2 = (a * b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [e1, show a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      positivity
    exact continuousAt_const.div hc.continuousAt hne
  -- derivative of g ↦ -g * F g at 0 is -F 0
  rw [hEq]
  have := (hasDerivAt_id (0 : ℝ)).neg
  rw [hasDerivAt_iff_tendsto_slope] at this ⊢
  have hlim : Filter.Tendsto (fun g => -F g) (nhdsWithin 0 {0}ᶜ) (nhds (-F 0)) :=
    (hFc.neg).tendsto.mono_left nhdsWithin_le_nhds
  rw [hF0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : g ≠ 0 := hg
  rw [slope_def_field]
  field_simp
  simp

/-- **The shell factor is the second-order zero-point shift** (Supp. Prop. `qeguvquarticbeta`,
proof): for two fast modes of frequencies `a, b > 0` coupled by `g q_a q_b`, the coefficient of
`g²` in the zero-point energy is `E''(0)/2 = -1/(4ab(a+b))`, so the shell term
`1/(ab(a+b))` is `-4` times it (second-order energy denominator `a + b`, normalizations `1/2a`,
`1/2b` of the two excited quanta). -/
theorem shell_term_second_order (μa μb : ℝ) (σ : Fin 3 → Bool) (ha : 0 < QEG.N.Gravity.Shell.freq μa σ)
    (hb : 0 < QEG.N.Gravity.Shell.freq μb σ) :
    HasDerivAt (E2' (QEG.N.Gravity.Shell.freq μa σ) (QEG.N.Gravity.Shell.freq μb σ))
      (-(1 / 2) * QEG.N.Gravity.Shell.term μa μb σ) 0 := by
  have h := hasDerivAt_E2' _ _ ha hb
  convert h using 1
  unfold QEG.N.Gravity.Shell.term
  field_simp

end QEG.PaperVN.ShellDerivation
