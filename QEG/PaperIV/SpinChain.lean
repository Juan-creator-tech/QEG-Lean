module

public import Mathlib

/-!
# Paper IV, Section 6: complements

* `stereo_parity`: the inverse stereographic map `h(x) = (|x|² − 1, 2x)/(1 + |x|²)` satisfies
  `h(−x) = P̂ h(x)` with `P̂ = diag(1, −1, −1, −1)` (Prop 6.4);
* `quaternion_conj_pow`: conjugation commutes with powers of a unit quaternion (Prop 6.4);
* `unit_mode`: for `n = 1`, `F₁ = F₂ = exp(−∫₀^r m)` solves the radial zero-mode system with
  `ℓ = b = 0` (Thm 6.9).
-/

@[expose] public section

namespace QEG.PaperIV.SpinChain

/-- **Parity of the inverse stereographic projection** (Prop 6.4). -/
theorem stereo_parity (s : ℝ) (x : Fin 3 → ℝ) (hs : s = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :
    let h := fun y : Fin 3 → ℝ => ![(s - 1) / (1 + s), 2 * y 0 / (1 + s), 2 * y 1 / (1 + s),
      2 * y 2 / (1 + s)]
    h (-x) = fun i => (![1, -1, -1, -1] : Fin 4 → ℝ) i * h x i := by
  intro h; funext i; fin_cases i <;> simp [h] <;> ring

/-- Conjugation commutes with powers (`h_k(−x) = P̂h_k(x)`, Prop 6.4). -/
theorem quaternion_conj_pow (ζ : Quaternion ℝ) (k : ℕ) : star (ζ ^ k) = (star ζ) ^ k :=
  star_pow ζ k

/-- **The unit zero mode** (Thm 6.9, radial model, `n = 1`, `ℓ = b = 0`): if `E' = −mE`, then
`(F₁, F₂) = (E, E)` solves `F₁' + mF₂ = 0`, `F₂' + mF₁ = 0`. -/
theorem unit_mode {E m : ℝ → ℝ} {r : ℝ} (hE : HasDerivAt E (-(m r) * E r) r) :
    HasDerivAt E (-(m r * E r)) r ∧ (-(m r) * E r) + m r * E r = 0 := by
  refine ⟨by simpa [neg_mul] using hE, by ring⟩

/-- `E(r) = exp(−∫₀^r m)` satisfies `E' = −mE` for continuous `m`. -/
theorem exp_mode {m : ℝ → ℝ} (hm : Continuous m) (r : ℝ) :
    HasDerivAt (fun r => Real.exp (-∫ s in (0 : ℝ)..r, m s))
      (-(m r) * Real.exp (-∫ s in (0 : ℝ)..r, m s)) r := by
  have hI : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, m s) (m r) r :=
    intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
      (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt
  have := (hI.neg).exp
  simpa [mul_comm] using this

end QEG.PaperIV.SpinChain
