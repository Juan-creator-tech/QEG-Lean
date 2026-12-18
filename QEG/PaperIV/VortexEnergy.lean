module

public import Mathlib
public import QEG.PaperIV.LimitingFlux

/-!
# Paper IV: energy of the critical vortex relative to the norm multiplier

* `augmented_split` (Thm. `thm:qegIVv46BPSRigidity`(ii)): `∫(V(q) - V(v²)) = ∫V̂(q) + V'(v²)∫(q - v²)`
  with the augmented potential `V̂`;
* `multiplier_shift`: for the physical critical vortex the multiplier term is
  `-4πnK V'(v²)/κ_Π`, from the total deficit `4πnK/κ_Π`
  (`QEG.PaperIV.LimitingFlux.total_deficit`);
* `quartic_relative`, `quartic_multiplier`, `quartic_vortex_energy` (Thm. `thm:qegIVv46BPSRigidity`(iv)):
  for the quartic `V_Π` the multiplier is `c_{2,Π} + 2c_{4,Π}v²`, `V̂ = c_{4,Π}(q - v²)²`, and on the
  critical vortex `T_{V_Π} = -4πnKc_{2,Π}/κ_Π`;
* `norm_below` (Thm. `thm:qegIVv33normdeficit`): `|Y_*|² < v²` everywhere, under the cited
  subunitarity of Bogomolny vortices (`QEG.Cited.JaffeTaubesSubunit`).
-/

@[expose] public section

namespace QEG.PaperIV.VortexEnergy

open MeasureTheory QEG.Cited QEG.PaperIV.Vortex

/-- **Splitting by the norm multiplier** (Thm. `thm:qegIVv46BPSRigidity`(ii)): with the augmented
potential `V̂(q) = V(q) - V(v²) - V'(v²)(q - v²)`, for configurations with `q - v² ∈ L¹`,
`∫(V(q) - V(v²)) = ∫V̂(q) + V'(v²) ∫(q - v²)`. -/
theorem augmented_split (V : ℝ → ℝ) (dV v2 : ℝ) (q : E2 → ℝ)
    (h1 : Integrable (fun x => V (q x) - V v2 - dV * (q x - v2)))
    (h2 : Integrable (fun x => q x - v2)) :
    ∫ x, (V (q x) - V v2) = (∫ x, (V (q x) - V v2 - dV * (q x - v2))) + dV * ∫ x, (q x - v2) := by
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul dV)]
  congr 1; funext x; ring

/-- **Energy shift of a critical vortex** (Thm. `thm:qegIVv46BPSRigidity`, with
Thm. `thm:qegIVv33normdeficit`): for the physical critical vortex `Y_* = vΦ(cx)` of a Bogomolny
solution with flux `2πn`, the multiplier term is `V'(v²) ∫(|Y_*|² - v²) = -4πn K V'(v²)/κ_Π`. -/
theorem multiplier_shift (P : CriticalData) (F : AHField) (hB : F.BogomolnyPlus) (n : ℤ)
    (hq : F.FluxQuantized n) (dV : ℝ) :
    dV * ∫ x, ((scale P.c P.v F).q x - P.v ^ 2) = -(4 * Real.pi * n * P.K * dV / P.κ) := by
  have h := LimitingFlux.total_deficit P F hB n hq
  have e : (fun x => (scale P.c P.v F).q x - P.v ^ 2) = fun x => -(P.v ^ 2 - (scale P.c P.v F).q x) := by
    funext x; ring
  rw [e, integral_neg, h]; ring


/-- **The quartic reduced potential** (Thm. `thm:qegIVv46BPSRigidity`(iv)): for
`V_Π(q) = V₀ + c₂q + c₄q²` the norm multiplier is `V_Π'(v²) = c₂ + 2c₄v²` and the augmented
potential is exactly `V̂ = c₄(q - v²)²`. -/
theorem quartic_relative (V₀ c₂ c₄ v2 q : ℝ) :
    (V₀ + c₂ * q + c₄ * q ^ 2) - (V₀ + c₂ * v2 + c₄ * v2 ^ 2) - (c₂ + 2 * c₄ * v2) * (q - v2) =
      c₄ * (q - v2) ^ 2 := by ring

theorem quartic_multiplier (V₀ c₂ c₄ v2 : ℝ) :
    HasDerivAt (fun q => V₀ + c₂ * q + c₄ * q ^ 2) (c₂ + 2 * c₄ * v2) v2 := by
  have := ((hasDerivAt_id v2).const_mul c₂).const_add V₀ |>.add ((hasDerivAt_pow 2 v2).const_mul c₄)
  convert this using 1
  · funext q; simp [Pi.add_apply]
  · norm_num; ring

/-- **Energy of the critical vortex with the quartic reduced potential**
(Thm. `thm:qegIVv46BPSRigidity`(iv)): on the physical critical vortex `Y_* = vΦ(cx)` of flux
`2πn` the energy of `V_Π` relative to its vacuum is the Bogomolny energy `πκ_Πv²n` plus the
multiplier term `-4πnK(c_{2,Π} + 2c_{4,Π}v²)/κ_Π`; at the critical coupling `8c_{4,Π}K = κ_Π²`
the two `v²` terms cancel and `T_{V_Π} = -4πnKc_{2,Π}/κ_Π`. -/
theorem quartic_vortex_energy (P : CriticalData) (F : AHField) (hs : F.Smooth)
    (hE : F.FiniteEnergy) (hB : F.BogomolnyPlus) (n : ℤ) (hq : F.FluxQuantized n) (c₂ : ℝ) :
    P.energy (scale P.c P.v F) + (c₂ + 2 * P.c₄ * P.v ^ 2) *
        ∫ x, ((scale P.c P.v F).q x - P.v ^ 2) = -(4 * Real.pi * n * P.K * c₂ / P.κ) := by
  have hFr := hs.regular
  obtain ⟨-, b2, -⟩ := F.bogomolny_bound hFr hE hq
  rw [P.energy_scale hFr, b2.mpr hB, multiplier_shift P F hB n hq]
  have hK := P.hK.ne'; have hκ := P.hκ.ne'
  have hc := P.hcrit
  field_simp
  have : P.c₄ = P.κ ^ 2 / (8 * P.K) := by field_simp; linarith
  rw [this]; field_simp; ring

end QEG.PaperIV.VortexEnergy


namespace QEG.PaperIV.VortexEnergy

open QEG.Cited QEG.PaperIV.Vortex

/-- **Mean norm below the prescribed value** (Thm. `thm:qegIVv33normdeficit`): under the cited
subunitarity, the physical critical vortex has `|Y_*|² < v²` at every point, so on every bounded
region of positive area its mean norm is below the prescribed value. -/
theorem norm_below (hJT : JaffeTaubesSubunit) (P : CriticalData) (F : AHField) (hs : F.Smooth)
    (hE : F.FiniteEnergy) (hB : F.BogomolnyPlus) (n : ℤ) (hn : n ≠ 0) (hq : F.FluxQuantized n)
    (x : E2) : (scale P.c P.v F).q x < P.v ^ 2 := by
  have h := hJT F hs hE hB n hn hq (P.c • x)
  have hv : 0 < P.v ^ 2 := pow_pos P.hv 2
  have : (scale P.c P.v F).q x = P.v ^ 2 * F.q (P.c • x) := by
    simp only [AHField.q, scale]; ring
  rw [this]; nlinarith

end QEG.PaperIV.VortexEnergy
