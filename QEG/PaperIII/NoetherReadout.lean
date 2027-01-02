module

public import Mathlib
public import QEG.PaperIII.ClosureAssembly

/-!
# Paper III, Definition «Metric readouts» (iii): the Noether readout

For the two-derivative metric action `ζ∫√−g R + S_m` with `ζ = c³/(16πG)`, the metric variation is
`E = ζ𝔊 − ½T`, where `𝔊 = −δ(√−g R)/δg` is the Einstein density and `T` the source density. The
diffeomorphism identity of the gravitational term is `div 𝔊 = 0` (contracted Bianchi identity). The
Noether readout is the coefficient `k` of that identity's source: on shell `𝔊 = kT`, and
`div T = 0`.

* `noether_conservation`: on shell the source is conserved (`div T = 0`);
* `noether_coefficient`: the coefficient is unique, `k = 1/(2ζ)`;
* `noether_readout`: the coupling read from it, `G_N = c³k/(8π)`, equals the Einstein–Hilbert
  readout `G = c³/(16πζ)`; together with `einstein_hilbert_coefficient` the four readouts of
  Thm 10.2 carry one coefficient.
-/

@[expose] public section
namespace QEG.PaperIII.NoetherReadout

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Conservation from the diffeomorphism identity**: if `div 𝔊 = 0` and `ζ𝔊 − ½T = 0`, then
`div T = 0`. -/
theorem noether_conservation (div : V →ₗ[ℝ] W) (𝔊 T : V) (ζ : ℝ) (hB : div 𝔊 = 0)
    (hE : ζ • 𝔊 - (1 / 2 : ℝ) • T = 0) : div T = 0 := by
  have hT : T = (2 * ζ) • 𝔊 := by
    have : (1 / 2 : ℝ) • T = ζ • 𝔊 := (sub_eq_zero.mp hE).symm
    calc T = (2 : ℝ) • ((1 / 2 : ℝ) • T) := by rw [smul_smul]; norm_num
      _ = (2 * ζ) • 𝔊 := by rw [this, smul_smul]
  rw [hT, map_smul, hB, smul_zero]

/-- **The Noether coefficient is unique**: on shell `𝔊 = kT` with `T ≠ 0` forces `k = 1/(2ζ)`. -/
theorem noether_coefficient (𝔊 T : V) (ζ k : ℝ) (hζ : ζ ≠ 0) (hT : T ≠ 0)
    (hE : ζ • 𝔊 - (1 / 2 : ℝ) • T = 0) (hk : 𝔊 = k • T) : k = 1 / (2 * ζ) := by
  rw [hk, smul_smul, sub_eq_zero, ← sub_eq_zero, ← sub_smul] at hE
  have h : ζ * k - 1 / 2 = 0 := (smul_eq_zero.mp hE).resolve_right hT
  field_simp; linarith

/-- **The Noether readout equals the Einstein–Hilbert readout**: with `ζ = c³/(16πG)`, the coupling
read from the Noether coefficient, `c³k/(8π)`, is `G`. -/
theorem noether_readout (𝔊 T : V) (c G k : ℝ) (hc : 0 < c) (hG : 0 < G) (hT : T ≠ 0)
    (hE : (c ^ 3 / (16 * Real.pi * G)) • 𝔊 - (1 / 2 : ℝ) • T = 0) (hk : 𝔊 = k • T) :
    c ^ 3 * k / (8 * Real.pi) = G := by
  have hpi := Real.pi_pos
  have hζ : c ^ 3 / (16 * Real.pi * G) ≠ 0 := by positivity
  rw [noether_coefficient 𝔊 T _ k hζ hT hE hk]
  field_simp; ring

end QEG.PaperIII.NoetherReadout
