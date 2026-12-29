module

public import Mathlib

/-!
# Conserved split of the response fraction (Paper V, Theorem 13.18)

The covariant divergence acting on symmetric tensors is a derivation over functions:
`∇_μ(f T^{μν}) = (∂_μ f) T^{μν} + f ∇_μ T^{μν}` (Leibniz rule). Abstractly: an additive map `div` from tensor fields `T`
to vector fields `V`, a module structure of functions `F` on both, and a pairing `grad f • T` with
`div (f • T) = gradT f T + f • div T`. From it and `div T_m = 0`:

* `split_divergence`: `∇·T_coh = −Q`, `∇·T_sh = Q`, `Q = (∇𝒳)·T_m/6`, and the sum is conserved;
* `density_split`: on a common comoving dust frame `0 ≤ ρ_sh/ρ_m = 𝒳/6 ≤ 1/6` and `0 ≤ ρ_sh/ρ_coh = 𝒳/(6−𝒳) ≤ 1/5`
  for `0 ≤ 𝒳 ≤ 1`.
-/

@[expose] public section

namespace QEG.PaperVN.ConservedSplit

variable {F T V : Type*} [CommRing F] [AddCommGroup T] [Module F T] [AddCommGroup V] [Module F V]

/-- **The conserved split** (Thm 13.18): with a Leibniz divergence and a conserved `T_m`, the coherent and shear parts
`(1 − 𝒳/6)T_m`, `(𝒳/6)T_m` exchange the current `Q = gradT (𝒳/6) T_m`, and their sum is conserved. -/
theorem split_divergence (div : T →+ V) (gradT : F → T → V)
    (hleib : ∀ (f : F) (t : T), div (f • t) = gradT f t + f • div t)
    (hgrad : ∀ (f g : F) (t : T), gradT (f + g) t = gradT f t + gradT g t)
    (hconst : ∀ t : T, gradT 1 t = 0)
    (Tm : T) (hTm : div Tm = 0) (x6 : F) :
    div ((1 - x6) • Tm) = -gradT x6 Tm ∧ div (x6 • Tm) = gradT x6 Tm ∧
      div ((1 - x6) • Tm + x6 • Tm) = 0 := by
  have hsh : div (x6 • Tm) = gradT x6 Tm := by rw [hleib, hTm, smul_zero, add_zero]
  have hneg : gradT (-x6) Tm = -gradT x6 Tm := by
    have h := hgrad x6 (-x6) Tm
    rw [add_neg_cancel] at h
    have h0 : gradT 0 Tm = 0 := by
      have := hgrad 0 0 Tm; rw [add_zero] at this; exact left_eq_add.mp this
    rw [h0] at h; exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hcoh : div ((1 - x6) • Tm) = -gradT x6 Tm := by
    rw [hleib, hTm, smul_zero, add_zero, sub_eq_add_neg, hgrad, hconst, zero_add, hneg]
  refine ⟨hcoh, hsh, ?_⟩
  rw [map_add, hcoh, hsh, neg_add_cancel]

/-- **The density split** (Thm 13.18, eq. `reservoirbound`): for `0 ≤ 𝒳 ≤ 1` and `ρ_m > 0`, on a common comoving
frame `ρ_sh = (𝒳/6)ρ_m`, `ρ_coh = (1 − 𝒳/6)ρ_m` obey `0 ≤ ρ_sh/ρ_m = 𝒳/6 ≤ 1/6` and
`0 ≤ ρ_sh/ρ_coh = 𝒳/(6 − 𝒳) ≤ 1/5`. -/
theorem density_split {X ρm : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hρ : 0 < ρm) :
    (0 ≤ (X / 6 * ρm) / ρm ∧ (X / 6 * ρm) / ρm = X / 6 ∧ X / 6 ≤ 1 / 6) ∧
      (0 ≤ (X / 6 * ρm) / ((1 - X / 6) * ρm) ∧ (X / 6 * ρm) / ((1 - X / 6) * ρm) = X / (6 - X) ∧
        X / (6 - X) ≤ 1 / 5) := by
  have h6 : 0 < 6 - X := by linarith
  have hc : 0 < (1 - X / 6) * ρm := mul_pos (by linarith) hρ
  refine ⟨⟨by positivity, by field_simp, by linarith⟩, ⟨div_nonneg (by positivity) hc.le, ?_, ?_⟩⟩
  · field_simp
  · rw [div_le_div_iff₀ h6 (by norm_num)]; linarith

end QEG.PaperVN.ConservedSplit
