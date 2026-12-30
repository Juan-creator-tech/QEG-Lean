module

public import Mathlib

/-!
# Paper V, main Thm. 13.20: the record strain of the memory

`record_strain`: the scalar strain whose trace coordinate is `M` is `h^{(M)} = (M/3)𝟙₃`; a scalar
insertion `λ(M/3)𝟙` has record `λM` (so `λ = 1` when `M ≠ 0`), and every strain with record `M` differs
from `h^{(M)}` by a traceless strain (the `𝟓` shear block), which carries no record value. The cubic
density, pair amplitude, spectral coefficient, vanishing damping, threshold, transfer and share are
`Cosmology.record_TT_density`, `TT_pair_amplitude`, `TT_spectral_coefficient`, `TT_gamma_zero` and
`Partials10.pair_threshold`, `energy_transfer_pos`, `continuum_share`.
-/

@[expose] public section

namespace QEG.PaperVN.TwoTTN

/-- **The record strain.** -/
theorem record_strain (M lam : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.trace = M) :
    ((M / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = M ∧
      ((lam * (M / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = lam * M ∧
      (M ≠ 0 → ((lam * (M / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = M → lam = 1) ∧
      (X - (M / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 0 := by
  have t1 : ∀ c : ℝ, (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 3 * c := by
    intro c; simp [Matrix.trace_smul, Matrix.trace_one]; ring
  refine ⟨by rw [t1]; ring, by rw [t1]; ring, ?_, ?_⟩
  · intro hM h; rw [t1] at h
    have : (lam - 1) * M = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hM
  · rw [Matrix.trace_sub, t1, hX]; ring

end QEG.PaperVN.TwoTTN

namespace QEG.PaperVN.TwoTTN

/-- **The TT cone on the record background** (Prop. 13.19): on `−s δ_ij`, `s = 1 − M/3`, the TT density
`½(s^{-1/2}(∂₀q)² − s^{-3/2}(∂₃q)²)` has spatial-to-temporal ratio `s^{-3/2}/s^{-1/2} = s⁻¹`, the
coordinate speed squared of the null cone of the metric `−s δ_ij`: TT propagates on the light cone. -/
theorem tt_cone_ratio {s : ℝ} (hs : 0 < s) :
    s ^ (-(3 / 2 : ℝ)) / s ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
  rw [← Real.rpow_sub hs]; norm_num [Real.rpow_neg_one]

end QEG.PaperVN.TwoTTN
