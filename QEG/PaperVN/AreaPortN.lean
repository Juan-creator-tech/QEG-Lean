module

public import Mathlib

/-!
# Negligible population of the character `111` (Paper V, Lemma 12.19 (vi))

Gravitational production per Hubble time yields `n₁₁₁/s ≲ (k_BT/M_Pc²)³` (Planck-suppressed production, CITED);
for `k_BT ≤ 100 E_* ≤ 2082 GeV` and `M_P c² ≥ 1.2208·10¹⁹ GeV` this is below `10⁻⁴⁷`.
-/

@[expose] public section

namespace QEG.PaperVN.AreaPort

/-- **The gravitational yield of the character `111` is below `10⁻⁴⁷`.** -/
theorem gravitational_yield {T MP : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 2082) (hMP : 1.2208e19 ≤ MP) :
    (T / MP) ^ 3 < 1e-47 := by
  have hMP0 : 0 < MP := by linarith
  have h1 : T / MP ≤ 2082 / 1.2208e19 := by
    rw [div_le_div_iff₀ hMP0 (by norm_num)]; nlinarith
  have h0 : 0 ≤ T / MP := div_nonneg hT0 hMP0.le
  calc (T / MP) ^ 3 ≤ (2082 / 1.2208e19) ^ 3 := pow_le_pow_left₀ h0 h1 3
    _ < 1e-47 := by norm_num

end QEG.PaperVN.AreaPort
