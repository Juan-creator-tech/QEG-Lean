module

public import Mathlib

/-!
# Paper V, Proposition 12.22: thermal determination of the partition

* `responses`: with `χ_+(0) = 1/6` per chiral fermion state and `χ_-(0) = 1/3` per complex boson
  state, the hypercharge responses are `3·(10/3)·(1/6) = 5/3` (families) and `2·(1/4)·(1/3) = 1/6`
  (doublet), the isospin responses `3·2·(1/6) = 1`, `1/6` and `2·1·(1/3) = 2/3`: `G_YY = G_33 = 11/6`;
* `neutrality_solution`: `4/3 + (a+c)u − cw = 0`, `(a+c)w − cu = 0` give
  `u = −(4/3)(a+c)/(a(a+2c))`;
  (uniqueness; existence and the values at `h = 0`, `h = 3/2` and `h → ∞` are `neutrality`,
  `visible_ratio_zero`, `partition_at_closing`, `partition_limit` in `PaperV/DarkSector`);
* `partition_window`: with the certified `X₆(y) ∈ [1.8068, 1.8277]` for `k_BT ∈ [120, 135]` GeV,
  `x = −L/(B + X₆)` lies in `(0.3963, 0.4002)`.
-/

@[expose] public section

namespace QEG.PaperVN.ThermalPartition

theorem responses :
    3 * (6 * (1 / 6) ^ 2 + 3 * (2 / 3) ^ 2 + 3 * (1 / 3) ^ 2 + 2 * (1 / 2) ^ 2 + 1 * 1 ^ 2) * (1 / 6) +
        2 * (1 / 2) ^ 2 * (1 / 3) = (11 / 6 : ℚ) ∧
      3 * (6 * (1 / 2) ^ 2 + 2 * (1 / 2) ^ 2) * (1 / 6) + 2 * (1 / 2) ^ 2 * (1 / 3) +
        2 * 1 ^ 2 * (1 / 3) = (11 / 6 : ℚ) := by
  constructor <;> norm_num

theorem neutrality_solution (a c u w : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (h1 : 4 / 3 + (a + c) * u - c * w = 0) (h2 : (a + c) * w - c * u = 0) :
    u = -(4 / 3) * (a + c) / (a * (a + 2 * c)) := by
  have hac : 0 < a + c := by linarith
  have hw : w = c * u / (a + c) := by field_simp; linarith
  rw [hw] at h1
  have hpos : 0 < a * (a + 2 * c) := by positivity
  field_simp at h1 ⊢
  nlinarith [h1]

theorem partition_window (X : ℝ) (h1 : 1.8068 ≤ X) (h2 : X ≤ 1.8277) :
    0.3963 < (1423 / 1562) / (1102 / 2343 + X) ∧ (1423 / 1562) / (1102 / 2343 + X) < 0.4002 := by
  have hp : 0 < 1102 / 2343 + X := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end QEG.PaperVN.ThermalPartition
