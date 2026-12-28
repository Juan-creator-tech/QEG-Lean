module

public import Mathlib
public import QEG.N.Gravity.CarrierInputs

/-!
# Paper V: the concrete window margin of the first-block bound

Supplemental Corollary `qeguvwindowmargin`. With `γ₄ = νλ_QEG ∈ [5.227, 5.228]·10⁻⁹⁶`
(`QEG.N.Gravity.CarrierInputs.gamma_range`) and the prefactor `C_*²/(1 - ν b₋)^{3/2} ≤ 9.0001`
(`prefactor_range`):

* `BN_scale`: enlarging the window by a factor `t ≥ 1` enlarges `B_N` by at most `√t`;
* `B0_sharp`: `B₀ ≤ 6.64·10⁻⁴⁶` (printed value `6.63448·10⁻⁴⁶`);
* `window_margin`: `B₁ ≤ 9.4·10⁻⁴⁶`, `B_{10⁶} ≤ 6.65·10⁻⁴³`, and `B_N ≤ 1/5` for every
  `N ≤ 9.0·10⁸⁸`, the quarter-contraction region of Supp. Thm. `qeguvrelativederivation`.
-/

@[expose] public section

namespace QEG.PaperVN.WindowMargin

open QEG.N.Gravity

/-- **Scaling of `B_N` with the window**: enlarging the slow moment `n(N+1)` by a factor `t ≥ 1`
enlarges `B_N` by at most `√t` (the slow second moment scales as `√t`, its square root as
`t^{1/4}`, the fast term not at all). -/
theorem BN_scale {K Y2 Y3 Y4 c nN g t : ℝ} (hK : 0 ≤ K) (_hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3)
    (hY4 : 0 ≤ Y4) (hc : 0 < c) (_hn : 0 ≤ nN) (hg : 0 ≤ g) (ht : 1 ≤ t) :
    Mixing.BN K Y2 Y3 Y4 c (nN * t) g g ≤ Real.sqrt t * Mixing.BN K Y2 Y3 Y4 c nN g g := by
  have ht0 : 0 ≤ t := by linarith
  have hst : 1 ≤ Real.sqrt t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht
  have hU : Mixing.U2 c (nN * t) g = Real.sqrt t * Mixing.U2 c nN g := by
    unfold Mixing.U2
    rw [show nN * t / g = t * (nN / g) by ring, Real.sqrt_mul ht0]; ring
  have hU0 : 0 ≤ Mixing.U2 c nN g := by unfold Mixing.U2; positivity
  have hsq : Real.sqrt (Mixing.U2 c (nN * t) g) ≤ Real.sqrt t * Real.sqrt (Mixing.U2 c nN g) := by
    rw [hU, Real.sqrt_mul (by positivity)]
    gcongr
    nlinarith [Real.sq_sqrt ht0, hst]
  unfold Mixing.BN
  simp only [Nat.cast_ofNat]
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have e1 : Y4 / 4 ≤ Real.sqrt t * (Y4 / 4) := le_mul_of_one_le_left (by positivity) hst
  have e2 : 3 * Y2 * Mixing.U2 c (nN * t) g / 16 = Real.sqrt t * (3 * Y2 * Mixing.U2 c nN g / 16) := by
    rw [hU]; ring
  have e3 : Y3 * Real.sqrt (Mixing.U2 c (nN * t) g) / Real.sqrt 8 ≤
      Real.sqrt t * (Y3 * Real.sqrt (Mixing.U2 c nN g) / Real.sqrt 8) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right h8]
    nlinarith [mul_le_mul_of_nonneg_left hsq hY3]
  have hbr : Y4 / 4 + 3 * Y2 * Mixing.U2 c (nN * t) g / 16 + Y3 * Real.sqrt (Mixing.U2 c (nN * t) g) / Real.sqrt 8
      ≤ Real.sqrt t * (Y4 / 4 + 3 * Y2 * Mixing.U2 c nN g / 16 + Y3 * Real.sqrt (Mixing.U2 c nN g) / Real.sqrt 8) := by
    rw [e2]; nlinarith
  calc g * K * (Y4 / 4 + 3 * Y2 * Mixing.U2 c (nN * t) g / 16 + Y3 * Real.sqrt (Mixing.U2 c (nN * t) g) / Real.sqrt 8)
      ≤ g * K * (Real.sqrt t * (Y4 / 4 + 3 * Y2 * Mixing.U2 c nN g / 16 + Y3 * Real.sqrt (Mixing.U2 c nN g) / Real.sqrt 8)) := by
        gcongr
    _ = _ := by ring

/-- **Sharp first-block bound at the carrier point** (Supp. Cor. `qeguvwindowmargin`,
`B₀ = 6.63448·10⁻⁴⁶`): `B₀ ≤ 6.64·10⁻⁴⁶`. -/
theorem B0_sharp (γ K : ℝ) (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96) (hK0 : 0 ≤ K)
    (hK : K ≤ 9.0001) :
    Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
      ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ ≤ 6.64e-46 := by
  obtain ⟨y2, y3, y4⟩ := CarrierInputs.fast_moments
  have hγ0 : 0 < γ := by linarith
  set Y2 := (1 / 2) * Real.sqrt (42 * 44)
  set Y3 := Real.sqrt (42 * 44 * 46 / 8)
  set Y4 := (1 / 4) * Real.sqrt (42 * 44 * 46 * 48)
  have hY2 : 0 ≤ Y2 := by positivity
  have hY3 : 0 ≤ Y3 := by positivity
  have hY4 : 0 ≤ Y4 := by positivity
  -- the slow moments: `γ U₂ = 8 √γ`, `U₂ ≤ 3.6·10⁴⁸`, `√U₂ ≤ 1.9·10²⁴`
  have hsg : Real.sqrt γ ≤ 2.2865e-48 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hsg0 : 2.286e-48 ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hU2 : Mixing.U2 1 64 γ = 8 / Real.sqrt γ := by
    unfold Mixing.U2
    rw [Real.sqrt_div' _ hγ0.le, show Real.sqrt 64 = 8 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hU2b : Mixing.U2 1 64 γ ≤ 3.6e48 := by
    rw [hU2, div_le_iff₀ (by linarith)]; nlinarith
  have hU2n : 0 ≤ Mixing.U2 1 64 γ := by rw [hU2]; positivity
  have hsU : Real.sqrt (Mixing.U2 1 64 γ) ≤ 1.9e24 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hgU : γ * Mixing.U2 1 64 γ ≤ 8 * 2.2865e-48 := by
    rw [hU2, mul_div_assoc', div_le_iff₀ (by linarith)]
    have : γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ0.le).symm
    nlinarith
  have h8 : 2.8 ≤ Real.sqrt 8 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold Mixing.BN
  simp only [Nat.cast_ofNat]
  -- three terms
  have t1 : γ * K * (Y4 / 4) ≤ 5.228e-96 * 9.0001 * (505 / 4) := by gcongr
  have t2 : γ * K * (3 * Y2 * Mixing.U2 1 64 γ / 16) ≤ 9.0001 * (3 * (43 / 2) / 16) * (8 * 2.2865e-48) := by
    have : γ * K * (3 * Y2 * Mixing.U2 1 64 γ / 16) = K * (3 * Y2 / 16) * (γ * Mixing.U2 1 64 γ) := by ring
    rw [this]; gcongr
  have t3 : γ * K * (Y3 * Real.sqrt (Mixing.U2 1 64 γ) / Real.sqrt 8) ≤
      5.228e-96 * 9.0001 * (1031 / 10 * 1.9e24 / 2.8) := by
    gcongr
  have : γ * K * (Y4 / 4 + 3 * Y2 * Mixing.U2 1 64 γ / 16 + Y3 * Real.sqrt (Mixing.U2 1 64 γ) /
      Real.sqrt 8) = γ * K * (Y4 / 4) + γ * K * (3 * Y2 * Mixing.U2 1 64 γ / 16) +
      γ * K * (Y3 * Real.sqrt (Mixing.U2 1 64 γ) / Real.sqrt 8) := by ring
  rw [this]
  norm_num at t1 t2 t3 ⊢
  linarith

/-- The bound `B_N` of eq. `qeguvBN` at the carrier point: `C_*²/(1 - ν b₋)^{3/2} ≤ 9.0001`,
`c_* = 1`, `n = 8`, `D = 42`, window `N`. -/
noncomputable def BNcar (K γ N : ℝ) : ℝ :=
  Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
    ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 (64 * (N + 1)) γ γ

/-- **Concrete QEG margin** (Supp. Cor. `qeguvwindowmargin`): at the carrier point
`B₀ ≤ 6.64·10⁻⁴⁶`, `B₁ ≤ 9.4·10⁻⁴⁶`, `B_{10⁶} ≤ 6.65·10⁻⁴³`, and `B_N ≤ 1/5` on every window
`N ≤ 9.0·10⁸⁸`, so the first-block estimate lies in the quarter-contraction region there. -/
theorem window_margin (γ K : ℝ) (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96) (hK0 : 0 ≤ K)
    (hK : K ≤ 9.0001) :
    BNcar K γ 0 ≤ 6.64e-46 ∧ BNcar K γ 1 ≤ 9.4e-46 ∧ BNcar K γ 1e6 ≤ 6.65e-43 ∧
      ∀ N : ℝ, 0 ≤ N → N ≤ 9.0e88 → BNcar K γ N ≤ 1 / 5 := by
  have hB0 : BNcar K γ 0 ≤ 6.64e-46 := by
    unfold BNcar; simpa using B0_sharp γ K hγ1 hγ2 hK0 hK
  have hscale : ∀ N : ℝ, 0 ≤ N → BNcar K γ N ≤ Real.sqrt (N + 1) * 6.64e-46 := by
    intro N hN
    have h := BN_scale (K := K) (Y2 := (1 / 2) * Real.sqrt (42 * 44))
      (Y3 := Real.sqrt (42 * 44 * 46 / 8)) (Y4 := (1 / 4) * Real.sqrt (42 * 44 * 46 * 48))
      (c := 1) (nN := 64) (g := γ) (t := N + 1) hK0 (by positivity) (by positivity)
      (by positivity) one_pos (by norm_num) (by linarith) (by linarith)
    unfold BNcar
    calc _ ≤ Real.sqrt (N + 1) * Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44))
          (Real.sqrt (42 * 44 * 46 / 8)) ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ := h
      _ ≤ Real.sqrt (N + 1) * 6.64e-46 := by
          gcongr; simpa [BNcar] using hB0
  refine ⟨hB0, ?_, ?_, ?_⟩
  · refine (hscale 1 (by norm_num)).trans ?_
    have : Real.sqrt (1 + 1) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith
  · refine (hscale 1e6 (by norm_num)).trans ?_
    have : Real.sqrt (1e6 + 1) ≤ 1000.001 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith
  · intro N hN hN9
    refine (hscale N hN).trans ?_
    have : Real.sqrt (N + 1) ≤ 3.0000001e44 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    nlinarith

/-- **Higher-order part of the coefficient map** (Supp. Prop. `qeguvpoleconditions`, proof): with
`‖H'|0⟩‖ ≤ 160γ₄`, `‖H''|0⟩‖ ≤ 81γ₄`, `‖V|0⟩‖ ≤ 255γ₄` and fast gap `Δ₂ ≥ 0.999` (units of `E_*`),
second-order perturbation theory gives
`γ₄|r| ≤ (16‖H'|0⟩‖² + 8‖H''|0⟩‖‖V|0⟩‖)/Δ₂ < 5.8·10⁵ γ₄²`, hence `|r_{A,n}| < 3.1·10⁻⁹⁰` at
`γ₄ ≤ 5.228·10⁻⁹⁶`. -/
theorem higher_order_part {γ h1 h2 v Δ r : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ 5.228e-96)
    (h1n : 0 ≤ h1) (h1b : h1 ≤ 160 * γ) (h2n : 0 ≤ h2) (h2b : h2 ≤ 81 * γ) (vn : 0 ≤ v)
    (vb : v ≤ 255 * γ) (hΔ : 0.999 ≤ Δ) (hr : γ * |r| ≤ (16 * h1 ^ 2 + 8 * h2 * v) / Δ) :
    γ * |r| < 5.8e5 * γ ^ 2 ∧ |r| < 3.1e-90 := by
  have hnum : 16 * h1 ^ 2 + 8 * h2 * v ≤ 574840 * γ ^ 2 := by
    have := mul_le_mul h2b vb vn (by positivity)
    nlinarith [pow_le_pow_left₀ h1n h1b 2]
  have hΔ0 : 0 < Δ := by linarith
  have hlt : (16 * h1 ^ 2 + 8 * h2 * v) / Δ < 5.8e5 * γ ^ 2 := by
    rw [div_lt_iff₀ hΔ0]; nlinarith [sq_nonneg γ, pow_pos hγ 2]
  have h1' := hr.trans_lt hlt
  refine ⟨h1', ?_⟩
  have : |r| < 5.8e5 * γ := by
    have h := h1'; rw [show 5.8e5 * γ ^ 2 = γ * (5.8e5 * γ) by ring] at h
    exact lt_of_mul_lt_mul_left h hγ.le
  linarith

end QEG.PaperVN.WindowMargin
