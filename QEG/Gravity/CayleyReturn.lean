module

public import QEG.Gravity.AlphaStructure

/-!
# Quantum gravity, tanda 25: the spectral Cayley return (Paper III)

The closed return of the fine-structure invariant uses the spectral return
`r = 1 - 2z/(1 + qz)`. Paper III obtains it as the boundary Cayley transfer
`C = (I - zΣ)(I + zΣ)⁻¹` of the positive Schur generator read on the retained trace `b`, after
the completed fast block enlarges the primitive generator `P = b b*` to the rank-one generator
`Σ = u u*` with `u = b + w` (`w ⟂ b` the normalized fast image, `‖u‖² = q`). This file derives

* `cayley_transfer`: for `Σ x = ⟨u, x⟩ u`, the map `C x = x - (2z/(1 + z‖u‖²)) ⟨u, x⟩ u` satisfies
  `C (I + zΣ) = I - zΣ`, and `I + zΣ` is injective for `z ≥ 0`;
* `cayley_readout`: `⟨b, C b⟩ = 1 - 2z/(1 + q z)` when `⟨b, b⟩ = 1`, `⟨b, w⟩ = 0`, `u = b + w`,
  `q = ‖u‖²`; at `w = 0` this is the primitive value `(1 - z)/(1 + z)`;
* `gram_moment`: `q = 1 + ‖w‖²` with `‖w‖² = 9 J_τ(ε)/J_τ(0) + (5/4)(u_{τS}/u_{ττ})² J_S(ε)/J_τ(0)`,
  which on the source ray and at `J_S = J_τ = J` is `q = 1 + (86/9) J(ε)/J(0)`;
* `alpha_from_cayley`: the window `137.035998 ≤ α_ret⁻¹ ≤ 137.036` with the return read from the
  Cayley transfer of the enlarged generator.
-/

@[expose] public section

namespace QEG.Gravity.Cayley

open Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Cayley transfer of a rank-one positive generator.** With `Σ x = ⟨u, x⟩ u` and
`C x = x - (2z/(1 + z⟨u,u⟩)) ⟨u, x⟩ u`, one has `C (x + z Σ x) = x - z Σ x`; and `x + z Σ x = 0`
forces `x = 0` for `z ≥ 0`. -/
theorem cayley_transfer (u x : E) (z : ℝ) (hz : 0 ≤ z) :
    let s := 2 * z / (1 + z * ⟪u, u⟫)
    let y := x + (z * ⟪u, x⟫) • u
    (y - (s * ⟪u, y⟫) • u = x - (z * ⟪u, x⟫) • u) ∧ (y = 0 → x = 0) := by
  intro s y
  have huu : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
  have hd : 0 < 1 + z * ⟪u, u⟫ := by positivity
  have hy : ⟪u, y⟫ = ⟪u, x⟫ * (1 + z * ⟪u, u⟫) := by
    simp only [y, inner_add_right, inner_smul_right]; ring
  constructor
  · have hs : s * ⟪u, y⟫ = 2 * z * ⟪u, x⟫ := by
      rw [hy]; simp only [s]; field_simp
    rw [hs]
    simp only [y]
    rw [show (2 * z * ⟪u, x⟫) = z * ⟪u, x⟫ + z * ⟪u, x⟫ by ring, add_smul]
    abel
  · intro h0
    have h1 : ⟪u, y⟫ = 0 := by rw [h0, inner_zero_right]
    rw [hy] at h1
    have ha : ⟪u, x⟫ = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · linarith
    have : y = x := by simp only [y, ha, mul_zero, zero_smul, add_zero]
    rw [← this]; exact h0

/-- **Spectral return.** Read on the retained trace `b` (`⟨b,b⟩ = 1`), the Cayley transfer of the
enlarged generator `u = b + w`, `w ⟂ b`, `q = ⟨u,u⟩`, is `1 - 2z/(1 + qz)`. -/
theorem cayley_readout (b w : E) (z : ℝ) (hb : ⟪b, b⟫ = 1) (hbw : ⟪b, w⟫ = 0) :
    let u := b + w
    let q := ⟪u, u⟫
    ⟪b, b - (2 * z / (1 + z * q) * ⟪u, b⟫) • u⟫ = 1 - 2 * z / (1 + q * z) ∧
      q = 1 + ⟪w, w⟫ := by
  intro u q
  have hwb : ⟪w, b⟫ = 0 := by rw [real_inner_comm]; exact hbw
  have hub : ⟪u, b⟫ = 1 := by simp only [u, inner_add_left, hb, hwb, add_zero]
  have hbu : ⟪b, u⟫ = 1 := by simp only [u, inner_add_right, hb, hbw, add_zero]
  have hq : q = 1 + ⟪w, w⟫ := by
    simp only [q, u, inner_add_left, inner_add_right, hb, hbw, hwb]; ring
  refine ⟨?_, hq⟩
  rw [inner_sub_right, inner_smul_right, hb, hub, hbu, mul_one, mul_one, mul_comm z q]

/-- **Primitive value.** With no fast image the readout is `(1 - z)/(1 + z)`. -/
theorem cayley_primitive (z : ℝ) (hz : 0 ≤ z) : 1 - 2 * z / (1 + 1 * z) = (1 - z) / (1 + z) := by
  have : 0 < 1 + z := by linarith
  field_simp
  ring

/-- **Gram moment.** With the trace Gram norm `(u_{ττ}²/2) J_τ(ε)`, the shear Gram norm
`(5u_{τS}²/8) J_S(ε)`, the physical trace vertex three times the unit one and the normalization
`N₀ = (u_{ττ}²/2) J_τ(0)`, the normalized fast image has
`‖w‖² = 9 J_τ(ε)/J_τ(0) + (5/4)(u_{τS}/u_{ττ})² J_S(ε)/J_τ(0)`; on the ray `u_{τS} = (2/3)u_{ττ}`
and at `J_S = J_τ = J`, `q = 1 + ‖w‖² = 1 + (86/9) J(ε)/J(0)`. -/
theorem gram_moment (utt uts Jt Js Jt0 J J0 : ℝ) (hu : utt ≠ 0) (h0 : Jt0 ≠ 0) (hJ0 : J0 ≠ 0) :
    (9 * (utt ^ 2 / 2 * Jt) + 5 * uts ^ 2 / 8 * Js) / (utt ^ 2 / 2 * Jt0)
      = 9 * Jt / Jt0 + 5 / 4 * (uts / utt) ^ 2 * Js / Jt0 ∧
    1 + (9 * J / J0 + 5 / 4 * (2 / 3) ^ 2 * J / J0) = 1 + 86 / 9 * (J / J0) := by
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **The fine-structure return from the Cayley transfer.** With `z = (1/16π)√(5/(12π))`,
`ε = 4π²(1 - e^{-z})`, `q = 1 + (86/9)R(ε)`, the spectral return `r = 1 - 2z/(1 + qz)` read from
the Cayley transfer and the renewal `α = z/(1 - z r)`, one has `137.035998 ≤ α⁻¹ ≤ 137.036`. -/
theorem alpha_from_cayley (z ε q : ℝ) (hz : z = 1 / (16 * π) * √(5 / (12 * π)))
    (hε : ε = 4 * π ^ 2 * (1 - Real.exp (-z)))
    (hq : q = 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)))) :
    137.035998 ≤ 1 / (z / (1 - z * (1 - 2 * z / (1 + q * z)))) ∧
    1 / (z / (1 - z * (1 - 2 * z / (1 + q * z)))) ≤ 137.036 := by
  have hp1 : 3.14 < π := Real.pi_gt_d2
  have hp2 : π < 3.15 := Real.pi_lt_d2
  have hπ : 0 < π := Real.pi_pos
  have hs0 : 0 < √(5 / (12 * π)) := Real.sqrt_pos.2 (by positivity)
  have hs1 : √(5 / (12 * π)) ≤ 0.37 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz2 : z ≤ 0.0074 := by
    rw [hz]
    calc 1 / (16 * π) * √(5 / (12 * π)) ≤ 1 / (16 * π) * 0.37 := by gcongr
      _ = 0.37 / (16 * π) := by ring
      _ ≤ 0.0074 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hε1 : ε < 1 := by
    rw [hε]
    have h1 := Real.add_one_le_exp (-z)
    have h2 : π ^ 2 < 3.15 ^ 2 := by nlinarith
    have h3 : 0 ≤ 1 - Real.exp (-z) := by linarith [Real.exp_le_one_iff.2 (by linarith : -z ≤ 0)]
    nlinarith
  have r2 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have r3 : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a1 : 0 < 2 - ε := by linarith
  have a2 : 0 < 2 * √2 - ε := by linarith
  have a3 : 0 < 2 * √3 - ε := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hd : 0 < 1 + z * q := by positivity
  have hr : 0 < 1 - z * (1 - 2 * z / (1 + q * z)) := by
    have : 0 ≤ 2 * z / (1 + q * z) := by positivity
    nlinarith
  rw [Alpha.return_inverse z q hz0 hd hr]
  have h := Alpha.alpha_window z ε q _ hz hε hq rfl
  exact ⟨h.1, h.2.1⟩

end QEG.Gravity.Cayley
