module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 8: the scalar eigenchannel, Klein–Gordon and the Schrödinger limit

* `common_cone`: a symmetric form `A` that vanishes on every null covector of the carrier
  metric `g = diag(1,-1,-1,-1)` is `A = A⁰⁰ g`. The principal part of the scalar channel is
  fixed by the carrier cone.
* `kg_dispersion`: a plane wave solves the Klein–Gordon symbol exactly when
  `E² = c²p² + m²c⁴`.
* `schrodinger_identity`, `schrodinger_bound`: with `E = √(m²c⁴ + c²p²)`,
  `0 ≤ p²/2m - (E - mc²) = (E - mc²)²/(2mc²) ≤ p⁴/(8m³c²)`, and on `|p| ≤ ε m c` the
  difference is at most `(ε²/4)·p²/2m ≤ ε⁴ m c²/8`: the Schrödinger dynamics is the
  slow-envelope limit with an error of two further powers of `|p|/(mc)`.
-/

namespace QEG.PaperII

/-- The quadratic form of a symmetric `4 × 4` array on a covector. -/
def qf (A : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) : ℝ := ∑ μ, ∑ ν, A μ ν * k μ * k ν

/-- The carrier cone in the `(+---)` convention. -/
def nullG (k : Fin 4 → ℝ) : Prop := k 0 ^ 2 - k 1 ^ 2 - k 2 ^ 2 - k 3 ^ 2 = 0

set_option maxHeartbeats 2000000 in
/-- **A common null cone fixes the principal form.** -/
theorem common_cone (A : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ i j, A i j = A j i)
    (h : ∀ k, nullG k → qf A k = 0) :
    A 1 1 = -A 0 0 ∧ A 2 2 = -A 0 0 ∧ A 3 3 = -A 0 0 ∧
      (∀ i j, i ≠ j → A i j = 0) := by
  have ev : ∀ a b c d : ℝ, a ^ 2 - b ^ 2 - c ^ 2 - d ^ 2 = 0 → qf A ![a, b, c, d] = 0 :=
    fun a b c d hn => h _ (by simpa [nullG] using hn)
  have q : ∀ a b c d : ℝ, qf A ![a, b, c, d] =
      A 0 0 * a ^ 2 + A 1 1 * b ^ 2 + A 2 2 * c ^ 2 + A 3 3 * d ^ 2
      + 2 * A 0 1 * a * b + 2 * A 0 2 * a * c + 2 * A 0 3 * a * d
      + 2 * A 1 2 * b * c + 2 * A 1 3 * b * d + 2 * A 2 3 * c * d := by
    intro a b c d
    simp [qf, Fin.sum_univ_four, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
    ring
  have e1p := ev 1 1 0 0 (by norm_num); have e1m := ev 1 (-1) 0 0 (by norm_num)
  have e2p := ev 1 0 1 0 (by norm_num); have e2m := ev 1 0 (-1) 0 (by norm_num)
  have e3p := ev 1 0 0 1 (by norm_num); have e3m := ev 1 0 0 (-1) (by norm_num)
  have e12 := ev 5 3 4 0 (by norm_num); have e13 := ev 5 3 0 4 (by norm_num)
  have e23 := ev 5 0 3 4 (by norm_num)
  rw [q] at e1p e1m e2p e2m e3p e3m e12 e13 e23
  have a01 : A 0 1 = 0 := by linarith
  have a02 : A 0 2 = 0 := by linarith
  have a03 : A 0 3 = 0 := by linarith
  have a11 : A 1 1 = -A 0 0 := by linarith
  have a22 : A 2 2 = -A 0 0 := by linarith
  have a33 : A 3 3 = -A 0 0 := by linarith
  have a12 : A 1 2 = 0 := by nlinarith
  have a13 : A 1 3 = 0 := by nlinarith
  have a23 : A 2 3 = 0 := by nlinarith
  have a10 : A 1 0 = 0 := by rw [hs]; exact a01
  have a20 : A 2 0 = 0 := by rw [hs]; exact a02
  have a30 : A 3 0 = 0 := by rw [hs]; exact a03
  have a21 : A 2 1 = 0 := by rw [hs]; exact a12
  have a31 : A 3 1 = 0 := by rw [hs]; exact a13
  have a32 : A 3 2 = 0 := by rw [hs]; exact a23
  refine ⟨a11, a22, a33, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

/-- **The relativistic dispersion of the scalar channel.** -/
theorem kg_dispersion (E p m c ħ : ℝ) (hc : c ≠ 0) (hħ : ħ ≠ 0) :
    (E / (ħ * c)) ^ 2 - (p / ħ) ^ 2 - (m * c / ħ) ^ 2 = 0 ↔ E ^ 2 = c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4 := by
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

section Schrodinger

/-- **The dispersion identity of the slow-envelope limit.** -/
theorem schrodinger_identity (m c p : ℝ) (hm : 0 < m) (hc : 0 < c) :
    p ^ 2 / (2 * m) - (Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) - m * c ^ 2) =
      (Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) - m * c ^ 2) ^ 2 / (2 * m * c ^ 2) := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) := ⟨_, rfl⟩
  rw [← hE]
  have hE2 : E ^ 2 = m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2 := by
    rw [hE]; exact Real.sq_sqrt (by positivity)
  rw [eq_div_iff (by positivity)]
  have : (p ^ 2 / (2 * m) - (E - m * c ^ 2)) * (2 * m * c ^ 2) =
      p ^ 2 * c ^ 2 - 2 * m * c ^ 2 * (E - m * c ^ 2) := by
    field_simp
  rw [this]; linear_combination (-1 : ℝ) * hE2

/-- **The quantitative Schrödinger limit.** -/
theorem schrodinger_bound (m c p : ℝ) (hm : 0 < m) (hc : 0 < c) (ε : ℝ)
    (hp : |p| ≤ ε * m * c) :
    0 ≤ p ^ 2 / (2 * m) - (Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) - m * c ^ 2) ∧
    p ^ 2 / (2 * m) - (Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) - m * c ^ 2) ≤
      ε ^ 2 / 4 * (p ^ 2 / (2 * m)) ∧
    ε ^ 2 / 4 * (p ^ 2 / (2 * m)) ≤ ε ^ 4 * m * c ^ 2 / 8 := by
  set E := Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) with hEdef
  have hE2 : E ^ 2 = m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hmc : 0 < m * c ^ 2 := by positivity
  have hEge : m * c ^ 2 ≤ E := by
    rw [hEdef]; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (c * p)]
  have hid := schrodinger_identity m c p hm hc
  rw [← hEdef] at hid
  have hnn : 0 ≤ p ^ 2 / (2 * m) - (E - m * c ^ 2) := by
    rw [hid]; positivity
  have hp2 : p ^ 2 ≤ (ε * m * c) ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hp) (le_of_abs_le hp); simpa using this
  have hup : E - m * c ^ 2 ≤ p ^ 2 / (2 * m) := by linarith
  have hlow : 0 ≤ E - m * c ^ 2 := by linarith
  refine ⟨hnn, ?_, ?_⟩
  · rw [hid]
    have h1 : (E - m * c ^ 2) ^ 2 ≤ (p ^ 2 / (2 * m)) ^ 2 := pow_le_pow_left₀ hlow hup 2
    have h2 : (p ^ 2 / (2 * m)) ^ 2 / (2 * m * c ^ 2) ≤ ε ^ 2 / 4 * (p ^ 2 / (2 * m)) := by
      rw [div_le_iff₀ (by positivity)]
      have hq : 0 ≤ p ^ 2 / (2 * m) := by positivity
      have : (p ^ 2 / (2 * m)) ^ 2 = p ^ 2 / (2 * m) * (p ^ 2 / (2 * m)) := by ring
      rw [this]
      have hb : p ^ 2 / (2 * m) ≤ ε ^ 2 / 4 * (2 * m * c ^ 2) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    calc (E - m * c ^ 2) ^ 2 / (2 * m * c ^ 2) ≤ (p ^ 2 / (2 * m)) ^ 2 / (2 * m * c ^ 2) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ _ := h2
  · have hq : p ^ 2 / (2 * m) ≤ ε ^ 2 * m * c ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have he : 0 ≤ ε ^ 2 / 4 := by positivity
    calc ε ^ 2 / 4 * (p ^ 2 / (2 * m)) ≤ ε ^ 2 / 4 * (ε ^ 2 * m * c ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hq he
      _ = ε ^ 4 * m * c ^ 2 / 8 := by ring

end Schrodinger

end QEG.PaperII
