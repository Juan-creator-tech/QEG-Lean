module

public import QEG.Generation
public import QEG.PaperII.Quartic
public import QEG.Gravity.ShellCardinality
public import QEG.Gravity.CayleyReturn

/-!
# Quantum gravity, tanda 28: the selection principles from the principle of generation

The carrier modules take three selection principles as inputs: the equal weights of the primitive
shell, its antipodal (line) character, and the unit Gram normalization of the retained trace in the
spectral return. This file derives them from the principle of generation of Paper I
(`QEG.Generation`) and from the Riesz storage law of Paper II (`QEG.PaperII.Quartic`).

* `shell_weights_uniform`: a normalized weight on the lines of a shell that is physical at the
  stage where the lines are not yet distinguished (Prop. 3.2, `physical_initial_const`) is
  `1/m` on every line.
* `shell_card_generated`, `shell_equiangular_generated`: the cardinality bound `m ≥ 6` and the
  equiangularity `(u_a·u_b)² = 1/5` for Hessian-exact shells with physical weights.
* `odd_moment_vanishes`: under unmarked reversal (Lemma 3.13, `physical_even`) every odd moment of
  a physical weight on a reversal-closed configuration vanishes, so the shell is a configuration
  of lines.
* `source_unit`: the unit source direction is the normalized minimum-storage section, and every
  preparation of the datum splits as `‖B a‖ b + w` with `w ⟂ b`, `D w = 0`.
* `readout_scale_free`: the readout ratio `⟨x, C x⟩/⟨x, x⟩` does not depend on the scale of `x`,
  so the unit normalization of the retained trace carries no datum.
* `cayley_from_storage`: the spectral return of a preparation is `1 - 2z/(1 + qz)` with `q` the
  storage ratio `‖v‖²/‖B a‖²`.
* `primitive_return_from_storage`: the unmarked preparation has `q = 1` and returns
  `(1 - z)/(1 + z)`.
-/

@[expose] public section

namespace QEG.Gravity.Selection

open Real Finset InnerProductSpace QEG.Gravity.Packing QEG.PaperII.Quartic

/-! ## Equal weights from uniformity before any change -/

/-- **Equal weights.** A normalized weight on the `m` lines of a shell that is physical at the
stage where the lines are not yet distinguished is `1/m` on every line. -/
theorem shell_weights_uniform (m : ℕ) (w : Fin m → ℝ)
    (hw : QEG.Physical (QEG.initialStage (Fin m)) w) (hsum : ∑ a, w a = 1) :
    0 < m ∧ ∀ a, w a = 1 / (m : ℝ) := by
  have hc : ∀ a b, w a = w b := QEG.physical_initial_const w hw
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hsum
    · exact h
  refine ⟨hm, fun a => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have : ∑ b, w b = (m : ℝ) * w a := by
    rw [Finset.sum_congr rfl (fun b _ => hc b a), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [this] at hsum
  field_simp
  linarith

theorem weighted_sum_uniform (m : ℕ) (w : Fin m → ℝ)
    (hw : QEG.Physical (QEG.initialStage (Fin m)) w) (hsum : ∑ a, w a = 1) (f : Fin m → ℝ) :
    ∑ a, w a * f a = (1 / (m : ℝ)) * ∑ a, f a := by
  obtain ⟨_, hwa⟩ := shell_weights_uniform m w hw hsum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by rw [hwa a])

/-- **Least cardinality from the principle of generation.** A shell of `m` unit lines with a
physical normalized weight that reproduces the rank-two carrier Hessian has `m ≥ 6`. -/
theorem shell_card_generated (m : ℕ) (u : Fin m → Fin 3 → ℝ) (hu : ∀ a, dot (u a) (u a) = 1)
    (w : Fin m → ℝ) (hw : QEG.Physical (QEG.initialStage (Fin m)) w) (hsum : ∑ a, w a = 1)
    (hH : ∀ S T : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) → (∀ i j, T i j = T j i) →
      ∑ a, w a * (rd (u a) S * rd (u a) T) = (tr S * tr T + 2 * frob S T) / 15) :
    6 ≤ m := by
  refine shell_card m u hu (fun S T hS hT => ?_)
  rw [← weighted_sum_uniform m w hw hsum]
  exact hH S T hS hT

/-- **Equiangularity from the principle of generation.** A six-line shell with a physical
normalized weight that reproduces the carrier Hessian is equiangular, `(u_a·u_b)² = 1/5`. -/
theorem shell_equiangular_generated (u : Fin 6 → Fin 3 → ℝ) (hu : ∀ a, dot (u a) (u a) = 1)
    (w : Fin 6 → ℝ) (hw : QEG.Physical (QEG.initialStage (Fin 6)) w) (hsum : ∑ a, w a = 1)
    (hH : ∀ S T : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) → (∀ i j, T i j = T j i) →
      ∑ a, w a * (rd (u a) S * rd (u a) T) = (tr S * tr T + 2 * frob S T) / 15) :
    ∀ a b, a ≠ b → dot (u a) (u b) ^ 2 = 1 / 5 := by
  refine shell_equiangular u hu (fun S T hS hT => ?_)
  have h := weighted_sum_uniform 6 w hw hsum (fun a => rd (u a) S * rd (u a) T)
  rw [show ((6 : ℕ) : ℝ) = 6 by norm_num] at h
  rw [← h]
  exact hH S T hS hT

/-! ## Lines from unmarked reversal -/

/-- **Odd moments vanish.** Under unmarked reversal, a physical weight on a reversal-closed finite
configuration of increments has vanishing odd moments: `Σ_v W v · ℓ v = 0` for linear `ℓ`. -/
theorem odd_moment_vanishes {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (S : QEG.Stage (V ≃ₗ[ℝ] V)) (hrev : (QEG.reversal : V ≃ₗ[ℝ] V) ∈ S.Aut)
    (W : V → ℝ) (hW : QEG.Physical S W) (A : Finset V) (hA : ∀ v ∈ A, -v ∈ A)
    (ℓ : V →ₗ[ℝ] ℝ) : ∑ v ∈ A, W v * ℓ v = 0 := by
  have heven : ∀ v, W (-v) = W v := QEG.physical_even S hrev W hW
  have hflip : ∑ v ∈ A, W v * ℓ v = ∑ v ∈ A, W (-v) * ℓ (-v) := by
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => hA v hv)
      (fun v hv => hA v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) ?_
    intro v _; simp
  have hneg : ∑ v ∈ A, W (-v) * ℓ (-v) = -∑ v ∈ A, W v * ℓ v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun v _ => by rw [heven, map_neg]; ring)
  linarith [hflip.trans hneg]

/-! ## The retained trace from the Riesz storage law -/

section Storage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem norm_B_pos {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} (ha : a ≠ 0) : 0 < ‖B D a‖ := by
  have h := norm_B_sq hD a
  have hp := DDstar_pos hD
  have : 0 < ‖B D a‖ ^ 2 := by rw [h]; positivity
  rcases (norm_nonneg (B D a)).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at this; simp at this

/-- **Unit source direction.** The normalized minimum-storage section `b = B a/‖B a‖` has
`⟨b, b⟩ = 1`, and every preparation `v` of the datum `a` splits as `v = ‖B a‖ b + w` with
`D w = 0` and `⟨b, w⟩ = 0`. -/
theorem source_unit {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} (ha : a ≠ 0) {v : H}
    (hv : D v = a) :
    let c := ‖B D a‖
    let b := c⁻¹ • B D a
    let w := v - B D a
    ⟪b, b⟫ = 1 ∧ D w = 0 ∧ ⟪b, w⟫ = 0 ∧ v = c • b + w := by
  intro c b w
  have hc : 0 < c := norm_B_pos hD ha
  have hw : D w = 0 := by simp only [w, map_sub, hv, D_B hD, sub_self]
  refine ⟨?_, hw, ?_, ?_⟩
  · simp only [b, c, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    have := norm_B_pos hD ha
    field_simp
  · simp only [b, inner_smul_left, B_inner_ker D a hw, mul_zero]
  · simp only [b, w, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]; abel

omit [CompleteSpace H] in
/-- **The readout is scale free.** For a linear transfer `C`, the readout ratio
`⟨x, C x⟩/⟨x, x⟩` is unchanged by `x ↦ s x`, `s ≠ 0`: the unit normalization of the retained
trace carries no datum. -/
theorem readout_scale_free (C : H →ₗ[ℝ] H) (x : H) {s : ℝ} (hs : s ≠ 0) :
    ⟪s • x, C (s • x)⟫ / ⟪s • x, s • x⟫ = ⟪x, C x⟫ / ⟪x, x⟫ := by
  rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  by_cases hx : ⟪x, x⟫ = 0
  · rw [hx]; simp
  · field_simp

/-- **Spectral return from the storage law.** For a preparation `v` of the datum `a`, the
normalized preparation `u = v/‖B a‖ = b + w/‖B a‖` read on the unit source direction `b` returns
`1 - 2z/(1 + qz)`, and `q = ⟨u,u⟩` is the storage ratio `‖v‖²/‖B a‖²`. -/
theorem cayley_from_storage {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} (ha : a ≠ 0) {v : H}
    (hv : D v = a) (z : ℝ) :
    let c := ‖B D a‖
    let b := c⁻¹ • B D a
    let u := c⁻¹ • v
    let q := ⟪u, u⟫
    ⟪b, b - (2 * z / (1 + z * q) * ⟪u, b⟫) • u⟫ = 1 - 2 * z / (1 + q * z) ∧
      q = ‖v‖ ^ 2 / ‖B D a‖ ^ 2 := by
  intro c b u q
  obtain ⟨hbb, _, hbw, hsplit⟩ := source_unit hD ha hv
  have hc : 0 < c := norm_B_pos hD ha
  set w := v - B D a with hwdef
  have hu : u = b + c⁻¹ • w := by
    simp only [u]
    conv_lhs => rw [hsplit]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hbw' : ⟪b, c⁻¹ • w⟫ = 0 := by rw [inner_smul_right, hbw, mul_zero]
  have hR := QEG.Gravity.Cayley.cayley_readout b (c⁻¹ • w) z hbb hbw'
  simp only at hR
  rw [← hu] at hR
  refine ⟨hR.1, ?_⟩
  simp only [q, u, c, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
  field_simp

/-- **Primitive return from the storage law.** The unmarked preparation (fixed by every isometry
fixing the determination) is the minimum-storage section, has `q = 1`, and returns
`(1 - z)/(1 + z)`. -/
theorem primitive_return_from_storage {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {v : H} (hv : D v = a)
    (hinv : ∀ R : H ≃ₗᵢ[ℝ] H, R (rieszVec D) = rieszVec D → R v = v) (z : ℝ) (hz : 0 ≤ z) :
    let c := ‖B D a‖
    let b := c⁻¹ • B D a
    let u := c⁻¹ • v
    ⟪u, u⟫ = 1 ∧ ⟪b, b - (2 * z / (1 + z * ⟪u, u⟫) * ⟪u, b⟫) • u⟫ = (1 - z) / (1 + z) := by
  intro c b u
  have hvB : v = B D a := unmarked_section hD hv hinv
  have hc : 0 < c := norm_B_pos hD ha
  obtain ⟨h1, h2⟩ := cayley_from_storage hD ha hv z
  have hq : ⟪u, u⟫ = 1 := by
    rw [h2, hvB]; field_simp [(norm_B_pos hD ha).ne']
  refine ⟨hq, ?_⟩
  rw [h1, hq]
  exact QEG.Gravity.Cayley.cayley_primitive z hz

end Storage

end QEG.Gravity.Selection
