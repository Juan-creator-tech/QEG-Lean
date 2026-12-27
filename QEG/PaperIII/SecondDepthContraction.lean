module

public import QEG.Unification.Chain.PhaseFast

/-!
# Paper III, Supplementary Theorem S5.7 (complete second-depth scalar contraction), Lemma S5.10 (`δ₂ = 2‖w‖²`) and
Corollary 7.6 (second determination of the trace slot)

The second Feshbach term of a vertex `g τ₀² y²` on an oscillator of frequency `ω` is `−g² · pairWeight ω 0` per unit
`τ₀⁴` (`pairWeight`: squared pair matrix element over the two-quantum denominator, `pair_state`). With the trace vertex
`3u/(2n)` on the seven characters and the shear vertex `u_S/(4n)` on five components:
* `complete_second_depth`: `δu = −18 J_τ u² − (5/2) J_S u_S²`, `J_a = (2n²)⁻¹ Σ pairWeight(ω_a, 0)`;
* `bubble_zero`: at `n = 8`, `J_a(0) = (1/512) Σ ω⁻³`;
* `delta2_ray`: on the ray `u_S = (2/3)u`, `δ₂ = 18 + (10/9) J_S/J_τ`;
* `slot_closure`: the second Feshbach term in Gram form, `δ₂ = 2‖w‖²` with `‖w‖² = ρ² + (5/9) J_S/J_τ` for a trace
  slot `ρ`, holds iff `ρ = 3`, in every dimension (the bubble ratio enters both sides).
-/

@[expose] public section

open QEG.Unification.Chain Finset

namespace QEG.PaperIII

variable {ι : Type*} [Fintype ι]

/-- the second Feshbach contraction of the trace and shear vertices, per unit `¼τ₀⁴` -/
noncomputable def contraction (u uS n : ℝ) (ωτ ωS : ι → ℝ) : ℝ :=
  4 * (-(∑ σ, (3 * u / (2 * n)) ^ 2 * pairWeight (ωτ σ) 0) - 5 * ∑ σ, (uS / (4 * n)) ^ 2 * pairWeight (ωS σ) 0)

/-- the bubble sum -/
noncomputable def bubble (n : ℝ) (ω : ι → ℝ) : ℝ := 1 / (2 * n ^ 2) * ∑ σ, pairWeight (ω σ) 0

theorem complete_second_depth (u uS n : ℝ) (hn : n ≠ 0) (ωτ ωS : ι → ℝ) :
    contraction u uS n ωτ ωS = -18 * bubble n ωτ * u ^ 2 - 5 / 2 * bubble n ωS * uS ^ 2 := by
  unfold contraction bubble
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  field_simp
  ring

theorem bubble_zero (ω : ι → ℝ) (hω : ∀ σ, 0 < ω σ) :
    bubble 8 ω = 1 / 512 * ∑ σ, (ω σ)⁻¹ ^ 3 := by
  unfold bubble
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pairWeight_eq (hω σ)]
  have := (hω σ).ne'
  field_simp
  ring

theorem delta2_ray (u n : ℝ) (hu : u ≠ 0) (hn : n ≠ 0) (ωτ ωS : ι → ℝ) (hJ : bubble n ωτ ≠ 0) :
    -contraction u (2 / 3 * u) n ωτ ωS / (u ^ 2 * bubble n ωτ) = 18 + 10 / 9 * (bubble n ωS / bubble n ωτ) := by
  rw [complete_second_depth u _ n hn]
  field_simp
  ring

/-- the second Feshbach contraction at a load `ε` -/
noncomputable def contractionAt (u uS n : ℝ) (ωτ ωS : ι → ℝ) (ε : ℝ) : ℝ :=
  4 * (-(∑ σ, (3 * u / (2 * n)) ^ 2 * pairWeight (ωτ σ) ε) - 5 * ∑ σ, (uS / (4 * n)) ^ 2 * pairWeight (ωS σ) ε)

/-- the bubble at a load `ε`, `𝒥_a(ε)` -/
noncomputable def bubbleAt (n : ℝ) (ω : ι → ℝ) (ε : ℝ) : ℝ := 1 / (2 * n ^ 2) * ∑ σ, pairWeight (ω σ) ε

/-- **Corollary S5.11 (general `ν`)**: at a load `ε`, `δu(ε) = −18𝒥_τ(ε)u² − (5/2)𝒥_S(ε)u_S²`; with the
definition `δ₂(ε) := −δu(ε)/(u²𝒥_τ(0))` and the ray `u_{τS} = (2/3)u` (row S 1413),
`δ₂(ε) = 18𝒥_τ(ε)/𝒥_τ(0) + (10/9)𝒥_S(ε)/𝒥_τ(0)`. -/
theorem moment_dictionary_general (u n : ℝ) (hu : u ≠ 0) (hn : n ≠ 0) (ωτ ωS : ι → ℝ) (ε : ℝ)
    (hJ : bubbleAt n ωτ 0 ≠ 0) :
    contractionAt u (2 / 3 * u) n ωτ ωS ε =
        -18 * bubbleAt n ωτ ε * u ^ 2 - 5 / 2 * bubbleAt n ωS ε * (2 / 3 * u) ^ 2 ∧
      -contractionAt u (2 / 3 * u) n ωτ ωS ε / (u ^ 2 * bubbleAt n ωτ 0) =
        18 * (bubbleAt n ωτ ε / bubbleAt n ωτ 0) + 10 / 9 * (bubbleAt n ωS ε / bubbleAt n ωτ 0) := by
  have hc : contractionAt u (2 / 3 * u) n ωτ ωS ε =
      -18 * bubbleAt n ωτ ε * u ^ 2 - 5 / 2 * bubbleAt n ωS ε * (2 / 3 * u) ^ 2 := by
    unfold contractionAt bubbleAt
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
    ring
  refine ⟨hc, ?_⟩
  rw [hc]
  field_simp
  ring

theorem slot_closure (ρ r : ℝ) (hρ : 0 < ρ) : 18 + 10 / 9 * r = 2 * (ρ ^ 2 + 5 / 9 * r) ↔ ρ = 3 := by
  constructor
  · intro h
    have h2 : ρ ^ 2 = 9 := by linarith
    nlinarith [sq_nonneg (ρ - 3), sq_nonneg (ρ + 3)]
  · rintro rfl; ring

/-! ### On the chain objects -/

section Chain
open QEG.PaperI QEG.Gravity.Alpha Matrix
attribute [local instance] CellStorage.ng CellStorage.ip

/-- the trace part of the second Feshbach contraction on the chain: physical trace vertices `S.vertex σ none` over the
seven characters, with the derived pair weights at the derived frequencies -/
noncomputable def chainT {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) : ℝ :=
  ∑ σ : Fast, S.vertex σ none ^ 2 * pairWeight (I.freq σ.1) 0

/-- the shear part -/
noncomputable def chainSh {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) : ℝ :=
  ∑ σ : Fast, ∑ a : Fin 5, S.vertex σ (some a) ^ 2 * pairWeight (I.freq σ.1) 0

/-- the normalized second-depth moment: the contraction per unit of the carrier trace vertex, which is the physical
vertex divided by the binomial factor `C(4,2)/2` -/
noncomputable def delta2 {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) : ℝ :=
  2 * (chainT I S + chainSh I S) / (chainT I S / ((Nat.choose 4 2 : ℝ) / 2) ^ 2)

/-- the Gram norm of the fast image for a trace slot `ρ`: the source vertex per unit `s₀`, `s₀² = ρ τ₀²` -/
noncomputable def gramW {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) (ρ : ℝ) : ℝ :=
  (chainT I S + chainSh I S) / (chainT I S / ρ ^ 2)

theorem chainT_pos {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲) :
    0 < chainT I S ∧ 0 ≤ chainSh I S := by
  have hc : 0 < 1 / (2 * ‖S.d fun _ => false‖ ^ 2) := by
    have := norm_pos_iff.2 (S.ne fun _ => false); positivity
  have hP : ∀ σ : Fast, 0 < pairWeight (I.freq σ.1) 0 := fun σ => by
    rw [freq_eq h𝒲 I]
    have h1 := freq_pos σ
    rw [pairWeight_eq (by linarith)]
    have : 0 < 2 * √(wt σ.1 : ℝ) - 0 := by linarith
    positivity
  have hne : (Finset.univ : Finset Fast).Nonempty := ⟨⟨fun _ => true, by decide⟩, Finset.mem_univ _⟩
  refine ⟨Finset.sum_pos (fun σ _ => ?_) hne, Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (sq_nonneg _) (hP σ).le⟩
  rw [vertex_eq h𝒲 S σ none]
  simp only [vertexVal]
  exact mul_pos (pow_pos (mul_pos hc (by norm_num)) 2) (hP σ)

/-- **Gram form** (Lemma S5.10): the squared norm of the chain's fast image at zero load is the contraction divided by
the normalization `sourceNorm`, which is the trace contraction per unit `s₀` with `s₀² = (tr b)² τ₀²`. -/
theorem gram_form {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲) :
    sourceNorm I S = chainT I S / (trace traceB ^ 2) ^ 2 ∧
      inner ℝ (fastImage I S 0) (fastImage I S 0) = gramW I S (trace traceB ^ 2) := by
  have hP : ∀ σ : Fast, 0 < pairWeight (I.freq σ.1) 0 := fun σ => by
    rw [freq_eq h𝒲 I]
    have h1 := freq_pos σ
    rw [pairWeight_eq (by linarith)]
    have : 0 < 2 * √(wt σ.1 : ℝ) - 0 := by linarith
    positivity
  have hN : sourceNorm I S = chainT I S / (trace traceB ^ 2) ^ 2 := by
    unfold sourceNorm chainT; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hT := (chainT_pos h𝒲 I S).1
  have hN0 : 0 < sourceNorm I S := by rw [hN, trace_traceB]; positivity
  refine ⟨hN, ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [fastImage, Option.elim_none, Option.elim_some, inner_zero_left, zero_add]
  have e : ∀ σ : Fast, ∀ o, inner ℝ (S.vertex σ o * √(pairWeight (I.freq σ.1) 0) / √(sourceNorm I S))
      (S.vertex σ o * √(pairWeight (I.freq σ.1) 0) / √(sourceNorm I S)) =
      S.vertex σ o ^ 2 * pairWeight (I.freq σ.1) 0 / sourceNorm I S := fun σ o => by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt (hP σ).le,
      Real.sq_sqrt hN0.le]
  simp_rw [e]
  unfold gramW chainSh
  rw [← hN]
  have : chainT I S + ∑ σ : Fast, ∑ a : Fin 5, S.vertex σ (some a) ^ 2 * pairWeight (I.freq σ.1) 0 =
      ∑ σ : Fast, ∑ o : Option (Fin 5), S.vertex σ o ^ 2 * pairWeight (I.freq σ.1) 0 := by
    unfold chainT; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [Fintype.sum_option]
  rw [this, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_div]

/-- **The second determination of the trace slot** (Corollary 7.6, Lemma S5.10): equating the contraction per unit
carrier vertex with twice the Gram norm for a slot `ρ > 0`, `δ₂ = 2‖w‖²_ρ`, holds iff `ρ = 3`, for any positive
trace part and nonnegative shear part (the bubble sums enter both sides); the coupling slot `(tr b)² = 3`
(`trace_traceB`) satisfies it, so `δ₂ = 2‖w‖²` on the chain. -/
theorem slot_equation {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲) (ρ : ℝ)
    (hρ : 0 < ρ) : delta2 I S = 2 * gramW I S ρ ↔ ρ = 3 := by
  obtain ⟨hT, hSh⟩ := chainT_pos h𝒲 I S
  have hb : (Nat.choose 4 2 : ℝ) / 2 = 3 := by norm_num [Nat.choose]
  unfold delta2 gramW
  rw [hb]
  have hpos : 0 < chainT I S + chainSh I S := by linarith
  constructor
  · intro h
    have h' : (chainT I S + chainSh I S) * 3 ^ 2 = (chainT I S + chainSh I S) * ρ ^ 2 := by
      field_simp at h; nlinarith [h]
    have h9 : ρ ^ 2 = 9 := by
      have := mul_left_cancel₀ hpos.ne' h'; nlinarith [this]
    nlinarith [sq_nonneg (ρ - 3), sq_nonneg (ρ + 3)]
  · rintro rfl; ring

theorem delta2_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲) :
    delta2 I S = 2 * inner ℝ (fastImage I S 0) (fastImage I S 0) := by
  rw [(gram_form h𝒲 I S).2, trace_traceB]
  exact (slot_equation h𝒲 I S 3 (by norm_num)).2 rfl

/-- **The complete second-depth moment on the chain** (S5.7): with the derived vertices (`vertex_eq`: trace
`c₄·54/8`, shear `c₄·6/8` on five components, the ray `u_S/u = 2/3` in the text's normalization) and the common
frequencies (`𝖠 = I`), `chainSh = (5/81) chainT` and `δ₂ = 18 + 10/9`. -/
theorem delta2_value {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲) :
    chainSh I S = 5 / 81 * chainT I S ∧ delta2 I S = 18 + 10 / 9 := by
  have hSh : chainSh I S = 5 / 81 * chainT I S := by
    unfold chainSh chainT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [vertex_eq h𝒲 S, vertexVal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  obtain ⟨hT, -⟩ := chainT_pos h𝒲 I S
  refine ⟨hSh, ?_⟩
  unfold delta2
  rw [hSh, show (Nat.choose 4 2 : ℝ) / 2 = 3 by norm_num [Nat.choose]]
  field_simp
  ring

/-- **The Cayley expansion of the retained return** (Theorem 7.5 (ii), Lemma S5.10): for the Cayley transfer of the
enlarged generator `v` with `⟨b, v⟩ = 1`, the retained element is `1 − 2z/(1 + zμ₂)`, `μ₂ = ⟨v, v⟩`, which is
`1 − 2z + 2μ₂z² − 2μ₂²z³/(1 + zμ₂)`: its second-depth coefficient is `2μ₂`, a deformation `2(μ₂ − 1)` of the rank-one
value. -/
theorem cayley_retained {z : ℝ} (hz : 0 ≤ z) (v : RetSp) (hb : inner ℝ v retained = (1 : ℝ)) :
    inner ℝ retained (cayley z v retained) = 1 - 2 * z / (1 + z * inner ℝ v v) ∧
      1 - 2 * z / (1 + z * inner ℝ v v) =
        1 - 2 * z + 2 * inner ℝ v v * z ^ 2 - 2 * (inner ℝ v v) ^ 2 * z ^ 3 / (1 + z * inner ℝ v v) := by
  have hvv : 0 ≤ inner ℝ v v := real_inner_self_nonneg
  have hpos : 0 < 1 + z * inner ℝ v v := by positivity
  refine ⟨?_, ?_⟩
  · have hb' : inner ℝ retained v = (1 : ℝ) := by rw [real_inner_comm]; exact hb
    rw [cayley_eq hz, inner_sub_right, inner_smul_right, hb, hb']
    have : inner ℝ retained retained = (1 : ℝ) := by simp [retained]
    rw [this]; ring
  · field_simp; ring

/-- **The second-depth deformation of the chain's return is `2‖w‖²`**: on the generator `v = b + w` of the carrier
(`gen_moments`: `⟨b, Σb⟩ = 1`, `⟨b, Σ²b⟩ = 1 + ‖w‖²`), `μ₂ = 1 + ‖w‖²`, so `2(μ₂ − 1) = 2‖w‖²`. -/
theorem cayley_deformation {𝒲 : World} (P : PhaseCarrier 𝒲) :
    2 * (inner ℝ retained (rankOne P.gen (rankOne P.gen retained)) - 1) =
      2 * inner ℝ (fastImage P.incidence P.sites P.load) (fastImage P.incidence P.sites P.load) := by
  rw [P.gen_moments.2]; ring

/-- **The slot equation in any dimension**: for any positive trace part `T` and nonnegative shear part `Sh` of the
second Feshbach term (the bubble sums of the `2^d − 1` characters enter both sides), the direct contraction per unit
carrier vertex `2(T + Sh)/(T/3²)` equals the Cayley deformation `2(T + Sh)/(T/ρ²)` for the slot `ρ > 0` iff
`ρ = 3`. -/
theorem slot_equation_generic (T Sh ρ : ℝ) (hT : 0 < T) (hSh : 0 ≤ Sh) (hρ : 0 < ρ) :
    2 * (T + Sh) / (T / ((Nat.choose 4 2 : ℝ) / 2) ^ 2) = 2 * ((T + Sh) / (T / ρ ^ 2)) ↔ ρ = 3 := by
  rw [show (Nat.choose 4 2 : ℝ) / 2 = 3 by norm_num [Nat.choose]]
  have hpos : 0 < T + Sh := by linarith
  constructor
  · intro h
    field_simp at h
    have h9 : ρ ^ 2 = 9 := by
      have h' : (T + Sh) * 9 = (T + Sh) * ρ ^ 2 := by nlinarith [h]
      have := mul_left_cancel₀ hpos.ne' h'; linarith
    nlinarith [sq_nonneg (ρ - 3), sq_nonneg (ρ + 3)]
  · rintro rfl; ring

/-! ### At a load `ε` below the pair threshold -/

/-- the contraction (trace and shear parts) at the load `ε` -/
noncomputable def chainX {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) (ε : ℝ) : ℝ :=
  ∑ σ : Fast, ∑ o : Option (Fin 5), S.vertex σ o ^ 2 * pairWeight (I.freq σ.1) ε

/-- `δ₂(ε)`: the contraction at `ε` per unit carrier vertex at zero load (bubble unit) -/
noncomputable def delta2At {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) (ε : ℝ) : ℝ :=
  2 * chainX I S ε / (chainT I S / ((Nat.choose 4 2 : ℝ) / 2) ^ 2)

/-- `‖w_ε‖²_ρ`: the Gram norm at `ε` with the source normalization `N₀(ρ)` at zero load -/
noncomputable def gramAt {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) (ε ρ : ℝ) : ℝ :=
  chainX I S ε / (chainT I S / ρ ^ 2)

theorem gram_at {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲) {ε : ℝ} (hε : ε < 2) :
    inner ℝ (fastImage I S ε) (fastImage I S ε) = gramAt I S ε (trace traceB ^ 2) ∧ 0 < chainX I S ε := by
  have hP : ∀ σ : Fast, ∀ e < 2, 0 < pairWeight (I.freq σ.1) e := fun σ e he => by
    rw [freq_eq h𝒲 I]
    have h1 := freq_pos σ
    rw [pairWeight_eq (by linarith)]
    have : 0 < 2 * √(wt σ.1 : ℝ) - e := by linarith
    positivity
  have hN := (gram_form h𝒲 I S).1
  have hT := (chainT_pos h𝒲 I S).1
  have hN0 : 0 < sourceNorm I S := by rw [hN, trace_traceB]; positivity
  have hc : 0 < 1 / (2 * ‖S.d fun _ => false‖ ^ 2) := by
    have := norm_pos_iff.2 (S.ne fun _ => false); positivity
  have hne : (Finset.univ : Finset Fast).Nonempty := ⟨⟨fun _ => true, by decide⟩, Finset.mem_univ _⟩
  refine ⟨?_, ?_⟩
  · rw [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_prod_type]
    simp only [fastImage, Option.elim_none, Option.elim_some, inner_zero_left, zero_add]
    have e : ∀ σ : Fast, ∀ o, inner ℝ (S.vertex σ o * √(pairWeight (I.freq σ.1) ε) / √(sourceNorm I S))
        (S.vertex σ o * √(pairWeight (I.freq σ.1) ε) / √(sourceNorm I S)) =
        S.vertex σ o ^ 2 * pairWeight (I.freq σ.1) ε / sourceNorm I S := fun σ o => by
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt (hP σ ε hε).le,
        Real.sq_sqrt hN0.le]
    simp_rw [e]
    unfold gramAt chainX
    rw [← hN, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_div]
  · refine Finset.sum_pos (fun σ _ => ?_) hne
    rw [Fintype.sum_option]
    refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hP σ ε hε).le)
    rw [vertex_eq h𝒲 S σ none]
    simp only [vertexVal]
    exact mul_pos (pow_pos (mul_pos hc (by norm_num)) 2) (hP σ ε hε)

/-- **The second determination of the trace slot on the carrier** (Corollary 7.6, Theorem 7.5 (ii)): at the physical
load `ε = P.load`, the direct second Feshbach term in the bubble unit, `δ₂(ε)` (its definition in S5.7: the
second-depth coefficient of the return, `q = 1 + ½δ₂`), equals the Cayley deformation `2(μ₂ − 1)` of the return of the
carrier's generator (`cayley_retained`, `cayley_deformation`), computed with the source slot `ρ`, iff `ρ = 3`; the
coupling slot `(tr b)² = 3` satisfies it. -/
theorem second_determination {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) (ρ : ℝ) (hρ : 0 < ρ) :
    (delta2At P.incidence P.sites P.load = 2 * gramAt P.incidence P.sites P.load ρ ↔ ρ = 3) ∧
      delta2At P.incidence P.sites P.load =
        2 * (inner ℝ retained (rankOne P.gen (rankOne P.gen retained)) - 1) := by
  have hl : P.load < 2 := by linarith [(P.z_bounds h𝒲).2.2]
  obtain ⟨hg, hX⟩ := gram_at h𝒲 P.incidence P.sites hl
  have hT := (chainT_pos h𝒲 P.incidence P.sites).1
  have hgen : ∀ ρ' : ℝ, 0 < ρ' → (delta2At P.incidence P.sites P.load = 2 * gramAt P.incidence P.sites P.load ρ' ↔
      ρ' = 3) := fun ρ' hρ' => by
    unfold delta2At gramAt
    rw [show (Nat.choose 4 2 : ℝ) / 2 = 3 by norm_num [Nat.choose]]
    constructor
    · intro h
      field_simp at h
      have h9 : ρ' ^ 2 = 9 := by
        have h' : chainX P.incidence P.sites P.load * 9 = chainX P.incidence P.sites P.load * ρ' ^ 2 := by
          nlinarith [h]
        have := mul_left_cancel₀ hX.ne' h'; linarith
      nlinarith [sq_nonneg (ρ' - 3), sq_nonneg (ρ' + 3)]
    · rintro rfl; ring
  refine ⟨hgen ρ hρ, ?_⟩
  rw [cayley_deformation P, hg, trace_traceB]
  exact (hgen 3 (by norm_num)).2 rfl

/-- The energy bubble of Eq. (S5.x) at the relational value `ν = 0` (`μ_τ = μ_S = 0`):
`𝒥(ε) = (1/256) Σ_{k=1}^3 m_k/(k(2√k − ε))` with multiplicities `(3, 3, 1)`. -/
noncomputable def bubbleJ0 (ε : ℝ) : ℝ :=
  1 / 256 * (3 / (1 * (2 * √1 - ε)) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε)))

/-- **Corollary S5.11 (second-depth–Cayley moment correspondence)**: below the pair threshold the
normalized second-depth coefficient and the Gram of the fast image satisfy `δ₂(ε) = 2‖w_ε‖²`, so
the Cayley generator moment is `q(ε) = 1 + ‖w_ε‖² = 1 + ½δ₂(ε)`; with the ray `u_{τS}/u_{ττ} = 2/3`
the general-ratio coefficients are `18` and `(5/2)(4/9) = 10/9`; at `ν = 0` both bubbles are `𝒥`,
`‖w_ε‖² = (86/9)𝒥(ε)/𝒥(0)`, `½(18 + 10/9) = 86/9`, and `q(0) = 95/9`. -/
theorem moment_dictionary {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲)
    {ε : ℝ} (hε : ε < 2) :
    delta2At I S ε = 2 * inner ℝ (fastImage I S ε) (fastImage I S ε) ∧
      1 + inner ℝ (fastImage I S ε) (fastImage I S ε) = 1 + 1 / 2 * delta2At I S ε ∧
      (5 / 2 : ℝ) * (2 / 3) ^ 2 = 10 / 9 ∧ (1 / 2 : ℝ) * (18 + 10 / 9) = 86 / 9 ∧
      inner ℝ (fastImage I S ε) (fastImage I S ε) = 86 / 9 * (bubbleJ0 ε / bubbleJ0 0) ∧
      1 + inner ℝ (fastImage I S 0) (fastImage I S 0) = (95 / 9 : ℝ) := by
  obtain ⟨hg, hX⟩ := gram_at h𝒲 I S hε
  have hT := (chainT_pos h𝒲 I S).1
  have hd : delta2At I S ε = 2 * inner ℝ (fastImage I S ε) (fastImage I S ε) := by
    rw [hg, trace_traceB]
    unfold delta2At gramAt
    rw [show (Nat.choose 4 2 : ℝ) / 2 = 3 by norm_num [Nat.choose]]
    field_simp
  have h2 : (2 : ℝ) < 2 * √2 := by
    have : (1 : ℝ) < √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h3 : (2 : ℝ) < 2 * √3 := by
    have : (1 : ℝ) < √3 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hJ0 : 0 < bubbleJ0 0 := by
    unfold bubbleJ0; simp only [Real.sqrt_one, sub_zero]; positivity
  have hR : bubbleR ε = bubbleJ0 ε / bubbleJ0 0 := by
    unfold bubbleR bubbleJ0
    simp only [Real.sqrt_one, mul_one, one_mul, sub_zero]
    have a1 : (0 : ℝ) < 2 - ε := by linarith
    have a2 : (0 : ℝ) < 2 * √2 - ε := by linarith
    have a3 : (0 : ℝ) < 2 * √3 - ε := by linarith
    have s2 : (0 : ℝ) < √2 := by positivity
    have s3 : (0 : ℝ) < √3 := by positivity
    field_simp
    ring
  refine ⟨hd, by rw [hd]; ring, by norm_num, by norm_num, ?_, ?_⟩
  · rw [fast_gram h𝒲 I S hε, hR]
  · rw [fast_gram h𝒲 I S (by norm_num : (0 : ℝ) < 2)]
    have hR0 : bubbleR 0 = 1 := by
      have : (0 : ℝ) < 2 := by norm_num
      unfold bubbleR
      simp only [sub_zero]
      have s2 : (0 : ℝ) < √2 := by positivity
      have s3 : (0 : ℝ) < √3 := by positivity
      field_simp
      ring
    rw [hR0]; norm_num

/-- **Theorem S5.12 (value on the chain)**: with `q(0) = 1 + ‖w₀‖² = 95/9` (`moment_dictionary`),
the bound `−2(q(0)² − 1)` is `−17888/81`. -/
theorem third_moment_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲) :
    -2 * ((1 + inner ℝ (fastImage I S 0) (fastImage I S 0)) ^ 2 - 1) = -17888 / 81 := by
  rw [(moment_dictionary h𝒲 I S (by norm_num : (0 : ℝ) < 2)).2.2.2.2.2]; norm_num

end Chain

section ThirdMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem S5.12 (positive third-moment bound)**: for a positive symmetric generator with
`μ₁ = ⟨b, Σb⟩ = 1` and `μ₂ = q`, Cauchy–Schwarz for the positive form `⟨x, Σy⟩` at `x = b`,
`y = Σb` gives `μ₃ ≥ q²`, hence `δ₃ = −2(μ₃ − 1) ≤ −2(q² − 1)`. -/
theorem third_moment (S : E →ₗ[ℝ] E) (hsym : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y))
    (hpos : ∀ x, 0 ≤ inner ℝ x (S x)) (b : E) (h1 : inner ℝ b (S b) = 1) (q : ℝ)
    (h2 : inner ℝ b (S (S b)) = q) :
    q ^ 2 ≤ inner ℝ b (S (S (S b))) ∧ -2 * (inner ℝ b (S (S (S b))) - 1) ≤ -2 * (q ^ 2 - 1) := by
  set m3 := inner ℝ b (S (S (S b)))
  have key : ∀ t : ℝ, 0 ≤ m3 * (t * t) + 2 * q * t + 1 := by
    intro t
    have h := hpos (b + t • S b)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at h
    have e1 : inner ℝ (S b) (S b) = q := by rw [hsym]; exact h2
    have e2 : inner ℝ (S b) (S (S b)) = m3 := by rw [hsym]
    rw [h1, h2, e1, e2] at h; nlinarith [h]
  have hd := discrim_le_zero key
  unfold discrim at hd
  have : q ^ 2 ≤ m3 := by nlinarith [hd]
  exact ⟨this, by linarith⟩

/-- **Theorem S5.12 (value)**: at `q = q(0) = 95/9` (`moment_dictionary`), `−2(q² − 1) = −17888/81`. -/
theorem third_moment_value : -2 * ((95 / 9 : ℝ) ^ 2 - 1) = -17888 / 81 := by norm_num

/-- **Theorem S5.12 (equality for rank one)**: for `Σx = ⟨v, x⟩v` with `⟨v, b⟩ = 1`,
`μ₂ = ‖v‖²` and `μ₃ = ‖v‖⁴ = μ₂²`. -/
theorem rank_one_moments (v b : E) (hb : inner ℝ v b = 1) :
    let S : E → E := fun x => inner ℝ v x • v
    inner ℝ b (S (S b)) = ‖v‖ ^ 2 ∧ inner ℝ b (S (S (S b))) = (‖v‖ ^ 2) ^ 2 := by
  intro S
  have hSb : S b = v := by simp [S, hb]
  have hSv : S v = ‖v‖ ^ 2 • v := by simp [S, real_inner_self_eq_norm_sq]
  have hbv : inner ℝ b v = 1 := by rw [real_inner_comm]; exact hb
  refine ⟨?_, ?_⟩
  · rw [hSb, hSv, inner_smul_right, hbv, mul_one]
  · rw [hSb, hSv]
    have : S (‖v‖ ^ 2 • v) = (‖v‖ ^ 2) ^ 2 • v := by
      simp only [S, inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]; ring_nf
    rw [this, inner_smul_right, hbv, mul_one]

end ThirdMoment

end QEG.PaperIII
