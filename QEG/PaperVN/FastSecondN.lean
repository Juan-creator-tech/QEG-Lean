module

public import QEG.PaperVN.FastPolyN
public import QEG.PaperVN.FastBN

/-!
# The free second-order term of the fast block and its quartic coefficient
(Paper V, Supplement, Lemma S1.44, field `8c₄(S₂) = −zp` of `StepRealization`)

The free second Feshbach term of a step is `S₂(s) = ⟨V(s)†|0⟩, R₀ Q V(s)|0⟩`, with `V(s)` the vertex of the step at
collective coordinate `s` along `v = X/√8` (`FastHermite.vfun`) and `R₀ = Q h₀⁻¹ Q` the reduced free resolvent of the
42 fast oscillators (`FastFock.R0`). This module derives, on these concrete objects, that `S₂` is a polynomial in
`s` and that its quartic coefficient is the second-order zero-point shift of the block beta:
`8c₄(S₂) = −zp(u, μ, X)`.

* Part 1, `xop_vac`, `xop_one`: `z_j|0⟩ = σ_j e_{1_j}`, `z_i e_{1_j} = σ_i(δ_ij|0⟩ + √(1+δ_ij) e_{1_i+1_j})`;
* Part 2, `R0_sg`, `inner_sg`, `r0d_pair`, `pair_iff`, `vec2`, `inner_vec2`, `sum_pair`: `R₀` on two-quanta vectors
  and the regrouping `Σ_k f_k|Σ_{e_i+e_j=k} c_ij|² = 2Σ c_ij² f_ij − Σ c_ii² f_ii`;
* Part 3, `cell_sum_zero`, `cell_cross`, `Amode`, `vertex_two`, `vertex_three`: by Walsh orthogonality the order-`s²`
  vertex is the quadratic form `Σ_ij A_ij z_i z_j` of the coupling `A` of the fast modes (diagonal in the character),
  and the order-`s³` vertex vanishes because the cell fields sum to zero;
* Part 4, `vord`, `vfun_decomp`, `rep_of_raises`, `pair_ae`, `vec2_eq`, `rep_two`: the five orders of the vertex in
  `s`, and the order-`s²` vertex on the vacuum as an explicit two-quanta vector;
* Part 5, `vord_rep`, `vfun_ae`, `memLp_vfun`, `S2_poly`, `width_sum`, `c4_second`: the vertex and its adjoint on
  the vacuum in the Fock space, `S₂(s) = Σ_{m,n} ⟨W_m, R₀W_n⟩ s^{m+n}`, and
  `8c₄(S₂) = ¼ Σ_ij A_ij²/(ω_iω_j(ω_i+ω_j))` with the widths `σ_j² = 1/(2ω_j)`;
* Part 6, `iotaE`, `modeE`, `freq_modeE`, `Gfast_modeE`, `c4_second_zp`, `second_contDiff`, `second_order_field`:
  the relabelling of the 42 modes by (leg type, cube character) of the block beta, with equal frequencies and
  `G_fast = A/2`, which gives `8c₄(S₂) = −zp`; with the cited Hermite basis and `min μ ≥ −1/4`, the field holds
  along every direction and `S₂` is analytic there.

This replaces the citation of the second-order Rayleigh–Schrödinger term for this field (CITED, «Second-order
Feshbach term of a quadratic coupling»).
-/

@[expose] public section

namespace QEG.PaperVN.FastSecond

open MeasureTheory QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite QEG.PaperVN.FastCell
  QEG.PaperVN.FastMult QEG.PaperVN.FastPoly

/-- the basis vector of the occupation numbers `k` -/
noncomputable abbrev sg (k : Fin 42 → ℕ) : Fock := lp.single 2 k (1 : ℂ)

theorem sg_apply (k k' : Fin 42 → ℕ) : sg k k' = if k' = k then 1 else 0 := by
  classical
  simp [sg, lp.single_apply, Pi.single_apply]

theorem add_e1_ne_zero (k : Fin 42 → ℕ) (j : Fin 42) : k + e1 j ≠ 0 := by
  intro h
  have := congrFun h j
  simp [e1] at this

theorem e1_ne_zero (j : Fin 42) : e1 j ≠ 0 := by
  simpa using add_e1_ne_zero 0 j

theorem deg_one (j : Fin 42) : HasDeg 1 (sg (e1 j)) := by
  intro k hk
  rw [sg_apply, if_neg]
  rintro rfl
  simp [quanta, e1] at hk

/-- `z_j |0⟩ = σ_j e_{1_j}` -/
theorem xop_vac (σ : ℝ) (j : Fin 42) : xop single_deg0 σ j = (σ : ℂ) • sg (e1 j) := by
  ext k
  simp only [xop, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, smul_eq_mul, low_apply,
    rai_apply, raiF]
  have h0 : (sg 0) (k + e1 j) = 0 := by rw [sg_apply, if_neg (add_e1_ne_zero k j)]
  have hs : ∀ k', (sg 0) k' = if k' = 0 then 1 else 0 := fun k' => sg_apply 0 k'
  simp only [sg] at h0 hs
  rw [h0, mul_zero, zero_add, sg_apply (e1 j) k]
  simp only [hs]
  by_cases hk : k = e1 j
  · subst hk
    have h1 : e1 j j = 1 := by simp [e1]
    have h2 : e1 j - e1 j = 0 := by funext i; simp
    rw [if_neg (by rw [h1]; norm_num), h2, if_pos rfl, if_pos rfl, h1]
    simp
  · rw [if_neg hk]
    split_ifs with hj h2
    · simp
    · exfalso; apply hk
      have := eq_add_e1 hj; rw [h2, zero_add] at this; exact this.symm
    · simp

/-- `z_i e_{1_j} = σ_i(δ_ij |0⟩ + √(1+δ_ij) e_{1_i+1_j})` -/
theorem xop_one (σ : ℝ) (i j : Fin 42) :
    xop (deg_one j) σ i = (σ : ℂ) • ((if i = j then (1 : ℂ) else 0) • sg 0 +
      (Real.sqrt (1 + if i = j then 1 else 0) : ℂ) • sg (e1 i + e1 j)) := by
  ext k
  simp only [xop, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, smul_eq_mul, low_apply,
    rai_apply, raiF, sg_apply]
  congr 1
  -- the lowering part
  have hlow : (if k + e1 i = e1 j then (1 : ℂ) else 0) * (Real.sqrt ((k i : ℝ) + 1) : ℂ) =
      (if i = j then 1 else 0) * (if k = 0 then 1 else 0) := by
    by_cases hij : i = j
    · subst hij
      by_cases hk : k = 0
      · subst hk; simp
      · rw [if_neg, if_pos rfl, if_neg hk]; · simp
        intro h; apply hk; funext l
        have := congrFun h l; simp [e1] at this ⊢; exact this
    · rw [if_neg, if_neg hij]; · simp
      intro h
      have := congrFun h i
      simp [e1, hij] at this
  -- the raising part
  have hrai : (if k i = 0 then (0 : ℂ) else (Real.sqrt (k i) : ℂ) * (if k - e1 i = e1 j then 1 else 0)) =
      (Real.sqrt (1 + if i = j then 1 else 0) : ℂ) * (if k = e1 i + e1 j then 1 else 0) := by
    by_cases hk : k = e1 i + e1 j
    · subst hk
      have hki : (e1 i + e1 j) i = 1 + (if i = j then 1 else 0) := by
        by_cases hij : i = j <;> simp [e1, hij]
      have hsub : e1 i + e1 j - e1 i = e1 j := by funext l; simp
      rw [if_neg (by rw [hki]; omega), hsub, if_pos rfl, if_pos rfl, hki]
      push_cast; ring
    · rw [if_neg hk, mul_zero]
      split_ifs with h1 h2
      · rfl
      · exfalso; apply hk
        have := eq_add_e1 h1; rw [h2] at this; rw [← this, add_comm]
      · simp
  rw [mul_comm (Real.sqrt _ : ℂ), hlow, add_comm, hrai]
  ring


/-! ## Part 2: the free resolvent on two-quanta vectors -/

section Second

variable (w : Fin 42 → ℝ) {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ w j)

theorem R0_sg0 : R0 w hm hw (sg 0) = 0 := by
  ext k
  rw [R0_apply, sg_apply]
  split_ifs with h
  · subst h; simp [r0d]
  · simp

theorem R0_sg (k : Fin 42 → ℕ) : R0 w hm hw (sg k) = (r0d w k : ℂ) • sg k := by
  ext k'
  rw [R0_apply, lp.coeFn_smul, Pi.smul_apply, sg_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

theorem inner_sg (k k' : Fin 42 → ℕ) : inner ℂ (sg k) (sg k') = if k = k' then 1 else 0 := by
  classical
  rw [show sg k = lp.single 2 k (1 : ℂ) from rfl, lp.inner_single_left, sg_apply]
  split_ifs <;> simp

theorem level_pair (i j : Fin 42) : level w (e1 i + e1 j) = w i + w j := by
  unfold level
  simp [e1, Pi.single_apply, mul_add, Finset.sum_add_distrib]

theorem r0d_pair (i j : Fin 42) : r0d w (e1 i + e1 j) = 1 / (w i + w j) := by
  unfold r0d
  rw [if_neg (add_e1_ne_zero _ j), level_pair]

/-- two two-quanta occupation vectors agree exactly when the pairs of modes agree -/
theorem pair_iff (i j i' j' : Fin 42) :
    e1 i + e1 j = e1 i' + e1 j' ↔ (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  have he : ∀ a b : Fin 42, e1 a = e1 b → a = b := by
    intro a b h
    have := congrFun h a
    by_contra hab
    simp [e1, Pi.single_apply, Ne.symm hab] at this
  constructor
  · intro h
    have hi := congrFun h i
    simp only [Pi.add_apply, e1, Pi.single_apply] at hi
    by_cases h1 : i = i'
    · subst h1
      left; refine ⟨rfl, ?_⟩
      exact (he _ _ (add_left_cancel h)).symm
    · by_cases h2 : i = j'
      · subst h2
        right; refine ⟨?_, rfl⟩
        rw [add_comm (e1 i') (e1 i)] at h
        exact (he _ _ (add_left_cancel h)).symm
      · exfalso
        simp only [if_true, if_neg h1, if_neg h2] at hi
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

theorem sum4_swap {ι κ α : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid α] (f : ι → ι → κ → κ → α) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- a two-quanta vector plus a vacuum component -/
noncomputable def vec2 (c : Fin 42 → Fin 42 → ℝ) (d : ℂ) : Fock :=
  (∑ i, ∑ j, (c i j : ℂ) • sg (e1 i + e1 j)) + d • sg 0

theorem inner_vec2 (c c' : Fin 42 → Fin 42 → ℝ) (d d' : ℂ) :
    inner ℂ (vec2 c d) (R0 w hm hw (vec2 c' d')) =
      ((∑ i, ∑ j, ∑ i', ∑ j', c i j * c' i' j' *
        (if e1 i + e1 j = e1 i' + e1 j' then 1 / (w i' + w j') else 0) : ℝ) : ℂ) := by
  unfold vec2
  have hz : r0d w 0 = 0 := by simp [r0d]
  have h0 : ∀ i j, (if (0 : Fin 42 → ℕ) = e1 i + e1 j then (1 : ℂ) else 0) = 0 := fun i j => by
    rw [if_neg (Ne.symm (add_e1_ne_zero _ j))]
  have h0' : ∀ i j, (if e1 i + e1 j = (0 : Fin 42 → ℕ) then (1 : ℂ) else 0) = 0 := fun i j => by
    rw [if_neg (add_e1_ne_zero _ j)]
  simp only [map_add, map_sum, map_smul, R0_sg, hz, Complex.ofReal_zero, zero_smul, smul_zero, add_zero,
    inner_add_left, inner_add_right, sum_inner, inner_smul_left, inner_sum, inner_smul_right, inner_sg, r0d_pair,
    h0, h0', mul_zero, Complex.conj_ofReal]
  push_cast
  simp only [Finset.mul_sum]
  rw [sum4_swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  split_ifs <;> push_cast <;> ring

/-- **The regrouping of the two-quanta sum.** -/
theorem sum_pair (c f : Fin 42 → Fin 42 → ℝ) (hc : ∀ i j, c i j = c j i) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, ∑ i', ∑ j', c i j * c i' j' * (if e1 i + e1 j = e1 i' + e1 j' then f i' j' else 0) =
      2 * ∑ i, ∑ j, c i j ^ 2 * f i j - ∑ i, c i i ^ 2 * f i i := by
  have key : ∀ i j, ∑ i', ∑ j', c i j * c i' j' * (if e1 i + e1 j = e1 i' + e1 j' then f i' j' else 0) =
      2 * (c i j ^ 2 * f i j) - (if i = j then c i i ^ 2 * f i i else 0) := by
    intro i j
    have e : ∀ i' j', c i j * c i' j' * (if e1 i + e1 j = e1 i' + e1 j' then f i' j' else 0) =
        (if i' = i then (if j' = j then c i j * c i' j' * f i' j' else 0) else 0) +
        (if i' = j then (if j' = i then c i j * c i' j' * f i' j' else 0) else 0) -
        (if i = j then (if i' = i then (if j' = i then c i j * c i' j' * f i' j' else 0) else 0) else 0) := by
      intro i' j'
      simp only [pair_iff]
      by_cases a1 : i' = i <;> by_cases a2 : j' = j <;> by_cases a3 : i' = j <;> by_cases a4 : j' = i <;>
        by_cases a5 : i = j <;> simp_all
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij, hc j i, hf j i]; ring
  simp only [key, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Second

/-! ## Part 3: the order-`s²` vertex as a quadratic form in the mode amplitudes -/

section Quadratic

open QEG.Unification.Chain QEG.PaperVN.FastB

/-- the nonzero Walsh characters have zero sum over the cells -/
theorem walsh_sum (k : Fin 7) : ∑ c : Fin 8, walshR k.succ c = 0 := by
  fin_cases k <;> simp [walshR, QEG.PaperIII.Cube.walshVec, Fin.sum_univ_eight]

/-- the cell fields sum to zero -/
theorem cell_sum_zero (z : Fin 42 → ℝ) (e : Fin 6) : ∑ c, fastEmb z c e = 0 := by
  simp only [fastEmb]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [← Finset.mul_sum, walsh_sum]

/-- `Σ_c y_{c,e} y_{c,f} = Σ_{σ≠0} z_{σ,e} z_{σ,f}` -/
theorem cell_cross (z : Fin 42 → ℝ) (e f : Fin 6) :
    ∑ c, fastEmb z c e * fastEmb z c f =
      ∑ k : Fin 7, z (fastIndex.symm (k, e)) * z (fastIndex.symm (k, f)) := by
  set a : Fin 7 → ℝ := fun k => z (fastIndex.symm (k, e))
  set a' : Fin 7 → ℝ := fun k => z (fastIndex.symm (k, f))
  have h8 : (1 / √8) * (1 / √8) = (1 / 8 : ℝ) := by
    rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc ∑ c, fastEmb z c e * fastEmb z c f
      = ∑ c, (1 / 8) * ∑ k, ∑ k', a k * a' k' * (walshR k.succ c * walshR k'.succ c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [fastEmb]
        rw [mul_mul_mul_comm, h8, Finset.sum_mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_)
        simp only [a, a']; ring
    _ = (1 / 8) * ∑ k, ∑ k', a k * a' k' * ∑ c, walshR k.succ c * walshR k'.succ c := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ k, a k * a' k := by
        simp only [walsh_orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring

/-- the coupling matrix of the fast modes induced by a retained vector `v`: `M_ef = Σ_ab T_abef v_a v_b` -/
noncomputable def Mv (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (e f : Fin 6) : ℝ :=
  ∑ a, ∑ b, T a b e f * v a * v b

/-- its lift to the 42 fast modes: diagonal in the character -/
noncomputable def Amode (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (i j : Fin 42) : ℝ :=
  if (fastIndex i).1 = (fastIndex j).1 then Mv T v (fastIndex i).2 (fastIndex j).2 else 0

theorem T4_vvyy (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v y : Fin 6 → ℝ) :
    QEG.PaperVN.FastSector.T4 T v v y y = ∑ e, ∑ f, Mv T v e f * (y e * y f) := by
  unfold QEG.PaperVN.FastSector.T4 Mv
  rw [sum4_swap]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The order-`s²` vertex is the quadratic form of `Amode`**: `Σ_c T₄(v,v,y_c,y_c) = Σ_ij A_ij z_i z_j`. -/
theorem vertex_two (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (z : Fin 42 → ℝ) :
    ∑ c, QEG.PaperVN.FastSector.T4 T v v (fastEmb z c) (fastEmb z c) =
      ∑ i, ∑ j, Amode T v i j * z i * z j := by
  simp only [T4_vvyy]
  rw [Finset.sum_comm]
  have h1 : ∀ e, ∑ c, ∑ f, Mv T v e f * (fastEmb z c e * fastEmb z c f) =
      ∑ f, Mv T v e f * ∑ k : Fin 7, z (fastIndex.symm (k, e)) * z (fastIndex.symm (k, f)) := by
    intro e; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, cell_cross]
  simp only [h1]
  rw [← Equiv.sum_comp fastIndex.symm (fun i => ∑ j, Amode T v i j * z i * z j)]
  simp only [← Equiv.sum_comp fastIndex.symm (fun j => Amode T v _ j * z _ * z j)]
  simp only [Amode, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have hR : ∀ k e, ∑ k', ∑ f, (if k = k' then Mv T v e f else 0) * z (fastIndex.symm (k, e)) *
      z (fastIndex.symm (k', f)) = ∑ f, Mv T v e f * z (fastIndex.symm (k, e)) * z (fastIndex.symm (k, f)) := by
    intro k e
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [hR, Finset.mul_sum]
  calc ∑ e, ∑ f, ∑ k, Mv T v e f * (z (fastIndex.symm (k, e)) * z (fastIndex.symm (k, f)))
      = ∑ e, ∑ k, ∑ f, Mv T v e f * (z (fastIndex.symm (k, e)) * z (fastIndex.symm (k, f))) :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ k, ∑ e, ∑ f, Mv T v e f * (z (fastIndex.symm (k, e)) * z (fastIndex.symm (k, f))) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        ring

/-- the order-`s³` vertex vanishes: `Σ_c T₄(v,v,v,y_c) = T₄(v,v,v,Σ_c y_c) = 0` -/
theorem vertex_three (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (z : Fin 42 → ℝ) :
    ∑ c, QEG.PaperVN.FastSector.T4 T v v v (fastEmb z c) = 0 := by
  unfold QEG.PaperVN.FastSector.T4
  have : ∀ c, ∑ i, ∑ j, ∑ k, ∑ l, T i j k l * v i * v j * v k * fastEmb z c l =
      ∑ i, ∑ j, ∑ k, ∑ l, (T i j k l * v i * v j * v k) * fastEmb z c l := fun c => rfl
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.mul_sum, cell_sum_zero, mul_zero]

end Quadratic

/-! ## Part 4: the vertex in the Fock space, order by order in `s` -/

section Decomp

open QEG.Unification.Chain QEG.PaperVN.FastSector

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

/-- the five orders of the vertex in the collective coordinate -/
noncomputable def vord (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) :
    Fin 5 → (Fin 42 → ℝ) → ℂ := ![
  fun z => ∑ c, ((T4 T (fastEmb z c) (fastEmb z c) (fastEmb z c) (fastEmb z c) / 24 : ℝ) : ℂ),
  fun z => ∑ c, ((4 * T4 T v (fastEmb z c) (fastEmb z c) (fastEmb z c) / 24 : ℝ) : ℂ),
  fun z => ∑ c, ((6 * T4 T v v (fastEmb z c) (fastEmb z c) / 24 : ℝ) : ℂ),
  fun z => ∑ c, ((4 * T4 T v v v (fastEmb z c) / 24 : ℝ) : ℂ),
  fun z => ∑ c : Fin 8, ((T4 T v v v v / 24 : ℝ) : ℂ)]

theorem vfun_decomp (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ) (z : Fin 42 → ℝ) :
    vfun utt uts uss v s z =
      ∑ m : Fin 5, s ^ (m : ℕ) * vord (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v m z := by
  unfold vfun QEG.PaperVN.FastVertex.vert
  rw [Fin.sum_univ_five]
  simp only [vord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  norm_num
  ring

theorem vord_conj (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (m : Fin 5) (z : Fin 42 → ℝ) :
    (starRingEnd ℂ) (vord T v m z) = vord T v m z := by
  fin_cases m <;>
    simp only [vord, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons,
      map_sum, Complex.conj_ofReal]

/-- a function that raises by `d` is, on the vacuum, a vector with at most `d` quanta -/
theorem rep_of_raises (hb0 : b 0 = vacOne μτ μS) {d : ℕ} {g : (Fin 42 → ℝ) → ℂ} (hg : Raises b d g) :
    ∃ c : Fock, HasDeg d c ∧ ∀ᵐ z ∂vac μτ μS, g z = (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z := by
  obtain ⟨c, hc, he⟩ := hg 0 _ single_deg0
  refine ⟨c, by simpa using hc, ?_⟩
  rw [b.repr_symm_single, hb0] at he
  filter_upwards [he, (memLp_const (1 : ℂ) (p := 2) (μ := vac μτ μS)).coeFn_toLp] with z h2 h3
  unfold vacOne at h2
  rw [h3, mul_one] at h2
  exact h2

/-- the vacuum as a function is `1` -/
theorem vac_one_ae (hb0 : b 0 = vacOne μτ μS) :
    ∀ᵐ z ∂vac μτ μS, (b.repr.symm (sg 0) : (Fin 42 → ℝ) → ℂ) z = 1 := by
  rw [show sg 0 = lp.single 2 (0 : Fin 42 → ℕ) (1 : ℂ) from rfl, b.repr_symm_single, hb0]
  exact (memLp_const (1 : ℂ) (p := 2) (μ := vac μτ μS)).coeFn_toLp

/-- the widths of the fast modes, `σ_j = (1/(2ω_j))^{1/2}` -/
noncomputable def sw (μτ μS : ℝ) (j : Fin 42) : ℝ := Real.sqrt (modeVar μτ μS j)

/-- **`z_i z_j |0⟩ = σ_j z_i e_{1_j}`**, almost everywhere -/
theorem pair_ae (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (i j : Fin 42) :
    ∀ᵐ z ∂vac μτ μS, (z i : ℂ) * (z j : ℂ) =
      (b.repr.symm ((sw μτ μS j : ℂ) • xop (deg_one j) (sw μτ μS i) i) : (Fin 42 → ℝ) → ℂ) z := by
  have h1 := mul_mode b hr single_deg0 j
  rw [xop_vac] at h1
  have h2 := mul_mode b hr (deg_one j) i
  have h0 := vac_one_ae b hb0
  rw [map_smul] at h1 ⊢
  filter_upwards [h1, h2, h0, Lp.coeFn_smul (sw μτ μS j : ℂ) (b.repr.symm (sg (e1 j))),
    Lp.coeFn_smul (sw μτ μS j : ℂ) (b.repr.symm (xop (deg_one j) (sw μτ μS i) i))] with z a1 a2 a0 a3 a4
  simp only [sg] at a0
  simp only [sw] at a3 a4 ⊢
  rw [a0, mul_one, a3] at a1
  rw [a4, a1]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← a2]; ring

/-- the coefficients of the order-`s²` vector -/
noncomputable def c2 (μτ μS : ℝ) (A : Fin 42 → Fin 42 → ℝ) (i j : Fin 42) : ℝ :=
  A i j * sw μτ μS i * sw μτ μS j * Real.sqrt (1 + if i = j then 1 else 0)

noncomputable def d2 (μτ μS : ℝ) (A : Fin 42 → Fin 42 → ℝ) : ℂ := ((∑ i, A i i * sw μτ μS i ^ 2 : ℝ) : ℂ)

theorem vec2_eq (μτ μS : ℝ) (A : Fin 42 → Fin 42 → ℝ) :
    ∑ i, ∑ j, (A i j : ℂ) • ((sw μτ μS j : ℂ) • xop (deg_one j) (sw μτ μS i) i) =
      vec2 (c2 μτ μS A) (d2 μτ μS A) := by
  simp only [xop_one, smul_add, Finset.sum_add_distrib, smul_smul]
  unfold vec2
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold c2; push_cast; ring_nf
  · simp only [← Finset.sum_smul]
    unfold d2
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

/-- **The order-`s²` vertex on the vacuum.** -/
theorem rep_two (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ)
    (v : Fin 6 → ℝ) :
    ∀ᵐ z ∂vac μτ μS, vord T v 2 z =
      (b.repr.symm (vec2 (c2 μτ μS (fun i j => Amode T v i j / 4)) (d2 μτ μS (fun i j => Amode T v i j / 4))) :
        (Fin 42 → ℝ) → ℂ) z := by
  set A : Fin 42 → Fin 42 → ℝ := fun i j => Amode T v i j / 4
  have hpt : ∀ z, vord T v 2 z = ∑ i, ∑ j, (A i j : ℂ) * ((z i : ℂ) * (z j : ℂ)) := by
    intro z
    have h := vertex_two T v z
    simp only [vord, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have e : ∑ c, ((6 * T4 T v v (fastEmb z c) (fastEmb z c) / 24 : ℝ) : ℂ) =
        (((1 / 4) * ∑ c, T4 T v v (fastEmb z c) (fastEmb z c) : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [e, h]
    push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A]; push_cast; ring
  set u : Fin 42 → Fin 42 → Fock := fun i j => (sw μτ μS j : ℂ) • xop (deg_one j) (sw μτ μS i) i with hu
  have hall : ∀ᵐ z ∂vac μτ μS, ∀ i j, (z i : ℂ) * (z j : ℂ) = (b.repr.symm (u i j) : (Fin 42 → ℝ) → ℂ) z := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact pair_ae b hb0 hr i j
  have hv : vec2 (c2 μτ μS A) (d2 μτ μS A) = ∑ i, ∑ j, (A i j : ℂ) • u i j := (vec2_eq μτ μS A).symm
  rw [hv]
  simp only [map_sum, map_smul]
  have hsum := Lp.coeFn_finsetSum Finset.univ fun i => ∑ j, (A i j : ℂ) • b.repr.symm (u i j)
  have hin : ∀ᵐ z ∂vac μτ μS, ∀ i, ((∑ j, (A i j : ℂ) • b.repr.symm (u i j) : L2vac μτ μS) :
      (Fin 42 → ℝ) → ℂ) z = ∑ j, (A i j : ℂ) * (b.repr.symm (u i j) : (Fin 42 → ℝ) → ℂ) z := by
    rw [ae_all_iff]; intro i
    have h1 := Lp.coeFn_finsetSum Finset.univ fun j => (A i j : ℂ) • b.repr.symm (u i j)
    have h2 : ∀ᵐ z ∂vac μτ μS, ∀ j, (((A i j : ℂ) • b.repr.symm (u i j) : L2vac μτ μS) : (Fin 42 → ℝ) → ℂ) z =
        (A i j : ℂ) * (b.repr.symm (u i j) : (Fin 42 → ℝ) → ℂ) z := by
      rw [ae_all_iff]; intro j
      filter_upwards [Lp.coeFn_smul (A i j : ℂ) (b.repr.symm (u i j))] with z hz
      rw [hz]; rfl
    filter_upwards [h1, h2] with z a1 a2
    rw [a1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => a2 j
  filter_upwards [hall, hsum, hin] with z a0 a1 a2
  rw [hpt, a1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a2 i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [a0 i j]

end Decomp

/-! ## Part 5: the free second-order term as a polynomial and its quartic coefficient -/

section Coefficient

open QEG.Unification.Chain QEG.PaperVN.FastSector QEG.PaperVN.EtaRemainder

theorem c4_mono (a : ℂ) (n : ℕ) : c4 (fun s => a * s ^ n) = if n = 4 then a.re else 0 := by
  unfold c4
  rw [iteratedDeriv_const_mul_field a (fun s : ℂ => s ^ n), iteratedDeriv_fun_pow_zero]
  by_cases h : n = 4
  · subst h; simp [Nat.factorial]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem c4_fsum {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i, ContDiffAt ℂ 4 (f i) 0) :
    c4 (fun s => ∑ i ∈ t, f i s) = ∑ i ∈ t, c4 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [c4]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [c4_add (hf a) (ContDiffAt.sum fun i _ => hf i), ih]

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

/-- **The Fock vectors of the five orders of the vertex.** -/
theorem vord_rep (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ)
    (v : Fin 6 → ℝ) :
    ∃ W : Fin 5 → Fock, W 2 = vec2 (c2 μτ μS (fun i j => Amode T v i j / 4))
        (d2 μτ μS (fun i j => Amode T v i j / 4)) ∧ W 3 = 0 ∧ (∃ κ : ℂ, W 4 = κ • sg 0) ∧
      ∀ m, ∀ᵐ z ∂vac μτ μS, vord T v m z = (b.repr.symm (W m) : (Fin 42 → ℝ) → ℂ) z := by
  have hy : ∀ c i, Raises b 1 fun z => (fastEmb z c i : ℂ) := fun c i => raises_cell b hr c i
  have hv : ∀ i, Raises b 0 fun (_ : Fin 42 → ℝ) => (v i : ℂ) := raises_vec b v
  -- order 0
  have r0 : Raises b (1 + 1 + 1 + 1) (vord T v 0) := by
    have e : vord T v 0 = fun z => ∑ c ∈ Finset.univ, (1 / 24 : ℂ) *
        ((T4 T (fastEmb z c) (fastEmb z c) (fastEmb z c) (fastEmb z c) : ℝ) : ℂ) := by
      funext z; simp only [vord, Matrix.cons_val_zero]; push_cast
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [e]
    exact raises_sum b _ fun c _ => Raises.const_mul b (raises_T4 b T (hy c) (hy c) (hy c) (hy c)) _
  -- order 1
  have r1 : Raises b (0 + 1 + 1 + 1) (vord T v 1) := by
    have e : vord T v 1 = fun z => ∑ c ∈ Finset.univ, (4 / 24 : ℂ) *
        ((T4 T v (fastEmb z c) (fastEmb z c) (fastEmb z c) : ℝ) : ℂ) := by
      funext z; simp only [vord, Matrix.cons_val_one, Matrix.head_cons]; push_cast
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [e]
    exact raises_sum b _ fun c _ => Raises.const_mul b (raises_T4 b T hv (hy c) (hy c) (hy c)) _
  obtain ⟨W0, -, h0⟩ := rep_of_raises b hb0 r0
  obtain ⟨W1, -, h1⟩ := rep_of_raises b hb0 r1
  set κ : ℂ := ∑ c : Fin 8, ((T4 T v v v v / 24 : ℝ) : ℂ)
  refine ⟨![W0, W1, vec2 (c2 μτ μS (fun i j => Amode T v i j / 4)) (d2 μτ μS (fun i j => Amode T v i j / 4)),
    0, κ • sg 0], rfl, rfl, ⟨κ, rfl⟩, ?_⟩
  intro m
  fin_cases m
  · exact h0
  · exact h1
  · exact rep_two b hb0 hr T v
  · have hz : ∀ z, vord T v 3 z = 0 := by
      intro z
      simp only [vord, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      have : ∑ c, ((4 * T4 T v v v (fastEmb z c) / 24 : ℝ) : ℂ) =
          (((4 / 24) * ∑ c, T4 T v v v (fastEmb z c) : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [this, vertex_three]; simp
    filter_upwards [Lp.coeFn_zero ℂ 2 (vac μτ μS)] with z hz0
    simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, map_zero]
    rw [hz0, hz z]; rfl
  · filter_upwards [vac_one_ae b hb0, Lp.coeFn_smul κ (b.repr.symm (sg 0))] with z a0 a1
    simp only [Fin.reduceFinMk, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, map_smul]
    rw [a1, Pi.smul_apply, a0, smul_eq_mul, mul_one]
    simp only [vord, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, κ]

/-- **The vertex and its adjoint on the vacuum, in the Fock space.** -/
theorem vfun_ae (utt uts uss : ℝ) (v : Fin 6 → ℝ) {W : Fin 5 → Fock}
    (hW : ∀ m, ∀ᵐ z ∂vac μτ μS, vord (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v m z =
      (b.repr.symm (W m) : (Fin 42 → ℝ) → ℂ) z) (s : ℂ) :
    (∀ᵐ z ∂vac μτ μS, vfun utt uts uss v s z =
      (b.repr.symm (∑ m : Fin 5, s ^ (m : ℕ) • W m) : (Fin 42 → ℝ) → ℂ) z) ∧
    (∀ᵐ z ∂vac μτ μS, (starRingEnd ℂ) (vfun utt uts uss v s z) =
      (b.repr.symm (∑ m : Fin 5, (starRingEnd ℂ s) ^ (m : ℕ) • W m) : (Fin 42 → ℝ) → ℂ) z) := by
  have hall : ∀ᵐ z ∂vac μτ μS, ∀ m, vord (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v m z =
      (b.repr.symm (W m) : (Fin 42 → ℝ) → ℂ) z := ae_all_iff.mpr hW
  have hlin : ∀ t : ℂ, ∀ᵐ z ∂vac μτ μS,
      (b.repr.symm (∑ m : Fin 5, t ^ (m : ℕ) • W m) : (Fin 42 → ℝ) → ℂ) z =
        ∑ m : Fin 5, t ^ (m : ℕ) * (b.repr.symm (W m) : (Fin 42 → ℝ) → ℂ) z := by
    intro t
    simp only [map_sum, map_smul]
    have h1 := Lp.coeFn_finsetSum Finset.univ fun m : Fin 5 => t ^ (m : ℕ) • b.repr.symm (W m)
    have h2 : ∀ᵐ z ∂vac μτ μS, ∀ m : Fin 5, ((t ^ (m : ℕ) • b.repr.symm (W m) : L2vac μτ μS) :
        (Fin 42 → ℝ) → ℂ) z = t ^ (m : ℕ) * (b.repr.symm (W m) : (Fin 42 → ℝ) → ℂ) z := by
      rw [ae_all_iff]; intro m
      filter_upwards [Lp.coeFn_smul (t ^ (m : ℕ)) (b.repr.symm (W m))] with z hz
      rw [hz]; rfl
    filter_upwards [h1, h2] with z a1 a2
    rw [a1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ => a2 m
  constructor
  · filter_upwards [hall, hlin s] with z a1 a2
    rw [vfun_decomp, a2]
    exact Finset.sum_congr rfl fun m _ => by rw [a1 m]
  · filter_upwards [hall, hlin (starRingEnd ℂ s)] with z a1 a2
    rw [vfun_decomp, a2, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, vord_conj, a1 m]

/-- the vertex is square integrable on the free vacuum (it is a vector with at most four quanta) -/
theorem memLp_vfun (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ) :
    MemLp (vfun utt uts uss v s) 2 (vac μτ μS) := by
  obtain ⟨W, -, -, -, hW⟩ := vord_rep b hb0 hr (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v
  have h : (b.repr.symm (∑ m : Fin 5, s ^ (m : ℕ) • W m) : (Fin 42 → ℝ) → ℂ) =ᵐ[vac μτ μS]
      vfun utt uts uss v s := by
    filter_upwards [(vfun_ae b utt uts uss v hW s).1] with z hz using hz.symm
  exact (Lp.memLp _).ae_eq h

/-- **The free second-order term is a polynomial in the collective coordinate.** With
`ψ = b(V(s)†|0⟩)` and `φ = b(Q V(s)|0⟩)`, `⟨ψ, R₀ φ⟩ = Σ_{m,n} ⟨W_m, R₀ W_n⟩ s^{m+n}`. -/
theorem S2_poly (utt uts uss : ℝ) (v : Fin 6 → ℝ) (hb0 : b 0 = vacOne μτ μS) {W : Fin 5 → Fock}
    (hW : ∀ m, ∀ᵐ z ∂vac μτ μS, vord (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v m z =
      (b.repr.symm (W m) : (Fin 42 → ℝ) → ℂ) z)
    (hV : ∀ s, MemLp (vfun utt uts uss v s) 2 (vac μτ μS)) (w : Fin 42 → ℝ) {m : ℝ} (hm : 0 < m)
    (hw : ∀ j, m ≤ w j) (s : ℂ) :
    inner ℂ (b.repr ((memLp_conj (hV s)).toLp _))
        (R0 w hm hw (b.repr ((hV s).toLp _ - inner ℂ (vacOne μτ μS) ((hV s).toLp _) • vacOne μτ μS))) =
      ∑ m : Fin 5, ∑ n : Fin 5, inner ℂ (W m) (R0 w hm hw (W n)) * s ^ ((m : ℕ) + n) := by
  have e1 : (hV s).toLp _ = b.repr.symm (∑ m : Fin 5, s ^ (m : ℕ) • W m) := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hV s), (vfun_ae b utt uts uss v hW s).1] with z h1 h2
    rw [h1, h2]
  have e2 : (memLp_conj (hV s)).toLp _ = b.repr.symm (∑ m : Fin 5, (starRingEnd ℂ s) ^ (m : ℕ) • W m) := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_conj (hV s)), (vfun_ae b utt uts uss v hW s).2] with z h1 h2
    rw [h1, ← h2]
  have e3 : ∀ x : Fock, inner ℂ (vacOne μτ μS) (b.repr.symm x) = x 0 := by
    intro x; rw [← hb0, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [e1, e2, e3, map_sub, map_smul, ← hb0, b.repr_self, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, map_sub, map_smul,
    show lp.single 2 (0 : Fin 42 → ℕ) (1 : ℂ) = sg 0 from rfl, R0_sg0, smul_zero, sub_zero]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_pow,
    Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]; ring

/-- the two-quanta algebra of the widths: `2Σc²f − Σc_ii²f_ii = ½ Σ A²/(ω_iω_j(ω_i+ω_j))` -/
theorem width_sum (A : Fin 42 → Fin 42 → ℝ) (w σ : Fin 42 → ℝ) (hw : ∀ j, 0 < w j)
    (hσ : ∀ j, σ j ^ 2 = 1 / (2 * w j)) :
    2 * ∑ i, ∑ j, (A i j * σ i * σ j * Real.sqrt (1 + if i = j then 1 else 0)) ^ 2 * (1 / (w i + w j)) -
      ∑ i, (A i i * σ i * σ i * Real.sqrt (1 + if i = i then 1 else 0)) ^ 2 * (1 / (w i + w i)) =
      1 / 2 * ∑ i, ∑ j, A i j ^ 2 / (w i * w j * (w i + w j)) := by
  have hsq : ∀ i j, (A i j * σ i * σ j * Real.sqrt (1 + if i = j then 1 else 0)) ^ 2 =
      A i j ^ 2 * σ i ^ 2 * σ j ^ 2 * (1 + if i = j then 1 else 0) := by
    intro i j
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by split_ifs <;> norm_num)]
  simp only [hsq, if_true]
  have hsplit : ∀ i, ∑ j, A i j ^ 2 * σ i ^ 2 * σ j ^ 2 * (1 + if i = j then 1 else 0) * (1 / (w i + w j)) =
      ∑ j, A i j ^ 2 * σ i ^ 2 * σ j ^ 2 * (1 / (w i + w j)) +
        A i i ^ 2 * σ i ^ 2 * σ i ^ 2 * (1 / (w i + w i)) := by
    intro i
    have e : ∀ j, A i j ^ 2 * σ i ^ 2 * σ j ^ 2 * (1 + if i = j then 1 else 0) * (1 / (w i + w j)) =
        A i j ^ 2 * σ i ^ 2 * σ j ^ 2 * (1 / (w i + w j)) +
          (if i = j then A i j ^ 2 * σ i ^ 2 * σ j ^ 2 * (1 / (w i + w j)) else 0) := by
      intro j; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  simp only [hsplit]
  rw [Finset.sum_add_distrib, mul_add]
  have hH : ∑ i, (A i i * σ i * σ i * Real.sqrt (1 + 1)) ^ 2 * (1 / (w i + w i)) =
      2 * ∑ i, A i i ^ 2 * σ i ^ 2 * σ i ^ 2 * (1 / (w i + w i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hH, add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hσ i, hσ j]
  have := hw i; have := hw j
  field_simp

theorem Amode_symm (utt uts uss : ℝ) (v : Fin 6 → ℝ) (i j : Fin 42) :
    Amode (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v i j =
      Amode (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v j i := by
  unfold Amode Mv
  by_cases h : (fastIndex i).1 = (fastIndex j).1
  · rw [if_pos h, if_pos h.symm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [QEG.PaperVN.BlockBeta.Lam_swap34]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem c2_symm (A : Fin 42 → Fin 42 → ℝ) (hA : ∀ i j, A i j = A j i) (i j : Fin 42) :
    c2 μτ μS A i j = c2 μτ μS A j i := by
  unfold c2
  rw [hA i j, show (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 by
    by_cases h : i = j <;> simp [h, eq_comm]]
  ring

theorem sw_sq {j : Fin 42} (hpos : 0 < QEG.UnifN.fastFreq μτ μS j) :
    sw μτ μS j ^ 2 = 1 / (2 * QEG.UnifN.fastFreq μτ μS j) := by
  unfold sw modeVar
  rw [Real.sq_sqrt (NNReal.coe_nonneg _), Real.coe_toNNReal _ (by unfold QEG.UnifN.oscVar; positivity)]
  rfl

/-- **The quartic coefficient of the free second-order term of the fast block**, in the mode labels:
`8 c₄(⟨ψ, R₀ φ⟩) = ¼ Σ_ij A_ij² / (ω_iω_j(ω_i+ω_j))`, with `A` the coupling of the fast modes induced by `v`. -/
theorem c4_second (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (utt uts uss : ℝ) (v : Fin 6 → ℝ)
    (hV : ∀ s, MemLp (vfun utt uts uss v s) 2 (vac μτ μS)) {m : ℝ} (hm : 0 < m)
    (hw : ∀ j, m ≤ QEG.UnifN.fastFreq μτ μS j) :
    8 * c4 (fun s => inner ℂ (b.repr ((memLp_conj (hV s)).toLp _))
        (R0 (QEG.UnifN.fastFreq μτ μS) hm hw
          (b.repr ((hV s).toLp _ - inner ℂ (vacOne μτ μS) ((hV s).toLp _) • vacOne μτ μS)))) =
      1 / 4 * ∑ i, ∑ j, Amode (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v i j ^ 2 /
        (QEG.UnifN.fastFreq μτ μS i * QEG.UnifN.fastFreq μτ μS j *
          (QEG.UnifN.fastFreq μτ μS i + QEG.UnifN.fastFreq μτ μS j)) := by
  set w := QEG.UnifN.fastFreq μτ μS
  set T := QEG.N.Gravity.QuarticBeta.Lam utt uts uss
  obtain ⟨W, hW2, hW3, ⟨κ, hW4⟩, hW⟩ := vord_rep b hb0 hr T v
  have hp := fun s => S2_poly b utt uts uss v hb0 hW hV w hm hw s
  rw [show (fun s => inner ℂ (b.repr ((memLp_conj (hV s)).toLp _))
        (R0 w hm hw (b.repr ((hV s).toLp _ - inner ℂ (vacOne μτ μS) ((hV s).toLp _) • vacOne μτ μS)))) =
      fun s => ∑ m : Fin 5, ∑ n : Fin 5, inner ℂ (W m) (R0 w hm hw (W n)) * s ^ ((m : ℕ) + n) from funext hp]
  rw [c4_fsum _ _ (fun m => by fun_prop)]
  have hin : ∀ m : Fin 5, c4 (fun s => ∑ n : Fin 5, inner ℂ (W m) (R0 w hm hw (W n)) * s ^ ((m : ℕ) + n)) =
      ∑ n : Fin 5, if (m : ℕ) + n = 4 then (inner ℂ (W m) (R0 w hm hw (W n))).re else 0 := by
    intro m; rw [c4_fsum _ _ (fun n => by fun_prop)]; simp only [c4_mono]
  simp only [hin]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num
  -- the vanishing terms
  have z13 : inner ℂ (W 1) (R0 w hm hw (W 3)) = 0 := by rw [hW3, map_zero, inner_zero_right]
  have z31 : inner ℂ (W 3) (R0 w hm hw (W 1)) = 0 := by rw [hW3, inner_zero_left]
  have z04 : inner ℂ (W 0) (R0 w hm hw (W 4)) = 0 := by
    rw [hW4, map_smul, R0_sg0, smul_zero, inner_zero_right]
  have z40 : inner ℂ (W 4) (R0 w hm hw (W 0)) = 0 := by
    rw [hW4, inner_smul_left, show sg 0 = lp.single 2 (0 : Fin 42 → ℕ) (1 : ℂ) from rfl,
      lp.inner_single_left, R0_apply]
    simp [r0d]
  have hpos : ∀ j, 0 < w j := fun j => lt_of_lt_of_le hm (hw j)
  have e22 := inner_vec2 w hm hw (c2 μτ μS (fun i j => Amode T v i j / 4)) (c2 μτ μS (fun i j => Amode T v i j / 4))
    (d2 μτ μS (fun i j => Amode T v i j / 4)) (d2 μτ μS (fun i j => Amode T v i j / 4))
  have hA : ∀ i j, Amode T v i j / 4 = Amode T v j i / 4 := fun i j => by rw [Amode_symm]
  have hsp := sum_pair (c2 μτ μS (fun i j => Amode T v i j / 4)) (fun i j => 1 / (w i + w j))
    (c2_symm _ hA) (fun i j => by ring)
  have hws := width_sum (fun i j => Amode T v i j / 4) w (sw μτ μS) hpos (fun j => sw_sq (hpos j))
  simp only [z13, z31, z04, z40, hW2, e22, Complex.zero_re, add_zero, zero_add, Complex.ofReal_re]
  rw [hsp]
  unfold c2 at hws ⊢
  rw [hws]
  simp only [div_pow]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Coefficient

/-! ## Part 6: the mode labels of the block beta, and the field `8c₄(S₂) = −zp` -/

section Labels

open QEG.Unification.Chain QEG.PaperVN.EtaRemainder QEG.PaperVN.BlockBeta

/-- the nonzero cube character of the Walsh index `k + 1`: its binary digits -/
def iotaF (k : Fin 7) : Fin 3 → Bool := fun i => Nat.testBit (k.val + 1) i.val

theorem iotaF_ne (k : Fin 7) : iotaF k ≠ fun _ => false := by
  fin_cases k <;> decide

/-- the nonzero characters as cube characters -/
def iota (k : Fin 7) : QEG.PaperVN.BlockBeta.Fast := ⟨iotaF k, iotaF_ne k⟩

theorem iota_bij : Function.Bijective iota := by decide

/-- the labels of the fast modes by Walsh index and by cube character agree -/
noncomputable def iotaE : Fin 7 ≃ QEG.PaperVN.BlockBeta.Fast := Equiv.ofBijective iota iota_bij

/-- the weight of a character is the Walsh eigenvalue of its index divided by two -/
theorem wt_iota (k : Fin 7) :
    ((QEG.N.Gravity.Shell.wt (iotaE k).1 : ℕ) : ℝ) = charWeight k.succ := by
  show ((QEG.N.Gravity.Shell.wt (iotaF k) : ℕ) : ℝ) = charWeight k.succ
  have h : ∀ k : Fin 7, (QEG.N.Gravity.Shell.wt (iotaF k) : ℤ) * 2 = QEG.PaperIII.Cube.walshEig k.succ := by
    decide
  unfold charWeight
  rw [← h k]
  push_cast; ring

/-- **The two labellings of the 42 fast modes**: `j ↦ (leg type, cube character)`. -/
noncomputable def modeE : Fin 42 ≃ Fin 6 × QEG.PaperVN.BlockBeta.Fast :=
  fastIndex.trans ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) iotaE))

theorem modeE_apply (j : Fin 42) : modeE j = ((fastIndex j).2, iotaE (fastIndex j).1) := rfl

/-- the frequencies agree under the relabelling -/
theorem freq_modeE (μτ μS : ℝ) (j : Fin 42) :
    QEG.PaperVN.BlockBeta.fastFreq μτ μS (modeE j) = QEG.UnifN.fastFreq μτ μS j := by
  rw [modeE_apply]
  unfold QEG.PaperVN.BlockBeta.fastFreq QEG.N.Gravity.Shell.freq QEG.UnifN.fastFreq legMass
    QEG.UnifN.fastM fastS
  simp only
  rw [wt_iota]

/-- the coupling of the retained field at `v = X/√8` is a quarter of the pair coupling -/
theorem Mv_scaled (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (X : Fin 6 → ℝ) (e f : Fin 6) :
    Mv L ((1 / Real.sqrt 8) • X) e f = 1 / 4 * Gpair L X e f := by
  unfold Mv Gpair
  have h8 : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = (1 / 8 : ℝ) := by
    rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  linear_combination (L a b e f * X a * X b) * h8

theorem Gfast_modeE (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (X : Fin 6 → ℝ) (i j : Fin 42) :
    Gfast L X (modeE i) (modeE j) = 1 / 2 * Amode L ((1 / Real.sqrt 8) • X) i j := by
  rw [modeE_apply, modeE_apply]
  unfold Gfast Amode
  simp only
  by_cases h : (fastIndex i).1 = (fastIndex j).1
  · rw [if_pos (by rw [h]), if_pos h, Mv_scaled]; ring
  · rw [if_neg (fun h' => h (iotaE.injective h')), if_neg h]; ring

end Labels

section Field

open QEG.PaperVN.EtaRemainder QEG.PaperVN.QuarticStep

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

/-- **The field `8c₄(S₂) = −zp` of `StepRealization`, derived on the concrete fast block.** The free
second-order term `S₂(s) = ⟨ψ, R₀φ⟩`, with `ψ = b(V(s)†|0⟩)` and `φ = b(QV(s)|0⟩)` built from the vertex of the step
at `v = X/√8`, has quartic coefficient `8c₄(S₂) = −zp(u, μ, X)`: the vertex at order `s²` is the quadratic form of
the coupling `A` of the fast modes (Walsh orthogonality, `vertex_two`); on the vacuum it is a two-quanta vector
(`rep_two`); the orders `s³` (zero, since the cell fields sum to zero) and `s⁴` (a multiple of the vacuum) do
not contribute; the two-quanta sum regroups into `½ Σ A²/(ω_iω_j(ω_i+ω_j))` with the widths `σ_j² = 1/(2ω_j)`. -/
theorem c4_second_zp (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (u0 u1 u2 : ℝ) (X : Fin 6 → ℝ)
    (hV : ∀ s, MemLp (vfun u0 u1 u2 ((1 / Real.sqrt 8) • X) s) 2 (vac μτ μS)) {m : ℝ} (hm : 0 < m)
    (hw : ∀ j, m ≤ QEG.UnifN.fastFreq μτ μS j) :
    8 * c4 (fun s => inner ℂ (b.repr ((memLp_conj (hV s)).toLp _))
        (R0 (QEG.UnifN.fastFreq μτ μS) hm hw
          (b.repr ((hV s).toLp _ - inner ℂ (vacOne μτ μS) ((hV s).toLp _) • vacOne μτ μS)))) =
      -zp u0 u1 u2 μτ μS X := by
  rw [c4_second b hb0 hr u0 u1 u2 _ hV hm hw]
  unfold zp
  rw [← Equiv.sum_comp modeE]
  simp only [← Equiv.sum_comp modeE (fun j => QEG.PaperVN.BlockBeta.Gfast _ X (modeE _) j ^ 2 / _),
    Gfast_modeE, freq_modeE]
  have hS : ∀ S : ℝ, -(8 * (-(1 / 8) * S)) = S := fun S => by ring
  rw [hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- the free second-order term is analytic along each direction (a polynomial of degree eight) -/
theorem second_contDiff (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (u0 u1 u2 : ℝ) (v : Fin 6 → ℝ)
    (hV : ∀ s, MemLp (vfun u0 u1 u2 v s) 2 (vac μτ μS)) (w : Fin 42 → ℝ) {m : ℝ} (hm : 0 < m)
    (hw : ∀ j, m ≤ w j) :
    ContDiffAt ℂ 4 (fun s => inner ℂ (b.repr ((memLp_conj (hV s)).toLp _))
        (R0 w hm hw (b.repr ((hV s).toLp _ - inner ℂ (vacOne μτ μS) ((hV s).toLp _) • vacOne μτ μS)))) 0 := by
  obtain ⟨W, -, -, -, hW⟩ := vord_rep b hb0 hr (QEG.N.Gravity.QuarticBeta.Lam u0 u1 u2) v
  rw [show (fun s => inner ℂ (b.repr ((memLp_conj (hV s)).toLp _))
        (R0 w hm hw (b.repr ((hV s).toLp _ - inner ℂ (vacOne μτ μS) ((hV s).toLp _) • vacOne μτ μS)))) =
      fun s => ∑ m : Fin 5, ∑ n : Fin 5, inner ℂ (W m) (R0 w hm hw (W n)) * s ^ ((m : ℕ) + n) from
    funext fun s => S2_poly b u0 u1 u2 v hb0 hW hV w hm hw s]
  fun_prop

/-- **The second-order field of Lemma S1.44 from the cited Hermite basis.** With the product Hermite basis of
`L²` of the free vacuum (`HermiteONB`, cited) and masses `min μτ μS ≥ −1/4`, the vertex of the step is a vacuum
vector for every `s`, and along every retained direction `X` the free second-order term
`S₂(s) = ⟨V(s)†|0⟩, R₀ Q V(s)|0⟩` is analytic with `8c₄(S₂) = −zp(u, μ, X)`. -/
theorem second_order_field (hH : HermiteONB μτ μS) (hμ : -(1 / 4) ≤ min μτ μS) (u0 u1 u2 : ℝ) :
    ∃ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS ∧ Rec b ∧
      (∀ (v : Fin 6 → ℝ) (s : ℂ), MemLp (vfun u0 u1 u2 v s) 2 (vac μτ μS)) ∧
      ∀ (X : Fin 6 → ℝ) (hV : ∀ s, MemLp (vfun u0 u1 u2 ((1 / Real.sqrt 8) • X) s) 2 (vac μτ μS)),
        ContDiffAt ℂ 4 (fun s => inner ℂ (b.repr ((memLp_conj (hV s)).toLp _))
          (R0 (QEG.UnifN.fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS)
            (b.repr ((hV s).toLp _ - inner ℂ (vacOne μτ μS) ((hV s).toLp _) • vacOne μτ μS)))) 0 ∧
        8 * c4 (fun s => inner ℂ (b.repr ((memLp_conj (hV s)).toLp _))
          (R0 (QEG.UnifN.fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS)
            (b.repr ((hV s).toLp _ - inner ℂ (vacOne μτ μS) ((hV s).toLp _) • vacOne μτ μS)))) =
          -zp u0 u1 u2 μτ μS X := by
  obtain ⟨b, hb0, hr⟩ := hermite_rec hH
  refine ⟨b, hb0, hr, fun v s => memLp_vfun b hb0 hr u0 u1 u2 v s, fun X hV => ⟨?_, ?_⟩⟩
  · exact second_contDiff b hb0 hr u0 u1 u2 _ hV _ _ _
  · exact c4_second_zp b hb0 hr u0 u1 u2 X hV _ _

end Field

end QEG.PaperVN.FastSecond
