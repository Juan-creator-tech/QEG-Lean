module

public import QEG.Unification.Chain.QGRemainderSources
public import QEG.Unification.Chain.QGFastEmbed

/-!
# The chains of one block step (CJP Supplement, Lemma S-coeff and Lemma S-dressed (d), (e))

**Starting points**: the dressed fast vacuum of the step and its gap (`QGGap.carrier_gap_window`), the pointwise
bounds of the factors (`Gravity.CoeffDerived`: `Fu_pointwise`, `Fuu_pointwise`, `Fuv_pointwise`, `Fu_split`), the
lower bound of the storage (`Gravity.FastPotential.H4V_lower`), the Walsh isometry (`QGFastEmbed.fastEmb_N`), Hargé's
moment comparison (`QGRemainderSources.HargeComparison`, cited) and the Gaussian moments of the carrier vacuum
(Isserlis–Wick, cited).

The text writes the generated coefficients of the step as second-order terms `κ_aκ_b⟨QF_aψ₀, L^{−2j−1}QF_bψ₀⟩` and
products of chains `⟨ψ₀, F̃_{a₁} R^{p₁} F̃_{a₂} ⋯ R^{p_{k−1}} F̃_{a_k} ψ₀⟩`, `R = QL^{−1}Q` (the reduction of the
cumulants to chains, with their time integrals, is the cited linked-cluster expansion). This module builds them from
the objects of the step and derives the bounds of `CoeffDerived.GenCoeff`: the ends `‖R^{1/2}κF̃ψ₀‖ ≤ β_n`
(Lemma S-dressed (b), (d)) and the interior factors `‖R^{1/2}κF̃R^{1/2}‖ ≤ α_n(1 + E₀/Δ) + β_n/Δ` (Lemma S-dressed (e)).

* `form_lin_bound`: a symmetric linear map with `|⟨Tx, x⟩| ≤ M‖x‖²` has `‖Tx‖ ≤ M‖x‖`.
* `interior_lin`, `interiorOp`: the interior factor `S(A − a)S` as a bounded operator of norm at most `ε`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory RealInnerProductSpace

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A symmetric linear map is bounded by its quadratic form** (polarization over `ℝ`). -/
theorem form_lin_bound (T : E →ₗ[ℝ] E) (hT : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, |⟪T x, x⟫| ≤ M * ‖x‖ ^ 2) (x : E) : ‖T x‖ ≤ M * ‖x‖ := by
  have key : ∀ x y, 4 * ⟪T x, y⟫ ≤ 2 * M * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have e : 4 * ⟪T x, y⟫ = ⟪T (x + y), x + y⟫ - ⟪T (x - y), x - y⟫ := by
      have hyx : ⟪T y, x⟫ = ⟪T x, y⟫ := by rw [hT y x, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      linarith [hyx]
    have h1 := abs_le.1 (hM (x + y))
    have h2 := abs_le.1 (hM (x - y))
    have hp : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ x y
      nlinarith [this]
    rw [e]; nlinarith
  rcases eq_or_ne (T x) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hx : x ≠ 0 := fun hx => h0 (by rw [hx, map_zero])
  set y : E := (‖x‖ / ‖T x‖) • T x with hy
  have hny : ‖y‖ = ‖x‖ := by
    rw [hy, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
  have hin : ⟪T x, y⟫ = ‖x‖ * ‖T x‖ := by
    rw [hy, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have := key x y
  rw [hin, hny] at this
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
  nlinarith

/-- the linear map `S (A − a) S` -/
noncomputable def interiorLin (S : E →L[ℝ] E) (A : E →ₗ[ℝ] E) (a : ℝ) : E →ₗ[ℝ] E :=
  S.toLinearMap ∘ₗ (A - a • LinearMap.id) ∘ₗ S.toLinearMap

/-- **The interior factor of a chain** (Lemma S-coeff, from Lemma S-dressed (b), (e)): with `S` the symmetric square
root of the reduced resolvent (`⟨L Sx, Sx⟩ = ‖x‖²`, `Δ‖Sx‖² ≤ ⟨L Sx, Sx⟩`), `A = κF` with the form bound
`|⟨Ax, x⟩| ≤ α(⟨Lx, x⟩ + E₀‖x‖²)` and `|a| ≤ β`, `‖S(A − a)S x‖ ≤ (α(1 + E₀/Δ) + β/Δ)‖x‖`. -/
theorem interior_lin (S : E →L[ℝ] E) (A L : E →ₗ[ℝ] E) (a α β E₀ Δ : ℝ) (hα : 0 ≤ α) (hE0 : 0 ≤ E₀)
    (hΔ : 0 < Δ) (ha : |a| ≤ β)
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hform : ∀ x, |⟪A x, x⟫| ≤ α * (⟪L x, x⟫ + E₀ * ‖x‖ ^ 2))
    (hLS : ∀ x, ⟪L (S x), S x⟫ = ‖x‖ ^ 2) (hgap : ∀ x, Δ * ‖S x‖ ^ 2 ≤ ⟪L (S x), S x⟫) (x : E) :
    ‖interiorLin S A a x‖ ≤ (α * (1 + E₀ / Δ) + β / Δ) * ‖x‖ := by
  have hβ0 : 0 ≤ β := le_trans (abs_nonneg _) ha
  have hSS : ∀ x, ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2 / Δ := fun x => by
    rw [le_div_iff₀ hΔ]; linarith [hgap x, hLS x]
  refine form_lin_bound _ (fun x y => ?_) _ (by positivity) (fun x => ?_) x
  · simp only [interiorLin, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe]
    rw [hS (A (S x) - a • S x) y, ← hS x (A (S y) - a • S y), inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, hA (S x) (S y)]
    simp [real_inner_comm]
  · simp only [interiorLin, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe]
    rw [hS, inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    rw [real_inner_self_eq_norm_sq]
    have h1 := hform (S x)
    have h3 := hSS x
    have hSx : 0 ≤ ‖S x‖ ^ 2 := sq_nonneg _
    have e1 : |⟪A (S x), S x⟫| ≤ α * (1 + E₀ / Δ) * ‖x‖ ^ 2 := by
      calc |⟪A (S x), S x⟫| ≤ α * (⟪L (S x), S x⟫ + E₀ * ‖S x‖ ^ 2) := h1
        _ ≤ α * (‖x‖ ^ 2 + E₀ * (‖x‖ ^ 2 / Δ)) := by rw [hLS]; gcongr
        _ = α * (1 + E₀ / Δ) * ‖x‖ ^ 2 := by field_simp
    have e2 : |a * ‖S x‖ ^ 2| ≤ β / Δ * ‖x‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hSx]
      calc |a| * ‖S x‖ ^ 2 ≤ β * (‖x‖ ^ 2 / Δ) := mul_le_mul ha h3 hSx hβ0
        _ = β / Δ * ‖x‖ ^ 2 := by ring
    calc |⟪A (S x), S x⟫ - a * ‖S x‖ ^ 2| ≤ |⟪A (S x), S x⟫| + |a * ‖S x‖ ^ 2| := abs_sub _ _
      _ ≤ α * (1 + E₀ / Δ) * ‖x‖ ^ 2 + β / Δ * ‖x‖ ^ 2 := add_le_add e1 e2
      _ = (α * (1 + E₀ / Δ) + β / Δ) * ‖x‖ ^ 2 := by ring

end Operators


/-! ## The factors of the vertex and their bounds -/

/-- the factors of the retained–fast vertex: the cubic factors `F_{u_i}` and the quadratic `F_{u_iu_j}`
(`F_{u_i²}` on the diagonal) -/
abbrev Fac := Fin 6 ⊕ (Fin 6 × Fin 6)

/-- the factor as a function of the cell coordinates -/
noncomputable def facF : Fac → (Fin 8 → Fin 6 → ℝ) → ℝ
  | Sum.inl i => QEG.Gravity.CoeffDerived.Fu i
  | Sum.inr (i, j) => if i = j then QEG.Gravity.CoeffDerived.Fuu i else QEG.Gravity.CoeffDerived.Fuv i j

theorem facF_quad (i j : Fin 6) (y : Fin 8 → Fin 6 → ℝ) :
    |facF (Sum.inr (i, j)) y| ≤ 27 / 16 * QEG.Gravity.CoeffDerived.N y := by
  show |(if i = j then QEG.Gravity.CoeffDerived.Fuu i else QEG.Gravity.CoeffDerived.Fuv i j) y| ≤ _
  split_ifs with h
  · obtain ⟨h0, h1⟩ := QEG.Gravity.CoeffDerived.Fuu_pointwise i y
    rw [abs_of_nonneg h0]; exact h1
  · have := QEG.Gravity.CoeffDerived.Fuv_pointwise i j h y
    have := QEG.Gravity.CoeffDerived.N_nonneg y
    linarith

/-- the quadratic potential of the fast oscillators, `½Σ ω_j² z_j²` -/
noncomputable def vf (ω : Fin 42 → ℝ) (z : Fin 42 → ℝ) : ℝ := (1 / 2) * ∑ j, ω j ^ 2 * z j ^ 2

theorem vf_floor {ω : Fin 42 → ℝ} (hω : ∀ j, 1 ≤ ω j) (z : Fin 42 → ℝ) : (1 / 2) * normSq42 z ≤ vf ω z := by
  unfold vf normSq42
  gcongr with j
  have h1 : 1 ≤ ω j ^ 2 := by nlinarith [hω j]
  nlinarith [sq_nonneg (z j)]

/-- **Pointwise domination of the factors** (Lemma S-dressed (e), pointwise): with `0 ≤ κ ≤ κ⁺`, frequencies at least
`1`, storage at least `κ⁻F₀` and `κ⁻ ≤ 1/10`, every factor obeys `κ|F_a| ≤ α (V_f + H₄)` with
`α = 3κ⁺/(2√κ⁻)`. -/
theorem factor_dom (a : Fac) {κ κp κm : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ κp) (hκm : 0 < κm) (hκm1 : κm ≤ 1 / 10)
    {ω : Fin 42 → ℝ} (hω : ∀ j, 1 ≤ ω j) (H4 : (Fin 42 → ℝ) → ℝ)
    (hH4 : ∀ z, κm * QEG.Gravity.CoeffDerived.F0 (fastEmb z) ≤ H4 z) (z : Fin 42 → ℝ) :
    |κ * facF a (fastEmb z)| ≤ 3 * κp / (2 * Real.sqrt κm) * (vf ω z + H4 z) := by
  have hsk : 0 < Real.sqrt κm := Real.sqrt_pos.2 hκm
  have hN := fastEmb_N z
  have hN0 : 0 ≤ normSq42 z := by unfold normSq42; positivity
  have hV := vf_floor hω z
  have hF00 : 0 ≤ QEG.Gravity.CoeffDerived.F0 (fastEmb z) := by
    unfold QEG.Gravity.CoeffDerived.F0; positivity
  have hH40 : 0 ≤ H4 z := le_trans (mul_nonneg hκm.le hF00) (hH4 z)
  have hκp0 : 0 ≤ κp := le_trans hκ0 hκ
  rw [abs_mul, abs_of_nonneg hκ0]
  rcases a with i | ⟨i, j⟩
  · -- cubic factor: `Fu_split` with `θ = (3/2)√κ⁻`
    set θ := 3 / 2 * Real.sqrt κm with hθ
    have hθ0 : 0 < θ := by positivity
    have hs := QEG.Gravity.CoeffDerived.Fu_split i (fastEmb z) θ hθ0
    simp only [facF]
    rw [hN] at hs
    have e1 : κp * θ * QEG.Gravity.CoeffDerived.F0 (fastEmb z) ≤ 3 * κp / (2 * Real.sqrt κm) * H4 z := by
      have : κp * θ * QEG.Gravity.CoeffDerived.F0 (fastEmb z) =
          3 * κp / (2 * Real.sqrt κm) * (κm * QEG.Gravity.CoeffDerived.F0 (fastEmb z)) := by
        rw [hθ]; field_simp; rw [Real.sq_sqrt hκm.le]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left (hH4 z) (by positivity)
    have e2 : κp * (9 / (8 * θ)) * normSq42 z ≤ 3 * κp / (2 * Real.sqrt κm) * vf ω z := by
      have : κp * (9 / (8 * θ)) * normSq42 z = 3 * κp / (2 * Real.sqrt κm) * ((1 / 2) * normSq42 z) := by
        rw [hθ]; field_simp; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hV (by positivity)
    have hF := abs_nonneg (QEG.Gravity.CoeffDerived.Fu i (fastEmb z))
    calc κ * |QEG.Gravity.CoeffDerived.Fu i (fastEmb z)|
        ≤ κp * |QEG.Gravity.CoeffDerived.Fu i (fastEmb z)| := mul_le_mul_of_nonneg_right hκ hF
      _ ≤ κp * (θ * QEG.Gravity.CoeffDerived.F0 (fastEmb z) + 9 / (8 * θ) * normSq42 z) :=
          mul_le_mul_of_nonneg_left hs hκp0
      _ = κp * θ * QEG.Gravity.CoeffDerived.F0 (fastEmb z) + κp * (9 / (8 * θ)) * normSq42 z := by ring
      _ ≤ _ := by nlinarith [e1, e2]
  · -- quadratic factor: `|F| ≤ (27/16)|y|² ≤ (27/8) V_f`, and `27/8 ≤ 3/(2√κ⁻)`
    have hq := facF_quad i j (fastEmb z)
    rw [hN] at hq
    have hsq : Real.sqrt κm ≤ 4 / 9 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    have hc : 27 / 8 * κp ≤ 3 * κp / (2 * Real.sqrt κm) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hF := abs_nonneg (facF (Sum.inr (i, j)) (fastEmb z))
    calc κ * |facF (Sum.inr (i, j)) (fastEmb z)| ≤ κp * (27 / 16 * normSq42 z) :=
          mul_le_mul hκ hq hF hκp0
      _ ≤ 27 / 8 * κp * vf ω z := by nlinarith
      _ ≤ 3 * κp / (2 * Real.sqrt κm) * vf ω z := mul_le_mul_of_nonneg_right hc (le_trans (by positivity) hV)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## The Gaussian sixth moment and the dressed moments -/

/-- **The sixth moment** of `|z|²` at variances at most `1/2`:
`(Σσ²)³ + 6(Σσ²)(Σσ⁴) + 8Σσ⁶ ≤ 21³ + 6·21·(21/2) + 8·(21/4) = 10626 = Y₃²`. -/
theorem moment_three_le (v : Fin 42 → ℝ) (h0 : ∀ j, 0 ≤ v j) (h1 : ∀ j, v j ≤ 1 / 2) :
    (∑ j, v j) ^ 3 + 6 * (∑ j, v j) * ∑ j, v j ^ 2 + 8 * ∑ j, v j ^ 3 ≤ 42 * 44 * 46 / 8 := by
  have hs : ∑ j, v j ≤ 21 := by
    calc ∑ j, v j ≤ ∑ _j : Fin 42, (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ => h1 j
      _ = 21 := by simp; norm_num
  have hs0 : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ => h0 j
  have hq : ∑ j, v j ^ 2 ≤ 21 / 2 := by
    calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin 42, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by nlinarith [h0 j, h1 j]
      _ = 21 / 2 := by simp; norm_num
  have hq0 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc : ∑ j, v j ^ 3 ≤ 21 / 4 := by
    calc ∑ j, v j ^ 3 ≤ ∑ _j : Fin 42, (1 / 8 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := h0 j; have := h1 j
          have : v j ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (h0 j) (h1 j) 3
          linarith
      _ = 21 / 4 := by simp; norm_num
  have h3 : (∑ j, v j) ^ 3 ≤ 21 ^ 3 := pow_le_pow_left₀ hs0 hs 3
  have h6 : (∑ j, v j) * ∑ j, v j ^ 2 ≤ 21 * (21 / 2) := mul_le_mul hs hq hq0 (by norm_num)
  nlinarith

theorem normSq42_convex : ConvexOn ℝ Set.univ normSq42 := by
  have h : normSq42 = fun z => ∑ j ∈ Finset.univ, (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 42 => ℝ) j z) ^ 2 := by
    funext z; simp [normSq42]
  rw [h]
  exact convexOn_finsum _ _ fun j => convexOn_sq_linear _

theorem normSq42_nonneg (z : Fin 42 → ℝ) : 0 ≤ normSq42 z := by unfold normSq42; positivity

theorem normSq42_even (z : Fin 42 → ℝ) : normSq42 (-z) = normSq42 z := by simp [normSq42]

/-- **The moments of the dressed vacuum** (Lemma S-dressed (c), (d)): a law with density `e^{−W}/Z` relative to the
Gaussian vacuum `P`, `W` convex and even (Feynman–Kac and Prékopa, cited), has `k`-th moments of `|z|²` at most those
of `P` (Hargé, cited, `HargeComparison`). -/
theorem dressed_moment {P Q : Measure (Fin 42 → ℝ)} (hH : HargeComparison P) (W : (Fin 42 → ℝ) → ℝ)
    (hW : ConvexOn ℝ Set.univ W) (hWe : ∀ z, W (-z) = W z)
    (hQ : ∃ Z : ℝ, 0 < Z ∧ Q = P.withDensity (fun z => ENNReal.ofReal (Real.exp (-W z) / Z))) (k : ℕ)
    (hiQ : Integrable (fun z => normSq42 z ^ k) Q) (hiP : Integrable (fun z => normSq42 z ^ k) P) :
    ∫ z, normSq42 z ^ k ∂Q ≤ ∫ z, normSq42 z ^ k ∂P :=
  hH W Q hW hWe hQ (fun z => normSq42 z ^ k)
    (normSq42_convex.pow (fun z _ => normSq42_nonneg z) k) (fun z => by rw [normSq42_even]) hiQ hiP

/-- **The sixth moment of the Gaussian vacuum of the carrier block** (CJP Supplement, Eq. `SY`): with the sixth moment
of `|z|²` given by Isserlis–Wick (cited, `hW6`), `∫|z|⁶ ≤ Y₃²`, `Y₃ = √(42·44·46/8)`. -/
theorem fast_moment6_vacuum {ν mτ b : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ mτ) (hb : 0 ≤ b)
    (hW6 : ∫ z, normSq42 z ^ 3 ∂fastVacuum ν mτ b = (∑ j, oscVar (fastFreq mτ (ν * b) j)) ^ 3 +
      6 * (∑ j, oscVar (fastFreq mτ (ν * b) j)) * ∑ j, oscVar (fastFreq mτ (ν * b) j) ^ 2 +
      8 * ∑ j, oscVar (fastFreq mτ (ν * b) j) ^ 3) :
    ∫ z, normSq42 z ^ 3 ∂fastVacuum ν mτ b ≤ Real.sqrt (42 * 44 * 46 / 8) ^ 2 := by
  have hv := fun j => variance_le (freq_floor hτ (mul_nonneg hν hb) j)
  rw [hW6, Real.sq_sqrt (by norm_num)]
  exact moment_three_le _ (fun j => (hv j).1) (fun j => (hv j).2)

/-! ## The realization of one block step -/

section Step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The realization of one block step on the complement of the dressed fast vacuum** (as in Paper V's
`FormRealization`): `mul f` is the compressed multiplication by a function of the fast modes (linear in `f`,
symmetric, with the weighted Cauchy–Schwarz inequality that defines a multiplication operator on `L²`); the shifted fast
operator `L = H_f' − E₀` has the Schrödinger form `⟨Lx, x⟩ + E₀‖x‖² = kin + ⟨x, (V_f + H₄)x⟩` with nonnegative kinetic
part; `fe a = κ_a Q F_a ψ₀` are the subtracted factors applied to the dressed vacuum, whose squared norm is the
variance of `κ_aF_a` under the dressed law `law = ψ₀²`; `S` is the symmetric square root of the reduced resolvent
`R = QL^{−1}Q` (functional calculus, cited: `L(S(Sy)) = y`, `⟨L Sx, Sx⟩ = ‖x‖²`). -/
structure StepReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : E →L[ℝ] E) (E₀ : ℝ)
    (ω : Fin 42 → ℝ) (H4 : (Fin 42 → ℝ) → ℝ) where
  mul : ((Fin 42 → ℝ) → ℝ) → E →ₗ[ℝ] E
  mul_add : ∀ f g, mul (f + g) = mul f + mul g
  mul_smul : ∀ (c : ℝ) f, mul (c • f) = c • mul f
  mul_symm : ∀ f x y, ⟪mul f x, y⟫ = ⟪x, mul f y⟫
  wcs : ∀ f g φ χ, (∀ z, |f z| ≤ g z) → |⟪φ, mul f χ⟫| ≤ √⟪φ, mul g φ⟫ * √⟪χ, mul g χ⟫
  kin : E → ℝ
  kin_nonneg : ∀ x, 0 ≤ kin x
  Hform : ∀ x, ⟪L x, x⟫ + E₀ * ‖x‖ ^ 2 = kin x + ⟪x, mul (fun z => vf ω z + H4 z) x⟫
  law : Measure (Fin 42 → ℝ)
  κa : Fac → ℝ
  fe : Fac → E
  hfe : ∀ a, ‖fe a‖ ^ 2 = ∫ z, (κa a * facF a (fastEmb z)) ^ 2 ∂law -
    (∫ z, κa a * facF a (fastEmb z) ∂law) ^ 2
  S : E →L[ℝ] E
  hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫
  hLR : ∀ y, L (S (S y)) = y
  hLS : ∀ x, ⟪L (S x), S x⟫ = ‖x‖ ^ 2

variable {L : E →L[ℝ] E} {E₀ : ℝ} {ω : Fin 42 → ℝ} {H4 : (Fin 42 → ℝ) → ℝ}

/-- the reduced resolvent `R = S²` -/
noncomputable def StepReal.R (T : StepReal E L E₀ ω H4) : E →L[ℝ] E := T.S.comp T.S

/-- the factor `κ_aF_a` as a function of the modes -/
noncomputable def StepReal.facM (T : StepReal E L E₀ ω H4) (a : Fac) : (Fin 42 → ℝ) → ℝ :=
  fun z => T.κa a * facF a (fastEmb z)

/-- the mean `⟨ψ₀, κ_aF_aψ₀⟩` subtracted in `F̃_a` -/
noncomputable def StepReal.mean (T : StepReal E L E₀ ω H4) (a : Fac) : ℝ := ∫ z, T.facM a z ∂T.law

/-- the subtracted factor `κ_a F̃_a = κ_aF_a − ⟨κ_aF_a⟩` on the complement -/
noncomputable def StepReal.At (T : StepReal E L E₀ ω H4) (a : Fac) : E →ₗ[ℝ] E :=
  T.mul (T.facM a) - T.mean a • LinearMap.id

theorem StepReal.form_nonneg (T : StepReal E L E₀ ω H4) {g : (Fin 42 → ℝ) → ℝ} (hg : ∀ z, 0 ≤ g z) (x : E) :
    0 ≤ ⟪x, T.mul g x⟫ := by
  have h := T.wcs g g x x (fun z => by rw [abs_of_nonneg (hg z)])
  by_contra hc
  push_neg at hc
  rw [Real.sqrt_eq_zero'.2 hc.le, zero_mul] at h
  linarith [abs_pos.2 hc.ne]

/-- **Lemma S-dressed (e) for every factor**: `|⟨κ_aF_a x, x⟩| ≤ α(⟨Lx, x⟩ + E₀‖x‖²)`, `α = 3κ⁺/(2√κ⁻)`. -/
theorem StepReal.factor_form (T : StepReal E L E₀ ω H4) (a : Fac) {κp κm : ℝ} (hκ0 : 0 ≤ T.κa a) (hκ : T.κa a ≤ κp)
    (hκm : 0 < κm) (hκm1 : κm ≤ 1 / 10) (hω : ∀ j, 1 ≤ ω j)
    (hH4 : ∀ z, κm * QEG.Gravity.CoeffDerived.F0 (fastEmb z) ≤ H4 z) (x : E) :
    |⟪T.mul (T.facM a) x, x⟫| ≤ 3 * κp / (2 * Real.sqrt κm) * (⟪L x, x⟫ + E₀ * ‖x‖ ^ 2) := by
  set α := 3 * κp / (2 * Real.sqrt κm)
  have hα : 0 ≤ α := by have := le_trans hκ0 hκ; positivity
  have hg0 : ∀ z, 0 ≤ vf ω z + H4 z := fun z => by
    have h1 : 0 ≤ vf ω z := by unfold vf; positivity
    have h2 : 0 ≤ QEG.Gravity.CoeffDerived.F0 (fastEmb z) := by unfold QEG.Gravity.CoeffDerived.F0; positivity
    nlinarith [hH4 z]
  have hw := T.wcs (T.facM a) (α • fun z => vf ω z + H4 z) x x (fun z => by
    simp only [Pi.smul_apply, smul_eq_mul, StepReal.facM]
    exact factor_dom a hκ0 hκ hκm hκm1 hω H4 hH4 z)
  have hq : ⟪x, T.mul (α • fun z => vf ω z + H4 z) x⟫ = α * ⟪x, T.mul (fun z => vf ω z + H4 z) x⟫ := by
    rw [T.mul_smul, LinearMap.smul_apply, inner_smul_right]
  have hp := T.form_nonneg hg0 x
  rw [hq, ← Real.sqrt_mul_self (mul_nonneg hα hp)] at hw
  rw [Real.sqrt_mul_self (mul_nonneg hα hp)] at hw
  rw [T.mul_symm, T.Hform x]
  have := T.kin_nonneg x
  calc |⟪x, T.mul (T.facM a) x⟫| ≤ α * ⟪x, T.mul (fun z => vf ω z + H4 z) x⟫ := by
        have e := Real.sqrt_mul_self (mul_nonneg hα hp)
        calc |⟪x, T.mul (T.facM a) x⟫| ≤ √(α * ⟪x, T.mul (fun z => vf ω z + H4 z) x⟫) *
              √(α * ⟪x, T.mul (fun z => vf ω z + H4 z) x⟫) := hw
          _ = α * ⟪x, T.mul (fun z => vf ω z + H4 z) x⟫ := Real.mul_self_sqrt (mul_nonneg hα hp)
    _ ≤ α * (T.kin x + ⟪x, T.mul (fun z => vf ω z + H4 z) x⟫) := by gcongr; linarith

/-- the mean of a factor is at most the norm of its end: `⟨κF⟩² ≤ ⟨(κF)²⟩` (`hfe`) -/
theorem StepReal.mean_sq_le (T : StepReal E L E₀ ω H4) (a : Fac) :
    T.mean a ^ 2 ≤ ∫ z, T.facM a z ^ 2 ∂T.law := by
  have h := T.hfe a
  have : 0 ≤ ‖T.fe a‖ ^ 2 := sq_nonneg _
  unfold StepReal.mean StepReal.facM
  linarith

/-- **The ends of the chains** (Lemma S-dressed (d)): with the fourth and sixth moments of the dressed law at most
`Y₂²` and `Y₃²` (`Y₂ ≤ 43/2`, `Y₃ = √(42·44·46/8)`) and `0 ≤ κ_a ≤ κ⁺`, `⟨(κ_aF_a)²⟩ ≤ β²`,
`β = 9κ⁺ Y₃/√8`. -/
theorem StepReal.end_sq (T : StepReal E L E₀ ω H4) (a : Fac) {κp Y₂ : ℝ} (hκ0 : 0 ≤ T.κa a) (hκ : T.κa a ≤ κp)
    (hY0 : 0 ≤ Y₂) (hY : Y₂ ≤ 43 / 2)
    (hi : Integrable (fun z => T.facM a z ^ 2) T.law)
    (hi4 : Integrable (fun z => normSq42 z ^ 2) T.law) (hi6 : Integrable (fun z => normSq42 z ^ 3) T.law)
    (hm4 : ∫ z, normSq42 z ^ 2 ∂T.law ≤ Y₂ ^ 2)
    (hm6 : ∫ z, normSq42 z ^ 3 ∂T.law ≤ Real.sqrt (42 * 44 * 46 / 8) ^ 2) :
    Real.sqrt (∫ z, T.facM a z ^ 2 ∂T.law) ≤ 9 * κp * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8) := by
  have hNe : ∀ k : ℕ, (fun z => QEG.Gravity.CoeffDerived.N (fastEmb z) ^ k) = fun z => normSq42 z ^ k := fun k => by
    funext z; rw [fastEmb_N]
  have hκp0 : 0 ≤ κp := le_trans hκ0 hκ
  have hY3 : 0 ≤ Real.sqrt (42 * 44 * 46 / 8) := Real.sqrt_nonneg _
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  rcases a with i | ⟨i, j⟩
  · have h := QEG.Gravity.CoeffDerived.end_L2 T.law fastEmb (T.κa (Sum.inl i)) _ hκ0 hY3 i hi
      (by rw [hNe 3]; exact hi6) (by rw [show (fun z => QEG.Gravity.CoeffDerived.N (fastEmb z) ^ 3) =
        fun z => normSq42 z ^ 3 from hNe 3]; exact hm6)
    refine le_trans h ?_
    have : T.κa (Sum.inl i) * (9 / Real.sqrt 8) * Real.sqrt (42 * 44 * 46 / 8) =
        9 * T.κa (Sum.inl i) * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8) := by field_simp
    rw [this]; gcongr
  · have h := QEG.Gravity.CoeffDerived.end_L2_quad T.law fastEmb (facF (Sum.inr (i, j))) (facF_quad i j)
      (T.κa (Sum.inr (i, j))) Y₂ hκ0 hY0 hi (by rw [hNe 2]; exact hi4)
      (by rw [show (fun z => QEG.Gravity.CoeffDerived.N (fastEmb z) ^ 2) = fun z => normSq42 z ^ 2 from hNe 2]
          exact hm4)
    refine le_trans h ?_
    have hq := QEG.Gravity.CoeffDerived.quad_end_le_cubic Y₂ hY
    have : 9 * κp * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8) =
        κp * (9 / Real.sqrt 8 * Real.sqrt (42 * 44 * 46 / 8)) := by field_simp
    rw [this, mul_assoc]
    exact mul_le_mul hκ hq (by positivity) hκp0

end Step

/-! ## Chains and generated coefficients of the step -/

section Chains

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : E →L[ℝ] E} {E₀ : ℝ} {ω : Fin 42 → ℝ} {H4 : (Fin 42 → ℝ) → ℝ}

theorem StepReal.S_comm_Rpow (T : StepReal E L E₀ ω H4) (p : ℕ) (v : E) :
    T.S ((T.R ^ p) v) = (T.R ^ p) (T.S v) := by
  induction p generalizing v with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, ContinuousLinearMap.mul_apply]
    simp [StepReal.R]

theorem StepReal.Rpow_succ (T : StepReal E L E₀ ω H4) (p : ℕ) (v : E) :
    (T.R ^ (p + 1)) v = T.S ((T.R ^ p) (T.S v)) := by
  rw [pow_succ, ContinuousLinearMap.mul_apply, T.S_comm_Rpow]; simp [StepReal.R, T.S_comm_Rpow]

/-- the product `A_{a₁} R^{p₁} ⋯ A_{a_k} R^{p_k}` applied to `y` (interior of a chain) -/
noncomputable def StepReal.foldR (T : StepReal E L E₀ ω H4) (l : List (Fac × ℕ)) (y : E) : E :=
  l.foldr (fun q v => T.At q.1 ((T.R ^ q.2) v)) y

/-- **A chain of the step** as the text writes it: `⟨κF̃_{a}ψ₀, R^{p₀} κF̃_{a₂} R^{p₂} ⋯ κF̃_{b}ψ₀⟩` -/
noncomputable def StepReal.chainR (T : StepReal E L E₀ ω H4) (a : Fac) (p₀ : ℕ) (l : List (Fac × ℕ)) (b : Fac) : ℝ :=
  ⟪T.fe a, (T.R ^ p₀) (T.foldR l (T.fe b))⟫

/-- the interior factors `R^{p−1} S κF̃ S` of a chain -/
noncomputable def StepReal.Mlist (T : StepReal E L E₀ ω H4) (I : Fac → E →L[ℝ] E) :
    ℕ → List (Fac × ℕ) → List (E →L[ℝ] E)
  | _, [] => []
  | p₀, q :: t => ((T.R ^ (p₀ - 1)).comp (I q.1)) :: T.Mlist I q.2 t

/-- the right end `R^{p−1} S κF̃ψ₀` -/
noncomputable def StepReal.evec (T : StepReal E L E₀ ω H4) : ℕ → List (Fac × ℕ) → E → E
  | p₀, [], y => (T.R ^ (p₀ - 1)) (T.S y)
  | _, q :: t, y => T.evec q.2 t y

theorem StepReal.Mlist_length (T : StepReal E L E₀ ω H4) (I : Fac → E →L[ℝ] E) (p₀ : ℕ) (l : List (Fac × ℕ)) :
    (T.Mlist I p₀ l).length = l.length := by
  induction l generalizing p₀ with
  | nil => rfl
  | cons q t ih => simp [StepReal.Mlist, ih]

/-- **The factorization of a chain through `S = R^{1/2}`** (Lemma S-coeff): with every power at least `1` and
`I a x = S(κF̃_a)(S x)`, `R^{p₀} A₁ R^{p₁} ⋯ A_k R^{p_k} y = S (M₁ ⋯ M_k (R^{p_k−1} S y))`. -/
theorem StepReal.factor (T : StepReal E L E₀ ω H4) (I : Fac → E →L[ℝ] E)
    (hI : ∀ a x, I a x = T.S (T.At a (T.S x))) (l : List (Fac × ℕ)) (hl : ∀ q ∈ l, 1 ≤ q.2) (y : E) :
    ∀ p₀, 1 ≤ p₀ → (T.R ^ p₀) (T.foldR l y) = T.S ((T.Mlist I p₀ l).prod (T.evec p₀ l y)) := by
  induction l with
  | nil =>
    intro p₀ hp
    obtain ⟨k, rfl⟩ : ∃ k, p₀ = k + 1 := ⟨p₀ - 1, by omega⟩
    simp [StepReal.foldR, StepReal.Mlist, StepReal.evec, T.Rpow_succ]
  | cons q t ih =>
    intro p₀ hp
    obtain ⟨k, rfl⟩ : ∃ k, p₀ = k + 1 := ⟨p₀ - 1, by omega⟩
    have hq := hl q (by simp)
    have ih' := ih (fun r hr => hl r (by simp [hr])) q.2 hq
    have e : T.foldR (q :: t) y = T.At q.1 ((T.R ^ q.2) (T.foldR t y)) := rfl
    rw [e, ih', T.Rpow_succ]
    simp only [StepReal.Mlist, StepReal.evec, List.prod_cons, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.comp_apply, Nat.add_sub_cancel, hI]

/-- the chain in the factorized form `⟨S κF̃_aψ₀, M₁ ⋯ M_k (R^{p_k−1} S κF̃_bψ₀)⟩` -/
theorem StepReal.chain_factor (T : StepReal E L E₀ ω H4) (I : Fac → E →L[ℝ] E)
    (hI : ∀ a x, I a x = T.S (T.At a (T.S x))) (a b : Fac) (p₀ : ℕ) (hp : 1 ≤ p₀) (l : List (Fac × ℕ))
    (hl : ∀ q ∈ l, 1 ≤ q.2) :
    T.chainR a p₀ l b = ⟪T.S (T.fe a), (T.Mlist I p₀ l).prod (T.evec p₀ l (T.fe b))⟫ := by
  unfold StepReal.chainR
  rw [T.factor I hI l hl _ p₀ hp, T.hS]

/-- **The combinatorial skeleton of a generated coefficient** (Lemma S-coeff; the reduction of the cumulants of the
vertex to products of chains and their time integrals is the cited linked-cluster expansion): the Leibniz weights and
the pair of factors of each second-order term, and for each term of orders three to six its chains, with their end
factors, interior factors and the powers of `R` between them. -/
structure StepSkeleton where
  j : ℕ
  hj : j ≤ 3
  w : Fin 6 × Fin (2 * j + 1) → ℝ
  hw : ∀ o k, |w (o, k)| ≤ (2 * j).choose k
  pa : Fin 6 × Fin (2 * j + 1) → Fac
  pb : Fin 6 × Fin (2 * j + 1) → Fac
  T : Finset QEG.Gravity.CoeffDerived.TermIndex
  c : QEG.Gravity.CoeffDerived.TermIndex → ℕ
  hc : ∀ t ∈ T, 1 ≤ c t
  ea : (t : QEG.Gravity.CoeffDerived.TermIndex) → Fin (c t) → Fac
  eb : (t : QEG.Gravity.CoeffDerived.TermIndex) → Fin (c t) → Fac
  p₀ : (t : QEG.Gravity.CoeffDerived.TermIndex) → Fin (c t) → ℕ
  hp₀ : ∀ t i, 1 ≤ p₀ t i
  ints : (t : QEG.Gravity.CoeffDerived.TermIndex) → Fin (c t) → List (Fac × ℕ)
  hints : ∀ t i, ∀ q ∈ ints t i, 1 ≤ q.2
  hk : ∀ t ∈ T, 3 ≤ 2 * c t + ∑ i, (ints t i).length

/-- **The generated coefficient of the step** as the text writes it: the second-order terms
`w_p ⟨κF̃_{a}ψ₀, R^{2j+1} κF̃_{b}ψ₀⟩` and the products of chains. -/
noncomputable def StepReal.value (T : StepReal E L E₀ ω H4) (K : StepSkeleton) : ℝ :=
  ∑ p, K.w p * ⟪T.fe (K.pa p), (T.R ^ (2 * K.j + 1)) (T.fe (K.pb p))⟫ +
    ∑ t ∈ K.T, ∏ i, T.chainR (K.ea t i) (K.p₀ t i) (K.ints t i) (K.eb t i)

/-- the bounds of `S` and of the powers of `R` from the gap `‖y‖² ≤ ⟨Ly, y⟩` -/
theorem StepReal.S_le (T : StepReal E L E₀ ω H4) (hgap : ∀ y, 1 * ‖y‖ ^ 2 ≤ ⟪L y, y⟫) (x : E) : ‖T.S x‖ ≤ ‖x‖ := by
  have h := hgap (T.S x)
  rw [T.hLS] at h
  nlinarith [norm_nonneg (T.S x), norm_nonneg x]

theorem StepReal.Rpow_norm (T : StepReal E L E₀ ω H4) (hgap : ∀ y, 1 * ‖y‖ ^ 2 ≤ ⟪L y, y⟫) (k : ℕ) :
    ‖T.R ^ k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, one_mul]
    refine le_trans (ih _) ?_
    rw [one_mul]
    exact le_trans (T.S_le hgap _) (T.S_le hgap _)

variable (T : StepReal E L E₀ ω H4) (K : StepSkeleton) {β ε : ℝ}

/-- the interior operator `S κF̃_a S` as a bounded operator -/
noncomputable def StepReal.intOp (hε : ∀ a x, ‖interiorLin T.S (T.mul (T.facM a)) (T.mean a) x‖ ≤ ε * ‖x‖)
    (a : Fac) : E →L[ℝ] E :=
  LinearMap.mkContinuous (interiorLin T.S (T.mul (T.facM a)) (T.mean a)) ε (hε a)

theorem StepReal.intOp_apply (hε : ∀ a x, ‖interiorLin T.S (T.mul (T.facM a)) (T.mean a) x‖ ≤ ε * ‖x‖)
    (a : Fac) (x : E) : T.intOp hε a x = T.S (T.At a (T.S x)) := rfl

/-- **The generated coefficient of the step as a `GenCoeff`**: ends `S κF̃ψ₀` and `R^{p−1} S κF̃ψ₀` of norm at most
`β`, interior factors `R^{p−1} S κF̃ S` of norm at most `ε`. -/
noncomputable def StepReal.toGen (hgap : ∀ y, 1 * ‖y‖ ^ 2 ≤ ⟪L y, y⟫) (hε0 : 0 ≤ ε)
    (hε : ∀ a x, ‖interiorLin T.S (T.mul (T.facM a)) (T.mean a) x‖ ≤ ε * ‖x‖)
    (hβ : ∀ a, ‖T.fe a‖ ≤ β) : QEG.Gravity.CoeffDerived.GenCoeff T.R β ε where
  j := K.j
  hj := K.hj
  w := K.w
  hw := K.hw
  u := fun p => T.fe (K.pa p)
  v := fun p => T.fe (K.pb p)
  hu := fun p => hβ _
  hv := fun p => hβ _
  T := K.T
  c := K.c
  eu := fun t i => T.S (T.fe (K.ea t i))
  ev := fun t i => T.evec (K.p₀ t i) (K.ints t i) (T.fe (K.eb t i))
  M := fun t i => T.Mlist (T.intOp hε) (K.p₀ t i) (K.ints t i)
  hc := K.hc
  hk := fun t ht => by simpa [T.Mlist_length] using K.hk t ht
  heu := fun t i => le_trans (T.S_le hgap _) (hβ _)
  hev := fun t i => by
    have key : ∀ (l : List (Fac × ℕ)) (p : ℕ) (y : E), ‖y‖ ≤ β → ‖T.evec p l y‖ ≤ β := by
      intro l
      induction l with
      | nil =>
        intro p y hy
        simp only [StepReal.evec]
        exact le_trans ((T.R ^ (p - 1)).le_opNorm _ |>.trans (by
          have := T.Rpow_norm hgap (p - 1)
          have := T.S_le hgap y
          nlinarith [norm_nonneg (T.S y), norm_nonneg (T.R ^ (p - 1))])) hy
      | cons q t ih => intro p y hy; exact ih q.2 y hy
    exact key _ _ _ (hβ _)
  hM := fun t i => by
    have key : ∀ (l : List (Fac × ℕ)) (p : ℕ), ∀ m ∈ T.Mlist (T.intOp hε) p l, ‖m‖ ≤ ε := by
      intro l
      induction l with
      | nil => intro p m hm; simp [StepReal.Mlist] at hm
      | cons q t ih =>
        intro p m hm
        simp only [StepReal.Mlist, List.mem_cons] at hm
        rcases hm with rfl | hm
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have h1 := T.Rpow_norm hgap (p - 1)
          have h2 : ‖T.intOp hε q.1‖ ≤ ε := LinearMap.mkContinuous_norm_le _ hε0 _
          nlinarith [norm_nonneg (T.intOp hε q.1)]
        · exact ih q.2 m hm
    exact key _ _

/-- **The value of the generated coefficient is the text's**: `toGen` has the value `StepReal.value`. -/
theorem StepReal.toGen_value (hgap : ∀ y, 1 * ‖y‖ ^ 2 ≤ ⟪L y, y⟫) (hε0 : 0 ≤ ε)
    (hε : ∀ a x, ‖interiorLin T.S (T.mul (T.facM a)) (T.mean a) x‖ ≤ ε * ‖x‖)
    (hβ : ∀ a, ‖T.fe a‖ ≤ β) : (T.toGen K hgap hε0 hε hβ).value = T.value K := by
  unfold QEG.Gravity.CoeffDerived.GenCoeff.value StepReal.value
  congr 1
  refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => ?_
  exact (T.chain_factor (T.intOp hε) (T.intOp_apply hε) _ _ _ (K.hp₀ t i) _ (K.hints t i)).symm

end Chains

end QEG.Unification.Chain
