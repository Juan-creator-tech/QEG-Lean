module

public import QEG.Unification.Chain.QGMoments
public import QEG.Gravity.FastPotential
public import QEG.Gravity.SchurSandwich

/-!
# The fast modes in the cell coordinates, the storage of a step, and the engineering contraction

* `fastEmb`: the 42 fast mode amplitudes as cell coordinates, `y_{c,i} = 8^{-1/2} Σ_{σ ≠ 0} z_{σ,i} w_σ(c)` (the fast
  part of the block, orthogonal to the cell mean), and `fastEmb_N`: it is an isometry, `|y|² = |z|²` (orthogonality of
  the Walsh vectors). In the N layer it is replaced by `QEG.PaperVN.FastCell.fastEmb`.
* `stepStorage`: the storage of step `n` on the fast modes, `H₄(λ_n)` at the embedded coordinates, and
  `stepStorage_le`: on the scale window it is at most `(9κ_n⁺/4)|z|⁴` (`H4V_upper`).
* `engJ`: the linearized blocking of the irrelevant couplings, diagonal with the engineering factors
  `2⁴/2^{2r_k}` of operators of scaling degree `r_k ≥ 3`, and `engJ_norm`: `‖J‖ ≤ 1/4` (`engineering_diag`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix

/-- the fast mode amplitudes as cell coordinates -/
noncomputable def fastEmb (z : Fin 42 → ℝ) : Fin 8 → Fin 6 → ℝ := fun c i =>
  (1 / √8) * ∑ k : Fin 7, z (fastIndex.symm (k, i)) * walshR k.succ c

theorem walsh_square (a : Fin 7 → ℝ) :
    ∑ c : Fin 8, ((1 / √8) * ∑ k : Fin 7, a k * walshR k.succ c) ^ 2 = ∑ k, a k ^ 2 := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have e : ∀ x : ℝ, ((1 / √8) * x) ^ 2 = x ^ 2 / 8 := fun x => by rw [mul_pow, div_pow, one_pow, h8]; ring
  simp only [e]
  simp [Fin.sum_univ_eight, Fin.sum_univ_seven, walshR, QEG.PaperIII.Cube.walshVec]
  ring

/-- **The embedding is an isometry**: `|y|² = |z|²`. -/
theorem fastEmb_N (z : Fin 42 → ℝ) : QEG.Gravity.CoeffDerived.N (fastEmb z) = normSq42 z := by
  unfold QEG.Gravity.CoeffDerived.N QEG.Gravity.CoeffDerived.nc normSq42
  rw [Finset.sum_comm]
  simp only [fastEmb, walsh_square]
  rw [← Equiv.sum_comp fastIndex.symm (fun j => z j ^ 2), Fintype.sum_prod_type, Finset.sum_comm]

/-- the storage of step `n` on the fast modes -/
noncomputable def stepStorage (l : Fin 3 → ℝ) (z : Fin 42 → ℝ) : ℝ :=
  QEG.Gravity.FastPotential.H4V l (fastEmb z)

/-- **The storage of a step in the window is at most `(9κ⁺/4)|z|⁴`.** -/
theorem stepStorage_le (γ κp : ℝ) (hγ : 0 < γ) (l : Fin 3 → ℝ) (hl0 : 0 ≤ l 0) (hl1 : 0 ≤ l 1)
    (hl2 : 0 ≤ l 2) (h0 : l 0 ≤ κp / γ * (9 * γ)) (h1 : l 1 ≤ κp / γ * (6 * γ)) (h2 : l 2 ≤ κp / γ * γ)
    (z : Fin 42 → ℝ) : stepStorage l z ≤ 9 * κp / 4 * normSq42 z ^ 2 := by
  have := QEG.Gravity.FastPotential.H4V_upper γ κp hγ l hl0 hl1 hl2 h0 h1 h2 (fastEmb z)
  rwa [fastEmb_N] at this

/-- the linearized blocking of the irrelevant couplings: the engineering factors `2⁴/2^{2r_k}` -/
noncomputable def engJ {ι : Type*} [Fintype ι] (rk : ι → ℕ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun k => ((2 : ℝ) ^ 4 / 2 ^ (2 * rk k)) • ContinuousLinearMap.proj k

/-- **The engineering contraction**: `‖J‖ ≤ 1/4` for scaling degrees `r_k ≥ 3`. -/
theorem engJ_norm {ι : Type*} [Fintype ι] (rk : ι → ℕ) (hr : ∀ k, 3 ≤ rk k) : ‖engJ rk‖ ≤ 1 / 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have hd := QEG.Gravity.Irrelevant.engineering_diag rk hr k
  simp only [engJ, ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hd (norm_le_pi_norm x k) (abs_nonneg _) (by norm_num)

end QEG.Unification.Chain
