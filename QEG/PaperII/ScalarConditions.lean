module

public import QEG.PaperII.PhaseClosure

@[expose] public section

/-!
# Paper II, Section 8: the conditions of the scalar channel are derived

* `scalar_principal_tensor`: a symmetric principal tensor `A^{μν}` invariant under the carrier
  stabilizer (two quarter turns and a boost generate the test set) is `A = A⁰⁰ g` with
  `g = diag(1,-1,-1,-1)`. A scalar mark preserves the stabilizer, so its characteristic cone
  is the carrier cone: property (ii).
* `bounded_forces_nonneg`: if every solution of `q'' + λ q = 0` is bounded, then `λ ≥ 0`.
* `scalar_stable`: the homogeneous scalar mode obeys `Z q'' + H q = 0`; bounded internal
  return forces `H ≥ 0`: property (iv).
-/

namespace QEG.PaperII

open Matrix

/-- The carrier metric `diag(1,-1,-1,-1)`. -/
def gmat : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]

set_option maxHeartbeats 4000000 in
/-- **A stabilizer-invariant principal tensor is a multiple of the carrier metric.** -/
theorem scalar_principal_tensor (A : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ i j, A i j = A j i)
    (hz : lz * A * lzᵀ = A) (hx : lx * A * lxᵀ = A) (hb : lb * A * lbᵀ = A) :
    A = A 0 0 • gmat := by
  have ez := fun i j => congrFun (congrFun hz i) j
  have ex := fun i j => congrFun (congrFun hx i) j
  have eb := fun i j => congrFun (congrFun hb i) j
  simp only [lz, lx, lb, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const] at ez ex eb
  have h01 := hs 0 1; have h02 := hs 0 2; have h03 := hs 0 3
  have h12 := hs 1 2; have h13 := hs 1 3; have h23 := hs 2 3
  have z01 := ez 0 1; have z02 := ez 0 2; have z11 := ez 1 1; have z12 := ez 1 2
  have z13 := ez 1 3; have z23 := ez 2 3
  have x02 := ex 0 2; have x03 := ex 0 3; have x22 := ex 2 2; have x23 := ex 2 3
  have x12 := ex 1 2; have x13 := ex 1 3
  have b00 := eb 0 0; have b01 := eb 0 1; have b11 := eb 1 1
  norm_num at z01 z02 z11 z12 z13 z23 x02 x03 x22 x23 x12 x13 b00 b01 b11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gmat, Matrix.smul_apply, Matrix.diagonal] <;> linarith

/-- **Bounded solutions force a nonnegative frequency square.** -/
theorem bounded_forces_nonneg (lam : ℝ)
    (hb : ∀ q : ℝ → ℝ, (∀ t, HasDerivAt q (deriv q t) t) →
      (∀ t, HasDerivAt (deriv q) (-lam * q t) t) → ∃ C, ∀ t, |q t| ≤ C) : 0 ≤ lam := by
  by_contra hneg
  push_neg at hneg
  set s := Real.sqrt (-lam) with hsdef
  have hs2 : s ^ 2 = -lam := Real.sq_sqrt (by linarith)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hd1 : ∀ t, HasDerivAt (fun r => Real.exp (s * r)) (s * Real.exp (s * t)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul s).exp
    simpa [mul_comm] using this
  have hderiv : deriv (fun r => Real.exp (s * r)) = fun t => s * Real.exp (s * t) :=
    funext fun t => (hd1 t).deriv
  obtain ⟨C, hC⟩ := hb (fun r => Real.exp (s * r))
    (fun t => by rw [hderiv]; exact hd1 t)
    (fun t => by
      rw [hderiv]
      have := (hd1 t).const_mul s
      convert this using 1
      rw [show -lam = s ^ 2 from hs2.symm]; ring)
  have hgrow := hC ((Real.log (|C| + 1)) / s)
  rw [abs_of_pos (Real.exp_pos _), mul_div_cancel₀ _ hspos.ne',
    Real.exp_log (by positivity)] at hgrow
  have := le_abs_self C
  linarith

/-- **Scalar stability** (property (iv)): bounded internal return of the homogeneous scalar
mode `Z q'' + H q = 0`, with `Z > 0`, forces `H ≥ 0`. -/
theorem scalar_stable {Z H : ℝ} (hZ : 0 < Z)
    (hb : ∀ q : ℝ → ℝ, (∀ t, HasDerivAt q (deriv q t) t) →
      (∀ t, HasDerivAt (deriv q) (-(H / Z) * q t) t) → ∃ C, ∀ t, |q t| ≤ C) : 0 ≤ H := by
  have := bounded_forces_nonneg (H / Z) hb
  exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hZ))

/-- A continuous returning history is bounded. -/
theorem return_bounded {q : ℝ → ℝ} {T : ℝ} (hT : T ≠ 0) (hp : Function.Periodic q T)
    (hq : Continuous q) : ∃ C, ∀ t, |q t| ≤ C := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hT hq).exists_norm_le
  exact ⟨C, fun t => by simpa [Real.norm_eq_abs] using hC (q t) ⟨t, rfl⟩⟩

/-- **Scalar stability from the reflexive return.** If every history of the homogeneous scalar
mode `Z q'' + H q = 0` returns (is periodic), then `H ≥ 0`. -/
theorem scalar_stable_of_return {Z H : ℝ} (hZ : 0 < Z)
    (hret : ∀ q : ℝ → ℝ, (∀ t, HasDerivAt q (deriv q t) t) →
      (∀ t, HasDerivAt (deriv q) (-(H / Z) * q t) t) → ∃ T ≠ 0, Function.Periodic q T) :
    0 ≤ H := by
  refine scalar_stable hZ fun q h1 h2 => ?_
  obtain ⟨T, hT, hp⟩ := hret q h1 h2
  exact return_bounded hT hp (continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt)

end QEG.PaperII
