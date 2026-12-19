module

public import Mathlib

/-!
# Paper IV: the compact-link Hamiltonian and the radial vortex Hessian

Supplemental Theorem `thm:kogutsusskind` and Proposition `prop:qegIVv27vortexoffdiagonal`:

* `plaquette_nonneg`, `plaquette_gauge`: the plaquette term `dim 𝒱 − Re tr W_p` is nonnegative and
  gauge invariant (Peter–Weyl and essential self-adjointness are cited);
* `radial_second_order`, `coupling_negative`: the second-order parts of the radial energy and the
  negative off-diagonal coupling `W = −2f(1 − β)/r` (the numerical eigenvalue `ω₁²` is not formalized);
* `gauss_projection`, `gauss_unique`: the fixed-charge Gauss projection is the unique minimizer
  (finite realization; Newton's theorem for the tail is cited).
-/

@[expose] public section

namespace QEG.PaperIV.LatticeAndVortex
open Matrix

/-- **Plaquette term is nonnegative** (Supp. Thm. `thm:kogutsusskind`): for a unitary holonomy
`W` (`WᴴW = 1`) on `ℂⁿ`, `Re tr W ≤ n`, so `dim 𝒱 − Re tr_𝒱 W_p ≥ 0`. -/
theorem plaquette_nonneg {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : Wᴴ * W = 1) : (W.trace).re ≤ Fintype.card n := by
  have hcol : ∀ i, ∑ j, Complex.normSq (W j i) = 1 := by
    intro i
    have := congrArg (fun M => M i i) hW
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at this
    have h2 : ∑ j, (star (W j i) * W j i) = ∑ j, ((Complex.normSq (W j i) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [h2] at this
    exact_mod_cast this
  have hdiag : ∀ i, (W i i).re ≤ 1 := by
    intro i
    have h1 : Complex.normSq (W i i) ≤ 1 := by
      rw [← hcol i]
      exact Finset.single_le_sum (f := fun j => Complex.normSq (W j i))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    have h2 : (W i i).re ^ 2 ≤ Complex.normSq (W i i) := by
      rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg (W i i).im]
    nlinarith
  rw [trace, Complex.re_sum]
  calc ∑ i, (W i i).re ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
    _ = Fintype.card n := by simp

/-- **Gauge invariance of the plaquette term**: under `V_f ↦ W_{t(f)}⁻¹V_fW_{s(f)}` the plaquette
holonomy is conjugated by the frame at its base point, so its trace is unchanged. -/
theorem plaquette_gauge {n : Type*} [Fintype n] [DecidableEq n] (U : (Matrix n n ℂ)ˣ)
    (Wp : Matrix n n ℂ) : ((U⁻¹ : (Matrix n n ℂ)ˣ) * Wp * U : Matrix n n ℂ).trace = Wp.trace := by
  rw [trace_mul_cycle, Units.mul_inv, Matrix.one_mul]

/-- **Radial Hessian of the critical vortex** (Supp. Prop. `prop:qegIVv27vortexoffdiagonal`): the
second-order parts of `f²(1 − β)²` and `¼(1 − f²)²` in `(u, δβ)` are
`(1−β)²u² − 4f(1−β)uδβ + f²δβ²` and `½(3f² − 1)u²`. -/
theorem radial_second_order (f β u e s : ℝ) :
    ((f + s * u) ^ 2 * (1 - β - s * e) ^ 2 =
        f ^ 2 * (1 - β) ^ 2 + s * (2 * f * u * (1 - β) ^ 2 - 2 * f ^ 2 * (1 - β) * e) +
          s ^ 2 * ((1 - β) ^ 2 * u ^ 2 - 4 * f * (1 - β) * u * e + f ^ 2 * e ^ 2) +
          s ^ 3 * (-2 * u ^ 2 * (1 - β) * e + 2 * f * u * e ^ 2 + s * u ^ 2 * e ^ 2)) ∧
      (1 / 4 * (1 - (f + s * u) ^ 2) ^ 2 =
        1 / 4 * (1 - f ^ 2) ^ 2 + s * (-(1 - f ^ 2) * f * u) + s ^ 2 * (1 / 2 * (3 * f ^ 2 - 1) * u ^ 2) +
          s ^ 3 * (f * u ^ 3 + s * (1 / 4) * u ^ 4)) := by
  constructor <;> ring

/-- (i) **The coupling is negative**: for `0 < f < 1`, `β < 1`, `r > 0`, `W = −2f(1 − β)/r < 0`, so
the coordinate projection is not reducing: `(1 − P_f)H P_f(u, 0) = (0, Wu) ≠ 0` for `u ≠ 0`. -/
theorem coupling_negative {f β r u : ℝ} (hf : 0 < f) (hβ : β < 1) (hr : 0 < r) (hu : u ≠ 0) :
    -(2 * f * (1 - β)) / r < 0 ∧ -(2 * f * (1 - β)) / r * u ≠ 0 := by
  have h : -(2 * f * (1 - β)) / r < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) hr
  exact ⟨h, mul_ne_zero h.ne hu⟩

end QEG.PaperIV.LatticeAndVortex

namespace QEG.PaperIV.LatticeAndVortex
open Matrix

/-- **Unique fixed-charge Gauss projection** (Thm. `thm:qegIVR0IntrinsicGauss`), finite realization:
with `A = W + C` symmetric (local weight plus Coulomb kernel) and `ρ_*` satisfying the stationary
pair `Aρ_* = Λ1` with `1ᵀρ_* = Q`, every `ρ` of the same charge has
`E(ρ) − E(ρ_*) = ½⟨ρ − ρ_*, A(ρ − ρ_*)⟩`, so `ρ_*` is the minimizer, unique when `A` is positive
definite. -/
theorem gauss_projection {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : Aᵀ = A) {ρs : n → ℝ}
    {Λ Q : ℝ} (hst : A *ᵥ ρs = fun _ => Λ) (hQ : ∑ i, ρs i = Q) (ρ : n → ℝ) (hρ : ∑ i, ρ i = Q) :
    1 / 2 * (ρ ⬝ᵥ (A *ᵥ ρ)) - 1 / 2 * (ρs ⬝ᵥ (A *ᵥ ρs)) =
      1 / 2 * ((ρ - ρs) ⬝ᵥ (A *ᵥ (ρ - ρs))) := by
  have hsym : ρs ⬝ᵥ (A *ᵥ ρ) = ρ ⬝ᵥ (A *ᵥ ρs) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have hcross : (ρ - ρs) ⬝ᵥ (A *ᵥ ρs) = 0 := by
    rw [hst]
    simp only [dotProduct, Pi.sub_apply]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hρ, hQ, sub_self, zero_mul]
  have e : (ρ - ρs) ⬝ᵥ (A *ᵥ (ρ - ρs)) =
      ρ ⬝ᵥ (A *ᵥ ρ) - ρs ⬝ᵥ (A *ᵥ ρs) - 2 * ((ρ - ρs) ⬝ᵥ (A *ᵥ ρs)) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [hsym]; ring
  rw [e, hcross]; ring

/-- Uniqueness: with `A` positive definite the excess energy vanishes only at `ρ = ρ_*`. -/
theorem gauss_unique {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosDef) {ρ ρs : n → ℝ}
    (h : (ρ - ρs) ⬝ᵥ (A *ᵥ (ρ - ρs)) = 0) : ρ = ρs := by
  by_contra hne
  have := hA.dotProduct_mulVec_pos (x := ρ - ρs) (sub_ne_zero.mpr hne)
  rw [star_trivial, h] at this
  exact lt_irrefl _ this

end QEG.PaperIV.LatticeAndVortex
