module

public import QEG.PaperII.PhaseClosure

@[expose] public section

/-!
# Paper II, Proposition 5.18: canonical reduction of the phase connection

In momentum space, with `k = (ω, k₁, k₂, k₃)` (units `c = 1`), the carrier pairing `etaPair` and the
Maxwell operator `maxwellOp k a = η(k,k) a − k η(k,a)` (the field equation `∂^μ f_{μν}` of the
Maxwell seed, `PaperII/PhaseClosure`):

* `primary_constraint`: `π^0 = −Z f^{00} = 0`, since `f` is antisymmetric.
* `gauss_no_second_time_derivative`: the `ν = 0` component of the field equation is
  `−|k|² a₀ + ω (k·a)`, with no `ω²` term: it is the constraint obtained by varying `a₀`
  (the Gauss constraint, `∇_i π^i − ħ j^0 = 0` with the source).
* `radiative_hessian`: on transverse spatial potentials (`a₀ = 0`, `k·a = 0`) the Hessian is
  `Z(|k|² − ω²)` times the transverse projector, which acts as the identity on them.
* `transverse_dim`: for `k ≠ 0` the transverse spatial potentials form a plane: two polarizations.
-/

namespace QEG.PaperII.MaxwellReduction

open QEG.PaperII Module Matrix

/-- the spatial pairing `k·a = k₁a₁ + k₂a₂ + k₃a₃` -/
def spatialDot (k a : Fin 4 → ℝ) : ℝ := k 1 * a 1 + k 2 * a 2 + k 3 * a 3

/-- `|k|²` -/
def ksq (k : Fin 4 → ℝ) : ℝ := k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2

/-- **Primary constraint.** The canonical momentum `π^μ = −Z f^{0μ}` has `π^0 = 0`. -/
theorem primary_constraint (Z : ℝ) (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) : -Z * f 0 0 = 0 := by
  have h := congrFun (congrFun hf 0) 0
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  have : f 0 0 = 0 := by linarith
  rw [this, mul_zero]

/-- **Gauss constraint.** The `ν = 0` component of the field equation has no second time derivative
of `a₀`: it is `−|k|² a₀ + ω (k·a)`. -/
theorem gauss_no_second_time_derivative (k a : Fin 4 → ℝ) :
    maxwellOp k a 0 = -ksq k * a 0 + k 0 * spatialDot k a := by
  simp only [maxwellOp, etaPair, LinearMap.coe_mk, AddHom.coe_mk, ksq, spatialDot]
  ring

/-- **Radiative Hessian.** On transverse spatial potentials the field equation is
`(ω² − |k|²) a`, i.e. the Hessian `−maxwellOp` is `(|k|² − ω²)` times the identity there; with
the stiffness `Z` this is `Z(|k|² − ω²)(δ_ij − k_ik_j/|k|²)` acting on them. -/
theorem radiative_hessian (Z : ℝ) (k a : Fin 4 → ℝ) (h0 : a 0 = 0) (hT : spatialDot k a = 0) :
    (fun ν => -Z * maxwellOp k a ν) = fun ν => Z * (ksq k - k 0 ^ 2) * a ν := by
  funext ν
  have hk : etaPair k a = 0 := by
    simp only [etaPair, LinearMap.coe_mk, AddHom.coe_mk, h0]
    simp only [spatialDot] at hT; linarith
  simp only [maxwellOp]
  rw [hk, mul_zero, sub_zero]
  simp only [etaPair, LinearMap.coe_mk, AddHom.coe_mk, ksq]
  ring

/-- the transverse projector `δ_ij − k_ik_j/|k|²` acts as the identity on transverse potentials -/
theorem transverse_projector_id (k a : Fin 4 → ℝ) (hT : spatialDot k a = 0) (i : Fin 4) :
    a i - k i * spatialDot k a / ksq k = a i := by
  rw [hT, mul_zero, zero_div, sub_zero]

/-- the spatial covector `(k₁, k₂, k₃)` as a functional on `ℝ³` -/
def kfun (k : Fin 4 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := k 1 * v 0 + k 2 * v 1 + k 3 * v 2
  map_add' v w := by simp; ring
  map_smul' c v := by simp; ring

/-- **Two polarizations.** For a nonzero spatial covector, the transverse spatial potentials form a
plane. -/
theorem transverse_dim (k : Fin 4 → ℝ) (hk : ksq k ≠ 0) : finrank ℝ (LinearMap.ker (kfun k)) = 2 := by
  have hsurj : LinearMap.range (kfun k) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨(c / ksq k) • ![k 1, k 2, k 3], ?_⟩
    simp only [kfun, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [ksq] at hk ⊢
    field_simp
  have h := LinearMap.finrank_range_add_finrank_ker (kfun k)
  rw [hsurj] at h
  simp only [finrank_top, finrank_self, finrank_fin_fun] at h
  omega

end QEG.PaperII.MaxwellReduction
