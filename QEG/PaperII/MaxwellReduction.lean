module

public import QEG.PaperII.PhaseClosure
public import QEG.PaperI.NormalizationComposite

@[expose] public section

/-!
# Paper II, Proposition 5.18: canonical reduction of the phase connection

In momentum space, with `k = (ω, k₁, k₂, k₃)` (units `c = 1`, the homogeneous orthonormal chart
in which the text displays the Hessian; its `ω²/c²` is `ω²` here), the carrier pairing `etaPair` and the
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

/-! ### Proposition S1.1: common-cone electromagnetic constitutive reduction -/

/-- the curvature in the history chart from `E` and `B` -/
noncomputable def fEB (c : ℝ) (E B : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, E 0 / c, E 1 / c, E 2 / c; -(E 0 / c), 0, B 2, -B 1; -(E 1 / c), -B 2, 0, B 0;
    -(E 2 / c), B 1, -B 0, 0]

/-- **The covariant density in the history chart.** With `x⁰ = ct`, `f_{0i} = E_i/c` and the
magnetic components `f_{23} = B₁`, `f_{31} = B₂`, `f_{12} = B₃`, the density
`−(Z/4) f_{μν} f^{μν}` is `½ (Z/c²) |E|² − ½ Z |B|²`: `Z_E = Z/c²`, `Z_B = Z`. -/
theorem covariant_density (Z c : ℝ) (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    -(Z / 4) * ∑ μ, ∑ ν, fEB c E B μ ν * (eta * fEB c E B * eta) μ ν =
      (1 / 2) * (Z / c ^ 2) * (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) - (1 / 2) * Z * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) := by
  simp only [fEB, eta, Fin.sum_univ_four, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
  simp
  field_simp
  ring

/-- **The common cone fixes the constitutive ratio** (Proposition S1.1). If the transverse dispersion
`Z_E ω² − Z_B |k|² = 0` has the carrier null cone `ω² = c²|k|²` as its characteristic set, then
`Z_B = c² Z_E`; a common positive factor leaves the cone unchanged. -/
theorem common_cone_ratio (ZE ZB c : ℝ)
    (cone : ∀ ω k : ℝ, ZE * ω ^ 2 - ZB * k ^ 2 = 0 ↔ ω ^ 2 = c ^ 2 * k ^ 2) : ZB = c ^ 2 * ZE := by
  have := (cone c 1).2 (by ring)
  linarith

theorem common_cone_scale (ZE ZB c u : ℝ) (hu : u ≠ 0)
    (cone : ∀ ω k : ℝ, ZE * ω ^ 2 - ZB * k ^ 2 = 0 ↔ ω ^ 2 = c ^ 2 * k ^ 2) :
    ∀ ω k : ℝ, (u * ZE) * ω ^ 2 - (u * ZB) * k ^ 2 = 0 ↔ ω ^ 2 = c ^ 2 * k ^ 2 := by
  intro ω k
  rw [← cone ω k]
  constructor
  · intro h
    have : u * (ZE * ω ^ 2 - ZB * k ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hu
  · intro h; rw [show u * ZE * ω ^ 2 - u * ZB * k ^ 2 = u * (ZE * ω ^ 2 - ZB * k ^ 2) by ring, h,
      mul_zero]

/-- **The magnetic stiffness is positive** (sign step of Proposition S1.1). The static magnetic
block has its bare source/determination port (Paper I, Proposition 3.3, static clause), so its
Hessian is `κ g_V` (`self_calibration_from_bareness`, Paper I row 3414) with `κ > 0` once the action
orientation is fixed, and its comparison `g_V(f, f) = |B|²` is, in the homogeneous orthonormal chart,
the identity on the three magnetic components (in a general chart `g^{ik}g^{jl}f_{ij}f_{kl}`); hence `Z_B = κ > 0`. -/
theorem magnetic_stiffness_pos {Dst Hs : Type*} (R : Set Dst) (ρ : (Fin 3 → ℝ) → Dst)
    (hρ : Function.Injective ρ) (hfresh : ∀ w, ρ w ∉ R) (dat : Hs → Set Dst)
    (Φ : (Fin 3 → ℝ) → Hs) (D : Hs → (Fin 3 → ℝ)) (hprep : ∀ v, dat (Φ v) = insert (ρ v) R)
    (hread : ∀ x, ρ (D x) ∈ dat x) (hV : Matrix (Fin 3) (Fin 3) ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hu : IsUnit hV.det) (hprepared : ∀ v, D (Φ v) = (hV⁻¹ * (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ v) :
    hV = κ • 1 ∧ 0 < hV 0 0 := by
  have h := QEG.PaperI.self_calibration_from_bareness R ρ hρ hfresh dat Φ D hprep hread hV 1 κ hu hprepared
  refine ⟨h, ?_⟩
  rw [h]; simpa using hκ

/-- **Signs** (Proposition S1.1): with `Z_B = Z > 0` (the magnetic block is `κ g_V`, `κ > 0`,
`g_V(f, f) = |B|²` positive; Paper I self-calibration) and `Z_E = Z_B/c²`, both are positive. -/
theorem constitutive_signs (Z c : ℝ) (hZ : 0 < Z) (hc : c ≠ 0) : 0 < Z / c ^ 2 ∧ 0 < Z :=
  ⟨div_pos hZ (by positivity), hZ⟩

end QEG.PaperII.MaxwellReduction
