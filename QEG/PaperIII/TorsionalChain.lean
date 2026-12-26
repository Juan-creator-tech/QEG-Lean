module

public import QEG.PaperIII.TorsionalScalar
public import QEG.PaperI.NormalizationComposite
public import QEG.PaperII.SameDatum
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-!
# Paper III, §4 on the carrier: the torsional response, the response circle and the action period

`TorsionalPort`: the transverse torsional block of the carrier in an orthonormal chart of the
return plane (`g_J = 1`, definition of the chart), its Hessian `h_T`, the carrier modulus `κ > 0`
(Paper I row 1943) and the bare source/determination port of the block (Paper I, static clause),
whose prepared state of the bare source is `h_T⁻¹ (κ g_J) v`.

* `K_eq` (Proposition 4.6): `K_tor = h_T = κ • 1`, by Paper I `self_calibration_from_bareness`; so
  `κ_tor` is the carrier modulus.
* `response_norm` (Proposition 4.8): the response `a = K_tor⁻¹ (J e)` of the unit source has
  `a ⬝ a = κ⁻²`, i.e. radius `ℓ_ap = κ⁻¹`.
* `action_period` (Theorem 4.10): the canonical action of the circular orbit `(a, J a)` is `ℓ_ap²`.
* `mode_independent` (Proposition 4.6): moduli read on modes related by an isometry of the spatial
  space carry one description (stage-wise naturality, as a reading of the world); the postulate and
  the transitivity of isometries on unit vectors (reflection through `(v − w)^⊥`) make the modulus
  one number.
-/

namespace QEG.PaperIII

open Matrix QEG.PaperI QEG.PaperII.SameDatum

/-- the torsional block with its bare port -/
structure TorsionalPort where
  hT : Matrix (Fin 2) (Fin 2) ℝ
  hTu : IsUnit hT.det
  κ : ℝ
  κpos : 0 < κ
  Dst : Type
  Hs : Type
  R : Set Dst
  ρ : (Fin 2 → ℝ) → Dst
  ρinj : Function.Injective ρ
  fresh : ∀ w, ρ w ∉ R
  dat : Hs → Set Dst
  Φ : (Fin 2 → ℝ) → Hs
  D : Hs → (Fin 2 → ℝ)
  prep : ∀ v, dat (Φ v) = insert (ρ v) R
  read : ∀ x, ρ (D x) ∈ dat x
  prepared : ∀ v, D (Φ v) = (hT⁻¹ * (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ v

namespace TorsionalPort

variable (T : TorsionalPort)

/-- **The torsional response is the carrier modulus** (Proposition 4.6). -/
theorem K_eq : T.hT = T.κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  self_calibration_from_bareness T.R T.ρ T.ρinj T.fresh T.dat T.Φ T.D T.prep T.read T.hT 1 T.κ
    T.hTu T.prepared

/-- **Universality** (Proposition 4.6): if the block Hessian is the pullback of the carrier Hessian
`κ_c K` through the block inclusion `ι` (one modulus inherited by blocks, Paper I row 3414,
`pullback_modulus`) and the block comparison `ιᵀ K ι` is the identity of the orthonormal chart, then
the torsional coefficient is the carrier modulus, `κ_tor = κ_c`. -/
theorem κ_universal {m : Type*} [Fintype m] (κc : ℝ) (K : Matrix m m ℝ) (ι : Matrix m (Fin 2) ℝ)
    (hpull : T.hT = ιᵀ * (κc • K) * ι) (hcomp : ιᵀ * K * ι = 1) : T.κ = κc := by
  have h1 : T.hT = κc • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hpull, Matrix.mul_smul, Matrix.smul_mul, hcomp]
  have h2 := T.K_eq
  rw [h1] at h2
  have := congrFun (congrFun h2 0) 0
  simpa using this.symm

/-- the aperture `ℓ_ap = κ_tor⁻¹` -/
noncomputable def ell : ℝ := T.κ⁻¹

/-- the response of the unit source `J e` -/
noncomputable def resp (e : Fin 2 → ℝ) : Fin 2 → ℝ := T.hT⁻¹ *ᵥ (quarterTurn *ᵥ e)

theorem resp_eq (e : Fin 2 → ℝ) : T.resp e = T.κ⁻¹ • (quarterTurn *ᵥ e) := by
  have hinv : (T.κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = T.κ⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ T.κpos.ne', one_smul]
  rw [resp, T.K_eq, hinv, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem quarter_norm (e : Fin 2 → ℝ) : (quarterTurn *ᵥ e) ⬝ᵥ (quarterTurn *ᵥ e) = e ⬝ᵥ e := by
  simp [quarterTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- **The response circle has radius `ℓ_ap`** (Proposition 4.8). -/
theorem response_norm (e : Fin 2 → ℝ) (he : e ⬝ᵥ e = 1) : T.resp e ⬝ᵥ T.resp e = T.ell ^ 2 := by
  rw [resp_eq, smul_dotProduct, dotProduct_smul, quarter_norm, he, ell]
  simp [smul_eq_mul]; ring

/-- **The primitive action period** (Theorem 4.10): `½[g(a,a) + g(Ja,Ja)] = ℓ_ap²`. -/
theorem action_period (e : Fin 2 → ℝ) (he : e ⬝ᵥ e = 1) :
    (T.resp e ⬝ᵥ T.resp e + (quarterTurn *ᵥ T.resp e) ⬝ᵥ (quarterTurn *ᵥ T.resp e)) / 2 =
      T.ell ^ 2 := by
  rw [quarter_norm, T.response_norm e he]; ring

/-- non-vacuity -/
noncomputable def witness : TorsionalPort where
  hT := 1
  hTu := by simp
  κ := 1
  κpos := one_pos
  Dst := Fin 2 → ℝ
  Hs := Fin 2 → ℝ
  R := ∅
  ρ := id
  ρinj := Function.injective_id
  fresh _ := Set.notMem_empty _
  dat x := {x}
  Φ := id
  D := id
  prep v := by simp
  read x := rfl
  prepared v := by simp

end TorsionalPort

/-- **Mode independence of the torsional modulus** (Proposition 4.6). -/
theorem mode_independent {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (κ : F → ℝ)
    (hread : ∀ (g : F ≃ₗᵢ[ℝ] F) (k : F), (pairWorld 𝒲.B fun b => if b then κ k else κ (g k)).Part 𝒲)
    {v w : F} (hvw : ‖v‖ = ‖w‖) : κ v = κ w := by
  have h := pair_eq ((hread (Submodule.reflection (ℝ ∙ (v - w))ᗮ) v).single h𝒲)
  simp only [ite_true, Bool.false_eq_true, ite_false] at h
  rw [h, Submodule.reflection_sub hvw]

end QEG.PaperIII
