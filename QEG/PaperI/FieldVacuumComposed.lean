module

public import QEG.PaperI.FieldVacuum
public import QEG.PaperI.Model

/-!
# Paper I, Proposition «The represented field state is the Fock vacuum», composed

On a finite family of modes in the energy frame (`R(t) = exp(tB)`, `B` skew-symmetric and
invertible, `J = B|B|⁻¹`, `g = 1`, `Ω(x, y) = xᵀ J y`), a centred quasi-free state
`ω(W(x)) = exp(−xᵀTx/4ħ)` is a positive-definite function for the Weyl relations
(`QuasiFreeState`). The criterion for a `J`-linear covariance is cited
(`Cited.QuasiFreeCriterion`, Bratteli–Robinson 1997, §5.2.3; Manuceau–Verbeure 1968): positivity
holds exactly when `T − 1 ≥ 0`. Return invariance of the state makes `T` commute with `J`
(`covariance_commutes`), so `T = 1 + 2N`, `N ≥ 0` (`invariant_state_occupation`); the energy of the
occupation above the vacuum is `tr(|B| N) ≥ 0`, zero exactly for `N = 0`. The represented state
of the block (`FieldState`, read once from clauses (a)/(f) and the reflexive clause) has no
linear term (`FieldState.ℓ_eq_zero`, derived from `ker B = 0`), and is the Fock vacuum `T = 1`
(`FieldState.is_vacuum`, with the occupation excluded by the postulate).
-/

@[expose] public section

namespace QEG.PaperI.FieldFock

open Matrix
open scoped Matrix.Norms.Operator MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A centred quasi-free state of the Weyl relations** with covariance `T` at `ħ > 0`: the kernel
`K(x, y) = exp(i Ω(x, y)/2ħ) exp(−(y − x)ᵀT(y − x)/4ħ)` of `ω(W(x)* W(y))` is positive
semidefinite. -/
def QuasiFreeState (Ωm T : Matrix n n ℝ) (ħ : ℝ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → n → ℝ) (c : Fin m → ℂ),
    ∃ r : ℝ, 0 ≤ r ∧ (∑ i, ∑ j, star (c i) * c j *
      Complex.exp (Complex.I * ((x i ⬝ᵥ (Ωm *ᵥ x j) : ℝ) : ℂ) / (2 * ħ)) *
      Complex.exp (-(((x j - x i) ⬝ᵥ (T *ᵥ (x j - x i)) : ℝ) : ℂ) / (4 * ħ))) = r

/-- **The quasi-free positivity criterion for a `J`-linear covariance** (cited: Bratteli–Robinson,
*Operator Algebras and Quantum Statistical Mechanics 2*, §5.2.3; Manuceau–Verbeure 1968), in an
orthonormal frame with a compatible complex structure (`J² = −1`, `JᵀJ = 1`, `Ω(x, y) = xᵀJy`):
a symmetric covariance commuting with `J` defines a state exactly when `T − 1 ≥ 0`. -/
def Cited.QuasiFreeCriterion : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (J T : Matrix n n ℝ) (ħ : ℝ), 0 < ħ →
    J * J = -1 → Jᵀ * J = 1 → Tᵀ = T → Commute T J →
      (QuasiFreeState J T ħ ↔ (T - 1).PosSemidef)

/-- **An invariant quasi-free state is an occupation above the vacuum**: `T = 1 + 2N`, `N ≥ 0`,
with `N` commuting with the generator. -/
theorem invariant_state_occupation (hQF : Cited.QuasiFreeCriterion) (B T : Matrix n n ℝ)
    (hB : Bᵀ = -B) (hu : IsUnit B) (ħ : ℝ) (hħ : 0 < ħ) (hT : Tᵀ = T)
    (hinv : ∀ t : ℝ, (NormedSpace.exp (t • B))ᵀ * T * NormedSpace.exp (t • B) = T)
    (hstate : QuasiFreeState (B * (CFC.sqrt (Bᵀ * B))⁻¹) T ħ) :
    ∃ N : Matrix n n ℝ, T = 1 + (2 : ℝ) • N ∧ N.PosSemidef ∧ Commute N B := by
  obtain ⟨P, J, hPd, hJd, -, -, hJ2, -, hJt, -, -⟩ := field_J B hB hu
  obtain ⟨hTB, -, hTJ⟩ := covariance_commutes B T hB hinv
  rw [← hPd, ← hJd] at hTJ
  rw [← hPd, ← hJd] at hstate
  have hpsd := (hQF n J T ħ hħ hJ2 hJt hT hTJ).1 hstate
  refine ⟨(1 / 2 : ℝ) • (T - 1), ?_, ?_, ?_⟩
  · rw [smul_smul]; norm_num
  · exact hpsd.smul (by norm_num)
  · exact (hTB.sub_left (Commute.one_left B)).smul_left _

/-! ## The represented field state, by the reading of clauses (a)/(f) -/

/-- **A state of the Weyl relations** at `ħ > 0` given by its generating functional
`φ(x) = ω(W(x))`: normalized, and the kernel `exp(i Ω(x, y)/2ħ) φ(y − x)` of `ω(W(x)* W(y))` is
positive semidefinite. -/
def WeylState (Ωm : Matrix n n ℝ) (ħ : ℝ) (φ : (n → ℝ) → ℂ) : Prop :=
  φ 0 = 1 ∧ ∀ (m : ℕ) (x : Fin m → n → ℝ) (c : Fin m → ℂ),
    ∃ r : ℝ, 0 ≤ r ∧ (∑ i, ∑ j, star (c i) * c j *
      Complex.exp (Complex.I * ((x i ⬝ᵥ (Ωm *ᵥ x j) : ℝ) : ℂ) / (2 * ħ)) * φ (x j - x i)) = r

/-- **A pure state**: not a proper convex combination of two states other than itself. -/
def PureWeylState (Ωm : Matrix n n ℝ) (ħ : ℝ) (φ : (n → ℝ) → ℂ) : Prop :=
  WeylState Ωm ħ φ ∧ ∀ (φ₁ φ₂ : (n → ℝ) → ℂ) (lam : ℝ), 0 < lam → lam < 1 →
    WeylState Ωm ħ φ₁ → WeylState Ωm ħ φ₂ →
      (∀ x, φ x = (lam : ℂ) * φ₁ x + ((1 - lam : ℝ) : ℂ) * φ₂ x) → φ₁ = φ

/-- The generating functional of the centred quasi-free state with covariance `T`. -/
noncomputable def gaussFn (T : Matrix n n ℝ) (ħ : ℝ) (x : n → ℝ) : ℂ :=
  Complex.exp (-((x ⬝ᵥ (T *ᵥ x) : ℝ) : ℂ) / (4 * ħ))

/-- **The purity criterion for quasi-free states** (cited: Manuceau–Verbeure, *Comm. Math. Phys.*
9 (1968) 293, Thm. 2; Petz, *An Invitation to the Algebra of Canonical Commutation Relations*,
1990, §3): in an orthonormal frame with a compatible complex structure, a quasi-free state whose
covariance commutes with `J` is pure exactly when it is the Fock state `T = 1`. -/
def Cited.QuasiFreePurity : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (J T : Matrix n n ℝ) (ħ : ℝ), 0 < ħ →
    J * J = -1 → Jᵀ * J = 1 → Tᵀ = T → Commute T J → QuasiFreeState J T ħ →
      (PureWeylState J ħ (gaussFn T ħ) ↔ T = 1)

/-- The generating functional is the exponential of a polynomial of degree two, with linear term `ℓ` and
covariance `T`: the state is quasi-free. -/
def QuasiFreeForm (ħ : ℝ) (φ : (n → ℝ) → ℂ) (ℓ : n → ℝ) (T : Matrix n n ℝ) : Prop :=
  Tᵀ = T ∧ ∀ x, φ x = Complex.exp (Complex.I * ((ℓ ⬝ᵥ x : ℝ) : ℂ)) * gaussFn T ħ x

open Classical in
/-- The covariance of a state (`1` if the state is not quasi-free). -/
noncomputable def covariance (ħ : ℝ) (φ : (n → ℝ) → ℂ) : Matrix n n ℝ :=
  if h : ∃ ℓ T, QuasiFreeForm ħ φ ℓ T then h.choose_spec.choose else 1

open Classical in
/-- The linear datum of a state (`0` if the state is not quasi-free). -/
noncomputable def linearDatum (ħ : ℝ) (φ : (n → ℝ) → ℂ) : n → ℝ :=
  if h : ∃ ℓ T, QuasiFreeForm ħ φ ℓ T then h.choose else 0

open Classical in
/-- The two presentations of the state of the block, both with the recorded data `(𝒵, Ω, R(t), J, ħ)` of the
block and nothing else: the represented state, and the state that these data generate. They have one
description. The quantities are the two contents that an alternative to the Fock vacuum carries: truncated
correlations, in the case that is not quasi-free, and occupation numbers `N = (T − 1)/2`. The generated
state has neither. -/
noncomputable def stateWorld (Bearer : Type) (ħ : ℝ) (φ : (n → ℝ) → ℂ) (e : n ≃ Fin (Fintype.card n)) :
    QEG.PaperI.World where
  B := Bearer
  ι := Option (Fin (Fintype.card n) × Fin (Fintype.card n))
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O
    | none, represented => if represented ∧ ¬ ∃ ℓ T, QuasiFreeForm ħ φ ℓ T then 1 else 0
    | some i, represented =>
      if represented then ((1 / 2 : ℝ) • (covariance ħ φ - 1)) (e.symm i.1) (e.symm i.2) else 0

/-- **Exclusion of additional state data.** Truncated correlations and an occupation `N ≠ 0` are differences
in the state that the recorded data do not contain, and the substrate records no difference that no change
has generated. -/
theorem no_additional_data {Bearer : Type} {ħ : ℝ} {φ : (n → ℝ) → ℂ} {e : n ≃ Fin (Fintype.card n)}
    (h : (stateWorld Bearer ħ φ e).SingleSubstrate) :
    (∃ ℓ T, QuasiFreeForm ħ φ ℓ T) ∧ (1 / 2 : ℝ) • (covariance ħ φ - 1) = 0 := by
  classical
  constructor
  · by_contra hno
    have := QEG.PaperI.World.no_uncaused_difference h none (x := true) (y := false) rfl
    simp [stateWorld, hno] at this
  · ext i j
    have := QEG.PaperI.World.no_uncaused_difference h (some (e i, e j)) (x := true) (y := false) rfl
    simp only [stateWorld, if_true, Equiv.symm_apply_apply] at this
    simpa using this

/-- **The represented state of the primitive field block.** The modes in the energy frame
(`R(t) = exp(tB)`, `B` skew and invertible); the state is given by its generating functional
`φ(x) = ω(W(x))`.
* `inv`: the state is a recorded datum of the block, and by the reflexive clause the returns, which act on
  the Weyl elements by `R(t)`, return it;
* `state`: it is a state of the Weyl relations of the block;
* `single`: the postulate for the contents of the state (`stateWorld`). -/
structure FieldState (M : QEG.PaperI.CarrierModel) (B : Matrix n n ℝ) (ħ : ℝ) where
  φ : (n → ℝ) → ℂ
  inv : ∀ (t : ℝ) x, φ (NormedSpace.exp (t • B) *ᵥ x) = φ x
  state : WeylState (B * (CFC.sqrt (Bᵀ * B))⁻¹) ħ φ
  single : (stateWorld M.Bearer ħ φ (Fintype.equivFin n)).SingleSubstrate

namespace FieldState

variable {M : QEG.PaperI.CarrierModel} {B : Matrix n n ℝ} {ħ : ℝ} (ω : FieldState M B ħ)

/-- The covariance of the represented state. -/
noncomputable def T : Matrix n n ℝ := covariance ħ ω.φ

/-- The linear datum of the represented state. -/
noncomputable def ℓ : n → ℝ := linearDatum ħ ω.φ

/-- **The represented state is quasi-free**: it carries no truncated correlations. -/
theorem quasiFree : QuasiFreeForm ħ ω.φ ω.ℓ ω.T := by
  classical
  have h := (no_additional_data ω.single).1
  have h2 := h.choose_spec.choose_spec
  simpa only [T, ℓ, covariance, linearDatum, dif_pos h] using h2

theorem T_symm : ω.Tᵀ = ω.T := ω.quasiFree.1

theorem norm_φ (x : n → ℝ) : ‖ω.φ x‖ = Real.exp (-(x ⬝ᵥ (ω.T *ᵥ x)) / (4 * ħ)) := by
  rw [ω.quasiFree.2 x, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, gaussFn,
    Complex.norm_exp]
  congr 1
  rw [show (-((x ⬝ᵥ (ω.T *ᵥ x) : ℝ) : ℂ) / (4 * ħ)) = ((-(x ⬝ᵥ (ω.T *ᵥ x)) / (4 * ħ) : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re]

theorem quad_inv (hħ : 0 < ħ) (t : ℝ) (x : n → ℝ) :
    (NormedSpace.exp (t • B) *ᵥ x) ⬝ᵥ (ω.T *ᵥ (NormedSpace.exp (t • B) *ᵥ x)) = x ⬝ᵥ (ω.T *ᵥ x) := by
  have h := congrArg norm (ω.inv t x)
  rw [norm_φ, norm_φ, Real.exp_eq_exp, div_left_inj' (by positivity)] at h
  exact neg_injective h

theorem symm_zero {S : Matrix n n ℝ} (hS : Sᵀ = S) (h : ∀ x : n → ℝ, x ⬝ᵥ (S *ᵥ x) = 0) : S = 0 := by
  ext i j
  have hb : ∀ a b, Pi.single a (1 : ℝ) ⬝ᵥ (S *ᵥ Pi.single b 1) = S a b := fun a b => by simp
  have hs : S j i = S i j := congrFun (congrFun hS i) j
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h, h, hb, hb, hs] at h1
  simp only [Matrix.zero_apply]; linarith

/-- **Return invariance gives `R(t)ᵀ T R(t) = T`.** -/
theorem T_inv (hħ : 0 < ħ) (t : ℝ) :
    (NormedSpace.exp (t • B))ᵀ * ω.T * NormedSpace.exp (t • B) = ω.T := by
  refine sub_eq_zero.mp (symm_zero ?_ fun x => ?_)
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, ω.T_symm, Matrix.mul_assoc]
  · rw [sub_mulVec, dotProduct_sub, sub_eq_zero, ← ω.quad_inv hħ t x, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **Return invariance of the linear datum**: `ℓ ∘ (R(t) − 1) = 0`. -/
theorem ℓ_inv (hħ : 0 < ħ) (t : ℝ) : (NormedSpace.exp (t • B))ᵀ *ᵥ ω.ℓ = ω.ℓ := by
  have hexp : ∀ x : n → ℝ, Complex.exp (Complex.I *
      (((NormedSpace.exp (t • B))ᵀ *ᵥ ω.ℓ - ω.ℓ) ⬝ᵥ x : ℝ)) = 1 := by
    intro x
    have h := ω.inv t x
    rw [ω.quasiFree.2, ω.quasiFree.2, gaussFn, gaussFn, ω.quad_inv hħ t x] at h
    have h1 := mul_right_cancel₀ (Complex.exp_ne_zero _) h
    have h2 : ω.ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x) = ((NormedSpace.exp (t • B))ᵀ *ᵥ ω.ℓ) ⬝ᵥ x := by
      rw [dotProduct_mulVec, mulVec_transpose]
    rw [h2] at h1
    rw [sub_dotProduct, Complex.ofReal_sub, mul_sub, Complex.exp_sub, h1,
      div_self (Complex.exp_ne_zero _)]
  refine sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_)
  set m := (NormedSpace.exp (t • B))ᵀ *ᵥ ω.ℓ - ω.ℓ with hm
  by_contra hd
  have h := hexp ((Real.pi / (m ⬝ᵥ m)) • m)
  rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hd, mul_comm, Complex.exp_pi_mul_I] at h
  norm_num at h

/-- **A linear term vanishes**: `ℓ ∘ (R(t) − 1) = 0` forces `ℓ ∘ B = 0`, and `ker B = 0`. -/
theorem ℓ_eq_zero (hu : IsUnit B) (hħ : 0 < ħ) : ω.ℓ = 0 := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) (NormedSpace.exp ((0 : ℝ) • B) * B)
      0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0
  have hdT : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ *ᵥ ω.ℓ)
      ((NormedSpace.exp ((0 : ℝ) • B) * B)ᵀ *ᵥ ω.ℓ) 0 := by
    let L : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) :=
      { toFun := fun M => Mᵀ *ᵥ ω.ℓ
        map_add' := fun a b => by simp [transpose_add, add_mulVec]
        map_smul' := fun c a => by simp [transpose_smul, smul_mulVec] }
    have := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) hd
    exact this
  have hconst : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ *ᵥ ω.ℓ) 0 0 := by
    have : (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ *ᵥ ω.ℓ) = fun _ => ω.ℓ := funext (ω.ℓ_inv hħ)
    rw [this]; exact hasDerivAt_const _ _
  have h0 := hdT.unique hconst
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h0
  have hBt : IsUnit Bᵀ := (isUnit_transpose B).mpr hu
  have := (Matrix.mulVec_injective_iff_isUnit.mpr hBt) (h0.trans (Matrix.mulVec_zero _).symm)
  exact this

/-- **The represented field state is the Fock vacuum** (Proposition «The represented field state
is the Fock vacuum»): the linear term vanishes, the covariance commutes with `J` by return
invariance, the state is quasi-free with `T = 1 + 2N`, `N ≥ 0`, and the occupation vanishes by the
postulate (`no_additional_data`). -/
theorem is_vacuum (hQF : Cited.QuasiFreeCriterion) (hB : Bᵀ = -B) (hu : IsUnit B) (hħ : 0 < ħ) :
    ω.ℓ = 0 ∧ (∃ N : Matrix n n ℝ, ω.T = 1 + (2 : ℝ) • N ∧ N.PosSemidef ∧ Commute N B) ∧
      ω.T = 1 := by
  have hl := ω.ℓ_eq_zero hu hħ
  have hW : WeylState (B * (CFC.sqrt (Bᵀ * B))⁻¹) ħ (gaussFn ω.T ħ) := by
    have h : ω.φ = gaussFn ω.T ħ := funext fun x => by
      rw [ω.quasiFree.2 x, hl]; simp
    exact h ▸ ω.state
  have hstate : QuasiFreeState (B * (CFC.sqrt (Bᵀ * B))⁻¹) ω.T ħ := by
    intro m x c
    obtain ⟨r, hr, e⟩ := hW.2 m x c
    exact ⟨r, hr, by simpa [gaussFn, mul_assoc] using e⟩
  have hocc := invariant_state_occupation hQF B ω.T hB hu ħ hħ ω.T_symm (ω.T_inv hħ) hstate
  obtain ⟨N, hTN, hN, hc⟩ := hocc
  have h0 : N = 0 := by
    have h1 : (1 / 2 : ℝ) • (ω.T - 1) = 0 := (no_additional_data ω.single).2
    rwa [hTN, add_sub_cancel_left, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h1
  refine ⟨hl, ⟨N, hTN, hN, hc⟩, ?_⟩
  rw [hTN, h0, smul_zero, add_zero]

/-- **The generating functional of the represented state is that of the Fock vacuum.** -/
theorem is_fock (hQF : Cited.QuasiFreeCriterion) (hB : Bᵀ = -B) (hu : IsUnit B) (hħ : 0 < ħ) :
    ω.φ = gaussFn 1 ħ := by
  obtain ⟨hl, -, hT⟩ := ω.is_vacuum hQF hB hu hħ
  funext x
  rw [ω.quasiFree.2 x, hl, hT]; simp

end FieldState

end QEG.PaperI.FieldFock
