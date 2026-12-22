module

public import QEG.PaperI.FieldVacuum
public import QEG.PaperI.StagedClosure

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
(`FieldState.is_vacuum`, with the occupation excluded by the staged reading of the clauses).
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

/-- **The occupation candidates of the field block**: the occupations `N ≥ 0` commuting with the
generator, the quasi-free invariant states `T = 1 + 2N` of the block (`invariant_state_occupation`). -/
abbrev OccCand (B : Matrix n n ℝ) : Type := {N : Matrix n n ℝ // N.PosSemidef ∧ Commute N B}

/-- Relabellings act trivially on occupation candidates (an occupation is a datum of the block's
own modes). -/
instance occCandAction (G : Type*) [Group G] (B : Matrix n n ℝ) : MulAction G (OccCand B) where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The content grading of the state.** The grade counts the independent data of the state: the
vacuum `N = 0`, built from the recorded data `(𝒵, Ω, R(t), J, ħ)` alone, has grade `1`, and an
occupation adds its `rank N` independent occupation numbers, grade `1 + rank N`. The grading, its closed levels and
`freeOver` are definitions of this file. Every positive level
realizes the Weyl relations of the block, so every positive grade is closed. The factor property
holds: a candidate above grade `j` carries occupation numbers beyond the first `j − 1`, freely
specifiable coordinates of the state. -/
noncomputable def occGrading (B : Matrix n n ℝ) : QEG.PaperI.Graded (OccCand B) where
  gr N := 1 + N.1.rank
  closed j := 1 ≤ j
  freeOver N j := j < 1 + N.1.rank
  factor _ _ _ hjk _ hN := hN ▸ hjk

theorem rank_eq_zero {N : Matrix n n ℝ} (h : N.rank = 0) : N = 0 := by
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  have : Matrix.toLin' N = 0 := h
  exact Matrix.toLin'.injective (by rw [this, map_zero])

/-- **The state as the realization of the represented-state operation on the stages of the
carrier**: the operation is read on the stages with the content grading, and the occupations of
the state are realized at a stage `stg ≥ 1`. -/
structure StagedOccupation (C : QEG.PaperI.Carrier) (B : Matrix n n ℝ) where
  stg : ℕ
  stg_pos : 1 ≤ stg
  op : QEG.PaperI.StagedOperation C (OccCand B)
  op_gr : op.Gr = occGrading B

/-- **The occupation of the state vanishes**, from the staged reading of the clauses. By Theorem «Minimal physical closure»,
part (ii), on the stages (`StagedOperation.primitiveUnmarked_of_realized`): the first closed grade
is `1`, so a realized occupation is at grade `1`, the vacuum. -/
theorem StagedOccupation.occ_zero {C : QEG.PaperI.Carrier} {B : Matrix n n ℝ}
    (S : StagedOccupation C B) {N : OccCand B} (hN : S.op.realizedAt S.stg N) : N.1 = 0 := by
  classical
  have hne : ∃ j, 0 < j ∧ S.op.Gr.closed j := ⟨1, one_pos, by rw [S.op_gr]; exact le_rfl⟩
  have h1 : Nat.find hne = 1 := by
    apply le_antisymm
    · exact Nat.find_min' hne ⟨one_pos, by rw [S.op_gr]; exact le_rfl⟩
    · exact (Nat.find_spec hne).1
  have hgr := S.op.first_closed hne (h1 ▸ S.stg_pos) hN
  rw [h1, S.op_gr] at hgr
  simp only [occGrading] at hgr
  exact rank_eq_zero (by omega)

/-- **The represented state of the primitive field block.** The modes in the energy frame
(`R(t) = exp(tB)`, `B` skew and invertible). The state is a recorded datum of the block:
* its generating functional is the exponential of a polynomial of degree at most two,
  `ω(W(x)) = exp(i ℓ·x − xᵀTx/4ħ)` (quasi-free form: clause (f), no truncated correlations recorded);
* reflexive clause: the returns of both orientations return the state, so the linear datum and the
  covariance are invariant under `R(t)`;
* it is a state of the Weyl relations of the block;
* the state is the realization of the represented-state operation on the stages of the carrier
  (`StagedOccupation`): each of its occupations is realized at the stage of the block. This field reads
  clauses (b) and (d) on the state and carries the content `N = 0` (`StagedOccupation.occ_zero`). -/
structure FieldState (C : QEG.PaperI.Carrier) (B : Matrix n n ℝ) (ħ : ℝ) where
  ℓ : n → ℝ
  T : Matrix n n ℝ
  T_symm : Tᵀ = T
  ℓ_inv : ∀ t : ℝ, (NormedSpace.exp (t • B))ᵀ *ᵥ ℓ = ℓ
  T_inv : ∀ t : ℝ, (NormedSpace.exp (t • B))ᵀ * T * NormedSpace.exp (t • B) = T
  state : WeylState (B * (CFC.sqrt (Bᵀ * B))⁻¹) ħ
    (fun x => Complex.exp (Complex.I * ((ℓ ⬝ᵥ x : ℝ) : ℂ)) * gaussFn T ħ x)
  staged : StagedOccupation C B
  occ_realized : ∀ (N : Matrix n n ℝ) (hN : N.PosSemidef) (hc : Commute N B),
    T = 1 + (2 : ℝ) • N → staged.op.realizedAt staged.stg ⟨N, hN, hc⟩

namespace FieldState

variable {C : QEG.PaperI.Carrier} {B : Matrix n n ℝ} {ħ : ℝ} (ω : FieldState C B ħ)

/-- **A linear term vanishes**: `ℓ ∘ (R(t) − 1) = 0` forces `ℓ ∘ B = 0`, and `ker B = 0`. -/
theorem ℓ_eq_zero (hu : IsUnit B) : ω.ℓ = 0 := by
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
    have : (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ *ᵥ ω.ℓ) = fun _ => ω.ℓ := funext ω.ℓ_inv
    rw [this]; exact hasDerivAt_const _ _
  have h0 := hdT.unique hconst
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h0
  have hBt : IsUnit Bᵀ := (isUnit_transpose B).mpr hu
  have := (Matrix.mulVec_injective_iff_isUnit.mpr hBt) (h0.trans (Matrix.mulVec_zero _).symm)
  exact this

/-- **The represented field state is the Fock vacuum** (Proposition «The represented field state
is the Fock vacuum»): the linear term vanishes, the covariance commutes with `J` by return
invariance, the state is quasi-free with `T = 1 + 2N`, `N ≥ 0`, and the occupation vanishes by
minimal closure on the stages. -/
theorem is_vacuum (hQF : Cited.QuasiFreeCriterion) (hB : Bᵀ = -B) (hu : IsUnit B) (hħ : 0 < ħ) :
    ω.ℓ = 0 ∧ (∃ N : Matrix n n ℝ, ω.T = 1 + (2 : ℝ) • N ∧ N.PosSemidef ∧ Commute N B) ∧
      ω.T = 1 := by
  have hl := ω.ℓ_eq_zero hu
  have hW : WeylState (B * (CFC.sqrt (Bᵀ * B))⁻¹) ħ (gaussFn ω.T ħ) := by
    have := ω.state
    simp only [hl, zero_dotProduct, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul] at this
    exact this
  have hstate : QuasiFreeState (B * (CFC.sqrt (Bᵀ * B))⁻¹) ω.T ħ := by
    intro m x c
    obtain ⟨r, hr, e⟩ := hW.2 m x c
    exact ⟨r, hr, by simpa [gaussFn, mul_assoc] using e⟩
  have hocc := invariant_state_occupation hQF B ω.T hB hu ħ hħ ω.T_symm ω.T_inv hstate
  obtain ⟨N, hTN, hN, hc⟩ := hocc
  have h0 := ω.staged.occ_zero (ω.occ_realized N hN hc hTN)
  refine ⟨hl, ⟨N, hTN, hN, hc⟩, ?_⟩
  rw [hTN, show N = 0 from h0, smul_zero, add_zero]

end FieldState

end QEG.PaperI.FieldFock
