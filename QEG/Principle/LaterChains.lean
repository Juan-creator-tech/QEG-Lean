module

public import QEG.Principle.GlobalSubstrate
public import QEG.PaperIV.ChargedFactors
public import QEG.PaperIV.LiteralCarrier
public import QEG.PaperIV.GenerationCensus
public import QEG.PaperIV.NeutralDescendant
public import QEG.PaperIV.EnergyReduction
public import QEG.PaperIV.LogStrain
public import QEG.PaperIV.ThermalChannel
public import QEG.PaperIV.LatticeAndVortex
public import QEG.PaperV.PrincipalHamiltonian
public import QEG.PaperV.MoveStrength

/-!
# Papers IV and V on the one substrate

The identifications of Papers IV and V, and the inputs their derived results consume, read at the
stages of the single substrate `qegSubstrate` of Papers I–III (`GlobalSubstrate`), in its transverse
sector `sRet 3` (rotations of the spatial carrier) and its increment sector `sInc`.

* Forced identifications: `qeg_unit_incidence` (P1, unit weights), `qeg_onsite_weight` (primitive
  on-site potential), `qeg_census` (one-generation census, minimally forced), `qeg_onsite_term` and
  `qeg_unit_quantum` (Paper V).
* Rotation invariance discharged by the stage: `Tens3`, `qeg_rotation_stage`, `qeg_tensor_scalar`,
  `qeg_no_tensorial_occupancy`, `qeg_invariant_projector`.
* The pair grade of the record: `qeg_record_quadratic` (from `qeg_metric`).
* The selector clause: `refinement_of_selector`, `log_chart_of_selector` (Paper I Prop. 3.2(a),(b)
  give the refinement semigroup and the logarithmic chart of Paper IV on any single substrate).
* The symmetric Hessian supplied by the principle: `form_matrix`, `qeg_hessian_matrix`, with the
  consumers `qeg_energy_decay` and `qeg_gauss_projection`.
* `later_papers_master`: the master theorem of Papers IV and V at every stage of the one substrate.
-/

@[expose] public section

open QEG.Readings Matrix

namespace QEG.Principle

/-! ## Tensors of the spatial carrier under rotations -/

/-- A spatial tensor, acted on by rotations through `A ↦ RARᵀ`. -/
@[ext] structure Tens3 where
  A : Matrix (Fin 3) (Fin 3) ℝ

noncomputable instance : MulAction (SO 3) Tens3 where
  smul R T := ⟨(R : Matrix (Fin 3) (Fin 3) ℝ) * T.A * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ⟩
  one_smul T := by ext1; show (1 : Matrix (Fin 3) (Fin 3) ℝ) * T.A * 1ᵀ = T.A; simp
  mul_smul R S T := by
    ext1
    show ((R * S : SO 3) : Matrix (Fin 3) (Fin 3) ℝ) * T.A * ((R * S : SO 3) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      (R : Matrix (Fin 3) (Fin 3) ℝ) * ((S : Matrix (Fin 3) (Fin 3) ℝ) * T.A *
        (S : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
    have h : ((R * S : SO 3) : Matrix (Fin 3) (Fin 3) ℝ) =
        (R : Matrix (Fin 3) (Fin 3) ℝ) * (S : Matrix (Fin 3) (Fin 3) ℝ) := rfl
    rw [h, transpose_mul]; simp only [Matrix.mul_assoc]

theorem tens3_smul_A (R : SO 3) (T : Tens3) :
    (R • T).A = (R : Matrix (Fin 3) (Fin 3) ℝ) * T.A * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := rfl

section Chains

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W]
  {k : ℝ} {ρ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E}
  {Γ : Type} {rev : Equiv.Perm Γ} {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
  [CompleteSpace Hp]

local notation "Q" => qegSubstrate ι W k ρ ψ rev Hp


/-- Every rotation of the spatial carrier is an automorphism of every stage of the one substrate
read in the transverse sector (nothing about directions is recorded). -/
theorem qeg_rotation_stage (n : ℕ) (R : SO 3) : R ∈ (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)).Aut := by
  rw [(sRet ι W k ρ ψ rev Hp 3).stage_eq, transverse_stage_top]; trivial

/-- **Paper IV (P1), unit weights, at the stages of the one substrate.** -/
theorem qeg_unit_incidence (hT : QEG.PaperIV.ChargedFactors.SphereTransitive) (n : ℕ) :
    Forced (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) (QEG.PaperIV.ChargedFactors.UnitCalibrated QEG.PaperIV.ChargedFactors.e3)
      (⟨fun _ => 1⟩ : QEG.PaperIV.ChargedFactors.IncWeight QEG.PaperIV.ChargedFactors.UnitInc) := by
  rw [(sRet ι W k ρ ψ rev Hp 3).stage_eq]
  exact QEG.PaperIV.ChargedFactors.unit_incidence_forced hT n

/-- **Paper IV, the primitive on-site potential, at the stages of the one substrate.** -/
theorem qeg_onsite_weight (D : QEG.PaperIV.LiteralCarrier.TraceData) (n : ℕ) :
    Forced (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) (QEG.PaperIV.LiteralCarrier.OnSiteCompatGen D)
      (QEG.PaperIV.LiteralCarrier.volForm D.c₂) := by
  rw [(sRet ι W k ρ ψ rev Hp 3).stage_eq]
  exact QEG.PaperIV.LiteralCarrier.onsite_weight_forced D n

/-- **Paper IV, the one-generation census, minimally forced at the stages of the one substrate.** -/
theorem qeg_census (wQ wL : ℕ) (hQ : 1 ≤ wQ) (hL : 1 ≤ wL) (n : ℕ) :
    MinimallyForced (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) QEG.PaperIV.GenerationCensus.Admissible
      (QEG.PaperIV.GenerationCensus.rank wQ wL) ⟨1, 1⟩ :=
  QEG.PaperIV.GenerationCensus.census_minimal _ wQ wL hQ hL

/-- **Paper V, the principal on-site term, from the forced on-site potential.** -/
theorem qeg_onsite_term (D : QEG.PaperIV.LiteralCarrier.TraceData) (ρv : ℝ) (hρ : D.c₂ = ρv / 2)
    (n : ℕ) :
    Forced (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) (QEG.PaperIV.LiteralCarrier.OnSiteCompatGen D)
        (QEG.PaperIV.LiteralCarrier.volForm D.c₂) ∧
      ∀ E : QEG.PaperIV.LiteralCarrier.Sym3,
        (QEG.PaperIV.LiteralCarrier.volForm D.c₂).q E = ρv * (1 / 2 * E.1.trace ^ 2) := by
  rw [(sRet ι W k ρ ψ rev Hp 3).stage_eq]
  exact QEG.PaperV.PrincipalHamiltonian.onsite_term D ρv hρ n

/-- **Paper V, unit strength of each quantum**, read through the one substrate. -/
theorem qeg_unit_quantum (hT : QEG.PaperIV.ChargedFactors.SphereTransitive) (n : ℕ)
    (Wt : QEG.PaperIV.ChargedFactors.IncWeight QEG.PaperIV.ChargedFactors.UnitInc)
    (hW : Physical (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) Wt) (hc : QEG.PaperIV.ChargedFactors.UnitCalibrated
      QEG.PaperIV.ChargedFactors.e3 Wt) (u : QEG.PaperIV.ChargedFactors.UnitInc) : Wt.w u = 1 := by
  rw [(qeg_unit_incidence (ι := ι) (W := W) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev) (Hp := Hp)
    hT n).2.2 Wt hW hc]

/-- **A physical spatial tensor is scalar** (Paper IV, no tensorial occupancy): the rotation
invariance is the physicality at the stages of the one substrate. -/
theorem qeg_tensor_scalar (n : ℕ) (T : Tens3) (hT : Physical (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) T) :
    T.A = T.A 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  QEG.PaperIV.EnergyReduction.invariant_scalar T.A fun R hR => by
    have := congrArg Tens3.A (hT ⟨R, hR⟩ (qeg_rotation_stage n ⟨R, hR⟩))
    simpa [tens3_smul_A] using this

/-- **No tensorial occupancy** (Thm. `thm:qegIVfullsourceDoesNotSelectCharged`(ii)) at the stages of
the one substrate: a physical traceless tensor is zero. -/
theorem qeg_no_tensorial_occupancy (n : ℕ) (T : Tens3) (hT : Physical (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) T)
    (htr : T.A.trace = 0) : T.A = 0 :=
  QEG.PaperIV.EnergyReduction.no_tensorial_occupancy T.A (fun R hR => by
    have := congrArg Tens3.A (hT ⟨R, hR⟩ (qeg_rotation_stage n ⟨R, hR⟩))
    simpa [tens3_smul_A] using this) htr

/-- **The invariant projector of the neutral descendant** at the stages of the one substrate. -/
theorem qeg_invariant_projector (n : ℕ) (T : Tens3) (hT : Physical (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) T)
    (hP : T.A * T.A = T.A) : T.A = 0 ∨ T.A = 1 :=
  QEG.PaperIV.NeutralDescendant.invariant_projector T.A hP fun R hR => by
    have := congrArg Tens3.A (hT ⟨R, hR⟩ (qeg_rotation_stage n ⟨R, hR⟩))
    simpa [tens3_smul_A] using this

/-- **The record is of the pair grade** (Paper IV, finite-strain record, homogeneity of degree two):
a physical response of the increments of the one substrate vanishing at zero and of the pair grade
is homogeneous of degree two under every rational refinement. -/
theorem qeg_record_quadratic (n : ℕ) (F : W → ℝ)
    (hF : Physical (stageMap (sInc ι W k ρ ψ rev Hp).proj ((Q).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) (q : ℚ) (v : W) :
    F (q • v) = ((q : ℝ)) ^ 2 * F v := by
  obtain ⟨B, ⟨-, hB⟩, -⟩ := qeg_metric (ι := ι) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev) (Hp := Hp)
    n F hF h0 h3
  rw [hB, hB, map_smul, map_smul, LinearMap.smul_apply, smul_smul, Rat.smul_def]
  push_cast; ring

end Chains

end QEG.Principle

namespace QEG.Principle

/-- **The refinement chart from the selector clause** (Paper I, Prop. 3.2(a),(b) → Paper IV,
Prop. `lem:finitestrainrecord`). On a single substrate, let the refinement step taken at stage `s`
be a physical function of its base point (`InvariantFun`: it reads recorded data only), and let
the base points be congruent (no base point is recorded). Then the step from `G_s` equals the step
from `Ḡ` (selector clause), and the relative operators form a one-parameter semigroup. -/
theorem refinement_of_selector {G R X 𝔸 : Type*} [Group G] [MulAction G R] [MulAction G X]
    [Monoid 𝔸] (U : SingleSubstrate G R) (n : ℕ) (Gt : ℝ → 𝔸ˣ) (Gb : 𝔸ˣ) (h0 : Gt 0 = Gb)
    (base : ℝ → X) (step : X → ℝ → 𝔸ˣ) (hstep : ∀ s t, (Gt s)⁻¹ * Gt (s + t) = step (base s) t)
    (hinv : ∀ t, InvariantFun (U.stage n) (fun x => step x t))
    (hcong : ∀ s, Congruent (U.stage n) (base s) (base 0)) :
    (Gb⁻¹ * Gt 0 : 𝔸ˣ) = 1 ∧ ∀ s t, (Gb⁻¹ * Gt (s + t) : 𝔸ˣ) = (Gb⁻¹ * Gt s) * (Gb⁻¹ * Gt t) := by
  apply QEG.PaperIV.LogStrain.refinement_semigroup Gt Gb h0
  intro s t
  rw [hstep, U.selector n (hinv t) (hcong s), ← hstep 0 t, zero_add, h0]

/-- **The logarithmic chart from the principle**: with the hypotheses of `refinement_of_selector`
in a complete normed algebra and a differentiable line at the base, the relative operator of the
comparison line is `exp(tA)`. -/
theorem log_chart_of_selector {G R X 𝔸 : Type*} [Group G] [MulAction G R] [MulAction G X]
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (U : SingleSubstrate G R) (n : ℕ)
    (Gt : ℝ → 𝔸ˣ) (Gb : 𝔸ˣ) (h0 : Gt 0 = Gb) (base : ℝ → X) (step : X → ℝ → 𝔸ˣ)
    (hstep : ∀ s t, (Gt s)⁻¹ * Gt (s + t) = step (base s) t)
    (hinv : ∀ t, InvariantFun (U.stage n) (fun x => step x t))
    (hcong : ∀ s, Congruent (U.stage n) (base s) (base 0)) {A : 𝔸}
    (hd : HasDerivAt (fun t => ((Gb⁻¹ * Gt t : 𝔸ˣ) : 𝔸)) A 0) (t : ℝ) :
    ((Gb⁻¹ * Gt t : 𝔸ˣ) : 𝔸) = NormedSpace.exp (t • A) := by
  obtain ⟨h1, hadd⟩ := refinement_of_selector U n Gt Gb h0 base step hstep hinv hcong
  refine QEG.PaperIV.LogStrain.semigroup_exp (fun t => ((Gb⁻¹ * Gt t : 𝔸ˣ) : 𝔸)) A ?_ ?_ hd t
  · rw [h1, Units.val_one]
  · intro s t; rw [hadd, Units.val_mul]

end QEG.Principle

namespace QEG.Principle

section HessianBridge

/-- A symmetric `ℚ`-bilinear form on `ℚᵐ` with real values is a real symmetric matrix. -/
theorem form_matrix {m : ℕ} (B : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) →ₗ[ℚ] ℝ)
    (hsym : ∀ u v, B u v = B v u) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, Aᵀ = A ∧
      ∀ v, B v v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ)) := by
  set e : Fin m → (Fin m → ℚ) := fun i => fun j => if i = j then 1 else 0
  refine ⟨Matrix.of fun i j => B (e i) (e j), ?_, fun v => ?_⟩
  · ext i j; simp only [transpose_apply, Matrix.of_apply]; exact hsym _ _
  · have hv : v = ∑ i, v i • e i := pi_eq_sum_univ v
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Rat.smul_def,
      dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℝ} {ρ : Type} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E} {Γ : Type} {rev : Equiv.Perm Γ}
  {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

/-- **The carrier Hessian is a symmetric matrix selected by the principle.** A physical response of
the increments `ℚᵐ` of the one substrate, vanishing at zero and of the pair grade, is the quadratic
form of a real symmetric matrix: this is the symmetric Hessian `Aᵀ = A` on which the reductions,
eliminations and Feshbach steps of Papers IV and V act. -/
theorem qeg_hessian_matrix (m n : ℕ) (F : (Fin m → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (Fin m → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (Fin m → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, Aᵀ = A ∧
      ∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ)) := by
  obtain ⟨B, ⟨hsym, hB⟩, -⟩ := qeg_metric (ι := ι) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev)
    (Hp := Hp) n F hF h0 h3
  obtain ⟨A, hA, hAB⟩ := form_matrix B hsym
  exact ⟨A, hA, fun v => by rw [hB, hAB]⟩

end HessianBridge

end QEG.Principle

namespace QEG.Principle

section HessianConsumers

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℝ} {ρ : Type} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E} {Γ : Type} {rev : Equiv.Perm Γ}
  {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

/-- **Energy decay of the carrier selected by the principle**: the damped finite dynamics generated
by the physical quadratic response of the one substrate dissipates energy at the rate `−γ|v|²`
(Paper IV, Thm. `thm:secondlaw`, with the symmetric Hessian supplied by the principle). -/
theorem qeg_energy_decay (m n : ℕ) (F : (Fin m → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (Fin m → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (Fin m → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) {γ τ D : ℝ} (hτ : τ ≠ 0) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, (∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ))) ∧
      ∀ (θ w : ℝ → Fin m → ℝ) (t : ℝ), HasDerivAt θ (w t) t →
        HasDerivAt w (τ⁻¹ • (-(w t) - D • (A *ᵥ θ t))) t →
        HasDerivAt (fun s => γ / 2 * (τ * (w s ⬝ᵥ w s) + D * (θ s ⬝ᵥ (A *ᵥ θ s))))
          (-γ * (w t ⬝ᵥ w t)) t := by
  obtain ⟨A, hA, hF'⟩ := qeg_hessian_matrix (ι := ι) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev)
    (Hp := Hp) m n F hF h0 h3
  exact ⟨A, hF', fun θ w t hθ hw => QEG.PaperIV.ThermalChannel.energy_decay A hA hτ hθ hw⟩

/-- **The fixed-charge Gauss projection of the carrier selected by the principle** (Paper IV,
Thm. `thm:qegIVR0IntrinsicGauss`, finite realization): the stationary pair of the physical quadratic
response minimizes it at fixed charge. -/
theorem qeg_gauss_projection (m n : ℕ) (F : (Fin m → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (Fin m → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (Fin m → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, (∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ))) ∧
      ∀ {ρs : Fin m → ℝ} {Λ Q : ℝ}, A *ᵥ ρs = (fun _ => Λ) → ∑ i, ρs i = Q →
        ∀ ρ' : Fin m → ℝ, ∑ i, ρ' i = Q →
          1 / 2 * (ρ' ⬝ᵥ (A *ᵥ ρ')) - 1 / 2 * (ρs ⬝ᵥ (A *ᵥ ρs)) =
            1 / 2 * ((ρ' - ρs) ⬝ᵥ (A *ᵥ (ρ' - ρs))) := by
  obtain ⟨A, hA, hF'⟩ := qeg_hessian_matrix (ι := ι) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev)
    (Hp := Hp) m n F hF h0 h3
  exact ⟨A, hF', fun hst hQ ρ' hρ' =>
    QEG.PaperIV.LatticeAndVortex.gauss_projection A hA hst hQ ρ' hρ'⟩

end HessianConsumers

end QEG.Principle

namespace QEG.Principle

section Master

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W]
  {k : ℝ} {ρ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E}
  {Γ : Type} {rev : Equiv.Perm Γ} {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
  [CompleteSpace Hp]

local notation "Q" => qegSubstrate ι W k ρ ψ rev Hp

/-- **The master theorem of Papers IV and V on the one substrate.** At every stage of the single
substrate of Papers I–III, read in its transverse and increment sectors: the unit weights (P1), the
primitive on-site potential, the one-generation census and the principal on-site term are the
candidates the principle leaves; every physical spatial tensor is scalar, a physical traceless one
vanishes and a physical idempotent one is `0` or `1`; and the record is of the pair grade. -/
theorem later_papers_master (hT : QEG.PaperIV.ChargedFactors.SphereTransitive)
    (D : QEG.PaperIV.LiteralCarrier.TraceData) (ρv : ℝ) (hρ : D.c₂ = ρv / 2) (wQ wL : ℕ)
    (hQ : 1 ≤ wQ) (hL : 1 ≤ wL) (n : ℕ) :
    -- Paper IV (P1): unit weights
    Forced (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n))
      (QEG.PaperIV.ChargedFactors.UnitCalibrated QEG.PaperIV.ChargedFactors.e3)
      (⟨fun _ => 1⟩ : QEG.PaperIV.ChargedFactors.IncWeight QEG.PaperIV.ChargedFactors.UnitInc) ∧
    -- Paper IV: the primitive on-site potential
    Forced (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n))
      (QEG.PaperIV.LiteralCarrier.OnSiteCompatGen D) (QEG.PaperIV.LiteralCarrier.volForm D.c₂) ∧
    -- Paper IV: the one-generation census
    MinimallyForced (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n))
      QEG.PaperIV.GenerationCensus.Admissible (QEG.PaperIV.GenerationCensus.rank wQ wL) ⟨1, 1⟩ ∧
    -- Paper V: the principal on-site term
    (∀ E : QEG.PaperIV.LiteralCarrier.Sym3,
      (QEG.PaperIV.LiteralCarrier.volForm D.c₂).q E = ρv * (1 / 2 * E.1.trace ^ 2)) ∧
    -- Paper IV: physical spatial tensors
    (∀ T : Tens3, Physical (stageMap (sRet ι W k ρ ψ rev Hp 3).proj ((Q).stage n)) T →
      T.A = T.A 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ (T.A.trace = 0 → T.A = 0) ∧
        (T.A * T.A = T.A → T.A = 0 ∨ T.A = 1)) ∧
    -- Paper IV: the record is of the pair grade
    (∀ F : W → ℝ, Physical (stageMap (sInc ι W k ρ ψ rev Hp).proj ((Q).stage n)) F → F 0 = 0 →
      (∀ z u v w, thirdDiffQ F z u v w = 0) → ∀ (q : ℚ) (v : W), F (q • v) = (q : ℝ) ^ 2 * F v) :=
  ⟨qeg_unit_incidence hT n, qeg_onsite_weight D n, qeg_census wQ wL hQ hL n,
    (QEG.PaperV.PrincipalHamiltonian.onsite_term D ρv hρ n).2,
    fun T hT' => ⟨qeg_tensor_scalar n T hT', qeg_no_tensorial_occupancy n T hT',
      qeg_invariant_projector n T hT'⟩,
    fun F hF h0 h3 q v => qeg_record_quadratic n F hF h0 h3 q v⟩

end Master

end QEG.Principle
