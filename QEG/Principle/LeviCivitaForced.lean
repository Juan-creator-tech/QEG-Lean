module

public import QEG.Principle.SelectedInstances
public import QEG.NaturalityExists

/-!
# Paper I: the Levi-Civita connection is forced at the stages of a single substrate

A chart presentation at a point records no chart. Its relabellings are the second-order
changes of chart `x = A y + ½ B(y, y)`, which form a group under composition, `ChartJet ι`.
They act on 1-jets of nondegenerate metrics, on connection coefficients by the affine law, and
on first-order connection rules by conjugation. The chart substrate `chartSubstrate` records
nothing, its reversal is the point reflection and its dilations are the scalar charts, so every
stage carries the whole group: a physical rule is a natural one, and the Levi-Civita rule is the
only one (`levi_civita_forced_substrate`).
-/

@[expose] public section



namespace QEG.Principle

open QEG.Naturality Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The group of second-order chart changes -/

/-- A second-order change of chart at a point, `x = A y + ½ B(y, y)`, with `B σ` the symmetric
matrix of the quadratic part of the `σ`-th coordinate. -/
@[ext] structure ChartJet (ι : Type*) [Fintype ι] [DecidableEq ι] where
  A : (Matrix ι ι ℝ)ˣ
  B : ι → Matrix ι ι ℝ
  symm : ∀ σ, (B σ)ᵀ = B σ

namespace ChartJet

/-- Quadratic part of the composite `φ ∘ ψ`. -/
def mulB (φ ψ : ChartJet ι) (σ : ι) : Matrix ι ι ℝ :=
  ∑ τ, (φ.A : Matrix ι ι ℝ) σ τ • ψ.B τ + (ψ.A : Matrix ι ι ℝ)ᵀ * φ.B σ * ψ.A

theorem mulB_symm (φ ψ : ChartJet ι) (σ : ι) : (mulB φ ψ σ)ᵀ = mulB φ ψ σ := by
  simp only [mulB, transpose_add, transpose_sum, transpose_smul, transpose_mul,
    transpose_transpose, ψ.symm, φ.symm, Matrix.mul_assoc]

/-- Quadratic part of the inverse chart. -/
def invB (φ : ChartJet ι) (σ : ι) : Matrix ι ι ℝ :=
  -∑ τ, ((φ.A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) σ τ •
    (((φ.A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)ᵀ * φ.B τ *
      ((φ.A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))

theorem invB_symm (φ : ChartJet ι) (σ : ι) : (invB φ σ)ᵀ = invB φ σ := by
  simp only [invB, transpose_neg, transpose_sum, transpose_smul, transpose_mul,
    transpose_transpose, φ.symm, Matrix.mul_assoc]

instance : Mul (ChartJet ι) := ⟨fun φ ψ => ⟨φ.A * ψ.A, mulB φ ψ, mulB_symm φ ψ⟩⟩
instance : One (ChartJet ι) := ⟨⟨1, 0, fun _ => by simp⟩⟩
instance : Inv (ChartJet ι) := ⟨fun φ => ⟨φ.A⁻¹, invB φ, invB_symm φ⟩⟩

@[simp] theorem mul_A (φ ψ : ChartJet ι) : (φ * ψ).A = φ.A * ψ.A := rfl
@[simp] theorem mul_B (φ ψ : ChartJet ι) : (φ * ψ).B = mulB φ ψ := rfl
@[simp] theorem one_A : (1 : ChartJet ι).A = 1 := rfl
@[simp] theorem one_B : (1 : ChartJet ι).B = 0 := rfl
@[simp] theorem inv_A (φ : ChartJet ι) : φ⁻¹.A = φ.A⁻¹ := rfl
@[simp] theorem inv_B (φ : ChartJet ι) : φ⁻¹.B = invB φ := rfl

omit [DecidableEq ι] in
theorem sum_mul_smul (P Q : Matrix ι ι ℝ) (X : ι → Matrix ι ι ℝ) (σ : ι) :
    ∑ τ, (P * Q) σ τ • X τ = ∑ υ, P σ υ • ∑ τ, Q υ τ • X τ := by
  calc ∑ τ, (P * Q) σ τ • X τ = ∑ τ, ∑ υ, (P σ υ * Q υ τ) • X τ := by
        simp only [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ υ, ∑ τ, (P σ υ * Q υ τ) • X τ := Finset.sum_comm
    _ = _ := by simp only [Finset.smul_sum, smul_smul]

theorem mul_assoc' (φ ψ χ : ChartJet ι) : φ * ψ * χ = φ * (ψ * χ) := by
  ext1
  · simp [_root_.mul_assoc]
  · funext σ
    simp only [mul_B, mul_A, mulB, Units.val_mul, sum_mul_smul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_add, Finset.smul_sum, Finset.sum_add_distrib, transpose_mul,
      Matrix.mul_assoc]
    abel

theorem one_mul' (φ : ChartJet ι) : 1 * φ = φ := by
  ext1
  · simp
  · funext σ
    simp [mulB, Matrix.one_apply, ite_smul]

theorem inv_mul_cancel' (φ : ChartJet ι) : φ⁻¹ * φ = 1 := by
  ext1
  · simp
  · funext σ
    have h1 : (φ.A : Matrix ι ι ℝ)ᵀ * ((φ.A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← transpose_mul, Units.inv_mul, transpose_one]
    have h2 : ((φ.A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) * φ.A = 1 := Units.inv_mul _
    simp only [mul_B, mulB, inv_A, inv_B, invB, one_B, Pi.zero_apply]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one, add_neg_cancel]

instance : Group (ChartJet ι) := Group.ofLeftAxioms mul_assoc' one_mul' inv_mul_cancel'

end ChartJet

/-! ## Matrix form of the transformation laws -/

/-- The slice `d, k ↦ B d k c` of a quadratic part. -/
def slice (B : ι → ι → ι → ℝ) (c : ι) : Matrix ι ι ℝ := of fun d k => B d k c

omit [DecidableEq ι] in
theorem transformJet_dg_matrix (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ) (J : Jet ι) (c : ι) :
    of ((transformJet A B J).dg c) = ∑ p, A p c • (Aᵀ * of (J.dg p) * A) +
      (slice B c)ᵀ * J.g * A + Aᵀ * J.g * slice B c := by
  ext k a
  simp only [transformJet, slice, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  rw [add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1 <;> rw [Finset.sum_comm] <;>
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transformConn_matrix (A : Matrix ι ι ℝ) (B Γ : ι → ι → ι → ℝ) (ρ : ι) :
    of (transformConn A B Γ ρ) = ∑ σ, A⁻¹ ρ σ • (Aᵀ * of (Γ σ) * A + of (B σ)) := by
  ext μ ν
  simp only [transformConn, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace ChartJet

/-- The 1-jet of the metric in the new chart. -/
noncomputable def pullJet (φ : ChartJet ι) (J : Jet ι) : Jet ι :=
  transformJet φ.A (fun d k c => φ.B d k c) J

/-- The connection coefficients in the new chart (the affine law). -/
noncomputable def pullConn (φ : ChartJet ι) (Γ : ι → ι → ι → ℝ) : ι → ι → ι → ℝ :=
  transformConn φ.A (fun σ μ ν => φ.B σ μ ν) Γ

omit [DecidableEq ι] in
theorem sum_mul_smul' (P Q : Matrix ι ι ℝ) (X : ι → Matrix ι ι ℝ) (c : ι) :
    ∑ p, (P * Q) p c • X p = ∑ υ, Q υ c • ∑ p, P p υ • X p := by
  calc ∑ p, (P * Q) p c • X p = ∑ p, ∑ υ, (P p υ * Q υ c) • X p := by
        simp only [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ υ, ∑ p, (P p υ * Q υ c) • X p := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun υ _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, mul_comm]

theorem slice_mul (φ ψ : ChartJet ι) (c : ι) :
    slice (fun d k c => (φ * ψ).B d k c) c =
      (φ.A : Matrix ι ι ℝ) * slice (fun d k c => ψ.B d k c) c +
        ∑ β, (ψ.A : Matrix ι ι ℝ) β c • (slice (fun d k c => φ.B d k c) β * ψ.A) := by
  ext d k
  simp only [slice, mul_B, mulB, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pullJet_g (φ : ChartJet ι) (J : Jet ι) :
    (pullJet φ J).g = (φ.A : Matrix ι ι ℝ)ᵀ * J.g * φ.A := rfl

theorem pullJet_dg_matrix (φ : ChartJet ι) (J : Jet ι) (c : ι) :
    of ((pullJet φ J).dg c) = ∑ p, (φ.A : Matrix ι ι ℝ) p c •
      ((φ.A : Matrix ι ι ℝ)ᵀ * of (J.dg p) * φ.A) +
      (slice (fun d k c => φ.B d k c) c)ᵀ * J.g * φ.A +
        (φ.A : Matrix ι ι ℝ)ᵀ * J.g * slice (fun d k c => φ.B d k c) c :=
  transformJet_dg_matrix _ _ _ c

theorem pullJet_mul (φ ψ : ChartJet ι) (J : Jet ι) :
    pullJet (φ * ψ) J = pullJet ψ (pullJet φ J) := by
  have hg : (pullJet (φ * ψ) J).g = (pullJet ψ (pullJet φ J)).g := by
    simp only [pullJet_g, mul_A, Units.val_mul, transpose_mul, Matrix.mul_assoc]
  have hdg : ∀ c, of ((pullJet (φ * ψ) J).dg c) = of ((pullJet ψ (pullJet φ J)).dg c) := by
    intro c
    simp only [pullJet_dg_matrix, pullJet_g, slice_mul, mul_A, Units.val_mul, sum_mul_smul']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_add, Finset.smul_sum, Finset.sum_add_distrib, transpose_mul,
      transpose_add, transpose_sum, transpose_smul, Matrix.mul_assoc]
    abel
  cases h1 : pullJet (φ * ψ) J
  cases h2 : pullJet ψ (pullJet φ J)
  rw [h1, h2] at hg hdg
  simp only at hg
  congr 1
  funext c k a
  exact congrFun (congrFun (hdg c) k) a


theorem pullConn_matrix (φ : ChartJet ι) (Γ : ι → ι → ι → ℝ) (ρ : ι) :
    of (pullConn φ Γ ρ) = ∑ σ, ((φ.A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) ρ σ •
      ((φ.A : Matrix ι ι ℝ)ᵀ * of (Γ σ) * φ.A + φ.B σ) := by
  rw [pullConn, transformConn_matrix, Matrix.coe_units_inv]
  rfl

theorem inv_smul_sum (φ : ChartJet ι) (X : ι → Matrix ι ι ℝ) (υ : ι) :
    ∑ σ, ((φ.A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) υ σ • ∑ τ, (φ.A : Matrix ι ι ℝ) σ τ • X τ =
      X υ := by
  rw [← sum_mul_smul, Units.inv_mul]
  simp [Matrix.one_apply, ite_smul]

theorem pullConn_mul (φ ψ : ChartJet ι) (Γ : ι → ι → ι → ℝ) :
    pullConn (φ * ψ) Γ = pullConn ψ (pullConn φ Γ) := by
  funext ρ
  have h : of (pullConn (φ * ψ) Γ ρ) = of (pullConn ψ (pullConn φ Γ) ρ) := by
    simp only [pullConn_matrix]
    simp only [mul_A, mul_B, mulB, _root_.mul_inv_rev, Units.val_mul, sum_mul_smul]
    simp only [smul_add, Finset.sum_add_distrib]
    simp only [inv_smul_sum]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_add, Finset.smul_sum, Finset.sum_add_distrib, transpose_mul,
      Matrix.mul_assoc]
    abel
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem jet_ext {J K : Jet ι} (hg : J.g = K.g) (hdg : ∀ c, of (J.dg c) = of (K.dg c)) :
    J = K := by
  cases J; cases K
  simp only at hg hdg
  congr 1
  funext c k a
  exact congrFun (congrFun (hdg c) k) a

theorem pullJet_one (J : Jet ι) : pullJet 1 J = J := by
  refine jet_ext (by simp [pullJet_g]) fun c => ?_
  rw [pullJet_dg_matrix]
  have h0 : slice (fun _ _ _ => (0 : ℝ)) c = 0 := by ext; simp [slice]
  simp [h0, Matrix.one_apply, ite_smul]

theorem pullConn_one (Γ : ι → ι → ι → ℝ) : pullConn 1 Γ = Γ := by
  funext ρ
  have h : of (pullConn 1 Γ ρ) = of (Γ ρ) := by
    rw [pullConn_matrix]
    simp [Matrix.one_apply, ite_smul]
  exact h

theorem det_ne_zero (φ : ChartJet ι) : (φ.A : Matrix ι ι ℝ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp φ.A.isUnit).ne_zero

theorem B_symm (φ : ChartJet ι) (σ μ ν : ι) : φ.B σ μ ν = φ.B σ ν μ := by
  have := congrFun (congrFun (φ.symm σ) ν) μ
  simpa [Matrix.transpose_apply] using this

theorem pullJet_admissible (φ : ChartJet ι) {J : Jet ι} (hJ : J.Admissible) :
    (pullJet φ J).Admissible := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pullJet_g, transpose_mul, hJ.1, Matrix.mul_assoc]
  · simp only [pullJet_g, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero φ.det_ne_zero hJ.2.1) φ.det_ne_zero
  · intro k a b
    have hD : ∀ p, (of (J.dg p))ᵀ = of (J.dg p) := fun p => by
      ext x y; simp [Matrix.transpose_apply, hJ.2.2 p y x]
    have h : (of ((pullJet φ J).dg k))ᵀ = of ((pullJet φ J).dg k) := by
      rw [pullJet_dg_matrix]
      simp only [transpose_add, transpose_sum, transpose_smul, transpose_mul, transpose_transpose,
        hD, hJ.1, Matrix.mul_assoc]
      abel
    have := congrFun (congrFun h b) a
    simpa [Matrix.transpose_apply] using this

end ChartJet

open ChartJet

/-! ## The actions on jets, connection coefficients and connection rules -/

/-- 1-jets of nondegenerate metrics. -/
abbrev AJet (ι : Type*) [Fintype ι] [DecidableEq ι] := {J : Jet ι // J.Admissible}

noncomputable instance : MulAction (ChartJet ι) (AJet ι) where
  smul g J := ⟨pullJet g⁻¹ J.val, pullJet_admissible _ J.property⟩
  one_smul J := Subtype.ext (by
    change pullJet (1 : ChartJet ι)⁻¹ J.val = J.val
    rw [inv_one, pullJet_one])
  mul_smul g h J := Subtype.ext (by
    change pullJet (g * h)⁻¹ J.val = pullJet g⁻¹ (pullJet h⁻¹ J.val)
    rw [_root_.mul_inv_rev, pullJet_mul])

theorem ajet_smul_val (g : ChartJet ι) (J : AJet ι) : (g • J).val = pullJet g⁻¹ J.val := rfl

/-- Connection coefficients at the point. -/
@[ext] structure ConnCoeffs (ι : Type*) where
  Γ : ι → ι → ι → ℝ

noncomputable instance : MulAction (ChartJet ι) (ConnCoeffs ι) where
  smul g x := ⟨pullConn g⁻¹ x.Γ⟩
  one_smul x := ConnCoeffs.ext (by
    change pullConn (1 : ChartJet ι)⁻¹ x.Γ = x.Γ
    rw [inv_one, pullConn_one])
  mul_smul g h x := ConnCoeffs.ext (by
    change pullConn (g * h)⁻¹ x.Γ = pullConn g⁻¹ (pullConn h⁻¹ x.Γ)
    rw [_root_.mul_inv_rev, pullConn_mul])

theorem conn_smul_Γ (g : ChartJet ι) (x : ConnCoeffs ι) : (g • x).Γ = pullConn g⁻¹ x.Γ := rfl

/-- A first-order connection rule: connection coefficients from the 1-jet of the metric. -/
@[ext] structure ConnRule (ι : Type*) [Fintype ι] [DecidableEq ι] where
  C : AJet ι → ConnCoeffs ι

noncomputable instance : MulAction (ChartJet ι) (ConnRule ι) where
  smul g R := ⟨fun J => g • R.C (g⁻¹ • J)⟩
  one_smul R := ConnRule.ext (funext fun J => by
    change (1 : ChartJet ι) • R.C ((1 : ChartJet ι)⁻¹ • J) = R.C J
    rw [inv_one, one_smul, one_smul])
  mul_smul g h R := ConnRule.ext (funext fun J => by
    change (g * h) • R.C ((g * h)⁻¹ • J) = g • (h • R.C (h⁻¹ • (g⁻¹ • J)))
    rw [_root_.mul_inv_rev, mul_smul, mul_smul])

theorem rule_smul_C (g : ChartJet ι) (R : ConnRule ι) (J : AJet ι) :
    (g • R).C J = g • R.C (g⁻¹ • J) := rfl

/-- A rule is fixed by every change of chart exactly when it is natural. -/
theorem rule_fixed_iff (R : ConnRule ι) :
    (∀ g : ChartJet ι, g • R = R) ↔ ∀ (g : ChartJet ι) (J : AJet ι), R.C (g • J) = g • R.C J := by
  constructor
  · intro h g J
    have := congrArg (fun R' : ConnRule ι => R'.C (g • J)) (h g)
    simp only [rule_smul_C, inv_smul_smul] at this
    exact this.symm
  · intro h g
    ext1; funext J
    rw [rule_smul_C, h, smul_inv_smul]

/-- The Levi-Civita rule. -/
noncomputable def lcRule : ConnRule ι := ⟨fun J => ⟨leviCivita J.val⟩⟩

theorem lcRule_fixed (g : ChartJet ι) : g • (lcRule : ConnRule ι) = lcRule := by
  refine (rule_fixed_iff lcRule).mpr (fun g J => ?_) g
  apply ConnCoeffs.ext
  change leviCivita (pullJet g⁻¹ J.val) = pullConn g⁻¹ (leviCivita J.val)
  exact leviCivita_natural J.val _ _ J.property (g⁻¹).det_ne_zero (fun σ μ ν => (g⁻¹).B_symm σ μ ν)

/-- **A rule fixed by every change of chart is the Levi-Civita rule.** -/
theorem rule_eq_lc (R : ConnRule ι) (hR : ∀ g : ChartJet ι, g • R = R) : R = lcRule := by
  classical
  have hfix := (rule_fixed_iff R).mp hR
  let C' : Jet ι → ι → ι → ι → ℝ := fun J => if h : J.Admissible then (R.C ⟨J, h⟩).Γ else 0
  have hNat : Natural C' := by
    intro J A B hJ hA hB
    let u : (Matrix ι ι ℝ)ˣ := ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA)).unit
    have hu : (u : Matrix ι ι ℝ) = A := IsUnit.unit_spec _
    let φ : ChartJet ι := ⟨u, fun σ => of (B σ), fun σ => by
      ext μ ν; simp [Matrix.transpose_apply, hB σ ν μ]⟩
    have hT : transformJet A B J = pullJet φ J := by rw [pullJet, hu]; rfl
    have hC : ∀ Γ, transformConn A B Γ = pullConn φ Γ := fun Γ => by rw [pullConn, hu]; rfl
    have hadm := pullJet_admissible φ hJ
    have hJφ : (φ⁻¹ • (⟨J, hJ⟩ : AJet ι)) = ⟨pullJet φ J, hadm⟩ :=
      Subtype.ext (by rw [ajet_smul_val, inv_inv])
    have h := congrArg ConnCoeffs.Γ (hfix φ⁻¹ ⟨J, hJ⟩)
    rw [hJφ, conn_smul_Γ, inv_inv] at h
    rw [hT, hC]
    simp only [C', hadm, hJ, dite_true]
    exact h
  ext1; funext J
  apply ConnCoeffs.ext
  have := natural_eq_levi_civita C' hNat J.val J.property
  change (R.C J).Γ = leviCivita J.val
  simpa [C', J.property] using this

/-! ## The chart substrate -/

/-- Linear changes of chart. -/
def linearChart : (Matrix ι ι ℝ)ˣ →* ChartJet ι where
  toFun A := ⟨A, 0, fun _ => by simp⟩
  map_one' := rfl
  map_mul' A A' := by
    ext1
    · rfl
    · funext σ; simp [mulB]

/-- The chart presentation at a point records no chart; its reversal is the point reflection and
its dilations are the scalar charts. -/
noncomputable def chartSubstrate : SingleSubstrate (ChartJet ι) Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := linearChart (-1)
  reversal_fixes _ := rfl
  dilation := linearChart.comp (Units.map (algebraMap ℚ (Matrix ι ι ℝ) : ℚ →* Matrix ι ι ℝ))
  dilation_fixes _ _ := rfl

theorem chart_stage_top (n : ℕ) : ((chartSubstrate (ι := ι)).stage n).Aut = ⊤ := by
  ext g; simp [SingleSubstrate.mem_stage]

/-- **The Levi-Civita connection is forced at every stage of the chart substrate.** -/
theorem levi_civita_forced_substrate (n : ℕ) :
    Forced ((chartSubstrate (ι := ι)).stage n) (fun _ : ConnRule ι => True) lcRule :=
  ⟨fun g _ => lcRule_fixed g, trivial, fun R hR _ =>
    rule_eq_lc R fun g => hR g (by rw [chart_stage_top]; exact Subgroup.mem_top g)⟩

end QEG.Principle
