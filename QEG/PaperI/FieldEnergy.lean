module

public import QEG.PaperI.StaticAction
public import QEG.PaperI.FieldVacuumRed

/-!
# Paper I, Theorem «Field-level one-particle structure», (i): the energy is positive

On smooth compactly supported Cauchy data `(q, v)` of the transverse field `q̈ = c² Δq`, the
Hamiltonian flow has generator `A(q, v) = (v, c² Δq)` and the energy is `E(x) = ½ Ω_red(x, Ax)`.
By `∫ ∇q·∇q' = −∫ q Δq'` (`ibp_grad`), `½ Ω_red(a, Ab) = ½ ∫ (v_a v_b + c² ∇q_a·∇q_b)`
(`energy_eq_omega`): the energy form is symmetric, nonnegative, and vanishes only on zero data
(`energy_pos`). On any linearly independent family of modes its Gram matrix is positive definite
(`energyGram_posDef`), which is the input `E` of the energy frame of `field_vacuum_red`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.Green
open scoped Matrix.Norms.Operator MatrixOrder

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "e" i => EuclideanSpace.single (i : Fin 3) (1 : ℝ)

/-- Smooth regular Cauchy data. -/
def SData : Submodule ℝ ((E3 → ℝ) × (E3 → ℝ)) where
  carrier := {a | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a.1 ∧ HasCompactSupport a.1 ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a.2 ∧ HasCompactSupport a.2}
  add_mem' := by
    rintro a b ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    exact ⟨h1.add k1, h2.add k2, h3.add k3, h4.add k4⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := by
    rintro c a ⟨h1, h2, h3, h4⟩
    exact ⟨contDiff_const.mul h1, h2.smul_left, contDiff_const.mul h3, h4.smul_left⟩

theorem SData_le_CData : SData ≤ CData := fun a ⟨h1, h2, h3, h4⟩ =>
  ⟨h1.continuous, h2, h3.continuous, h4⟩

/-- The energy density integrand. -/
noncomputable def energyDens (c : ℝ) (a b : (E3 → ℝ) × (E3 → ℝ)) (x : E3) : ℝ :=
  a.2 x * b.2 x + c ^ 2 * gradDot a.1 b.1 x

theorem energyDens_integrable (c : ℝ) {a b : (E3 → ℝ) × (E3 → ℝ)} (ha : a ∈ SData)
    (hb : b ∈ SData) : Integrable (energyDens c a b) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha; obtain ⟨b1, b2, b3, b4⟩ := hb
  refine Integrable.add ?_ ?_
  · exact (a3.continuous.mul b3.continuous).integrable_of_hasCompactSupport a4.mul_right
  · refine Integrable.const_mul ?_ _
    refine (gradDot_continuous _ _ (a1.of_le (by simp)) (b1.of_le (by simp))).integrable_of_hasCompactSupport ?_
    unfold gradDot
    refine HasCompactSupport.mono' a2 fun x hx => ?_
    by_contra hxs
    apply hx
    have h0 : fderiv ℝ a.1 x = 0 := by
      have : ∀ᶠ y in nhds x, a.1 y = 0 := by
        filter_upwards [(isClosed_tsupport a.1).isOpen_compl.mem_nhds hxs] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [show fderiv ℝ a.1 x = fderiv ℝ (fun _ : E3 => (0 : ℝ)) x from Filter.EventuallyEq.fderiv_eq this]
      simp
    simp [h0]

/-- **The energy form** `E(a, b) = ½ ∫ (v_a v_b + c² ∇q_a·∇q_b)` on smooth regular Cauchy data. -/
noncomputable def energyB (c : ℝ) (a b : SData) : ℝ := (1 / 2) * ∫ x, energyDens c a.1 b.1 x

theorem energyB_symm (c : ℝ) (a b : SData) : energyB c a b = energyB c b a := by
  unfold energyB energyDens; congr 2; funext x; rw [gradDot_comm]; ring

/-- **`E(a, b) = ½ Ω_red(a, Ab)`** with `A(q, v) = (v, c²Δq)`. -/
theorem energy_eq_omega (c : ℝ) (a b : SData) :
    energyB c a b = (1 / 2) * omegaRed a.1 (b.1.2, fun x => c ^ 2 * lap b.1.1 x) := by
  obtain ⟨a1, a2, a3, a4⟩ := a.2; obtain ⟨b1, b2, b3, b4⟩ := b.2
  unfold energyB energyDens omegaRed
  congr 1
  have hibp := ibp_grad a.1.1 b.1.1 (a1.of_le (by simp)) (b1.of_le (by simp)) b2
  have hi1 : Integrable fun x => a.1.2 x * b.1.2 x :=
    (a3.continuous.mul b3.continuous).integrable_of_hasCompactSupport a4.mul_right
  have hi2 : Integrable (gradDot a.1.1 b.1.1) := by
    have := energyDens_integrable 1 a.2 b.2
    have h := this.sub hi1
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [energyDens]
  have hlap : Continuous (lap b.1.1) := by
    unfold lap
    refine continuous_finsetSum _ fun i _ => ?_
    have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => fderiv ℝ b.1.1 y (e i) :=
      (b1.fderiv_right (by simp)).clm_apply contDiff_const
    exact (this.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi3 : Integrable fun x => a.1.1 x * lap b.1.1 x :=
    (a1.continuous.mul hlap).integrable_of_hasCompactSupport a2.mul_right
  rw [integral_add hi1 (hi2.const_mul _), integral_sub hi1 (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hi3.const_mul (c ^ 2)),
    integral_const_mul, hibp]
  have : ∫ x, c ^ 2 * lap b.1.1 x * a.1.1 x = c ^ 2 * ∫ x, a.1.1 x * lap b.1.1 x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [this]; ring

theorem energyDens_self_nonneg (c : ℝ) (a : (E3 → ℝ) × (E3 → ℝ)) (x : E3) :
    0 ≤ energyDens c a a x := by
  unfold energyDens gradDot
  have : 0 ≤ ∑ i : Fin 3, fderiv ℝ a.1 x (e i) * fderiv ℝ a.1 x (e i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith [mul_self_nonneg (a.2 x), sq_nonneg c]

theorem energyB_self_nonneg (c : ℝ) (a : SData) : 0 ≤ energyB c a a := by
  unfold energyB
  exact mul_nonneg (by norm_num) (integral_nonneg fun x => energyDens_self_nonneg c a.1 x)

/-- **The energy vanishes only on zero data** (`c ≠ 0`). -/
theorem energy_pos (c : ℝ) (hc : c ≠ 0) (a : SData) (h : energyB c a a = 0) : a = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := a.2
  have hint := energyDens_integrable c a.2 a.2
  have hcont : Continuous (energyDens c a.1 a.1) :=
    (a3.continuous.mul a3.continuous).add (continuous_const.mul
      (gradDot_continuous _ _ (a1.of_le (by simp)) (a1.of_le (by simp))))
  have hI : ∫ x, energyDens c a.1 a.1 x = 0 := by
    unfold energyB at h; linarith
  have hz : ∀ x, energyDens c a.1 a.1 x = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => energyDens_self_nonneg c a.1 x) hint).mp hI
    intro x
    exact congrFun (hcont.ae_eq_iff_eq volume continuous_const |>.mp hae) x
  -- both parts vanish
  have hparts : ∀ x, a.1.2 x = 0 ∧ ∀ i : Fin 3, fderiv ℝ a.1.1 x (e i) = 0 := by
    intro x
    have h0 := hz x
    unfold energyDens gradDot at h0
    have hs : ∀ i : Fin 3, 0 ≤ fderiv ℝ a.1.1 x (e i) * fderiv ℝ a.1.1 x (e i) :=
      fun i => mul_self_nonneg _
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hs i
    have hc2 : 0 < c ^ 2 := by positivity
    have hv : a.1.2 x * a.1.2 x = 0 := by nlinarith [mul_self_nonneg (a.1.2 x)]
    have hg : ∑ i : Fin 3, fderiv ℝ a.1.1 x (e i) * fderiv ℝ a.1.1 x (e i) = 0 := by
      nlinarith [mul_self_nonneg (a.1.2 x)]
    refine ⟨mul_self_eq_zero.mp hv, fun i => ?_⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) => hs i).mp hg i
      (Finset.mem_univ _)
    exact mul_self_eq_zero.mp this
  -- the gradient vanishes, so `q` is constant, hence zero (compact support)
  have hD : ∀ x, fderiv ℝ a.1.1 x = 0 := by
    intro x
    ext v
    have hv := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v
    rw [← hv, map_sum]
    simp [(hparts x).2]
  have hconst : ∀ x y, a.1.1 x = a.1.1 y := fun x y =>
    is_const_of_fderiv_eq_zero (a1.differentiable (by simp)) hD x y
  have hq : ∀ x, a.1.1 x = 0 := by
    obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport a.1.1 := by
      by_contra hall
      push Not at hall
      have : IsCompact (Set.univ : Set E3) := a2.isCompact.of_isClosed_subset isClosed_univ
        (fun x _ => hall x)
      exact noncompact_univ E3 this
    intro x
    rw [hconst x z]; exact image_eq_zero_of_notMem_tsupport hz
  apply Subtype.ext
  exact Prod.ext (funext hq) (funext fun x => (hparts x).1)

/-- The energy Gram matrix of a family of modes. -/
noncomputable def energyGram {ι : Type} (c : ℝ) (f : ι → SData) : Matrix ι ι ℝ :=
  Matrix.of fun i j => energyB c (f i) (f j)

theorem energyB_add_left (c : ℝ) (a a' b : SData) :
    energyB c (a + a') b = energyB c a b + energyB c a' b := by
  unfold energyB
  rw [← mul_add, ← integral_add (energyDens_integrable c a.2 b.2) (energyDens_integrable c a'.2 b.2)]
  congr 2; funext x
  have h1 := (a.2.1.differentiable (by simp) x)
  have h2 := (a'.2.1.differentiable (by simp) x)
  simp only [energyDens, gradDot, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [fderiv_add h1 h2]
  simp only [ContinuousLinearMap.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem energyB_smul_left (c : ℝ) (r : ℝ) (a b : SData) :
    energyB c (r • a) b = r * energyB c a b := by
  unfold energyB
  rw [mul_left_comm r, ← integral_const_mul r]
  congr 1
  congr 1; funext x
  have h1 := (a.2.1.differentiable (by simp) x)
  simp only [energyDens, gradDot, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul]
  rw [fderiv_const_smul h1]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The energy form as a bilinear map. -/
noncomputable def energyBL (c : ℝ) : SData →ₗ[ℝ] SData →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (energyB c) (energyB_add_left c) (fun r a b => by rw [energyB_smul_left]; rfl)
    (fun a b b' => by
      rw [energyB_symm, energyB_add_left, energyB_symm c b, energyB_symm c b'])
    (fun r a b => by rw [energyB_symm, energyB_smul_left, energyB_symm]; rfl)

/-- **The energy Gram matrix of a linearly independent family of modes is positive definite.** -/
theorem energyGram_posDef {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (hc : c ≠ 0)
    (f : ι → SData) (hf : LinearIndependent ℝ f) : (energyGram c f).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; simp [energyGram, energyB_symm]
  · have hsum : star x ⬝ᵥ (energyGram c f *ᵥ x) =
        energyBL c (∑ i, x i • f i) (∑ j, x j • f j) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        dotProduct, Matrix.mulVec, energyGram, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [energyBL, LinearMap.mk₂_apply]
      rw [energyB_symm c (f j)]; ring
    rw [hsum]
    set v := ∑ i, x i • f i
    have hv : v ≠ 0 := by
      intro h0
      apply hx
      exact funext fun i => (linearIndependent_iff'.mp hf Finset.univ x (by simpa using h0) i
        (Finset.mem_univ _))
    rcases (energyB_self_nonneg c v).lt_or_eq with h | h
    · exact h
    · exact absurd (energy_pos c hc v h.symm) hv

/-- **Theorem «Field-level one-particle structure» (i) and Proposition «The represented field state
is the Fock vacuum», on the field.** For any linearly independent finite family of smooth modes
(any number of helicity planes), with `Ω` the Gram matrix of `Ω_red` (invertible) and `E` the Gram
matrix of the energy `½ Ω_red(·, A·)`, which is positive definite: in the energy frame `S = √E` the
generator is `B = S Ω⁻¹ S`, `Ω_red` reads `B⁻¹`, `E` reads `1`, and every represented field state
is the Fock vacuum. -/
theorem field_vacuum_energy {ι : Type} [Fintype ι] [DecidableEq ι]
    (hQF : FieldFock.Cited.QuasiFreeCriterion) (hP : FieldFock.Cited.QuasiFreePurity)
    (c : ℝ) (hc : c ≠ 0) (f : ι → SData) (hf : LinearIndependent ℝ f)
    (hΩu : IsUnit (omegaGram fun i => Submodule.inclusion SData_le_CData (f i))) {ħ : ℝ}
    (hħ : 0 < ħ)
    (ω : FieldFock.FieldState (CFC.sqrt (energyGram c f) *
      (omegaGram fun i => Submodule.inclusion SData_le_CData (f i))⁻¹ *
        CFC.sqrt (energyGram c f)) ħ) :
    (energyGram c f).PosDef ∧ ω.ℓ = 0 ∧ ω.T = 1 := by
  have hE := energyGram_posDef c hc f hf
  have h0 : 0 ≤ energyGram c f := hE.posSemidef.nonneg
  have hSS : CFC.sqrt (energyGram c f) * CFC.sqrt (energyGram c f) = energyGram c f :=
    CFC.sqrt_mul_sqrt_self _ h0
  have hsa : IsSelfAdjoint (CFC.sqrt (energyGram c f)) := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hS : (CFC.sqrt (energyGram c f))ᵀ = CFC.sqrt (energyGram c f) := by
    have := hsa.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hSu : IsUnit (CFC.sqrt (energyGram c f)) := (CFC.isUnit_sqrt_iff _ h0).mpr hE.isUnit
  obtain ⟨-, -, hl, hT⟩ := field_vacuum_red hQF hP _ hΩu (energyGram c f) _ hS hSu hSS hħ ω
  exact ⟨hE, hl, hT⟩

/-- **On a family of modes invariant under the flow, the energy Hessian is `Ω A`.** If
`A f_j = Σ_k A_{kj} f_k` (`A(q, v) = (v, c²Δq)`), then `2 E = Ω_red-Gram · A`, so the generator of the
energy frame `Ω⁻¹(2E)` is the matrix of the flow. -/
theorem energyGram_flow {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (f : ι → SData)
    (Am : Matrix ι ι ℝ)
    (hA : ∀ j, (((f j).1.2, fun x => c ^ 2 * lap (f j).1.1 x) : (E3 → ℝ) × (E3 → ℝ)) =
      ∑ k, Am k j • (f k).1) :
    (2 : ℝ) • energyGram c f =
      omegaGram (fun i => Submodule.inclusion SData_le_CData (f i)) * Am := by
  ext i j
  have hmem : (∑ k, Am k j • (f k).1) ∈ CData :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (SData_le_CData (f k).2)
  have h := energy_eq_omega c (f i) (f j)
  rw [hA j] at h
  have hlin : omegaRed (f i).1 (∑ k, Am k j • (f k).1) =
      ∑ k, Am k j * omegaB (Submodule.inclusion SData_le_CData (f i))
        (Submodule.inclusion SData_le_CData (f k)) := by
    have heq : omegaRed (f i).1 (∑ k, Am k j • (f k).1) =
        omegaB (Submodule.inclusion SData_le_CData (f i))
          (∑ k, Am k j • Submodule.inclusion SData_le_CData (f k)) := by
      have hc : (∑ k, Am k j • (f k).1) =
          ((∑ k, Am k j • Submodule.inclusion SData_le_CData (f k) : CData) :
            (E3 → ℝ) × (E3 → ℝ)) := by
        simp [Submodule.coe_sum, Submodule.coe_smul]
      rw [hc]; rfl
    rw [heq, map_sum]
    simp [map_smul]
  simp only [Matrix.smul_apply, energyGram, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply,
    omegaGram]
  rw [h, hlin]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **The field state on a flow-invariant family of modes.** With the energy Hessian `H = 2E`
(positive definite), `S = √H` and `B = S Ω⁻¹ S`: `B = S A S⁻¹` is the flow `A` in the energy frame,
and every represented field state is the Fock vacuum. -/
theorem field_vacuum_flow {ι : Type} [Fintype ι] [DecidableEq ι]
    (hQF : FieldFock.Cited.QuasiFreeCriterion) (hP : FieldFock.Cited.QuasiFreePurity)
    (c : ℝ) (hc : c ≠ 0) (f : ι → SData) (hf : LinearIndependent ℝ f) (Am : Matrix ι ι ℝ)
    (hA : ∀ j, (((f j).1.2, fun x => c ^ 2 * lap (f j).1.1 x) : (E3 → ℝ) × (E3 → ℝ)) =
      ∑ k, Am k j • (f k).1)
    (hΩu : IsUnit (omegaGram fun i => Submodule.inclusion SData_le_CData (f i))) {ħ : ℝ}
    (hħ : 0 < ħ)
    (ω : FieldFock.FieldState (CFC.sqrt ((2 : ℝ) • energyGram c f) *
      (omegaGram fun i => Submodule.inclusion SData_le_CData (f i))⁻¹ *
        CFC.sqrt ((2 : ℝ) • energyGram c f)) ħ) :
    CFC.sqrt ((2 : ℝ) • energyGram c f) * Am * (CFC.sqrt ((2 : ℝ) • energyGram c f))⁻¹ =
      CFC.sqrt ((2 : ℝ) • energyGram c f) *
        (omegaGram fun i => Submodule.inclusion SData_le_CData (f i))⁻¹ *
          CFC.sqrt ((2 : ℝ) • energyGram c f) ∧ ω.ℓ = 0 ∧ ω.T = 1 := by
  have hE : ((2 : ℝ) • energyGram c f).PosDef := (energyGram_posDef c hc f hf).smul (by norm_num)
  have h0 : 0 ≤ (2 : ℝ) • energyGram c f := hE.posSemidef.nonneg
  have hSS := CFC.sqrt_mul_sqrt_self ((2 : ℝ) • energyGram c f) h0
  have hsa : IsSelfAdjoint (CFC.sqrt ((2 : ℝ) • energyGram c f)) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  have hS : (CFC.sqrt ((2 : ℝ) • energyGram c f))ᵀ = CFC.sqrt ((2 : ℝ) • energyGram c f) := by
    have := hsa.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hSu : IsUnit (CFC.sqrt ((2 : ℝ) • energyGram c f)) := (CFC.isUnit_sqrt_iff _ h0).mpr hE.isUnit
  obtain ⟨-, -, hl, hT⟩ := field_vacuum_red hQF hP _ hΩu _ _ hS hSu hSS hħ ω
  obtain ⟨-, -, hconj, -, -⟩ := FieldFock.energy_frame_of_symplectic _ _ _
    (omegaGram_antisymm _) hΩu hS hSu hSS
  have hHA : (omegaGram fun i => Submodule.inclusion SData_le_CData (f i))⁻¹ *
      ((2 : ℝ) • energyGram c f) = Am := by
    rw [energyGram_flow c f Am hA, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩu), Matrix.one_mul]
  rw [hHA] at hconj
  exact ⟨hconj, hl, hT⟩

end QEG.PaperI
