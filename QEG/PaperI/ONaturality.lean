module

public import QEG.PaperI.HannComposite

/-!
# Paper I: `O(G)`-naturality of the quadratic symbol, derived

The Hessian form of the action on the flat carrier is invariant under the tensor pullback
`H ↦ Bᵀ H(Bx) B` along every linear isometry `B` of the background metric (the action carries no
structure beyond `G`). By the change of variables in the Fourier integral and the uniqueness of the
symbol, the matrix symbol transforms tensorially, `𝕂(k) = T_B 𝕂(Bᵀk) T_Bᵀ`, and the quadratic
symbol is `O(G)`-natural. Composed with `tensor_pole_from_relabelling`, the Fierz–Pauli pole follows
with no symbol-level hypothesis.
-/

@[expose] public section
open scoped FourierTransform RealInnerProductSpace
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol
namespace QEG.PaperI.Hann
variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- The linear map of a matrix on the carrier chart. -/
noncomputable abbrev lin (B : Matrix (Idx n) (Idx n) ℝ) : (W n) →ₗ[ℝ] (W n) := Matrix.toEuclideanLin B

theorem lin_map_volume (B : Matrix (Idx n) (Idx n) ℝ) (hB : |B.det| = 1) :
    Measure.map (lin B) volume = (volume : Measure (W n)) := by
  have hd : LinearMap.det (lin B) = B.det := LinearMap.det_toLpLin 2 B
  have hd0 : LinearMap.det (lin B) ≠ 0 := by
    rw [hd]; intro h; rw [h, abs_zero] at hB; exact zero_ne_one hB
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd0, hd, abs_inv, hB, inv_one,
    ENNReal.ofReal_one, one_smul]

theorem integral_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Matrix (Idx n) (Idx n) ℝ) (hB : |B.det| = 1) (g : (W n) → E)
    (hg : AEStronglyMeasurable g volume) :
    ∫ x, g (lin B x) = ∫ y, g y := by
  have hc : Continuous (lin B) := LinearMap.continuous_of_finiteDimensional _
  rw [← integral_map hc.aemeasurable (by rwa [lin_map_volume B hB]), lin_map_volume B hB]

theorem inner_lin (B : Matrix (Idx n) (Idx n) ℝ) (x y : W n) :
    ⟪lin B x, y⟫ = ⟪x, lin Bᵀ y⟫ := by
  simp only [lin, Matrix.toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLpLin]
  simp [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem lin_comp (B C : Matrix (Idx n) (Idx n) ℝ) (x : W n) : lin C (lin B x) = lin (C * B) x := by
  apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
  simp [lin, Matrix.toEuclideanLin, mulVec_mulVec]

theorem lin_one (x : W n) : lin (1 : Matrix (Idx n) (Idx n) ℝ) x = x := by
  apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
  simp [lin, Matrix.toEuclideanLin]

/-- **Fourier transform of a field composed with a unimodular linear map.** -/
theorem fourier_comp_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (B Binv : Matrix (Idx n) (Idx n) ℝ) (hBi : Binv * B = 1) (hB : |B.det| = 1)
    (f : (W n) → E) (hf : Continuous f) (k : W n) :
    𝓕 (fun x => f (lin B x)) k = 𝓕 f (lin Binvᵀ k) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hx : ∀ x, ⟪x, k⟫ = ⟪lin B x, lin Binvᵀ k⟫ := by
    intro x
    rw [← inner_lin, lin_comp, hBi, lin_one]
  simp_rw [hx]
  exact integral_lin B hB (fun y => Real.fourierChar (-⟪y, lin Binvᵀ k⟫) • f y)
    ((by fun_prop : Continuous fun y => Real.fourierChar (-⟪y, lin Binvᵀ k⟫) • f y)).aestronglyMeasurable

/-- The tensor transformation matrix `(p, r) ↦ B_{p₁r₁} B_{p₂r₂}`. -/
def tmat (B : Matrix (Idx n) (Idx n) ℝ) : Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ :=
  fun p r => B p.1 r.1 * B p.2 r.2

theorem quad_eq (X : Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ) (H : Matrix (Idx n) (Idx n) ℝ) :
    (∑ i, ∑ j, H i.1 i.2 * X i j * H j.1 j.2) =
      (fun p : Idx n × Idx n => H p.1 p.2) ⬝ᵥ (X *ᵥ fun p => H p.1 p.2) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem tmat_vec (B H : Matrix (Idx n) (Idx n) ℝ) :
    (tmat B)ᵀ *ᵥ (fun p : Idx n × Idx n => H p.1 p.2) = fun r => (Bᵀ * H * B) r.1 r.2 := by
  funext r
  simp only [tmat, mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The quadratic symbol is invariant once the matrix symbol transforms tensorially.** -/
theorem symbolQ_transform (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      QEG.PaperI.symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (B : Matrix (Idx n) (Idx n) ℝ) (hK : ∀ k, K k = tmat B * K (Bᵀ *ᵥ k) * (tmat B)ᵀ)
    (k : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ) :
    QEG.PaperI.symbolQ c k H = QEG.PaperI.symbolQ c (Bᵀ *ᵥ k) (Bᵀ * H * B) := by
  rw [hQ, hQ, quad_eq, quad_eq, hK k, ← tmat_vec, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← vecMul_transpose, ← Matrix.mulVec_transpose]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier transform commutes with a constant matrix. -/
theorem fourier_mulVec {m m' : ℕ} (M : Matrix (Fin m') (Fin m) ℂ) (F : V → Fin m → ℂ)
    (hF : Integrable F) (k : V) : 𝓕 (fun x => M *ᵥ F x) k = M *ᵥ 𝓕 F k := by
  let A : (Fin m → ℂ) →L[ℂ] (Fin m' → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  have hA : ∀ v, A v = M *ᵥ v := fun v => rfl
  rw [Real.fourier_eq, Real.fourier_eq]
  have hint : Integrable (fun v => (Real.fourierChar (-⟪v, k⟫)) • F v) :=
    (Real.fourierIntegral_convergent_iff (μ := volume) k).2 hF
  have : (fun v => Real.fourierChar (-⟪v, k⟫) • (M *ᵥ F v)) =
      fun v => A (Real.fourierChar (-⟪v, k⟫) • F v) := by
    funext v
    rw [hA, Circle.smul_def, Circle.smul_def, Matrix.mulVec_smul]
  rw [this, ContinuousLinearMap.integral_comp_comm _ hint, hA]

/-- The Hermitian pairing moves a matrix to its adjoint. -/
theorem pair_mulVec {m m' : ℕ} (M : Matrix (Fin m') (Fin m) ℂ) (a : Fin m → ℂ) (b : Fin m' → ℂ) :
    pair (M *ᵥ a) b = pair a (Mᴴ *ᵥ b) := by
  unfold pair
  simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The pullback of a component field along a linear map, with a constant component mixing. -/
noncomputable def pull {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Idx n) (Idx n) ℝ)
    (h : (W n) → Fin m → ℂ) : (W n) → Fin m → ℂ :=
  fun x => P *ᵥ h (lin B x)

/-- The homeomorphism of an invertible matrix. -/
noncomputable def linHomeo (B Binv : Matrix (Idx n) (Idx n) ℝ) (hBi : Binv * B = 1) : (W n) ≃ₜ (W n) where
  toFun := lin B
  invFun := lin Binv
  left_inv x := by rw [lin_comp, hBi, lin_one]
  right_inv x := by rw [lin_comp, Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _) |>.1 hBi, lin_one]
  continuous_toFun := LinearMap.continuous_of_finiteDimensional _
  continuous_invFun := LinearMap.continuous_of_finiteDimensional _

theorem pull_test {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (B Binv : Matrix (Idx n) (Idx n) ℝ)
    (hBi : Binv * B = 1) {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) :
    pull P B h ∈ Test (W n) m := by
  refine ⟨?_, ?_⟩
  · have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => h (lin B x)) :=
      hh.1.comp (LinearMap.toContinuousLinearMap (lin B)).contDiff
    exact ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).restrictScalars ℝ).contDiff.comp h1
  · have h1 : HasCompactSupport (fun x => h (lin B x)) := hh.2.comp_homeomorph (linHomeo B Binv hBi)
    exact h1.comp_left (g := fun v => P *ᵥ v) (Matrix.mulVec_zero P)

theorem det_abs_inv (B Binv : Matrix (Idx n) (Idx n) ℝ) (hBi : Binv * B = 1) (hB : |B.det| = 1) :
    |Binv.det| = 1 := by
  have := congrArg Matrix.det hBi
  rw [Matrix.det_mul, Matrix.det_one] at this
  have h2 := congrArg abs this
  rw [abs_mul, hB, mul_one, abs_one] at h2
  exact h2

theorem test_integrable {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) : Integrable h :=
  hh.1.continuous.integrable_of_hasCompactSupport hh.2

theorem pull_fourier {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (B Binv : Matrix (Idx n) (Idx n) ℝ)
    (hBi : Binv * B = 1) (hB : |B.det| = 1) {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (k : W n) :
    𝓕 (pull P B h) k = P *ᵥ 𝓕 h (lin Binvᵀ k) := by
  have hint : Integrable (fun x => h (lin B x)) := by
    exact MeasurePreserving.integrable_comp_of_integrable (f := lin B)
      ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, lin_map_volume B hB⟩ (test_integrable hh)
  unfold pull
  rw [fourier_mulVec P _ hint, fourier_comp_lin B Binv hBi hB h hh.1.continuous]

theorem polyBounded_conj {m : ℕ} {K : (W n) → Matrix (Fin m) (Fin m) ℂ} (hK : PolyBounded K)
    (P : Matrix (Fin m) (Fin m) ℂ) (f : (W n) →L[ℝ] (W n)) :
    PolyBounded fun y => Pᴴ * K (f y) * P := by
  obtain ⟨C, N, hC⟩ := hK
  set T : ℝ := ∑ i', ∑ j', ∑ a, ∑ b, ‖Pᴴ i' a‖ * ‖P b j'‖
  refine ⟨T * (|C| * (max 1 ‖f‖) ^ N), N, fun y i j => ?_⟩
  have hX : ∀ a b, ‖K (f y) a b‖ ≤ |C| * (max 1 ‖f‖) ^ N * (1 + ‖y‖) ^ N := by
    intro a b
    have h1 : 1 + ‖f y‖ ≤ max 1 ‖f‖ * (1 + ‖y‖) := by
      nlinarith [f.le_opNorm y, le_max_left 1 ‖f‖, le_max_right 1 ‖f‖, norm_nonneg y, norm_nonneg f]
    have h2 : (1 + ‖f y‖) ^ N ≤ (max 1 ‖f‖) ^ N * (1 + ‖y‖) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 N
    calc ‖K (f y) a b‖ ≤ |C| * (1 + ‖f y‖) ^ N := (hC _ a b).trans (by gcongr; exact le_abs_self C)
      _ ≤ |C| * ((max 1 ‖f‖) ^ N * (1 + ‖y‖) ^ N) := by gcongr
      _ = _ := by ring
  set X := |C| * (max 1 ‖f‖) ^ N * (1 + ‖y‖) ^ N
  have hT : ∑ a, ∑ b, ‖Pᴴ i a‖ * ‖P b j‖ ≤ T := by
    have e1 : ∑ a, ∑ b, ‖Pᴴ i a‖ * ‖P b j‖ ≤ ∑ j', ∑ a, ∑ b, ‖Pᴴ i a‖ * ‖P b j'‖ :=
      Finset.single_le_sum (f := fun j' => ∑ a, ∑ b, ‖Pᴴ i a‖ * ‖P b j'‖)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    exact e1.trans (Finset.single_le_sum (f := fun i' => ∑ j', ∑ a, ∑ b, ‖Pᴴ i' a‖ * ‖P b j'‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  have hX0 : 0 ≤ X := by positivity
  calc ‖(Pᴴ * K (f y) * P) i j‖ = ‖∑ b, (∑ a, Pᴴ i a * K (f y) a b) * P b j‖ := by
        simp [Matrix.mul_apply]
    _ ≤ ∑ b, ∑ a, ‖Pᴴ i a‖ * ‖K (f y) a b‖ * ‖P b j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun a _ => by rw [norm_mul]
    _ ≤ ∑ b, ∑ a, ‖Pᴴ i a‖ * X * ‖P b j‖ := by
        gcongr with b _ a _; exact hX a b
    _ = (∑ a, ∑ b, ‖Pᴴ i a‖ * ‖P b j‖) * X := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ T * X := by gcongr
    _ = T * (|C| * (max 1 ‖f‖) ^ N) * (1 + ‖y‖) ^ N := by simp only [X]; ring

theorem integral_lin' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B Binv : Matrix (Idx n) (Idx n) ℝ) (hBi : Binv * B = 1) (hB : |B.det| = 1) (g : (W n) → E) :
    ∫ x, g (lin B x) = ∫ y, g y :=
  MeasurePreserving.integral_comp (f := lin B)
    ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, lin_map_volume B hB⟩
    (linHomeo B Binv hBi).measurableEmbedding g

/-- **The form of pulled-back fields.** Pulling both fields back along a unimodular linear map
with a constant component mixing `P` replaces the symbol by `Pᴴ 𝕂(Bᵀ·) P`. -/
theorem formOf_pull {m : ℕ} (K : (W n) → Matrix (Fin m) (Fin m) ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (B Binv : Matrix (Idx n) (Idx n) ℝ) (hBi : Binv * B = 1) (hB : |B.det| = 1)
    {h g : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (hg : g ∈ Test (W n) m) :
    formOf K (pull P B h) (pull P B g) = formOf (fun y => Pᴴ * K (lin Bᵀ y) * P) h g := by
  unfold formOf
  have hBiT : Bᵀ * Binvᵀ = 1 := by rw [← Matrix.transpose_mul, hBi, Matrix.transpose_one]
  have hBiT' : Binvᵀ * Bᵀ = 1 := Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _) |>.1 hBiT
  have hdet : |(Binvᵀ).det| = 1 := by rw [Matrix.det_transpose]; exact det_abs_inv B Binv hBi hB
  set F : (W n) → ℂ := fun y => pair (𝓕 h y) ((Pᴴ * K (lin Bᵀ y) * P) *ᵥ 𝓕 g y) with hF
  have hk : ∀ k, pair (𝓕 (pull P B h) k) (K k *ᵥ 𝓕 (pull P B g) k) = F (lin Binvᵀ k) := by
    intro k
    rw [pull_fourier P B Binv hBi hB hh, pull_fourier P B Binv hBi hB hg, hF]
    dsimp only
    rw [lin_comp, hBiT, lin_one, pair_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall hk)]
  exact integral_lin' Binvᵀ Bᵀ hBiT hdet F

/-- **Linear naturality, the symbol step.** If the form is invariant under pulling both fields
back along a unimodular linear map with component mixing `P`, its symbol obeys
`𝕂(y) = Pᴴ 𝕂(Bᵀ y) P`. -/
theorem symbol_linear (hU : Cited.SymbolUnique (W n)) {m : ℕ}
    (D2 : ((W n) → Fin m → ℂ) → ((W n) → Fin m → ℂ) → ℂ) (K : (W n) → Matrix (Fin m) (Fin m) ℂ)
    (hK : HasSymbol D2 K) (hKc : Continuous K) (hKb : PolyBounded K) (P : Matrix (Fin m) (Fin m) ℂ)
    (B Binv : Matrix (Idx n) (Idx n) ℝ) (hBi : Binv * B = 1) (hB : |B.det| = 1)
    (hinv : ∀ h ∈ Test (W n) m, ∀ g ∈ Test (W n) m, D2 (pull P B h) (pull P B g) = D2 h g)
    (y : W n) : K y = Pᴴ * K (lin Bᵀ y) * P := by
  have hc : Continuous (lin Bᵀ) := LinearMap.continuous_of_finiteDimensional _
  have hpb := polyBounded_conj hKb P (LinearMap.toContinuousLinearMap (lin Bᵀ))
  have e : K = fun y => Pᴴ * K (lin Bᵀ y) * P := by
    refine hU m m K _ hKc ((continuous_const.matrix_mul (hKc.comp hc)).matrix_mul continuous_const)
      hKb hpb fun h hh g hg => ?_
    rw [← hK h hh g hg, ← hinv h hh g hg,
      hK _ (pull_test P B Binv hBi hh) _ (pull_test P B Binv hBi hg),
      formOf_pull K P B Binv hBi hB hh hg]
  exact congrFun e y

/-- The component mixing of the tensor pullback `H ↦ Bᵀ H B`, in the flattened components. -/
noncomputable def Pt (B : Matrix (Idx n) (Idx n) ℝ) :
    Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ :=
  fun i j => ((tmat B (eP.symm j) (eP.symm i) : ℝ) : ℂ)

/-- `pull (Pt B) B` is the tensor pullback `H ↦ Bᵀ H(Bx) B` of a real symmetric-tensor field. -/
theorem pull_tensor (B : Matrix (Idx n) (Idx n) ℝ) (H : (W n) → Matrix (Idx n) (Idx n) ℝ)
    (x : W n) (r : Idx n × Idx n) :
    pull (Pt B) B (fun x i => ((H x (eP.symm i).1 (eP.symm i).2 : ℝ) : ℂ)) x (eP r) =
      (((Bᵀ * H (lin B x) * B) r.1 r.2 : ℝ) : ℂ) := by
  have hv := congrFun (tmat_vec B (H (lin B x))) r
  simp only [mulVec, dotProduct, Matrix.transpose_apply] at hv
  rw [← hv]
  simp only [pull, Pt, mulVec, dotProduct, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp eP]
  push_cast
  simp only [Equiv.symm_apply_apply]

theorem lin_toLp (B : Matrix (Idx n) (Idx n) ℝ) (k : Idx n → ℝ) :
    (fun i => (lin B (WithLp.toLp 2 k)) i) = B *ᵥ k := by
  funext i; simp [lin, Matrix.toEuclideanLin]

/-- **Linear naturality of a tensor symbol.** -/
theorem symbol_tensor (hU : Cited.SymbolUnique (W n))
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (D2 : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℂ)
    (hK : HasSymbol D2 (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K))
    (B Binv : Matrix (Idx n) (Idx n) ℝ) (hBi : Binv * B = 1) (hB : |B.det| = 1)
    (hinv : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      D2 (pull (Pt B) B h) (pull (Pt B) B g) = D2 h g) (k : Idx n → ℝ) :
    K k = tmat B * K (Bᵀ *ᵥ k) * (tmat B)ᵀ := by
  have e := symbol_linear hU D2 (Kc K) hK hKc hKb (Pt B) B Binv hBi hB hinv (WithLp.toLp 2 k)
  ext p q
  have e2 := congrFun (congrFun e (eP p)) (eP q)
  simp only [Kc, Matrix.mul_apply, Matrix.conjTranspose_apply, Pt, Equiv.symm_apply_apply,
    lin_toLp] at e2
  rw [← Equiv.sum_comp eP] at e2
  simp_rw [← Equiv.sum_comp eP, Equiv.symm_apply_apply] at e2
  have hk : (fun i => (WithLp.toLp 2 k : W n) i) = k := rfl
  rw [hk] at e2
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have e3 : ((K k p q : ℝ) : ℂ) = ((∑ b, (∑ a, tmat B p a * K (Bᵀ *ᵥ k) a b) * tmat B q b : ℝ) : ℂ) := by
    rw [e2]; push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    all_goals (try (refine Finset.sum_congr rfl fun a _ => ?_; simp))
  exact_mod_cast e3

open QEG.FPGeneral in
theorem Gm_mul_self : Gm n * Gm n = 1 := by
  ext μ ν
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Gm, Matrix.of_apply]
  rcases μ with a | A <;> rcases ν with b | B
  · fin_cases a <;> fin_cases b <;> simp [G]
  · fin_cases a <;> simp [G]
  · fin_cases b <;> simp [G]
  · simp [G, Matrix.one_apply, Finset.sum_ite_eq']

open QEG.FPGeneral in
/-- **`O(G)`-naturality of the quadratic symbol, derived.** If the Hessian form is invariant under
the tensor pullback along every linear isometry of the flat carrier, the quadratic symbol is
`O(G)`-natural. -/
theorem O_natural_from_invariance (hU : Cited.SymbolUnique (W n)) (hdet : (Gm n).det ≠ 0)
    (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (D2 : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℂ)
    (hK : HasSymbol D2 (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K))
    (hinv : ∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * Gm n * B = Gm n →
      ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      D2 (pull (Pt B) B h) (pull (Pt B) B g) = D2 h g) :
    ∀ A : Matrix (Idx n) (Idx n) ℝ, Aᵀ * Gm n * A = Gm n → ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      Hᵀ = H → symbolQ c (A *ᵥ k) (A * H * Aᵀ) = symbolQ c k H := by
  intro A hA k H _
  have hG := Gm_symm (n := n)
  have hGG := Gm_mul_self (n := n)
  obtain ⟨B, hBdef⟩ : ∃ B, B = Gm n * A * Gm n := ⟨_, rfl⟩
  have hBt : Bᵀ = Gm n * Aᵀ * Gm n := by
    rw [hBdef, Matrix.transpose_mul, Matrix.transpose_mul, hG, Matrix.mul_assoc]
  have hBG : Bᵀ * Gm n * B = Gm n := by
    rw [hBt, hBdef]
    calc Gm n * Aᵀ * Gm n * Gm n * (Gm n * A * Gm n)
        = Gm n * (Aᵀ * (Gm n * Gm n) * Gm n * A) * Gm n := by simp only [Matrix.mul_assoc]
      _ = Gm n * (Aᵀ * Gm n * A) * Gm n := by rw [hGG, Matrix.mul_one]
      _ = Gm n := by rw [hA, hGG, Matrix.one_mul]
  have hBi : Aᵀ * B = 1 := by
    rw [hBdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, hGG]
  have hBtA : Bᵀ * A = 1 := by
    rw [hBt, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, hGG]
  have hBdet : |B.det| = 1 := by
    have e := congrArg Matrix.det hBG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
    have e2 : B.det * B.det = 1 := by
      have : (B.det * B.det - 1) * (Gm n).det = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hdet
    have : |B.det| * |B.det| = 1 := by rw [← abs_mul, e2, abs_one]
    nlinarith [abs_nonneg B.det]
  have hKt := symbol_tensor hU K D2 hK hKc hKb B Aᵀ hBi hBdet (hinv B hBG)
  rw [symbolQ_transform c K hQ B hKt (A *ᵥ k) (A * H * Aᵀ), mulVec_mulVec, hBtA, one_mulVec]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBtA, Matrix.one_mul, Matrix.mul_assoc, hBi,
    Matrix.mul_one]

open QEG.FPGeneral in
/-- **The tensor pole, from relabelling and isometry invariance of the Hessian.** The Hessian
form of the action on the flat carrier annihilates infinitesimal relabellings and is invariant
under the tensor pullback along linear isometries of `G`; its quadratic symbol is then the
Fierz–Pauli symbol up to one constant. No symbol-level hypothesis remains. -/
theorem tensor_pole_natural (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n))
    (hdet : (Gm n).det ≠ 0) (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (hKs : ∀ k, (K k)ᵀ = K k)
    (D2 : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℂ)
    (hK : HasSymbol D2 (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K))
    (hann : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ ζ ∈ Test (W n) (Fintype.card (Idx n)), D2 h (relabOp ζ) = 0)
    (hinv : ∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * Gm n * B = Gm n →
      ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      D2 (pull (Pt B) B h) (pull (Pt B) B g) = D2 h g) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k H = u * Lgen (M := Gm n) ![-1, 2, -2, 1] k H :=
  tensor_pole_from_relabelling hFFT hU hdet c
    (O_natural_from_invariance hU hdet c K hQ D2 hK hKc hKb hinv) K hQ hKs D2 hK hKc hKb hann

end QEG.PaperI.Hann
