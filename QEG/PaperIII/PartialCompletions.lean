module

public import QEG.PaperIII.ConstitutiveClosure
public import QEG.PaperIII.GluingMap
public import QEG.PaperIII.ClosureAssembly

/-!
# Paper III: completions of the partially formalized statements

* Thm. 11.4: strict decay of every non-coherent mode under a negative semidefinite generator,
  and the coherent/dissipative splitting of the evolution.
* Lemma 6.4: the gluing map `Γ` is the unique unitarily invariant linear map that fixes the
  commutant; it is positive, unital and bimodular over `span{I, J}`. Uniqueness is proved by trace
  duality, so the normalized Haar average is `Γ`.
* Thm. 10.7: iterated Schur elimination equals single elimination of the union, and symmetric
  matrices are fixed by their quadratic forms.
* Thm. 8.23: spectral moments and resolvent elements of the retained source are invariant under
  isometric intertwiners (changes of presentation, exact blocking).
-/

@[expose] public section

open Filter Topology Matrix Module

namespace QEG.PaperIII

section Decay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A negative semidefinite symmetric operator vanishes on the vectors where its form vanishes. -/
theorem nsd_kernel (K : E →L[ℝ] E) (hs : ∀ v w, inner ℝ (K v) w = inner ℝ v (K w))
    (hK : ∀ v, inner ℝ v (K v) ≤ 0) (y : E) (hy : inner ℝ y (K y) = 0) : K y = 0 := by
  set a := ‖K y‖ ^ 2
  set c := inner ℝ (K y) (K (K y))
  have hq : ∀ s : ℝ, 2 * s * a + s ^ 2 * c ≤ 0 := by
    intro s
    have h := hK (y + s • K y)
    have e1 : inner ℝ y (K (K y)) = a := by rw [← hs, real_inner_self_eq_norm_sq]
    have e2 : inner ℝ (K y) (K y) = a := real_inner_self_eq_norm_sq _
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hy, e1, RCLike.conj_to_real] at h
    have e3 : inner ℝ (K y) (K y) = a := e2
    rw [e3] at h
    nlinarith [h]
  by_contra hne
  have ha : 0 < a := by positivity
  have := hq (a / (2 * (|c| + 1)))
  have hc : c ≤ |c| := le_abs_self c
  have hpos : 0 < |c| + 1 := by positivity
  set s := a / (2 * (|c| + 1)) with hsdef
  have hs0 : 0 < s := by positivity
  have hsle : s * |c| ≤ a / 2 := by
    rw [hsdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsc : -(a / 2) ≤ s * c := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le c) hs0.le
    linarith
  have key : 2 * s * a + s ^ 2 * c = s * (2 * a + s * c) := by ring
  have : 0 < s * (2 * a + s * c) := mul_pos hs0 (by linarith)
  linarith

/-- Prop. 11.4, strict decay: on `(ker K_dis)^⊥` a negative semidefinite symmetric generator
strictly contracts every nonzero vector, `‖e^{tK_dis} x‖ < ‖x‖` for `t > 0`. -/
theorem strict_decay (K : E →L[ℝ] E) (hs : ∀ v w, inner ℝ (K v) w = inner ℝ v (K w))
    (hK : ∀ v, inner ℝ v (K v) ≤ 0) (x : E) (hx0 : x ≠ 0)
    (hperp : ∀ k, K k = 0 → inner ℝ x k = 0) (t : ℝ) (ht : 0 < t) :
    ‖NormedSpace.exp (t • K) x‖ < ‖x‖ := by
  set f : ℝ → ℝ := fun u => ‖NormedSpace.exp (u • K) x‖ ^ 2 with hf
  have hanti : Antitone f := by
    apply antitone_of_deriv_nonpos (fun u => (evolution_hasDerivAt K x u).differentiableAt)
    intro u
    rw [(evolution_hasDerivAt K x u).deriv]
    nlinarith [hK (NormedSpace.exp (u • K) x)]
  have hf0 : f 0 = ‖x‖ ^ 2 := by simp [hf]
  rcases (contractive_evolution K hK x t ht.le).lt_or_eq with h | h
  · exact h
  exfalso
  have hft : f t = f 0 := by rw [hf0]; change ‖_‖ ^ 2 = _; rw [h]
  -- `f` is constant on `[0, t]`
  have hconst : ∀ u ∈ Set.Icc 0 t, f u = f 0 := fun u hu =>
    le_antisymm (hanti hu.1) (by rw [← hft]; exact hanti hu.2)
  set u := t / 2 with hudef
  have hu : u ∈ Set.Ioo 0 t := ⟨by rw [hudef]; positivity, by rw [hudef]; linarith⟩
  have hloc : f =ᶠ[𝓝 u] fun _ => f 0 := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact hconst v ⟨hv.1.le, hv.2.le⟩
  have hd : deriv f u = 0 := by rw [hloc.deriv_eq]; simp
  rw [(evolution_hasDerivAt K x u).deriv] at hd
  set y := NormedSpace.exp (u • K) x
  have hKy : K y = 0 := nsd_kernel K hs hK y (by linarith)
  have hfy : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by rw [← hf0, ← hconst u ⟨hu.1.le, hu.2.le⟩]
  -- `y` stays orthogonal to `ker K`
  have hyperp : inner ℝ y y = 0 := by
    have hc := is_const_of_deriv_eq_zero
      (f := fun v : ℝ => inner ℝ (NormedSpace.exp (v • K) x) y)
      (fun v => ?_) (fun v => ?_) u 0
    · simp only [zero_smul, NormedSpace.exp_zero] at hc
      rw [hc]; exact hperp y hKy
    · have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) K v
      exact ((h1.clm_apply (hasDerivAt_const v x)).inner ℝ (hasDerivAt_const v y)).differentiableAt
    · have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) K v
      have h2 := (h1.clm_apply (hasDerivAt_const v x)).inner ℝ (hasDerivAt_const v y)
      rw [h2.deriv, inner_zero_right, zero_add]
      rw [mul_apply_eq_comp, map_zero, add_zero, hs, hKy,
        inner_zero_right]
  have hy0 : ‖y‖ ^ 2 = 0 := by rw [← real_inner_self_eq_norm_sq]; exact hyperp
  have : ‖x‖ ^ 2 = 0 := by rw [← hfy, hy0]
  exact hx0 (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))

/-- With commuting coherent and dissipative parts, `‖e^{tK} x‖ = ‖e^{tK_dis} x‖`. -/
theorem coherent_dissipative_split (Kc Kd : E →L[ℝ] E) (hcomm : Commute Kc Kd)
    (hc : ∀ v, inner ℝ v (Kc v) = 0) (x : E) (t : ℝ) :
    ‖NormedSpace.exp (t • (Kc + Kd)) x‖ = ‖NormedSpace.exp (t • Kd) x‖ := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  rw [smul_add, NormedSpace.exp_add_of_commute ((hcomm.smul_left t).smul_right t)]
  change ‖NormedSpace.exp (t • Kc) (NormedSpace.exp (t • Kd) x)‖ = _
  rw [coherent_isometric Kc hc]

end Decay

end QEG.PaperIII

namespace QEG.PaperIII.Phase

/-- The trace pairing `⟨M, A⟩ = tr(M ∘ A)` on `End_ℝ(W)`. -/
noncomputable def tracePairing : (W →ₗ[ℝ] W) →ₗ[ℝ] Module.Dual ℝ (W →ₗ[ℝ] W) :=
  LinearMap.mk₂ ℝ (fun M A => LinearMap.trace ℝ W (M ∘ₗ A))
    (fun M₁ M₂ A => by simp [LinearMap.add_comp])
    (fun c M A => by simp [LinearMap.smul_comp])
    (fun M A₁ A₂ => by simp [LinearMap.comp_add])
    (fun c M A => by simp [LinearMap.comp_smul])

theorem tracePairing_apply (M A : W →ₗ[ℝ] W) :
    tracePairing M A = LinearMap.trace ℝ W (M ∘ₗ A) := rfl

/-- The trace pairing is nondegenerate. -/
theorem tracePairing_injective : Function.Injective tracePairing := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  refine LinearMap.ext fun w => ?_
  have : ∀ f : Module.Dual ℝ W, f (M w) = 0 := by
    intro f
    have h := congrArg (fun φ => φ (f.smulRight w)) hM
    simp only [tracePairing_apply, LinearMap.zero_apply] at h
    have e : M ∘ₗ f.smulRight w = f.smulRight (M w) := by
      refine LinearMap.ext fun v => ?_; simp
    rwa [e, LinearMap.trace_smulRight] at h
  simpa using (Module.forall_dual_apply_eq_zero_iff ℝ (M w)).mp this

theorem tracePairing_surjective : Function.Surjective tracePairing := by
  have h : finrank ℝ (W →ₗ[ℝ] W) = finrank ℝ (Module.Dual ℝ (W →ₗ[ℝ] W)) :=
    (Subspace.dual_finrank_eq).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp tracePairing_injective

/-- Lemma 6.4, uniqueness: a linear map on `End_ℝ(W)` that is invariant under unitary conjugation
and is the identity on the unitary commutant is the gluing map `Γ`. In particular the normalized
Haar average `A ↦ ∫ UAU⁻¹ dμ_H` is `Γ`. -/
theorem gluing_unique (Φ : (W →ₗ[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W))
    (hinv : ∀ U ∈ unitaryGroup (Fin 2) ℂ, ∀ A, Φ (conjU U A) = Φ A)
    (hfix : ∀ X, (∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U X = X) → Φ X = X) :
    Φ = gluingMap := by
  set D := Φ - gluingMap with hD
  have Dinv : ∀ U ∈ unitaryGroup (Fin 2) ℂ, ∀ A, D (conjU U A) = D A := by
    intro U hU A
    simp only [hD, LinearMap.sub_apply, hinv U hU, gluingMap_invariant U hU]
  have Dfix : ∀ X, (∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U X = X) → D X = 0 := by
    intro X hX
    simp only [hD, LinearMap.sub_apply, hfix X hX, gluingMap_fix X hX, sub_self]
  have hidfix : ∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U LinearMap.id = LinearMap.id :=
    fun U hU => conjU_id U hU
  have hJfix : ∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U J = J := fun U hU => conjU_J U hU
  -- every functional of `D` vanishes
  have hℓ : ∀ ℓ : Module.Dual ℝ (W →ₗ[ℝ] W), ℓ ∘ₗ D = 0 := by
    intro ℓ
    obtain ⟨M, hM⟩ := tracePairing_surjective (ℓ ∘ₗ D)
    have hMinv : ∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U M = M := by
      intro U hU
      have hUs : star U ∈ unitaryGroup (Fin 2) ℂ := Unitary.star_mem hU
      apply tracePairing_injective
      refine LinearMap.ext fun A => ?_
      have h1 := congrArg (fun φ => φ (conjU (star U) A)) hM
      have h2 := congrArg (fun φ => φ A) hM
      simp only [LinearMap.comp_apply, Dinv _ hUs] at h1 h2
      rw [tracePairing_apply] at h1 h2
      rw [tracePairing_apply, tracePairing_apply, h2, ← h1]
      change LinearMap.trace ℝ W ((Ur U ∘ₗ M ∘ₗ Ur (star U)) ∘ₗ A) =
        LinearMap.trace ℝ W (M ∘ₗ (Ur (star U) ∘ₗ A ∘ₗ Ur (star (star U))))
      rw [star_star, LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.trace_comp_comm']
      simp only [LinearMap.comp_assoc]
    obtain ⟨m, hm⟩ := invariant_form M hMinv
    have e1 : tracePairing M LinearMap.id = 0 := by
      rw [hM, LinearMap.comp_apply, Dfix _ hidfix, map_zero]
    have e2 : tracePairing M J = 0 := by
      rw [hM, LinearMap.comp_apply, Dfix _ hJfix, map_zero]
    rw [tracePairing_apply, hm] at e1 e2
    simp only [LinearMap.comp_id, map_add, map_smul, trace_id, trace_J, LinearMap.add_comp,
      LinearMap.smul_comp, LinearMap.id_comp, trace_JJ, smul_eq_mul] at e1 e2
    have hre : m.re = 0 := by linarith
    have him : m.im = 0 := by linarith
    rw [← hM, hm, hre, him, zero_smul, zero_smul, add_zero, map_zero]
  ext A : 1
  rw [← sub_eq_zero]
  change D A = 0
  have : ∀ ℓ : Module.Dual ℝ (W →ₗ[ℝ] W), ℓ (D A) = 0 := fun ℓ => by
    have := congrArg (fun φ => φ A) (hℓ ℓ); simpa using this
  simpa using (Module.forall_dual_apply_eq_zero_iff ℝ (D A)).mp this

/-- Lemma 6.4, bimodularity over the commutant `span{I, J}`. -/
theorem gluing_bimodular (A : W →ₗ[ℝ] W) :
    gluingMap (J ∘ₗ A) = J ∘ₗ gluingMap A ∧ gluingMap (A ∘ₗ J) = gluingMap A ∘ₗ J := by
  have hJJA : LinearMap.trace ℝ W (J ∘ₗ (J ∘ₗ A)) = -LinearMap.trace ℝ W A := by
    rw [← LinearMap.comp_assoc, J_comp_J, LinearMap.neg_comp, LinearMap.id_comp, map_neg]
  have hAJ : LinearMap.trace ℝ W (A ∘ₗ J) = LinearMap.trace ℝ W (J ∘ₗ A) :=
    (LinearMap.trace_comp_comm' A J).symm
  have hJAJ : LinearMap.trace ℝ W (J ∘ₗ (A ∘ₗ J)) = -LinearMap.trace ℝ W A := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, J_comp_J,
      LinearMap.neg_comp, LinearMap.id_comp, map_neg]
  constructor
  · simp only [gluingMap, LinearMap.coe_mk, AddHom.coe_mk, hJJA, LinearMap.comp_sub,
      LinearMap.comp_smul, LinearMap.comp_id, J_comp_J]
    module
  · simp only [gluingMap, LinearMap.coe_mk, AddHom.coe_mk, hAJ, hJAJ, LinearMap.sub_comp,
      LinearMap.smul_comp, LinearMap.id_comp, J_comp_J]
    module



/-- The real orthonormal basis `(e₁, i e₁, e₂, i e₂)` of `W`. -/
noncomputable def realBasis : Module.Basis ((_ : Fin 2) × Fin 2) ℝ W :=
  Pi.basis fun _ => Complex.basisOneI

theorem realBasis_repr (w : W) (k : (_ : Fin 2) × Fin 2) :
    realBasis.repr w k = rinner (realBasis k) w := by
  obtain ⟨j, l⟩ := k
  simp only [realBasis, Pi.basis_repr, Pi.basis_apply, rinner]
  fin_cases l <;> fin_cases j <;>
    simp [Complex.coe_basisOneI_repr, Complex.coe_basisOneI, dotProduct, Pi.single_apply]

theorem trace_eq_rinner_sum (A : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W A = ∑ k, rinner (realBasis k) (A (realBasis k)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ realBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, realBasis_repr]

theorem rinner_J (v : W) : rinner v (J v) = 0 := by
  simp only [rinner, J_apply, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub]
  have : (star v ⬝ᵥ v).im = 0 := by
    simp [dotProduct, Fin.sum_univ_two, Complex.mul_im]; ring
  rw [this, neg_zero]

/-- Lemma 6.4, positivity and unitality: `Γ` maps positive operators to positive operators, and
`Γ(I) = I`. -/
theorem gluing_positive (A : W →ₗ[ℝ] W) (hA : ∀ v, 0 ≤ rinner v (A v)) :
    (∀ v, 0 ≤ rinner v (gluingMap A v)) ∧ gluingMap LinearMap.id = LinearMap.id := by
  refine ⟨fun v => ?_, gluingMap_fix _ fun U hU => conjU_id U hU⟩
  have htr : 0 ≤ LinearMap.trace ℝ W A := by
    rw [trace_eq_rinner_sum]; exact Finset.sum_nonneg fun k _ => hA _
  have hvv : 0 ≤ rinner v v := by
    have := hA 0; simp only [map_zero] at this
    simp only [rinner, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re]
    nlinarith [Complex.mul_conj' (v 0), Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1),
      show (star (v 0) * v 0).re = Complex.normSq (v 0) by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp,
      show (star (v 1) * v 1).re = Complex.normSq (v 1) by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp]
  have e : rinner v (gluingMap A v) =
      LinearMap.trace ℝ W A / 4 * rinner v v -
        LinearMap.trace ℝ W (J ∘ₗ A) / 4 * rinner v (J v) := by
    simp only [gluingMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, rinner, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [e, rinner_J, mul_zero, sub_zero]
  positivity

end QEG.PaperIII.Phase

namespace QEG.PaperIII

/-- Thm 10.7, iterated elimination: eliminating `y₁` and then `y₂` gives the minimum over the
union `(y₁, y₂)` of the eliminated blocks. -/
theorem iterated_least {X Y₁ Y₂ : Type*} (g : X → Y₁ → Y₂ → ℝ) (m₁ : X → Y₂ → ℝ) (m : X → ℝ)
    (h₁ : ∀ x y₂, IsLeast (Set.range fun y₁ => g x y₁ y₂) (m₁ x y₂))
    (h₂ : ∀ x, IsLeast (Set.range (m₁ x)) (m x)) :
    ∀ x, IsLeast (Set.range fun p : Y₁ × Y₂ => g x p.1 p.2) (m x) := by
  intro x
  obtain ⟨⟨y₂, hy₂⟩, hlb₂⟩ := h₂ x
  obtain ⟨⟨y₁, hy₁⟩, -⟩ := h₁ x y₂
  refine ⟨⟨(y₁, y₂), by simp only [hy₁, hy₂]⟩, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact le_trans (hlb₂ ⟨b, rfl⟩) ((h₁ x b).2 ⟨a, rfl⟩)

/-- A symmetric matrix is determined by its quadratic form, so equal minimal comparisons give equal
Schur complements. -/
theorem symm_eq_of_quad {n : Type*} [Fintype n] (S T : Matrix n n ℝ)
    (hS : Sᵀ = S) (hT : Tᵀ = T) (h : ∀ x, x ⬝ᵥ S *ᵥ x = x ⬝ᵥ T *ᵥ x) : S = T := by
  classical
  set D := S - T with hDdef
  have hD : Dᵀ = D := by rw [hDdef, transpose_sub, hS, hT]
  have hq : ∀ x, x ⬝ᵥ D *ᵥ x = 0 := fun x => by
    rw [hDdef, sub_mulVec, dotProduct_sub, h, sub_self]
  have hsym : ∀ i j, D i j = D j i := fun i j => by
    rw [← transpose_apply D j i, hD]
  have hbil : ∀ i j, Pi.single i (1:ℝ) ⬝ᵥ D *ᵥ Pi.single j 1 = D i j := fun i j => by
    rw [mulVec_single, single_dotProduct]; simp
  have hdiag : ∀ i, D i i = 0 := fun i => by rw [← hbil]; exact hq _
  have hoff : ∀ i j, D i j = 0 := by
    intro i j
    have e := hq (Pi.single i 1 + Pi.single j 1)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hbil, hbil, hbil, hbil,
      hdiag, hdiag, hsym j i] at e
    linarith
  have : D = 0 := Matrix.ext fun i j => by rw [hoff]; rfl
  exact sub_eq_zero.mp this

/-- Inner products are preserved by an isometric embedding `TᵀT = I`. -/
theorem iso_dot {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (T : Matrix n m ℝ) (hT : Tᵀ * T = 1) (s u : m → ℝ) :
    (T *ᵥ s) ⬝ᵥ (T *ᵥ u) = s ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hT, one_mulVec]

/-- Thm 8.23: an isometric intertwiner (`TᵀT = I`, `L'T = TL`) of two presentations carries every
spectral polynomial and every resolvent matrix element of the retained source to the same value:
signed-permutation changes of presentation and exact homogeneous blocking leave the scalar
responses unchanged. -/
theorem intertwiner_invariance {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (L : Matrix m m ℝ) (L' : Matrix n n ℝ) (T : Matrix n m ℝ)
    (hT : Tᵀ * T = 1) (hint : L' * T = T * L) (s : m → ℝ) :
    (∀ k : ℕ, (T *ᵥ s) ⬝ᵥ (L' ^ k) *ᵥ (T *ᵥ s) = s ⬝ᵥ (L ^ k) *ᵥ s) ∧
      (∀ z : ℝ, IsUnit (L + z • 1).det → IsUnit (L' + z • 1).det →
        (T *ᵥ s) ⬝ᵥ (L' + z • 1)⁻¹ *ᵥ (T *ᵥ s) = s ⬝ᵥ (L + z • 1)⁻¹ *ᵥ s) := by
  have hback : ∀ (M' : Matrix n n ℝ) (M : Matrix m m ℝ), M' * T = T * M →
      (T *ᵥ s) ⬝ᵥ M' *ᵥ (T *ᵥ s) = s ⬝ᵥ M *ᵥ s := by
    intro M' M hM
    rw [mulVec_mulVec, hM, ← mulVec_mulVec, iso_dot T hT]
  refine ⟨fun k => hback _ _ ?_, fun z hA hA' => hback _ _ ?_⟩
  · induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hint, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  · have h1 : (L' + z • 1) * T = T * (L + z • 1) := by
      rw [Matrix.add_mul, Matrix.mul_add, hint, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
    calc (L' + z • 1)⁻¹ * T
        = (L' + z • 1)⁻¹ * (T * (L + z • 1)) * (L + z • 1)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
      _ = (L' + z • 1)⁻¹ * ((L' + z • 1) * T) * (L + z • 1)⁻¹ := by rw [h1]
      _ = T * (L + z • 1)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA', Matrix.one_mul]

end QEG.PaperIII
