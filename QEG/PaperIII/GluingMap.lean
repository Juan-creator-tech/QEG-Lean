module

public import QEG.PaperIII.PhaseCell

/-!
# Paper III, Lemma 6.4: the gluing expectation exists, and it is the trace projection

On `A_ℝ = End_ℝ(W_ℝ)`, `W = ℂ²`, with `J` the complex structure (multiplication by `i`):

* `invariant_form`: an operator fixed by conjugation with every unitary is `a I + b J`
  (the commutant of `U(2)` on `ℝ⁴` is `ℂ`);
* `gluingMap`: `Γ(A) = (tr A/4) I - (tr(JA)/4) J` is invariant under unitary conjugation
  (`gluingMap_invariant`), fixes `A^G` (`gluingMap_fix`), is idempotent (`gluingMap_idem`), and
  sends every real phase projector to `I/4` (`gluingMap_quarter`).

Together with `gluing_quarter`, the boxed value `Γ_gl(P_ξ) = I/4` holds for the explicit gluing
expectation and for every map with its defining properties.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII.Phase

/-- The complex structure `J v = i v`. -/
noncomputable def J : W →ₗ[ℝ] W := (Complex.I • (LinearMap.id : W →ₗ[ℂ] W)).restrictScalars ℝ

theorem J_apply (v : W) : J v = Complex.I • v := rfl

/-- Componentwise complex conjugation, a real-linear involution. -/
noncomputable def Cc : W →ₗ[ℝ] W where
  toFun v := fun i => star (v i)
  map_add' v w := by funext i; simp
  map_smul' r v := by funext i; simp

theorem finrank_W : Module.finrank ℝ W = 4 := by
  rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]

theorem trace_id : LinearMap.trace ℝ W LinearMap.id = 4 := by
  rw [LinearMap.trace_id, finrank_W]; norm_num

theorem trace_J : LinearMap.trace ℝ W J = 0 := by
  have hCC : Cc ∘ₗ Cc = LinearMap.id := by
    refine LinearMap.ext fun v => ?_; funext i; simp [Cc]
  have hCJC : Cc ∘ₗ J ∘ₗ Cc = -J := by
    refine LinearMap.ext fun v => ?_; funext i
    simp [Cc, J_apply, Complex.conj_I]
  have h : LinearMap.trace ℝ W (Cc ∘ₗ J ∘ₗ Cc) = LinearMap.trace ℝ W J := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hCC, LinearMap.comp_id]
  rw [hCJC, map_neg] at h
  linarith

theorem J_comp_J : J ∘ₗ J = -LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, J_apply, smul_smul, Complex.I_mul_I, LinearMap.neg_apply,
    LinearMap.id_apply, neg_one_smul]

theorem trace_JJ : LinearMap.trace ℝ W (J ∘ₗ J) = -4 := by
  rw [J_comp_J, map_neg, trace_id]

/-- The real-linear map of a unitary. -/
noncomputable abbrev Ur (U : Matrix (Fin 2) (Fin 2) ℂ) : W →ₗ[ℝ] W :=
  U.mulVecLin.restrictScalars ℝ

theorem Ur_J (U : Matrix (Fin 2) (Fin 2) ℂ) : Ur U ∘ₗ J = J ∘ₗ Ur U := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, J_apply, LinearMap.coe_restrictScalars, mulVecLin_apply,
    mulVec_smul]

theorem Ur_star_Ur (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    Ur (star U) ∘ₗ Ur U = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, mulVecLin_apply,
    mulVec_mulVec, LinearMap.id_apply]
  rw [show star U * U = 1 from hU.1, one_mulVec]

theorem trace_conjU (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (A : W →ₗ[ℝ] W) : LinearMap.trace ℝ W (conjU U A) = LinearMap.trace ℝ W A := by
  change LinearMap.trace ℝ W (Ur U ∘ₗ A ∘ₗ Ur (star U)) = _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, Ur_star_Ur U hU, LinearMap.comp_id]

theorem trace_J_conjU (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (A : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W (J ∘ₗ conjU U A) = LinearMap.trace ℝ W (J ∘ₗ A) := by
  change LinearMap.trace ℝ W (J ∘ₗ (Ur U ∘ₗ A ∘ₗ Ur (star U))) = _
  rw [← LinearMap.comp_assoc, ← Ur_J, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc, LinearMap.comp_assoc, Ur_star_Ur U hU, LinearMap.comp_id]

theorem Ur_Ur_star (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    Ur U ∘ₗ Ur (star U) = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, mulVecLin_apply,
    mulVec_mulVec, LinearMap.id_apply]
  rw [show U * star U = 1 from hU.2, one_mulVec]

theorem conjU_J (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    conjU U J = J := by
  change Ur U ∘ₗ J ∘ₗ Ur (star U) = J
  rw [← LinearMap.comp_assoc, Ur_J, LinearMap.comp_assoc, Ur_Ur_star U hU, LinearMap.comp_id]

/-! ## The commutant of `U(2)` on `ℝ⁴` -/

/-- The reflection `diag(1, -1)`. -/
def Rd : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem Rd_unitary : Rd ∈ unitaryGroup (Fin 2) ℂ := by
  apply unitary_check
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Rd, star_apply]

/-- `e₂`. -/
def e2 : W := ![0, 1]

theorem commute_of_invariant (X : W →ₗ[ℝ] W) (hX : ∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U X = X)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) (v : W) :
    X (U *ᵥ v) = U *ᵥ X v := by
  have h := hX U hU
  change Ur U ∘ₗ X ∘ₗ Ur (star U) = X at h
  have h2 : Ur U ∘ₗ X = X ∘ₗ Ur U := by
    conv_rhs => rw [← h]
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, Ur_star_Ur U hU, LinearMap.comp_id]
  have := congrArg (fun f => f v) h2
  simpa using this.symm

theorem complex_smul_decomp (c : ℂ) (v : W) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im c]
  ring

/-- An operator fixed by every unitary conjugation is `a I + b J`. -/
theorem invariant_form (X : W →ₗ[ℝ] W)
    (hX : ∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U X = X) :
    ∃ m : ℂ, X = m.re • LinearMap.id + m.im • J := by
  have hc := commute_of_invariant X hX
  have hI : ∀ v, X (Complex.I • v) = Complex.I • X v := by
    intro v
    have := hc _ scalarI_unitary v
    simpa [smul_mulVec, one_mulVec] using this
  have hlin : ∀ (c : ℂ) v, X (c • v) = c • X v := by
    intro c v
    rw [complex_smul_decomp, map_add, map_smul, map_smul, hI, complex_smul_decomp c (X v)]
  have hdec : ∀ v : W, v = v 0 • e1 + v 1 • e2 := by
    intro v; funext i; fin_cases i <;> simp [e1, e2]
  have hR1 : (X e1) 1 = 0 := by
    have := hc Rd Rd_unitary e1
    have hRe1 : Rd *ᵥ e1 = e1 := by
      funext i; fin_cases i <;> simp [Rd, e1, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hRe1] at this
    have h1 := congrFun this 1
    simp [Rd, mulVec, dotProduct, Fin.sum_univ_two] at h1
    linear_combination h1 / 2
  have hR2 : (X e2) 0 = 0 := by
    have := hc Rd Rd_unitary e2
    have hRe2 : Rd *ᵥ e2 = (-1 : ℂ) • e2 := by
      funext i; fin_cases i <;> simp [Rd, e2, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hRe2, hlin] at this
    have h0 := congrFun this 0
    simp [Rd, mulVec, dotProduct, Fin.sum_univ_two] at h0
    linear_combination -h0 / 2
  have hS : (X e2) 1 = (X e1) 0 := by
    have := hc swapU swapU_unitary e1
    rw [swap_e1] at this
    have h1 := congrFun this 1
    simpa [swapU, mulVec, dotProduct, Fin.sum_univ_two, e2] using h1
  refine ⟨(X e1) 0, LinearMap.ext fun v => ?_⟩
  conv_lhs => rw [hdec v]
  rw [map_add, hlin, hlin]
  funext i
  fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, Complex.real_smul,
      J_apply, hR1, hR2, hS, mul_zero, add_zero, zero_add] <;>
    (conv_lhs => rw [← Complex.re_add_im (X e1 0)]) <;> ring

/-! ## The gluing expectation -/

/-- `Γ(A) = (tr A/4) I - (tr(JA)/4) J`. -/
noncomputable def gluingMap : (W →ₗ[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W) where
  toFun A := (LinearMap.trace ℝ W A / 4) • LinearMap.id -
    (LinearMap.trace ℝ W (J ∘ₗ A) / 4) • J
  map_add' A B := by
    simp only [map_add, LinearMap.comp_add, add_div, add_smul]; abel
  map_smul' r A := by
    simp only [map_smul, LinearMap.comp_smul, smul_eq_mul, RingHom.id_apply, smul_sub,
      smul_smul, mul_div_assoc]

theorem gluingMap_invariant (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (A : W →ₗ[ℝ] W) : gluingMap (conjU U A) = gluingMap A := by
  simp only [gluingMap, LinearMap.coe_mk, AddHom.coe_mk, trace_conjU U hU, trace_J_conjU U hU]

theorem gluingMap_fix (X : W →ₗ[ℝ] W) (hX : ∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U X = X) :
    gluingMap X = X := by
  obtain ⟨m, rfl⟩ := invariant_form X hX
  simp only [gluingMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_id, map_add, map_smul,
    trace_id, trace_J, trace_JJ]
  module

theorem conjU_sub_smul (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) (A B : W →ₗ[ℝ] W) :
    conjU U (a • A - b • B) = a • conjU U A - b • conjU U B := by
  simp only [conjU, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp,
    LinearMap.comp_smul]

theorem gluingMap_idem (A : W →ₗ[ℝ] W) : gluingMap (gluingMap A) = gluingMap A := by
  apply gluingMap_fix
  intro U hU
  simp only [gluingMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [conjU_sub_smul, conjU_id U hU, conjU_J U hU]

theorem gluingMap_quarter (ξ : W) (hξ : star ξ ⬝ᵥ ξ = 1) :
    gluingMap (proj ξ) = (1 / 4 : ℝ) • LinearMap.id :=
  gluing_quarter gluingMap gluingMap_invariant gluingMap_fix ξ hξ

end QEG.PaperIII.Phase
