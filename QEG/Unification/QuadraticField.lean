module

public import QEG.Unification.MaxwellField

@[expose] public section

/-!
# Field equations of any first-order quadratic action, at field level

Fields `u : ι → ℝ⁴ → ℝ` (any finite set of components), a constant coefficient tensor
`C a ρ b σ`, a source `J`, and the density
`L[u] = ½ ∑ C a ρ b σ ∂_ρ u_a ∂_σ u_b - ∑ J_a u_a`.

* `quadratic_first_variation`: for `u` of class `C²`, `J` continuous and a variation `φ` of
  class `C¹` with compact support, the derivative at `s = 0` of
  `ΔS(s) = ∫ (L[u + sφ] - L[u])` is `∫ ∑_c E_c φ_c` with
  `E_c = -½ (∑ C a ρ c σ ∂_σ∂_ρ u_a + ∑ C c ρ b σ ∂_ρ∂_σ u_b) - J_c`.
* `quadratic_field_iff`: this first variation vanishes for every smooth compactly supported
  variation if and only if `E_c = 0` at every point.

No symmetry of `C` is assumed. Maxwell's equations and the linearized Einstein equations
are instances (`LinearizedEinstein`).
-/

set_option linter.unusedSectionVars false

namespace QEG.Unification

open MeasureTheory QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

variable {ι : Type*} [Fintype ι]

/-- The quadratic density. -/
noncomputable def qDens (C : ι → Fin 4 → ι → Fin 4 → ℝ) (J u : ι → X → ℝ) (x : X) : ℝ :=
  (1 / 2) * (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * dd (u a) ρ x * dd (u b) σ x) - ∑ a, J a x * u a x

/-- The varied field. -/
def qvary (u φ : ι → X → ℝ) (s : ℝ) : ι → X → ℝ := fun a y => u a y + s * φ a y

/-- Change of the action. -/
noncomputable def qDeltaS (C : ι → Fin 4 → ι → Fin 4 → ℝ) (J u φ : ι → X → ℝ) (s : ℝ) : ℝ :=
  ∫ x, (qDens C J (qvary u φ s) x - qDens C J u x)

/-- Euler–Lagrange expression. -/
noncomputable def qEL (C : ι → Fin 4 → ι → Fin 4 → ℝ) (J u : ι → X → ℝ) (c : ι) (x : X) : ℝ :=
  -(1 / 2) * ((∑ a, ∑ ρ, ∑ σ, C a ρ c σ * dd (dd (u a) ρ) σ x) +
    ∑ ρ, ∑ b, ∑ σ, C c ρ b σ * dd (dd (u b) σ) ρ x) - J c x

/-- Linear part of the change of density. -/
noncomputable def qLin (C : ι → Fin 4 → ι → Fin 4 → ℝ) (J u φ : ι → X → ℝ) (x : X) : ℝ :=
  (1 / 2) * (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * (dd (u a) ρ x * dd (φ b) σ x)) +
  (1 / 2) * (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * (dd (φ a) ρ x * dd (u b) σ x)) -
  ∑ a, J a x * φ a x

/-- Quadratic part of the change of density. -/
noncomputable def qQuad (C : ι → Fin 4 → ι → Fin 4 → ℝ) (φ : ι → X → ℝ) (x : X) : ℝ :=
  (1 / 2) * (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * dd (φ a) ρ x * dd (φ b) σ x)

theorem qdens_expand {C : ι → Fin 4 → ι → Fin 4 → ℝ} {J u φ : ι → X → ℝ}
    (hu : ∀ a, Differentiable ℝ (u a)) (hφ : ∀ a, Differentiable ℝ (φ a)) (s : ℝ) (x : X) :
    qDens C J (qvary u φ s) x - qDens C J u x = s * qLin C J u φ x + s ^ 2 * qQuad C φ x := by
  have hd : ∀ a ρ, dd (qvary u φ s a) ρ x = dd (u a) ρ x + s * dd (φ a) ρ x := fun a ρ =>
    dd_vary (hu a) (hφ a) s ρ x
  have key : (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * (dd (u a) ρ x + s * dd (φ a) ρ x) *
        (dd (u b) σ x + s * dd (φ b) σ x)) =
      (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * dd (u a) ρ x * dd (u b) σ x) +
      s * ((∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * (dd (u a) ρ x * dd (φ b) σ x)) +
        ∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * (dd (φ a) ρ x * dd (u b) σ x)) +
      s ^ 2 * ∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * dd (φ a) ρ x * dd (φ b) σ x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => by ring
  have keyJ : (∑ a, J a x * (u a x + s * φ a x)) = (∑ a, J a x * u a x) + s * ∑ a, J a x * φ a x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [qDens, qLin, qQuad, hd, qvary]
  rw [key, keyJ]
  ring

section Sums

theorem integral_sum3 {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    (F : κ₁ → κ₂ → κ₃ → X → ℝ) (h : ∀ i j k, Integrable (F i j k)) :
    ∫ x, ∑ i, ∑ j, ∑ k, F i j k x = ∑ i, ∑ j, ∑ k, ∫ x, F i j k x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => h i j k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h i j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => h i j k]

theorem integral_sum4 {κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
    (F : κ₁ → κ₂ → κ₃ → κ₄ → X → ℝ) (h : ∀ i j k l, Integrable (F i j k l)) :
    ∫ x, ∑ i, ∑ j, ∑ k, ∑ l, F i j k l x = ∑ i, ∑ j, ∑ k, ∑ l, ∫ x, F i j k l x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => h i j k l]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_sum3 (F i) (h i)

theorem integrable_sum3 {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    (F : κ₁ → κ₂ → κ₃ → X → ℝ) (h : ∀ i j k, Integrable (F i j k)) :
    Integrable (fun x => ∑ i, ∑ j, ∑ k, F i j k x) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => h i j k

theorem integrable_sum4 {κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
    (F : κ₁ → κ₂ → κ₃ → κ₄ → X → ℝ) (h : ∀ i j k l, Integrable (F i j k l)) :
    Integrable (fun x => ∑ i, ∑ j, ∑ k, ∑ l, F i j k l x) :=
  integrable_finsetSum _ fun i _ => integrable_sum3 (F i) (h i)

end Sums

/-- Standing hypotheses. -/
structure QAdmissible (J u φ : ι → X → ℝ) : Prop where
  hu : ∀ a, ContDiff ℝ 2 (u a)
  hJ : ∀ a, Continuous (J a)
  hφ : ∀ a, ContDiff ℝ 1 (φ a)
  hφs : ∀ a, HasCompactSupport (φ a)

namespace QAdmissible

variable {J u φ : ι → X → ℝ} (h : QAdmissible J u φ)
include h

theorem diff_u (a : ι) : Differentiable ℝ (u a) := (h.hu a).differentiable (by norm_num)
theorem diff_φ (a : ι) : Differentiable ℝ (φ a) := (h.hφ a).differentiable (by norm_num)
theorem C1_du (a : ι) (ρ : Fin 4) : ContDiff ℝ 1 (dd (u a) ρ) :=
  contDiff_dd (h.hu a) (by norm_num) ρ
theorem cont_du (a : ι) (ρ : Fin 4) : Continuous (dd (u a) ρ) := (h.C1_du a ρ).continuous
theorem cont_ddu (a : ι) (ρ σ : Fin 4) : Continuous (dd (dd (u a) ρ) σ) :=
  (contDiff_dd (h.C1_du a ρ) (m := 0) (by norm_num) σ).continuous
theorem cont_dφ (a : ι) (ρ : Fin 4) : Continuous (dd (φ a) ρ) :=
  (contDiff_dd (h.hφ a) (m := 0) (by norm_num) ρ).continuous

theorem int_T1 (a : ι) (ρ : Fin 4) (b : ι) (σ : Fin 4) :
    Integrable (fun x => dd (u a) ρ x * dd (φ b) σ x) := by
  have := h.cont_du a ρ; have := h.cont_dφ b σ
  exact integrable_of_cs (by fun_prop) ((hasCompactSupport_dd (h.hφs b) σ).mul_left)

theorem int_T2 (a : ι) (ρ : Fin 4) (b : ι) (σ : Fin 4) :
    Integrable (fun x => dd (φ a) ρ x * dd (u b) σ x) := by
  have := h.cont_du b σ; have := h.cont_dφ a ρ
  exact integrable_of_cs (by fun_prop) ((hasCompactSupport_dd (h.hφs a) ρ).mul_right)

theorem int_T3 (a : ι) (ρ σ : Fin 4) (b : ι) :
    Integrable (fun x => dd (dd (u a) ρ) σ x * φ b x) := by
  have := h.cont_ddu a ρ σ; have := (h.hφ b).continuous
  exact integrable_of_cs (by fun_prop) ((h.hφs b).mul_left)

theorem int_Jφ (a : ι) : Integrable (fun x => J a x * φ a x) := by
  have := h.hJ a; have := (h.hφ a).continuous
  exact integrable_of_cs (by fun_prop) ((h.hφs a).mul_left)

theorem int_φφ (a : ι) (ρ : Fin 4) (b : ι) (σ : Fin 4) :
    Integrable (fun x => dd (φ a) ρ x * dd (φ b) σ x) := by
  have := h.cont_dφ a ρ; have := h.cont_dφ b σ
  exact integrable_of_cs (by fun_prop) ((hasCompactSupport_dd (h.hφs b) σ).mul_left)

theorem int_qLin (C : ι → Fin 4 → ι → Fin 4 → ℝ) : Integrable (qLin C J u φ) := by
  unfold qLin
  refine ((((integrable_sum4 _ fun a ρ b σ => (h.int_T1 a ρ b σ).const_mul (C a ρ b σ))).const_mul
    _).add ((integrable_sum4 _ fun a ρ b σ => (h.int_T2 a ρ b σ).const_mul (C a ρ b σ)).const_mul
    _)).sub (integrable_finsetSum _ fun a _ => h.int_Jφ a)

theorem int_qQuad (C : ι → Fin 4 → ι → Fin 4 → ℝ) : Integrable (qQuad C φ) := by
  unfold qQuad
  refine Integrable.const_mul ?_ _
  refine integrable_sum4 _ fun a ρ b σ => ?_
  simpa [mul_assoc] using (h.int_φφ a ρ b σ).const_mul (C a ρ b σ)

theorem qDeltaS_eq (C : ι → Fin 4 → ι → Fin 4 → ℝ) (s : ℝ) :
    qDeltaS C J u φ s = s * (∫ x, qLin C J u φ x) + s ^ 2 * ∫ x, qQuad C φ x := by
  unfold qDeltaS
  simp_rw [qdens_expand h.diff_u h.diff_φ]
  rw [integral_add ((h.int_qLin C).const_mul s) ((h.int_qQuad C).const_mul _),
    integral_const_mul, integral_const_mul]

theorem deriv_qDeltaS (C : ι → Fin 4 → ι → Fin 4 → ℝ) :
    deriv (qDeltaS C J u φ) 0 = ∫ x, qLin C J u φ x := by
  set A := ∫ x, qLin C J u φ x
  set B := ∫ x, qQuad C φ x
  have hfun : qDeltaS C J u φ = fun s => s * A + s ^ 2 * B := funext (h.qDeltaS_eq C)
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s * A) A 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const A
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * B) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const B
  simpa using (h1.fun_add h2).deriv

theorem ibp1 (a : ι) (ρ : Fin 4) (b : ι) (σ : Fin 4) :
    ∫ x, dd (u a) ρ x * dd (φ b) σ x = -∫ x, dd (dd (u a) ρ) σ x * φ b x := by
  have := h.cont_du a ρ; have := (h.hφ b).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h.int_T3 a ρ σ b) (h.int_T1 a ρ b σ)
    (integrable_of_cs (by fun_prop) ((h.hφs b).mul_left (f := dd (u a) ρ)))
    (fun x _ => ((h.C1_du a ρ).differentiable (by norm_num)) x) (fun x _ => h.diff_φ b x)

theorem ibp2 (a : ι) (ρ : Fin 4) (b : ι) (σ : Fin 4) :
    ∫ x, dd (φ a) ρ x * dd (u b) σ x = -∫ x, dd (dd (u b) σ) ρ x * φ a x := by
  have := h.cont_du b σ; have := (h.hφ a).continuous
  have e : (fun x => dd (φ a) ρ x * dd (u b) σ x) = fun x => dd (u b) σ x * dd (φ a) ρ x :=
    funext fun x => mul_comm _ _
  rw [e]
  have i2' : Integrable (fun x => dd (u b) σ x * dd (φ a) ρ x) := by
    simpa only [mul_comm] using h.int_T2 a ρ b σ
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h.int_T3 b σ ρ a) i2'
    (integrable_of_cs (by fun_prop) ((h.hφs a).mul_left (f := dd (u b) σ)))
    (fun x _ => ((h.C1_du b σ).differentiable (by norm_num)) x) (fun x _ => h.diff_φ a x)

end QAdmissible

/-- **First variation of a quadratic action.** -/
theorem quadratic_first_variation {C : ι → Fin 4 → ι → Fin 4 → ℝ} {J u φ : ι → X → ℝ}
    (h : QAdmissible J u φ) :
    deriv (qDeltaS C J u φ) 0 = ∫ x, ∑ c, qEL C J u c x * φ c x := by
  rw [h.deriv_qDeltaS C]
  -- the integrands as explicit sums
  set S1 : X → ℝ := fun x => ∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * (dd (u a) ρ x * dd (φ b) σ x)
  set S2 : X → ℝ := fun x => ∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * (dd (φ a) ρ x * dd (u b) σ x)
  set SA : X → ℝ := fun x => ∑ c, ∑ a, ∑ ρ, ∑ σ, C a ρ c σ * (dd (dd (u a) ρ) σ x * φ c x)
  set SB : X → ℝ := fun x => ∑ c, ∑ ρ, ∑ b, ∑ σ, C c ρ b σ * (dd (dd (u b) σ) ρ x * φ c x)
  set SJ : X → ℝ := fun x => ∑ c, J c x * φ c x
  have hL : qLin C J u φ = fun x => (1 / 2) * S1 x + (1 / 2) * S2 x - SJ x := rfl
  have hR : (fun x => ∑ c, qEL C J u c x * φ c x) = fun x => -(1 / 2) * (SA x + SB x) - SJ x := by
    funext x
    simp only [qEL, SA, SB, SJ, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, sub_mul, mul_assoc]
  have i1 : Integrable S1 := integrable_sum4 _ fun a ρ b σ => (h.int_T1 a ρ b σ).const_mul _
  have i2 : Integrable S2 := integrable_sum4 _ fun a ρ b σ => (h.int_T2 a ρ b σ).const_mul _
  have iA : Integrable SA := integrable_sum4 _ fun c a ρ σ => (h.int_T3 a ρ σ c).const_mul _
  have iB : Integrable SB := integrable_sum4 _ fun c ρ b σ => (h.int_T3 b σ ρ c).const_mul _
  have iJ : Integrable SJ := integrable_finsetSum _ fun c _ => h.int_Jφ c
  have iL : Integrable (fun x => (1 / 2) * S1 x + (1 / 2) * S2 x) :=
    (i1.const_mul _).add (i2.const_mul _)
  have iR : Integrable (fun x => -(1 / 2) * (SA x + SB x)) := (iA.add iB).const_mul _
  rw [hL, hR, integral_sub iL iJ, integral_sub iR iJ, integral_add (i1.const_mul _)
    (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add iA iB]
  have e1 : ∫ x, S1 x = -∫ x, SA x := by
    simp only [S1, SA]
    rw [integral_sum4 _ fun a ρ b σ => (h.int_T1 a ρ b σ).const_mul _,
      integral_sum4 _ fun c a ρ σ => (h.int_T3 a ρ σ c).const_mul _]
    simp_rw [integral_const_mul, h.ibp1]
    have reorder : ∀ F : ι → Fin 4 → ι → Fin 4 → ℝ,
        ∑ a, ∑ ρ, ∑ b, ∑ σ, F a ρ b σ = ∑ b, ∑ a, ∑ ρ, ∑ σ, F a ρ b σ := by
      intro F
      calc _ = ∑ a, ∑ b, ∑ ρ, ∑ σ, F a ρ b σ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [reorder]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have e2 : ∫ x, S2 x = -∫ x, SB x := by
    simp only [S2, SB]
    rw [integral_sum4 _ fun a ρ b σ => (h.int_T2 a ρ b σ).const_mul _,
      integral_sum4 _ fun c ρ b σ => (h.int_T3 b σ ρ c).const_mul _]
    simp_rw [integral_const_mul, h.ibp2]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [e1, e2]
  ring

theorem continuous_qEL {C : ι → Fin 4 → ι → Fin 4 → ℝ} {J u : ι → X → ℝ}
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (hJ : ∀ a, Continuous (J a)) (c : ι) :
    Continuous (qEL C J u c) := by
  have hc : ∀ a ρ σ, Continuous (dd (dd (u a) ρ) σ) := fun a ρ σ =>
    (contDiff_dd (contDiff_dd (hu a) (m := 1) (by norm_num) ρ) (m := 0) (by norm_num) σ).continuous
  unfold qEL
  have := hJ c
  fun_prop

/-- **Field equations of a quadratic action.** The first variation vanishes for every
smooth compactly supported variation if and only if `E_c = 0` at every point. -/
theorem quadratic_field_iff [DecidableEq ι] {C : ι → Fin 4 → ι → Fin 4 → ℝ} {J u : ι → X → ℝ}
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (hJ : ∀ a, Continuous (J a)) :
    (∀ φ : ι → X → ℝ, (∀ a, ContDiff ℝ (⊤ : ℕ∞) (φ a)) → (∀ a, HasCompactSupport (φ a)) →
        deriv (qDeltaS C J u φ) 0 = 0) ↔ ∀ c x, qEL C J u c x = 0 := by
  constructor
  · intro H c0
    have hc := continuous_qEL (C := C) hu hJ c0
    have hae : ∀ᵐ x ∂(volume : Measure X), qEL C J u c0 x = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable ?_
      intro g hg hgs
      let φ : ι → X → ℝ := fun c x => if c = c0 then g x else 0
      have hφ : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (φ c) := fun c => by
        by_cases hcc : c = c0
        · simpa [φ, hcc] using hg
        · simpa [φ, hcc] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : X => (0 : ℝ))
      have hφs : ∀ c, HasCompactSupport (φ c) := fun c => by
        by_cases hcc : c = c0
        · simpa [φ, hcc] using hgs
        · simp only [φ, hcc, ite_false]
          exact HasCompactSupport.zero
      have adm : QAdmissible J u φ :=
        ⟨hu, hJ, fun c => (hφ c).of_le (by exact_mod_cast le_top), hφs⟩
      have := H φ hφ hφs
      rw [quadratic_first_variation adm] at this
      simpa [φ, mul_comm] using this
    have : qEL C J u c0 = fun _ => 0 :=
      (Continuous.ae_eq_iff_eq volume hc continuous_const).mp hae
    exact fun x => congrFun this x
  · intro H φ hφ hφs
    have adm : QAdmissible J u φ :=
      ⟨hu, hJ, fun c => (hφ c).of_le (by exact_mod_cast le_top), hφs⟩
    rw [quadratic_first_variation adm]
    simp [H]

end QEG.Unification
