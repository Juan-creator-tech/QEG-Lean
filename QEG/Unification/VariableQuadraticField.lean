module

public import QEG.Unification.QuadraticField

@[expose] public section

/-!
# Field equations of a first-order quadratic action with variable coefficients

The coefficients `C a ρ b σ : ℝ⁴ → ℝ` may depend on the point, as they do on a general
metric (for Maxwell, `C = -√(-G) G^{μα} G^{νβ}` antisymmetrized). With the fluxes
`P_{bσ} = ∑ C a ρ b σ ∂_ρ u_a` and `P'_{aρ} = ∑ C a ρ b σ ∂_σ u_b`:

* `var_first_variation`: the derivative at `s = 0` of `∫ (L[u + sφ] - L[u])` is
  `∫ ∑_c E_c φ_c` with `E_c = -½ (∑_σ ∂_σ P_{cσ} + ∑_ρ ∂_ρ P'_{cρ}) - J_c`;
* `var_field_iff`: this first variation vanishes for every smooth compactly supported
  variation if and only if `E_c = 0` at every point.
-/

set_option linter.unusedSectionVars false

namespace QEG.Unification

open MeasureTheory QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

variable {ι : Type*} [Fintype ι]

/-- The quadratic density with variable coefficients. -/
noncomputable def vDens (C : ι → Fin 4 → ι → Fin 4 → X → ℝ) (J u : ι → X → ℝ) (x : X) : ℝ :=
  (1 / 2) * (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * dd (u a) ρ x * dd (u b) σ x)
    - ∑ a, J a x * u a x

noncomputable def vDeltaS (C : ι → Fin 4 → ι → Fin 4 → X → ℝ) (J u φ : ι → X → ℝ) (s : ℝ) : ℝ :=
  ∫ x, (vDens C J (qvary u φ s) x - vDens C J u x)

/-- First flux `P_{bσ} = ∑ C a ρ b σ ∂_ρ u_a`. -/
noncomputable def flux1 (C : ι → Fin 4 → ι → Fin 4 → X → ℝ) (u : ι → X → ℝ) (b : ι) (σ : Fin 4)
    (x : X) : ℝ := ∑ a, ∑ ρ, C a ρ b σ x * dd (u a) ρ x

/-- Second flux `P'_{aρ} = ∑ C a ρ b σ ∂_σ u_b`. -/
noncomputable def flux2 (C : ι → Fin 4 → ι → Fin 4 → X → ℝ) (u : ι → X → ℝ) (a : ι) (ρ : Fin 4)
    (x : X) : ℝ := ∑ b, ∑ σ, C a ρ b σ x * dd (u b) σ x

noncomputable def vLin (C : ι → Fin 4 → ι → Fin 4 → X → ℝ) (J u φ : ι → X → ℝ) (x : X) : ℝ :=
  (1 / 2) * (∑ b, ∑ σ, flux1 C u b σ x * dd (φ b) σ x) +
  (1 / 2) * (∑ a, ∑ ρ, flux2 C u a ρ x * dd (φ a) ρ x) - ∑ a, J a x * φ a x

noncomputable def vQuad (C : ι → Fin 4 → ι → Fin 4 → X → ℝ) (φ : ι → X → ℝ) (x : X) : ℝ :=
  (1 / 2) * (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * dd (φ a) ρ x * dd (φ b) σ x)

/-- The Euler–Lagrange expression. -/
noncomputable def vEL (C : ι → Fin 4 → ι → Fin 4 → X → ℝ) (J u : ι → X → ℝ) (c : ι) (x : X) : ℝ :=
  -(1 / 2) * ((∑ σ, dd (flux1 C u c σ) σ x) + ∑ ρ, dd (flux2 C u c ρ) ρ x) - J c x

theorem vdens_expand {C : ι → Fin 4 → ι → Fin 4 → X → ℝ} {J u φ : ι → X → ℝ}
    (hu : ∀ a, Differentiable ℝ (u a)) (hφ : ∀ a, Differentiable ℝ (φ a)) (s : ℝ) (x : X) :
    vDens C J (qvary u φ s) x - vDens C J u x = s * vLin C J u φ x + s ^ 2 * vQuad C φ x := by
  have hd : ∀ a ρ, dd (qvary u φ s a) ρ x = dd (u a) ρ x + s * dd (φ a) ρ x := fun a ρ =>
    dd_vary (hu a) (hφ a) s ρ x
  have h1 : (∑ b, ∑ σ, flux1 C u b σ x * dd (φ b) σ x) =
      ∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * (dd (u a) ρ x * dd (φ b) σ x) := by
    simp only [flux1, Finset.sum_mul]
    calc _ = ∑ b, ∑ a, ∑ σ, ∑ ρ, C a ρ b σ x * dd (u a) ρ x * dd (φ b) σ x :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ b, ∑ a, ∑ ρ, ∑ σ, C a ρ b σ x * dd (u a) ρ x * dd (φ b) σ x :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ ρ, ∑ σ, C a ρ b σ x * dd (u a) ρ x * dd (φ b) σ x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ a, ∑ ρ, flux2 C u a ρ x * dd (φ a) ρ x) =
      ∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * (dd (φ a) ρ x * dd (u b) σ x) := by
    simp only [flux2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => by ring
  have key : (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * (dd (u a) ρ x + s * dd (φ a) ρ x) *
        (dd (u b) σ x + s * dd (φ b) σ x)) =
      (∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * dd (u a) ρ x * dd (u b) σ x) +
      s * ((∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * (dd (u a) ρ x * dd (φ b) σ x)) +
        ∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * (dd (φ a) ρ x * dd (u b) σ x)) +
      s ^ 2 * ∑ a, ∑ ρ, ∑ b, ∑ σ, C a ρ b σ x * dd (φ a) ρ x * dd (φ b) σ x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => by ring
  have keyJ : (∑ a, J a x * (u a x + s * φ a x)) = (∑ a, J a x * u a x) + s * ∑ a, J a x * φ a x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [vDens, vLin, vQuad, hd, qvary]
  rw [key, keyJ, h1, h2]
  ring

/-- Standing hypotheses. -/
structure VAdmissible (C : ι → Fin 4 → ι → Fin 4 → X → ℝ) (J u φ : ι → X → ℝ) : Prop where
  hC : ∀ a ρ b σ, ContDiff ℝ 1 (C a ρ b σ)
  hu : ∀ a, ContDiff ℝ 2 (u a)
  hJ : ∀ a, Continuous (J a)
  hφ : ∀ a, ContDiff ℝ 1 (φ a)
  hφs : ∀ a, HasCompactSupport (φ a)

theorem contDiff_flux1 {C : ι → Fin 4 → ι → Fin 4 → X → ℝ} {u : ι → X → ℝ}
    (hC : ∀ a ρ b σ, ContDiff ℝ 1 (C a ρ b σ)) (hu : ∀ a, ContDiff ℝ 2 (u a)) (b : ι)
    (σ : Fin 4) : ContDiff ℝ 1 (flux1 C u b σ) := by
  unfold flux1
  have : ∀ a ρ, ContDiff ℝ 1 (fun x => C a ρ b σ x * dd (u a) ρ x) := fun a ρ =>
    (hC a ρ b σ).mul (contDiff_dd (hu a) (by norm_num) ρ)
  exact ContDiff.sum fun a _ => ContDiff.sum fun ρ _ => this a ρ

theorem contDiff_flux2 {C : ι → Fin 4 → ι → Fin 4 → X → ℝ} {u : ι → X → ℝ}
    (hC : ∀ a ρ b σ, ContDiff ℝ 1 (C a ρ b σ)) (hu : ∀ a, ContDiff ℝ 2 (u a)) (a : ι)
    (ρ : Fin 4) : ContDiff ℝ 1 (flux2 C u a ρ) := by
  unfold flux2
  have : ∀ b σ, ContDiff ℝ 1 (fun x => C a ρ b σ x * dd (u b) σ x) := fun b σ =>
    (hC a ρ b σ).mul (contDiff_dd (hu b) (by norm_num) σ)
  exact ContDiff.sum fun b _ => ContDiff.sum fun σ _ => this b σ

namespace VAdmissible

variable {C : ι → Fin 4 → ι → Fin 4 → X → ℝ} {J u φ : ι → X → ℝ} (h : VAdmissible C J u φ)
include h

theorem diff_u (a : ι) : Differentiable ℝ (u a) := (h.hu a).differentiable (by norm_num)
theorem diff_φ (a : ι) : Differentiable ℝ (φ a) := (h.hφ a).differentiable (by norm_num)
theorem cont_dφ (a : ι) (ρ : Fin 4) : Continuous (dd (φ a) ρ) :=
  (contDiff_dd (h.hφ a) (m := 0) (by norm_num) ρ).continuous

theorem int_Pφ {P : X → ℝ} (hP : Continuous P) (b : ι) (σ : Fin 4) :
    Integrable (fun x => P x * dd (φ b) σ x) := by
  have := h.cont_dφ b σ
  exact integrable_of_cs (by fun_prop) ((hasCompactSupport_dd (h.hφs b) σ).mul_left)

/-- Integration by parts against a `C¹` flux. -/
theorem ibp {P : X → ℝ} (hP : ContDiff ℝ 1 P) (b : ι) (σ : Fin 4) :
    ∫ x, P x * dd (φ b) σ x = -∫ x, dd P σ x * φ b x := by
  have hcP := hP.continuous
  have hdP : Continuous (dd P σ) := (contDiff_dd hP (m := 0) (by norm_num) σ).continuous
  have := h.cont_dφ b σ; have := (h.hφ b).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_of_cs (by fun_prop) ((h.hφs b).mul_left))
    (h.int_Pφ hcP b σ)
    (integrable_of_cs (by fun_prop) ((h.hφs b).mul_left (f := P)))
    (fun x _ => (hP.differentiable (by norm_num)) x) (fun x _ => h.diff_φ b x)

theorem int_dPφ {P : X → ℝ} (hP : ContDiff ℝ 1 P) (b : ι) (σ : Fin 4) :
    Integrable (fun x => dd P σ x * φ b x) := by
  have hdP : Continuous (dd P σ) := (contDiff_dd hP (m := 0) (by norm_num) σ).continuous
  have := (h.hφ b).continuous
  exact integrable_of_cs (by fun_prop) ((h.hφs b).mul_left)

theorem int_Jφ (a : ι) : Integrable (fun x => J a x * φ a x) := by
  have := h.hJ a; have := (h.hφ a).continuous
  exact integrable_of_cs (by fun_prop) ((h.hφs a).mul_left)

theorem int_vLin : Integrable (vLin C J u φ) := by
  unfold vLin
  refine (((integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun σ _ =>
    h.int_Pφ (contDiff_flux1 h.hC h.hu b σ).continuous b σ).const_mul _).add
    ((integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun ρ _ =>
    h.int_Pφ (contDiff_flux2 h.hC h.hu a ρ).continuous a ρ).const_mul _)).sub
    (integrable_finsetSum _ fun a _ => h.int_Jφ a)

theorem int_vQuad : Integrable (vQuad C φ) := by
  unfold vQuad
  refine Integrable.const_mul ?_ _
  refine integrable_sum4 _ fun a ρ b σ => ?_
  have := (h.hC a ρ b σ).continuous; have := h.cont_dφ a ρ; have := h.cont_dφ b σ
  exact integrable_of_cs (by fun_prop) ((hasCompactSupport_dd (h.hφs b) σ).mul_left)

theorem deriv_vDeltaS : deriv (vDeltaS C J u φ) 0 = ∫ x, vLin C J u φ x := by
  set A := ∫ x, vLin C J u φ x
  set B := ∫ x, vQuad C φ x
  have hfun : vDeltaS C J u φ = fun s => s * A + s ^ 2 * B := by
    funext s
    unfold vDeltaS
    simp_rw [vdens_expand h.diff_u h.diff_φ]
    rw [integral_add (h.int_vLin.const_mul s) (h.int_vQuad.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s * A) A 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const A
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * B) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const B
  simpa using (h1.fun_add h2).deriv

end VAdmissible

theorem integral_sum2 {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (F : κ₁ → κ₂ → X → ℝ) (h : ∀ i j, Integrable (F i j)) :
    ∫ x, ∑ i, ∑ j, F i j x = ∑ i, ∑ j, ∫ x, F i j x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

/-- **First variation with variable coefficients.** -/
theorem var_first_variation {C : ι → Fin 4 → ι → Fin 4 → X → ℝ} {J u φ : ι → X → ℝ}
    (h : VAdmissible C J u φ) :
    deriv (vDeltaS C J u φ) 0 = ∫ x, ∑ c, vEL C J u c x * φ c x := by
  rw [h.deriv_vDeltaS]
  have c1 := contDiff_flux1 h.hC h.hu
  have c2 := contDiff_flux2 h.hC h.hu
  set S1 : X → ℝ := fun x => ∑ b, ∑ σ, flux1 C u b σ x * dd (φ b) σ x
  set S2 : X → ℝ := fun x => ∑ a, ∑ ρ, flux2 C u a ρ x * dd (φ a) ρ x
  set SA : X → ℝ := fun x => ∑ c, ∑ σ, dd (flux1 C u c σ) σ x * φ c x
  set SB : X → ℝ := fun x => ∑ c, ∑ ρ, dd (flux2 C u c ρ) ρ x * φ c x
  set SJ : X → ℝ := fun x => ∑ c, J c x * φ c x
  have hL : vLin C J u φ = fun x => (1 / 2) * S1 x + (1 / 2) * S2 x - SJ x := rfl
  have hR : (fun x => ∑ c, vEL C J u c x * φ c x) = fun x => -(1 / 2) * (SA x + SB x) - SJ x := by
    funext x
    simp only [vEL, SA, SB, SJ, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Finset.sum_mul, mul_add, add_mul, sub_mul, mul_assoc]
  have i1 : Integrable S1 := integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun σ _ =>
    h.int_Pφ (c1 b σ).continuous b σ
  have i2 : Integrable S2 := integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun ρ _ =>
    h.int_Pφ (c2 a ρ).continuous a ρ
  have iA : Integrable SA := integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun σ _ =>
    h.int_dPφ (c1 c σ) c σ
  have iB : Integrable SB := integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun ρ _ =>
    h.int_dPφ (c2 c ρ) c ρ
  have iJ : Integrable SJ := integrable_finsetSum _ fun c _ => h.int_Jφ c
  have iL : Integrable (fun x => (1 / 2) * S1 x + (1 / 2) * S2 x) :=
    (i1.const_mul _).add (i2.const_mul _)
  have iR : Integrable (fun x => -(1 / 2) * (SA x + SB x)) := (iA.add iB).const_mul _
  rw [hL, hR, integral_sub iL iJ, integral_sub iR iJ, integral_add (i1.const_mul _)
    (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add iA iB]
  have e1 : ∫ x, S1 x = -∫ x, SA x := by
    simp only [S1, SA]
    rw [integral_sum2 _ fun b σ => h.int_Pφ (c1 b σ).continuous b σ,
      integral_sum2 _ fun c σ => h.int_dPφ (c1 c σ) c σ]
    simp_rw [h.ibp (c1 _ _)]
    simp [Finset.sum_neg_distrib]
  have e2 : ∫ x, S2 x = -∫ x, SB x := by
    simp only [S2, SB]
    rw [integral_sum2 _ fun a ρ => h.int_Pφ (c2 a ρ).continuous a ρ,
      integral_sum2 _ fun c ρ => h.int_dPφ (c2 c ρ) c ρ]
    simp_rw [h.ibp (c2 _ _)]
    simp [Finset.sum_neg_distrib]
  rw [e1, e2]
  ring

theorem continuous_vEL {C : ι → Fin 4 → ι → Fin 4 → X → ℝ} {J u : ι → X → ℝ}
    (hC : ∀ a ρ b σ, ContDiff ℝ 1 (C a ρ b σ)) (hu : ∀ a, ContDiff ℝ 2 (u a))
    (hJ : ∀ a, Continuous (J a)) (c : ι) : Continuous (vEL C J u c) := by
  have h1 : ∀ σ, Continuous (dd (flux1 C u c σ) σ) := fun σ =>
    (contDiff_dd (contDiff_flux1 hC hu c σ) (m := 0) (by norm_num) σ).continuous
  have h2 : ∀ ρ, Continuous (dd (flux2 C u c ρ) ρ) := fun ρ =>
    (contDiff_dd (contDiff_flux2 hC hu c ρ) (m := 0) (by norm_num) ρ).continuous
  unfold vEL
  have := hJ c
  fun_prop

/-- **Field equations with variable coefficients.** -/
theorem var_field_iff [DecidableEq ι] {C : ι → Fin 4 → ι → Fin 4 → X → ℝ} {J u : ι → X → ℝ}
    (hC : ∀ a ρ b σ, ContDiff ℝ 1 (C a ρ b σ))
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (hJ : ∀ a, Continuous (J a)) :
    (∀ φ : ι → X → ℝ, (∀ a, ContDiff ℝ (⊤ : ℕ∞) (φ a)) → (∀ a, HasCompactSupport (φ a)) →
        deriv (vDeltaS C J u φ) 0 = 0) ↔ ∀ c x, vEL C J u c x = 0 := by
  constructor
  · intro H c0
    have hc := continuous_vEL hC hu hJ c0
    have hae : ∀ᵐ x ∂(volume : Measure X), vEL C J u c0 x = 0 := by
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
      have adm : VAdmissible C J u φ :=
        ⟨hC, hu, hJ, fun c => (hφ c).of_le (by exact_mod_cast le_top), hφs⟩
      have := H φ hφ hφs
      rw [var_first_variation adm] at this
      simpa [φ, mul_comm] using this
    have : vEL C J u c0 = fun _ => 0 :=
      (Continuous.ae_eq_iff_eq volume hc continuous_const).mp hae
    exact fun x => congrFun this x
  · intro H φ hφ hφs
    have adm : VAdmissible C J u φ :=
      ⟨hC, hu, hJ, fun c => (hφ c).of_le (by exact_mod_cast le_top), hφs⟩
    rw [var_first_variation adm]
    simp [H]

end QEG.Unification
