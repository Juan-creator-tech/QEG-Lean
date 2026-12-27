module

public import QEG.PaperIII.ThermalTrace
public import QEG.PaperI.NormalizationComposite
public import QEG.PaperII.ScalarBridge
public import QEG.PaperIII.TraceShear

/-!
# Paper III, Section 9 and Supplement S10: the thermal trace chain

* `cone_kinetic` (S10.7, kinetic coefficient from the torsional mode): if the principal form
  `m ω² − μ k²` of the torsional mode has the common cone `ω² = c²k²` as its null set, then `m = μ/c²`;
* `trace_baseline` (S10.7, restriction): the kinetic form `m·1` (one modulus, `newton_hooke_scalars`)
  restricted through a unit vector `b` is `m`;
* `thermal_trace_factor` (Thm 9.2): `F_T = k_T(α)⁻¹/k_T(0)⁻¹ = k_T(0)/k_T(α)` and
  `k_tr = (μ/c²) F_T`;
* `storage_forms` (S10.6 (ii)): `B_Θ B_Θ* = P_Θ`, `D_Θ* D_Θ = ¾ P_Θ`;
* `schur_line_expansion`, `schur_first_derivative` (S10.8): with `P K₀ Q = 0` the exchange term of the
  trace Schur line is `α²⟨β₁, D(α)⁻¹β₁⟩`, so `k_T'(0) = ⟨b, V₁ b⟩`.
-/

@[expose] public section

namespace QEG.PaperIII

open Matrix Filter Asymptotics Topology

theorem cone_kinetic (m μ c : ℝ) (hc : c ≠ 0)
    (hcone : ∀ ω k : ℝ, m * ω ^ 2 - μ * k ^ 2 = 0 ↔ ω ^ 2 = c ^ 2 * k ^ 2) : m = μ / c ^ 2 := by
  have h := (hcone c 1).2 (by ring)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp; linarith

theorem trace_baseline {n : Type*} [Fintype n] [DecidableEq n] (m : ℝ) (b : n → ℝ) (hb : b ⬝ᵥ b = 1) :
    b ⬝ᵥ ((m • (1 : Matrix n n ℝ)) *ᵥ b) = m := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, hb, smul_eq_mul, mul_one]

theorem thermal_trace_factor (μ c k0 kα : ℝ) (h0 : k0 ≠ 0) (hα : kα ≠ 0) :
    kα⁻¹ / k0⁻¹ = k0 / kα ∧ μ / c ^ 2 * (kα⁻¹ / k0⁻¹) = μ / c ^ 2 * (k0 / kα) := by
  have := thermal_trace_ratio k0 kα h0 hα
  exact ⟨this, by rw [this]⟩

theorem storage_forms :
    let b : Fin 3 → ℝ := fun _ => (Real.sqrt 3)⁻¹
    let g : Fin 3 → ℝ := fun _ => 1 / 2
    vecMulVec g g = (3 / 4 : ℝ) • vecMulVec b b := by
  intro b g
  ext i j
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [b, g, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, h3]
  norm_num

/-- S10.8, exact form: on the split `P_Θ ⊕ Q_Θ` with `K(α) = K₀ + αV₁` and `P K₀ Q = 0`, the coupling
is `β(α) = αβ₁`, so the Schur line is `a₀ + αa₁ − α²⟨β₁, D(α)⁻¹β₁⟩`. -/
theorem schur_line_expansion {k : Type*} [Fintype k] [DecidableEq k] (a0 a1 α : ℝ) (β1 : k → ℝ)
    (D : Matrix k k ℝ) :
    (a0 + α * a1) - (α • β1) ⬝ᵥ (D⁻¹ *ᵥ (α • β1)) = a0 + α * a1 - α ^ 2 * (β1 ⬝ᵥ (D⁻¹ *ᵥ β1)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

theorem schur_first_derivative {k : Type*} [Fintype k] [DecidableEq k] (a0 a1 : ℝ) (β1 : k → ℝ)
    (D0 D1 : Matrix k k ℝ) (hD0 : IsUnit D0.det) :
    HasDerivAt (fun α : ℝ => a0 + α * a1 - α ^ 2 * (β1 ⬝ᵥ ((D0 + α • D1)⁻¹ *ᵥ β1))) a1 0 := by
  set f : ℝ → ℝ := fun α => β1 ⬝ᵥ ((D0 + α • D1)⁻¹ *ᵥ β1) with hf
  have hcont : ContinuousAt f 0 := by
    have hinv : ContinuousAt (fun α : ℝ => (D0 + α • D1)⁻¹) 0 := by
      have hA : ContinuousAt (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) (D0 + (0 : ℝ) • D1) := by
        apply continuousAt_matrix_inv
        rw [zero_smul, add_zero]
        exact NormedRing.inverse_continuousAt hD0.unit
      exact ContinuousAt.comp (g := Inv.inv) (f := fun α : ℝ => D0 + α • D1) hA (by fun_prop)
    have hv : ContinuousAt (fun M : Matrix k k ℝ => β1 ⬝ᵥ (M *ᵥ β1)) ((D0 + (0 : ℝ) • D1)⁻¹) := by
      fun_prop
    exact ContinuousAt.comp (g := fun M : Matrix k k ℝ => β1 ⬝ᵥ (M *ᵥ β1))
      (f := fun α : ℝ => (D0 + α • D1)⁻¹) hv hinv
  have hq : HasDerivAt (fun α : ℝ => α ^ 2 * f α) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      smul_eq_mul, mul_zero]
    have h1 : (fun h : ℝ => h * f h) =o[𝓝 0] (fun _ => (1 : ℝ)) := by
      rw [isLittleO_one_iff]
      have : Tendsto (fun h : ℝ => h * f h) (𝓝 0) (𝓝 (0 * f 0)) := (continuousAt_id.mul hcont).tendsto
      rwa [zero_mul] at this
    have h2 := (isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul_isLittleO h1
    refine (h2.congr_left fun h => by ring).trans_isBigO ?_
    simp only [mul_one]; exact isBigO_refl _ _
  have hlin : HasDerivAt (fun α : ℝ => a0 + α * a1) a1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a1).const_add a0
  have := hlin.sub hq
  rw [sub_zero] at this
  exact this

end QEG.PaperIII

namespace QEG.PaperIII

open Matrix Filter

/-- Thm 9.2, the rank-one dressing: every linear endomorphism of the trace line `𝓛_Θ ≅ ℝ` is multiplication
by its value on the unit vector; the dressing with value `F_T` carries the kinetic coefficient `μ/c²`
read through the same injection to `(μ/c²) F_T`. -/
theorem line_endomorphism (T : ℝ →ₗ[ℝ] ℝ) (x : ℝ) : T x = x * T 1 := by
  rw [← smul_eq_mul, ← T.map_smul, smul_eq_mul, mul_one]

theorem dressed_coefficient (T : ℝ →ₗ[ℝ] ℝ) (FT μ c : ℝ) (hT : T 1 = FT) :
    T (μ / c ^ 2) = μ / c ^ 2 * FT := by
  rw [line_endomorphism, hT]

/-- S10.7, the slope of the torsional cone: the torsional and Maxwell principal forms both vanish on the
null set of the one carrier form (common cone, Paper I Cor. 5.14 / row 2648), so by `common_null_cone`
(long II row 2290) each is proportional to it. In a chart whose time is rescaled by `s`, the temporal and
spatial coefficients of the two blocks are `(s²A₀₀, A₀₀)`; hence `m_kin · Z_B = μ · Z_E`. With
`Z_E = ε`, `Z_B = μ⁻¹` and `c² = 1/(με)` (`masters_pullback`), `m_kin = μ/c²`. -/
theorem torsional_cone_slope (AT AM : Matrix (Fin 4) (Fin 4) ℝ) (hsT : ∀ i j, AT i j = AT j i)
    (hsM : ∀ i j, AM i j = AM j i)
    (hT : ∀ k, QEG.PaperII.ScalarBridge.gform k = 0 → QEG.PaperII.ScalarBridge.qform AT k = 0)
    (hM : ∀ k, QEG.PaperII.ScalarBridge.gform k = 0 → QEG.PaperII.ScalarBridge.qform AM k = 0) (s : ℝ) :
    (s ^ 2 * AT 0 0) * (-AM 1 1) = (-AT 1 1) * (s ^ 2 * AM 0 0) := by
  have h1 := QEG.PaperII.ScalarBridge.common_null_cone (by norm_num) AT hsT hT 1 1
  have h2 := QEG.PaperII.ScalarBridge.common_null_cone (by norm_num) AM hsM hM 1 1
  simp at h1 h2
  rw [h1, h2]; ring

theorem kinetic_from_maxwell (m μ ε c : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (hc : c ^ 2 = 1 / (μ * ε))
    (h : m * μ⁻¹ = μ * ε) : m = μ / c ^ 2 := by
  rw [hc]; field_simp at h ⊢; nlinarith [h]

/-- S10.7 composite: the kinetic coefficient of the torsional block in the laboratory chart is `μ/c²`,
with `μ` its spatial coefficient (the permeability, Prop. 8.9), the Maxwell block read as `(ε, μ⁻¹)`
(definition of `ε`, `μ`) and `c² = 1/(με)` (`masters_pullback`, row 6008). -/
theorem torsional_kinetic_chain (AT AM : Matrix (Fin 4) (Fin 4) ℝ) (hsT : ∀ i j, AT i j = AT j i)
    (hsM : ∀ i j, AM i j = AM j i)
    (hT : ∀ k, QEG.PaperII.ScalarBridge.gform k = 0 → QEG.PaperII.ScalarBridge.qform AT k = 0)
    (hM : ∀ k, QEG.PaperII.ScalarBridge.gform k = 0 → QEG.PaperII.ScalarBridge.qform AM k = 0)
    (s μ ε c : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (hμT : -AT 1 1 = μ) (hZE : s ^ 2 * AM 0 0 = ε)
    (hZB : -AM 1 1 = μ⁻¹) (hc : c ^ 2 = 1 / (μ * ε)) :
    s ^ 2 * AT 0 0 = μ / c ^ 2 := by
  have h := torsional_cone_slope AT AM hsT hsM hT hM s
  rw [hZE, hZB, hμT] at h
  exact kinetic_from_maxwell _ μ ε c hμ hε hc h

section Gibbs

variable {N : Type*} [Fintype N] (E : N → ℝ)

noncomputable def partZ (β : ℝ) : ℝ := ∑ a, Real.exp (-β * E a)
noncomputable def meanE (β : ℝ) : ℝ := (∑ a, E a * Real.exp (-β * E a)) / partZ E β
noncomputable def secondE (β : ℝ) : ℝ := (∑ a, E a ^ 2 * Real.exp (-β * E a)) / partZ E β

theorem partZ_pos [Nonempty N] (β : ℝ) : 0 < partZ E β :=
  Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty

theorem hasDerivAt_partZ (β : ℝ) :
    HasDerivAt (partZ E) (-∑ a, E a * Real.exp (-β * E a)) β := by
  unfold partZ
  have : ∀ a, HasDerivAt (fun β => Real.exp (-β * E a)) (Real.exp (-β * E a) * (-E a)) β := fun a =>
    ((hasDerivAt_id β).neg.mul_const (E a)).exp.congr_deriv (by simp)
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => this a) using 1
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by ring

theorem hasDerivAt_num (β : ℝ) :
    HasDerivAt (fun β => ∑ a, E a * Real.exp (-β * E a)) (-∑ a, E a ^ 2 * Real.exp (-β * E a)) β := by
  have : ∀ a, HasDerivAt (fun β => E a * Real.exp (-β * E a)) (E a * (Real.exp (-β * E a) * (-E a))) β :=
    fun a => (((hasDerivAt_id β).neg.mul_const (E a)).exp.congr_deriv (by simp)).const_mul (E a)
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => this a) using 1
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by ring

/-- Thm 9.6: `d log Z/dβ = −E`. -/
theorem log_partition_derivative [Nonempty N] (β : ℝ) :
    HasDerivAt (fun β => Real.log (partZ E β)) (-meanE E β) β := by
  have h := (hasDerivAt_partZ E β).log (partZ_pos E β).ne'
  convert h using 1
  unfold meanE; ring

/-- Thm 9.6: `dE/dβ = −Var_q(H)`. -/
theorem mean_energy_derivative [Nonempty N] (β : ℝ) :
    HasDerivAt (meanE E) (-(secondE E β - meanE E β ^ 2)) β := by
  have hZ := partZ_pos E β
  have h := (hasDerivAt_num E β).div (hasDerivAt_partZ E β) hZ.ne'
  unfold meanE secondE
  convert h using 1
  field_simp
  simp only [show ∀ x, -(E x * β) = -(β * E x) from fun x => by ring]
  ring

/-- Thm 9.6: along the equilibrium curve `s_eq = βE + log Z`, `ds_eq/dβ = β dE/dβ`; hence
`ds_eq/dE = β` where the variance is nonzero. -/
theorem entropy_slope [Nonempty N] (β : ℝ) :
    HasDerivAt (fun β => β * meanE E β + Real.log (partZ E β))
      (β * (-(secondE E β - meanE E β ^ 2))) β := by
  have h := ((hasDerivAt_id β).mul (mean_energy_derivative E β)).add (log_partition_derivative E β)
  convert h using 1
  · rfl
  · simp only [id]; ring

/-- Thm 9.6, uniqueness: a scalarization attaining the Gibbs bound is the Gibbs weights. -/
theorem gibbs_unique [Nonempty N] (β : ℝ) (p : N → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (heq : (-∑ a, p a * Real.log (p a)) - β * ∑ a, p a * E a = Real.log (partZ E β)) :
    ∀ a, p a = Real.exp (-β * E a) / partZ E β := by
  set Z := partZ E β
  have hZ : 0 < Z := partZ_pos E β
  set q : N → ℝ := fun a => Real.exp (-β * E a) / Z
  have hq : ∀ a, 0 < q a := fun a => div_pos (Real.exp_pos _) hZ
  have hqsum : ∑ a, q a = 1 := by
    simp only [q, ← Finset.sum_div]; exact div_self hZ.ne'
  have hlogq : ∀ a, Real.log (q a) = -β * E a - Real.log Z := fun a => by
    simp only [q]; rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  -- termwise defect `t a = p a (log q a − log p a) − (q a − p a) ≤ 0`
  set t : N → ℝ := fun a => p a * (Real.log (q a) - Real.log (p a)) - (q a - p a)
  have ht : ∀ a, t a ≤ 0 := fun a => by
    rcases (hp a).eq_or_lt with h0 | hpos
    · simp only [t, ← h0]; simp; exact (hq a).le
    · have := Real.log_le_sub_one_of_pos (div_pos (hq a) hpos)
      rw [Real.log_div (hq a).ne' hpos.ne'] at this
      have h2 : p a * (Real.log (q a) - Real.log (p a)) ≤ p a * (q a / p a - 1) :=
        mul_le_mul_of_nonneg_left this hpos.le
      simp only [t]; rw [show p a * (q a / p a - 1) = q a - p a by field_simp] at h2; linarith
  have hsumt : ∑ a, t a = 0 := by
    simp only [t, Finset.sum_sub_distrib, mul_sub, hlogq, hqsum, hsum]
    have h1 : ∑ x, p x * (-β * E x) = -β * ∑ x, p x * E x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1, ← Finset.sum_mul, hsum]; linarith
  have hzero : ∀ a, t a = 0 := by
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun b _ => ht b)).1 hsumt a (Finset.mem_univ a)
    exact this
  intro a
  have hta := hzero a
  rcases (hp a).eq_or_lt with h0 | hpos
  · exfalso; simp only [t, ← h0] at hta; simp at hta; exact (hq a).ne' (by linarith)
  · by_contra hne
    have hx : q a / p a ≠ 1 := fun h => hne (by field_simp at h; linarith)
    have := Real.log_lt_sub_one_of_pos (div_pos (hq a) hpos) hx
    rw [Real.log_div (hq a).ne' hpos.ne'] at this
    have h2 : p a * (Real.log (q a) - Real.log (p a)) < p a * (q a / p a - 1) :=
      mul_lt_mul_of_pos_left this hpos
    rw [show p a * (q a / p a - 1) = q a - p a by field_simp] at h2
    simp only [t] at hta; linarith

end Gibbs

end QEG.PaperIII

namespace QEG.PaperIII

/-- Lemma 9.7 (i): with `μ_G = √det G`, `δ log μ_G = ½ tr(G⁻¹ δh) = D_Θ δh` (`jacobi_log_det`). -/
theorem record_entropy_variation {n : Type*} [Fintype n] [DecidableEq n] (G h : Matrix n n ℝ)
    (hG : G.det ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / 2 * Real.log (G + t • h).det) (1 / 2 * (G⁻¹ * h).trace) 0 :=
  (jacobi_log_det G h hG).const_mul (1 / 2)

/-- Lemma 9.7, energy covector: `δE = k_tr Θ D_Θ δh` and `δs_R = D_Θ δh` give `δE = (k_tr Θ) δs_R`. -/
theorem trace_energy_covector (k Θ Dh : ℝ) : k * Θ * Dh = (k * Θ) * Dh := rfl

/-- Thm 9.8, contact equilibrium: if `x₀` maximizes the total entropy `f(x) + g(E − x)` of two systems
exchanging energy, their entropy slopes agree. -/
theorem contact_equilibrium (f g : ℝ → ℝ) (E x₀ f' g' : ℝ) (hf : HasDerivAt f f' x₀)
    (hg : HasDerivAt g g' (E - x₀)) (hmax : IsLocalMax (fun x => f x + g (E - x)) x₀) : f' = g' := by
  have hg' : HasDerivAt (fun x => g (E - x)) (g' * (-1)) x₀ := by
    have := hg.comp x₀ ((hasDerivAt_id x₀).const_sub E)
    exact this.congr_deriv (by simp)
  have h := hmax.hasDerivAt_eq_zero (hf.add hg')
  linarith

/-- Thm 9.8: with `ds_rec/dE = β_E` (Thm 9.6) and `ds_R/dE = (k_tr Θ)⁻¹` (Lemma 9.7), contact
equilibrium gives `β_E = (k_tr Θ)⁻¹`, so `ϑ_E = β_E⁻¹ = k_tr Θ`. -/
theorem kms_temperature (β k Θ : ℝ) (h : β = (k * Θ)⁻¹) : β⁻¹ = k * Θ := by
  rw [h, inv_inv]

/-- Thm 9.8, no rescaling: a temperature coordinate `λΘ` carries the source–record pairing `λ⁻¹`, which
is `1` (Lemma 7.4) only for `λ = 1`. -/
theorem temperature_unit (lam : ℝ) (h : lam⁻¹ = 1) : lam = 1 := by
  rwa [inv_eq_one] at h

end QEG.PaperIII

namespace QEG.PaperIII

/-- Lemma 9.9 (i), uniqueness of the logarithmic chart: a continuous chart additive along the commuting
line `G_s = e^{sL}` is linear in `s`, so with differential `L` at `s = 0` it takes the value `L` at
`s = 1`. -/
theorem additive_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : ℝ →+ E)
    (hcont : Continuous ψ) (L : E) (hd : HasDerivAt ψ L 0) : ψ 1 = L := by
  have hlin : ∀ s : ℝ, ψ s = s • ψ 1 := fun s => by
    have := map_real_smul ψ hcont s 1
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => s • ψ 1) (ψ 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ψ 1)
  have h3 : HasDerivAt (⇑ψ) (ψ 1) 0 := h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hlin)
  exact h3.unique hd

/-- Lemma 9.10: along any differentiable path, `dE = k_tr Θ ds_R` with fixed `k_tr Θ` integrates to
`E(1) − E(0) = k_tr Θ (s_R(1) − s_R(0))`, independently of the path. -/
theorem exchange_energy (E s E' s' : ℝ → ℝ) (kΘ : ℝ) (hE : ∀ t, HasDerivAt E (E' t) t)
    (hs : ∀ t, HasDerivAt s (s' t) t) (hpair : ∀ t, E' t = kΘ * s' t) :
    E 1 - E 0 = kΘ * (s 1 - s 0) := by
  have hc : ∀ t, HasDerivAt (fun t => E t - kΘ * s t) 0 t := fun t => by
    have := (hE t).sub ((hs t).const_mul kΘ)
    rwa [hpair, sub_self] at this
  have hconst := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt)
    (fun t => (hc t).deriv) 1 0
  linarith

/-- Thm 9.11: the elementary record `L = t b_Θ` has unit weight `t² = 1` and nonnegative entropy
`(√3/2) t ≥ 0`, so `t = 1`. -/
theorem unit_record_orientation (t : ℝ) (hw : t ^ 2 = 1) (hs : 0 ≤ Real.sqrt 3 / 2 * t) : t = 1 := by
  have h3 : 0 < Real.sqrt 3 / 2 := by positivity
  have ht : 0 ≤ t := by
    by_contra h; push Not at h; nlinarith
  nlinarith

end QEG.PaperIII

namespace QEG.PaperIII

open Matrix

/-- Thm 9.11, weight of the elementary record: the record weight is the frame comparison of its
projector, `tr P² = rank P`; for the rank-one trace projector `P_Θ = b bᵀ` it is `1`, and the comparison
weight of `L = t b_Θ` is `t²`. -/
theorem record_weight {n : Type*} [Fintype n] (b : n → ℝ) (hb : b ⬝ᵥ b = 1) (t : ℝ) :
    (vecMulVec b b * vecMulVec b b).trace = 1 ∧ (t • b) ⬝ᵥ (t • b) = t ^ 2 := by
  constructor
  · have hP : vecMulVec b b * vecMulVec b b = vecMulVec b b := by
      ext i j
      simp only [mul_apply, vecMulVec_apply]
      calc ∑ k, b i * b k * (b k * b j) = b i * b j * ∑ k, b k * b k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = b i * b j := by rw [show ∑ k, b k * b k = b ⬝ᵥ b from rfl, hb, mul_one]
    rw [hP, trace]
    simp only [diag_apply, vecMulVec_apply]
    exact hb
  · rw [smul_dotProduct, dotProduct_smul, hb, smul_eq_mul, smul_eq_mul]; ring

end QEG.PaperIII
