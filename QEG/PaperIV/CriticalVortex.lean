module

public import Mathlib
public import QEG.Cited.AbelianHiggs
public import QEG.StaticReturn

/-!
# Paper IV: the critical vortex of the charged plane

The charged plane at critical coupling (`8c₄K = κ²`, `bps_condition`) in the chart `x' = c x`,
`c²K = κv²`, is the normalized Abelian–Higgs model at `λ = 1` (`density_scale`, `energy_scale`:
`T = κv² T_norm`). The classical theorems on that model are cited in `QEG.Cited.AbelianHiggs` and
enter as hypotheses; what is proved here is their applicability and its consequences:

* `bogomolny_bound`: flux `2πn`, `T ≥ πκv²|n|`, equality exactly on the Bogomolny equations;
* `critical_vortex`: existence for every divisor, energy `πκv²|d|`, minimality in the flux class,
  uniqueness up to gauge (Taubes);
* `critical_points_bogomolny`: every finite-energy critical point is a Bogomolny solution
  (Taubes' equivalence);
* `charge_conjugation_vortex`: conjugation exchanges the two signs at equal energy;
* `zero_modes_dim`: the zero modes of the gauge-fixed linearized system form a space of dimension
  `2|d|` (Weinberg).
-/

@[expose] public section
open MeasureTheory QEG.Cited
open scoped ContDiff

namespace QEG.PaperIV
namespace Vortex

lemma pd_comp_smul {f : E2 → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (w x : E2) :
    pd w (fun y => f (c • y)) x = c * pd w f (c • x) := by
  have h : HasFDerivAt (fun y => f (c • y)) ((fderiv ℝ f (c • x)).comp (c • ContinuousLinearMap.id ℝ E2)) x :=
    (hf (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  unfold pd; rw [h.fderiv]; simp

lemma pd_const_mul {f : E2 → ℝ} (hf : Differentiable ℝ f) (k : ℝ) (w x : E2) :
    pd w (fun y => k * f y) x = k * pd w f x := by
  have h : HasFDerivAt (fun y => k * f y) (k • fderiv ℝ f x) x := (hf x).hasFDerivAt.const_mul k
  unfold pd; rw [h.fderiv]; simp

/-- Rescaling `x ↦ c x` of a normalized field to the QEG chart: `Y = vΦ(cx)`, `a = c a'(cx)`. -/
noncomputable def scale (c v : ℝ) (F : AHField) : AHField where
  y₁ := fun x => v * F.y₁ (c • x)
  y₂ := fun x => v * F.y₂ (c • x)
  a₁ := fun x => c * F.a₁ (c • x)
  a₂ := fun x => c * F.a₂ (c • x)

lemma pd_scaled {f : E2 → ℝ} (hf : Differentiable ℝ f) (k c : ℝ) (w x : E2) :
    pd w (fun y => k * f (c • y)) x = k * c * pd w f (c • x) := by
  have hd : Differentiable ℝ (fun y => f (c • y)) := fun y =>
    (hf (c • y)).comp y ((differentiableAt_id).const_smul c)
  rw [pd_const_mul hd k w x, pd_comp_smul hf c w x]; ring

section Scale
variable (c v : ℝ) (F : AHField) (hF : F.Regular)
include hF

lemma scale_parts (x : E2) :
    (scale c v F).D1r x = v * c * F.D1r (c • x) ∧ (scale c v F).D1i x = v * c * F.D1i (c • x) ∧
    (scale c v F).D2r x = v * c * F.D2r (c • x) ∧ (scale c v F).D2i x = v * c * F.D2i (c • x) ∧
    (scale c v F).B x = c ^ 2 * F.B (c • x) ∧ (scale c v F).q x = v ^ 2 * F.q (c • x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  have d1 := h1.differentiable (by norm_num); have d2 := h2.differentiable (by norm_num)
  have d3 := h3.differentiable (by norm_num); have d4 := h4.differentiable (by norm_num)
  simp only [AHField.D1r, AHField.D1i, AHField.D2r, AHField.D2i, AHField.B, AHField.q, scale]
  rw [pd_scaled d1, pd_scaled d2, pd_scaled d1, pd_scaled d2, pd_scaled d3, pd_scaled d4]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end Scale

lemma integral_comp_smul_E2 (g : E2 → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x, g (c • x) = (c ^ 2)⁻¹ * ∫ x, g x := by
  rw [Measure.integral_comp_smul]
  have : Module.finrank ℝ E2 = 2 := by simp [Module.finrank_prod]
  rw [this, smul_eq_mul, abs_of_pos (by positivity)]

lemma integrable_comp_smul_E2 {g : E2 → ℝ} (hg : Integrable g) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x => g (c • x)) :=
  hg.comp_smul hc

lemma integrable_comp_smul_E2_iff {g : E2 → ℝ} {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x => g (c • x)) ↔ Integrable g := by
  constructor
  · intro h
    have := h.comp_smul (inv_ne_zero hc)
    simpa [smul_smul, mul_inv_cancel₀ hc] using this
  · exact fun h => h.comp_smul hc


/-- Parameters of the charged plane at critical coupling, in the chart with `c = μ_b = 1/ℓ`:
`c²K = κv²` (definition of `ℓ`) and `8c₄K = κ²` (critical coupling, `bps_condition`). -/
structure CriticalData where
  K : ℝ
  κ : ℝ
  c₄ : ℝ
  v : ℝ
  c : ℝ
  hK : 0 < K
  hκ : 0 < κ
  hv : 0 < v
  hc : 0 < c
  hscale : c ^ 2 * K = κ * v ^ 2
  hcrit : 8 * c₄ * K = κ ^ 2

namespace CriticalData
variable (P : CriticalData)

/-- The Abelian–Higgs density of the charged plane, `K/2 B² + κ/2 |DY|² + c₄(|Y|² - v²)²`. -/
noncomputable def density (G : AHField) (x : E2) : ℝ :=
  P.K / 2 * G.B x ^ 2 + P.κ / 2 * (G.D1r x ^ 2 + G.D1i x ^ 2 + G.D2r x ^ 2 + G.D2i x ^ 2)
    + P.c₄ * (G.q x - P.v ^ 2) ^ 2

noncomputable def energy (G : AHField) : ℝ := ∫ x, P.density G x

/-- Bogomolny equations in the QEG chart: `D₊Y = 0`, `B = κ/(2K)(v² - |Y|²)`. -/
def BogomolnyPlus (G : AHField) : Prop :=
  ∀ x, G.D1r x - G.D2i x = 0 ∧ G.D1i x + G.D2r x = 0 ∧ G.B x = P.κ / (2 * P.K) * (P.v ^ 2 - G.q x)

/-- The inverse rescaling. -/
noncomputable def unscale (G : AHField) : AHField where
  y₁ := fun x => P.v⁻¹ * G.y₁ (P.c⁻¹ • x)
  y₂ := fun x => P.v⁻¹ * G.y₂ (P.c⁻¹ • x)
  a₁ := fun x => P.c⁻¹ * G.a₁ (P.c⁻¹ • x)
  a₂ := fun x => P.c⁻¹ * G.a₂ (P.c⁻¹ • x)

lemma scale_unscale (G : AHField) : scale P.c P.v (P.unscale G) = G := by
  have hc := P.hc.ne'; have hv := P.hv.ne'
  cases G
  simp only [scale, unscale, smul_smul, inv_mul_cancel₀ hc, one_smul, ← mul_assoc,
    mul_inv_cancel₀ hv, mul_inv_cancel₀ hc, one_mul]

lemma density_scale {F : AHField} (hF : F.Regular) (x : E2) :
    P.density (scale P.c P.v F) x = P.κ * P.v ^ 2 * P.c ^ 2 / 2 * F.density 1 (P.c • x) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := scale_parts P.c P.v F hF x
  have hK := P.hK.ne'
  unfold density AHField.density
  rw [e1, e2, e3, e4, e5, e6]
  have h1 : P.K * P.c ^ 4 = P.κ * P.v ^ 2 * P.c ^ 2 := by
    rw [show P.c ^ 4 = P.c ^ 2 * P.c ^ 2 by ring, ← mul_assoc, mul_comm P.K, P.hscale]
  have h2 : P.c₄ * P.v ^ 4 = P.κ * P.v ^ 2 * P.c ^ 2 / 8 := by
    have : P.c₄ = P.κ ^ 2 / (8 * P.K) := by field_simp; linarith [P.hcrit]
    rw [this]; field_simp
    have hs := P.hscale
    linear_combination (-(P.κ * P.v ^ 2)) * hs
  linear_combination (1 / 2 * F.B (P.c • x) ^ 2) * h1 + ((F.q (P.c • x) - 1) ^ 2) * h2

lemma integrable_scale_iff {F : AHField} (hF : F.Regular) :
    Integrable (P.density (scale P.c P.v F)) ↔ F.FiniteEnergy := by
  have e : P.density (scale P.c P.v F) =
      fun x => P.κ * P.v ^ 2 * P.c ^ 2 / 2 * F.density 1 (P.c • x) :=
    funext (P.density_scale hF)
  have hk : P.κ * P.v ^ 2 * P.c ^ 2 / 2 ≠ 0 := by
    have := P.hκ; have := P.hv; have := P.hc; positivity
  rw [e, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk),
    integrable_comp_smul_E2_iff (g := F.density 1) P.hc.ne']
  rfl

/-- **Energy transfer**: `T_QEG[scaled field] = κv² · T[normalized field]`. -/
lemma energy_scale {F : AHField} (hF : F.Regular) :
    P.energy (scale P.c P.v F) = P.κ * P.v ^ 2 * F.energy 1 := by
  unfold energy AHField.energy
  simp_rw [P.density_scale hF]
  rw [integral_const_mul, integral_comp_smul_E2 (F.density 1) P.hc]
  have := P.hc.ne'; field_simp

lemma flux_scale {F : AHField} (hF : F.Regular) :
    (scale P.c P.v F).flux = F.flux := by
  unfold AHField.flux
  simp_rw [fun x => (scale_parts P.c P.v F hF x).2.2.2.2.1]
  rw [integral_const_mul, integral_comp_smul_E2 F.B P.hc]
  have := P.hc.ne'; field_simp

lemma bogomolny_scale {F : AHField} (hF : F.Regular) :
    P.BogomolnyPlus (scale P.c P.v F) ↔ F.BogomolnyPlus := by
  have hc2 : P.κ / (2 * P.K) * P.v ^ 2 = P.c ^ 2 / 2 := by
    have := P.hK.ne'; field_simp; linarith [P.hscale]
  have hcne : P.c ^ 2 ≠ 0 := by have := P.hc; positivity
  have hvc : P.v * P.c ≠ 0 := by have := P.hc; have := P.hv; positivity
  constructor
  · intro h y
    obtain ⟨a, b, d⟩ := h (P.c⁻¹ • y)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := scale_parts P.c P.v F hF (P.c⁻¹ • y)
    rw [smul_smul, mul_inv_cancel₀ P.hc.ne', one_smul] at e1 e2 e3 e4 e5 e6
    rw [e1, e4] at a; rw [e2, e3] at b; rw [e5, e6] at d
    refine ⟨?_, ?_, ?_⟩
    · have : P.v * P.c * (F.D1r y - F.D2i y) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hvc
    · have : P.v * P.c * (F.D1i y + F.D2r y) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hvc
    · have : P.c ^ 2 * (F.B y - (1 - F.q y) / 2) = 0 := by
        have h' : P.κ / (2 * P.K) * (P.v ^ 2 - P.v ^ 2 * F.q y) =
            P.c ^ 2 / 2 * (1 - F.q y) := by rw [← hc2]; ring
        rw [h'] at d; linarith
      have := (mul_eq_zero.mp this).resolve_left hcne; linarith
  · intro h x
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := scale_parts P.c P.v F hF x
    obtain ⟨a, b, d⟩ := h (P.c • x)
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, e4]; linear_combination (P.v * P.c) * a
    · rw [e2, e3]; linear_combination (P.v * P.c) * b
    · rw [e5, e6, d]; linear_combination (-(1 - F.q (P.c • x))) * hc2

lemma smooth_scale {F : AHField} (hF : F.Smooth) : (scale P.c P.v F).Smooth := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  have hs := contDiff_const_smul (𝕜 := ℝ) (F := E2) (n := ∞) P.c
  exact ⟨contDiff_const.mul (h1.comp hs), contDiff_const.mul (h2.comp hs),
    contDiff_const.mul (h3.comp hs), contDiff_const.mul (h4.comp hs)⟩

lemma smooth_unscale {G : AHField} (hG : G.Smooth) : (P.unscale G).Smooth := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  have hs := contDiff_const_smul (𝕜 := ℝ) (F := E2) (n := ∞) P.c⁻¹
  exact ⟨contDiff_const.mul (h1.comp hs), contDiff_const.mul (h2.comp hs),
    contDiff_const.mul (h3.comp hs), contDiff_const.mul (h4.comp hs)⟩

lemma phi_scale (F : AHField) (x : E2) :
    (scale P.c P.v F).Phi x = (P.v : ℂ) * F.Phi (P.c • x) := by
  simp only [AHField.Phi, scale]; push_cast; ring

lemma gauge_scale {F F' : AHField} (h : F.GaugeEquiv F') :
    (scale P.c P.v F).GaugeEquiv (scale P.c P.v F') := by
  obtain ⟨χ, hχ, hx⟩ := h
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  refine ⟨fun x => χ (P.c • x),
    hχ.comp (contDiff_const_smul (𝕜 := ℝ) (F := E2) (n := ∞) P.c), fun x => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hx (P.c • x)
  refine ⟨?_, ?_, ?_⟩
  · rw [phi_scale, phi_scale, e1]; ring
  · simp only [scale]; rw [e2, pd_comp_smul hd]; ring
  · simp only [scale]; rw [e3, pd_comp_smul hd]; ring

/-- **Bogomolny bound in the QEG chart** (Paper IV, Thm. `bpsspectrum`(i)), applying the cited
flux quantization of Jaffe–Taubes: a smooth configuration of finite energy has flux `2πn` with
`n ∈ ℤ`, `T ≥ πκv²|n|`, and `T = πκv²n` exactly on the Bogomolny equations. -/
theorem bogomolny_bound (hJT : JaffeTaubesFlux) {G : AHField} (hG : G.Smooth)
    (hE : Integrable (P.density G)) :
    ∃ n : ℤ, G.flux = 2 * Real.pi * n ∧
      Real.pi * P.κ * P.v ^ 2 * |(n : ℝ)| ≤ P.energy G ∧
      (P.energy G = Real.pi * P.κ * P.v ^ 2 * n ↔ P.BogomolnyPlus G) := by
  set F := P.unscale G
  have hFs : F.Smooth := P.smooth_unscale hG
  have hFr := hFs.regular
  have hGF : scale P.c P.v F = G := P.scale_unscale G
  have hFE : F.FiniteEnergy := (P.integrable_scale_iff hFr).mp (by rw [hGF]; exact hE)
  obtain ⟨n, hn⟩ := hJT F hFs hFE
  obtain ⟨b1, b2, -⟩ := F.bogomolny_bound hFr hFE hn
  have hen := P.energy_scale hFr
  rw [hGF] at hen
  have hk : 0 < P.κ * P.v ^ 2 := by have := P.hκ; have := P.hv; positivity
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [← hGF, P.flux_scale hFr]; exact hn.2.2.2
  · rw [hen]; nlinarith
  · rw [hen, ← hGF, P.bogomolny_scale hFr, ← b2]
    constructor
    · intro h; apply mul_left_cancel₀ hk.ne'; linarith
    · intro h; rw [h]; ring

/-- **Existence, uniqueness and minimality of the critical vortex** (Paper IV, Thm.
`defectexistence`), applying the cited theorems of Taubes and Jaffe–Taubes: for every nonempty
multiset `d` of points (in the chart `x' = c x`) there is a smooth finite-energy solution of the
Bogomolny equations of the charged plane with zeros at `c⁻¹ d` and divisor `d`, of energy
`πκv²|d|`, minimizing the energy among all smooth finite-energy configurations of the same flux;
any two such solutions are gauge equivalent. -/
theorem critical_vortex (hT : TaubesVortices) (hJT : JaffeTaubesFlux) (d : Multiset E2)
    (hd : 0 < Multiset.card d) :
    (∃ G : AHField, G.Smooth ∧ Integrable (P.density G) ∧ P.BogomolnyPlus G ∧
        (∀ x, G.Phi x = 0 ↔ P.c • x ∈ d) ∧ (P.unscale G).HasDivisor d ∧
        P.energy G = Real.pi * P.κ * P.v ^ 2 * Multiset.card d ∧
        ∀ G' : AHField, G'.Smooth → Integrable (P.density G') →
          G'.flux = 2 * Real.pi * Multiset.card d → P.energy G ≤ P.energy G') ∧
      ∀ G₁ G₂ : AHField, G₁.Smooth → Integrable (P.density G₁) → P.BogomolnyPlus G₁ →
        (P.unscale G₁).HasDivisor d → G₂.Smooth → Integrable (P.density G₂) →
        P.BogomolnyPlus G₂ → (P.unscale G₂).HasDivisor d → G₁.GaugeEquiv G₂ := by
  obtain ⟨⟨F, hFs, hFE, hFB, hFd, hFfl⟩, huniq⟩ := hT d hd
  have hFr := hFs.regular
  have hk : 0 < P.κ * P.v ^ 2 := by have := P.hκ; have := P.hv; positivity
  -- normalized energy of the Taubes solution
  obtain ⟨n, hn⟩ := hJT F hFs hFE
  have hnd : (n : ℝ) = Multiset.card d := by
    have h1 := hn.2.2.2; rw [hFfl] at h1
    have := Real.pi_pos
    have : (2 * Real.pi) * (n : ℝ) = (2 * Real.pi) * Multiset.card d := by linarith
    exact (mul_left_cancel₀ (by positivity) this).symm ▸ rfl
  have hEF : F.energy 1 = Real.pi * Multiset.card d := by
    rw [← hnd]; exact ((F.bogomolny_bound hFr hFE hn).2.1).mpr hFB
  have hunsc : ∀ G, P.unscale (scale P.c P.v G) = G := by
    intro G; have hc := P.hc.ne'; have hv := P.hv.ne'
    cases G
    simp [scale, unscale, smul_smul, mul_inv_cancel₀ hc, inv_mul_cancel_left₀ hv,
      inv_mul_cancel_left₀ hc]
  refine ⟨⟨scale P.c P.v F, P.smooth_scale hFs, (P.integrable_scale_iff hFr).mpr hFE,
    (P.bogomolny_scale hFr).mpr hFB, ?_, by rw [hunsc]; exact hFd, ?_, ?_⟩, ?_⟩
  · intro x
    rw [phi_scale, mul_eq_zero, ← hFd.1]
    simp [P.hv.ne']
  · rw [P.energy_scale hFr, hEF]; ring
  · intro G' hG's hG'E hfl
    obtain ⟨m, hm, hb, -⟩ := P.bogomolny_bound hJT hG's hG'E
    have hmd : (m : ℝ) = Multiset.card d := by
      have := Real.pi_pos
      have : (2 * Real.pi) * (m : ℝ) = (2 * Real.pi) * Multiset.card d := by linarith
      exact mul_left_cancel₀ (by positivity) this
    rw [P.energy_scale hFr, hEF]
    rw [hmd, abs_of_nonneg (by positivity)] at hb
    linarith
  · intro G₁ G₂ h1s h1E h1B h1d h2s h2E h2B h2d
    have r1 := (P.smooth_unscale h1s).regular
    have r2 := (P.smooth_unscale h2s).regular
    have e1 := P.scale_unscale G₁
    have e2 := P.scale_unscale G₂
    have g := huniq (P.unscale G₁) (P.unscale G₂) (P.smooth_unscale h1s)
      ((P.integrable_scale_iff r1).mp (by rw [e1]; exact h1E))
      ((P.bogomolny_scale r1).mp (by rw [e1]; exact h1B)) h1d (P.smooth_unscale h2s)
      ((P.integrable_scale_iff r2).mp (by rw [e2]; exact h2E))
      ((P.bogomolny_scale r2).mp (by rw [e2]; exact h2B)) h2d
    have := P.gauge_scale g
    rwa [e1, e2] at this

/-- Negative Bogomolny equations in the QEG chart. -/
def BogomolnyMinus (G : AHField) : Prop :=
  ∀ x, G.D1r x + G.D2i x = 0 ∧ G.D1i x - G.D2r x = 0 ∧
    G.B x = -(P.κ / (2 * P.K) * (P.v ^ 2 - G.q x))

lemma bogomolny_minus_scale {F : AHField} (hF : F.Regular) :
    P.BogomolnyMinus (scale P.c P.v F) ↔ F.BogomolnyMinus := by
  have hc2 : P.κ / (2 * P.K) * P.v ^ 2 = P.c ^ 2 / 2 := by
    have := P.hK.ne'; field_simp; linarith [P.hscale]
  have hcne : P.c ^ 2 ≠ 0 := by have := P.hc; positivity
  have hvc : P.v * P.c ≠ 0 := by have := P.hc; have := P.hv; positivity
  constructor
  · intro h y
    obtain ⟨a, b, d⟩ := h (P.c⁻¹ • y)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := scale_parts P.c P.v F hF (P.c⁻¹ • y)
    rw [smul_smul, mul_inv_cancel₀ P.hc.ne', one_smul] at e1 e2 e3 e4 e5 e6
    rw [e1, e4] at a; rw [e2, e3] at b; rw [e5, e6] at d
    refine ⟨?_, ?_, ?_⟩
    · have : P.v * P.c * (F.D1r y + F.D2i y) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hvc
    · have : P.v * P.c * (F.D1i y - F.D2r y) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hvc
    · have : P.c ^ 2 * (F.B y + (1 - F.q y) / 2) = 0 := by
        have h' : P.κ / (2 * P.K) * (P.v ^ 2 - P.v ^ 2 * F.q y) =
            P.c ^ 2 / 2 * (1 - F.q y) := by rw [← hc2]; ring
        rw [h'] at d; linarith
      have := (mul_eq_zero.mp this).resolve_left hcne; linarith
  · intro h x
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := scale_parts P.c P.v F hF x
    obtain ⟨a, b, d⟩ := h (P.c • x)
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, e4]; linear_combination (P.v * P.c) * a
    · rw [e2, e3]; linear_combination (P.v * P.c) * b
    · rw [e5, e6, d]; linear_combination (1 - F.q (P.c • x)) * hc2

lemma scale_add_smul (F H : AHField) (t : ℝ) :
    scale P.c P.v (F.add (H.smul t)) = (scale P.c P.v F).add ((scale P.c P.v H).smul t) := by
  simp only [scale, AHField.add, AHField.smul, AHField.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext x <;> ring

lemma compactSupport_scale {H : AHField} (hH : H.CompactSupport) :
    (scale P.c P.v H).CompactSupport := by
  obtain ⟨h1, h2, h3, h4⟩ := hH
  have hc := P.hc.ne'
  exact ⟨(h1.comp_smul hc).mul_left, (h2.comp_smul hc).mul_left, (h3.comp_smul hc).mul_left,
    (h4.comp_smul hc).mul_left⟩

/-- Critical points of the QEG energy. -/
def IsCritical (G : AHField) : Prop :=
  ∀ H : AHField, H.Smooth → H.CompactSupport →
    HasDerivAt (fun t : ℝ => P.energy (G.add (H.smul t))) 0 0

lemma isCritical_unscale {G : AHField} (hG : G.Smooth) (h : P.IsCritical G) :
    (P.unscale G).IsCritical := by
  intro H hHs hHc
  have hFs := P.smooth_unscale hG
  have e : (fun t : ℝ => P.energy (G.add ((scale P.c P.v H).smul t))) =
      fun t => P.κ * P.v ^ 2 * ((P.unscale G).add (H.smul t)).energy 1 := by
    funext t
    rw [← P.energy_scale (AHField.add_smooth hFs (AHField.smul_smooth hHs t)).regular,
      P.scale_add_smul, P.scale_unscale]
  have hd := h _ (P.smooth_scale hHs) (P.compactSupport_scale hHc)
  rw [e] at hd
  have hk : P.κ * P.v ^ 2 ≠ 0 := by have := P.hκ; have := P.hv; positivity
  have := hd.const_mul (P.κ * P.v ^ 2)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hk, one_mul, mul_zero] at this
  exact this

/-- **Critical points are critical vortices** (Paper IV, Thm. `defectexistence`), applying
Taubes' equivalence theorem: every smooth finite-energy critical point of the charged-plane energy
at critical coupling solves the Bogomolny equations of one sign. -/
theorem critical_points_bogomolny (hTE : TaubesEquivalence) {G : AHField} (hG : G.Smooth)
    (hE : Integrable (P.density G)) (hc : P.IsCritical G) :
    P.BogomolnyPlus G ∨ P.BogomolnyMinus G := by
  have hFs := P.smooth_unscale hG
  have hFr := hFs.regular
  have hGF := P.scale_unscale G
  have hFE : (P.unscale G).FiniteEnergy :=
    (P.integrable_scale_iff hFr).mp (by rw [hGF]; exact hE)
  rcases hTE _ hFs hFE (P.isCritical_unscale hG hc) with h | h
  · left; rw [← hGF]; exact (P.bogomolny_scale hFr).mpr h
  · right; rw [← hGF]; exact (P.bogomolny_minus_scale hFr).mpr h

/-- **Charge conjugation** (Paper IV, Cor. `conjugate`): `C : (Y, a) ↦ (Ȳ, -a)` preserves the
energy, reverses the flux and exchanges the Bogomolny systems; hence the critical vortices of
fluxes `n` and `-n` have equal energies. -/
theorem charge_conjugation_vortex (G : AHField) :
    P.energy G.conj = P.energy G ∧ G.conj.flux = -G.flux ∧
      (P.BogomolnyPlus G.conj ↔ P.BogomolnyMinus G) ∧ G.conj.conj = G := by
  have hd : ∀ x, P.density G.conj x = P.density G x := by
    intro x
    obtain ⟨a, b, c, d, e, f⟩ := G.conj_parts x
    simp only [density, a, b, c, d, e, f]; ring
  refine ⟨by simp only [energy, hd], G.conj_flux, ?_, G.conj_conj⟩
  constructor
  · intro h x
    obtain ⟨a, b, c, d, e, f⟩ := G.conj_parts x
    obtain ⟨p, q', r⟩ := h x
    rw [a, d] at p; rw [b, c] at q'; rw [e, f] at r
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h x
    obtain ⟨a, b, c, d, e, f⟩ := G.conj_parts x
    obtain ⟨p, q', r⟩ := h x
    exact ⟨by rw [a, d]; linarith, by rw [b, c]; linarith, by rw [e, f]; linarith⟩

/-- Linearized Bogomolny system of the charged plane with its background gauge condition
(orthogonality to the gauge orbit in the metric of the energy). -/
def QLin (G : AHField) (H : Variation) (x : E2) : Prop :=
  let η₁ := fun y => H y 0
  let η₂ := fun y => H y 1
  let b₁ := fun y => H y 2
  let b₂ := fun y => H y 3
  (pd e₁ η₁ x + b₁ x * G.y₂ x + G.a₁ x * η₂ x) - (pd e₂ η₂ x - b₂ x * G.y₁ x - G.a₂ x * η₁ x) = 0 ∧
  (pd e₁ η₂ x - b₁ x * G.y₁ x - G.a₁ x * η₁ x) + (pd e₂ η₁ x + b₂ x * G.y₂ x + G.a₂ x * η₂ x) = 0 ∧
  (pd e₁ b₂ x - pd e₂ b₁ x) + P.κ / P.K * (G.y₁ x * η₁ x + G.y₂ x * η₂ x) = 0 ∧
  P.K * (pd e₁ b₁ x + pd e₂ b₂ x) - P.κ * (G.y₁ x * η₂ x - G.y₂ x * η₁ x) = 0

/-- Zero modes of the charged plane at `G`. -/
def zeroModes (G : AHField) : Submodule ℝ Variation where
  carrier := {H | ContDiff ℝ ∞ H ∧ (∀ i, MemLp (fun x => H x i) 2) ∧ ∀ x, P.QLin G H x}
  add_mem' := by
    rintro H₁ H₂ ⟨s1, l1, h1⟩ ⟨s2, l2, h2⟩
    refine ⟨s1.add s2, fun i => (l1 i).add (l2 i), fun x => ?_⟩
    have e : ∀ i w, pd w (fun y => (H₁ + H₂) y i) x =
        pd w (fun y => H₁ y i) x + pd w (fun y => H₂ y i) x :=
      fun i w => pd_add (differentiable_component s1 i x) (differentiable_component s2 i x)
    obtain ⟨a1, b1, c1, f1⟩ := h1 x
    obtain ⟨a2, b2, c2, f2⟩ := h2 x
    simp only [QLin, e] at *
    simp only [Pi.add_apply]
    refine ⟨by linarith, by linarith, by linear_combination c1 + c2,
      by linear_combination f1 + f2⟩
  zero_mem' := by
    refine ⟨contDiff_const, fun i => MemLp.zero, fun x => ?_⟩
    have : ∀ w, pd w (fun _ : E2 => (0 : ℝ)) x = 0 := fun w => by simp [pd]
    simp [QLin, this]
  smul_mem' := by
    rintro k H ⟨s, l, h⟩
    refine ⟨contDiff_const.smul s, fun i => (l i).const_smul k, fun x => ?_⟩
    have e : ∀ i w, pd w (fun y => (k • H) y i) x = k * pd w (fun y => H y i) x := by
      intro i w
      have hk : HasFDerivAt (fun y => k * H y i) (k • fderiv ℝ (fun y => H y i) x) x :=
        (differentiable_component s i x).hasFDerivAt.const_mul k
      unfold pd; rw [show (fun y => (k • H) y i) = fun y => k * H y i from rfl, hk.fderiv]; simp
    obtain ⟨a1, b1, c1, f1⟩ := h x
    simp only [QLin, e] at *
    simp only [Pi.smul_apply, smul_eq_mul]
    refine ⟨by linear_combination k * a1, by linear_combination k * b1,
      by linear_combination k * c1, by linear_combination k * f1⟩

/-- Weights of the rescaling of a variation: `(v, v, c, c)`. -/
noncomputable def wt (i : Fin 4) : ℝ := if i.val < 2 then P.v else P.c

lemma wt_ne (i : Fin 4) : P.wt i ≠ 0 := by
  unfold wt; split_ifs; exact P.hv.ne'; exact P.hc.ne'

/-- Rescaling of variations, a linear equivalence. -/
noncomputable def scaleVar : Variation ≃ₗ[ℝ] Variation where
  toFun H := fun x i => P.wt i * H (P.c • x) i
  invFun H := fun x i => (P.wt i)⁻¹ * H (P.c⁻¹ • x) i
  map_add' H₁ H₂ := by funext x i; simp only [Pi.add_apply]; ring
  map_smul' k H := by funext x i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv H := by
    funext x i
    simp only [smul_smul, inv_mul_cancel₀ P.hc.ne', one_smul, mul_inv_cancel₀ P.hc.ne']
    rw [← mul_assoc, inv_mul_cancel₀ (P.wt_ne i), one_mul]
  right_inv H := by
    funext x i
    simp only [smul_smul, inv_mul_cancel₀ P.hc.ne', one_smul, mul_inv_cancel₀ P.hc.ne']
    rw [← mul_assoc, mul_inv_cancel₀ (P.wt_ne i), one_mul]

lemma scaleVar_smooth {H : Variation} (hs : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (P.scaleVar H) := by
  refine contDiff_pi.mpr fun i => ?_
  exact contDiff_const.mul ((contDiff_pi.mp hs i).comp
    (contDiff_const_smul (𝕜 := ℝ) (F := E2) (n := ∞) P.c))

lemma scaleVar_symm_smooth {H : Variation} (hs : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (P.scaleVar.symm H) := by
  refine contDiff_pi.mpr fun i => ?_
  exact contDiff_const.mul ((contDiff_pi.mp hs i).comp
    (contDiff_const_smul (𝕜 := ℝ) (F := E2) (n := ∞) P.c⁻¹))

lemma memLp_scaled {f : E2 → ℝ} (hf : MemLp f 2) (hc : Continuous f) (k c : ℝ) (hc0 : c ≠ 0) :
    MemLp (fun x => k * f (c • x)) 2 := by
  have hm : Continuous (fun x => k * f (c • x)) :=
    continuous_const.mul (hc.comp (continuous_const_smul c))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable] at hf
  have := (hf.comp_smul hc0).const_mul (k ^ 2)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp]; ring

lemma qlin_scale {F : AHField} (hF : F.Regular) {H : Variation} (hs : ContDiff ℝ ∞ H) (x : E2) :
    P.QLin (scale P.c P.v F) (P.scaleVar H) x ↔ F.LinBogomolny H (P.c • x) := by
  have d : ∀ i, Differentiable ℝ (fun y => H y i) := differentiable_component hs
  have hp : ∀ i w, pd w (fun y => P.scaleVar H y i) x = P.wt i * P.c * pd w (fun y => H y i) (P.c • x) :=
    fun i w => pd_scaled (d i) (P.wt i) P.c w x
  obtain ⟨h1, h2, h3, h4⟩ := hF
  have dd : ∀ f : E2 → ℝ, ContDiff ℝ 2 f → ∀ w,
      pd w (fun y => P.c * f (P.c • y)) x = P.c * P.c * pd w f (P.c • x) :=
    fun f hf w => pd_scaled (hf.differentiable (by norm_num)) P.c P.c w x
  have w0 : P.wt 0 = P.v := by simp [wt]
  have w1 : P.wt 1 = P.v := by simp [wt]
  have w2 : P.wt 2 = P.c := by simp [wt]
  have w3 : P.wt 3 = P.c := by simp [wt]
  have hsc := P.hscale
  have hK := P.hK.ne'
  have hvc : P.v * P.c ≠ 0 := by have := P.hc; have := P.hv; positivity
  have hc2 : P.c * P.c ≠ 0 := by have := P.hc; positivity
  have hkv : P.κ * P.v ^ 2 ≠ 0 := by have := P.hκ; have := P.hv; positivity
  have hkK : P.κ / P.K * P.v ^ 2 = P.c ^ 2 := by field_simp; linarith
  simp only [QLin, AHField.LinBogomolny, hp, w0, w1, w2, w3]
  simp only [scaleVar, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, scale, w0, w1, w2, w3]
  constructor
  · rintro ⟨a, b, c', f⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : P.v * P.c * ((pd e₁ (fun y => H y 0) (P.c • x) + H (P.c • x) 2 * F.y₂ (P.c • x) +
          F.a₁ (P.c • x) * H (P.c • x) 1) - (pd e₂ (fun y => H y 1) (P.c • x) -
          H (P.c • x) 3 * F.y₁ (P.c • x) - F.a₂ (P.c • x) * H (P.c • x) 0)) = 0 := by
        linear_combination a
      exact (mul_eq_zero.mp this).resolve_left hvc
    · have : P.v * P.c * ((pd e₁ (fun y => H y 1) (P.c • x) - H (P.c • x) 2 * F.y₁ (P.c • x) -
          F.a₁ (P.c • x) * H (P.c • x) 0) + (pd e₂ (fun y => H y 0) (P.c • x) +
          H (P.c • x) 3 * F.y₂ (P.c • x) + F.a₂ (P.c • x) * H (P.c • x) 1)) = 0 := by
        linear_combination b
      exact (mul_eq_zero.mp this).resolve_left hvc
    · have : P.c * P.c * ((pd e₁ (fun y => H y 3) (P.c • x) - pd e₂ (fun y => H y 2) (P.c • x)) +
          (F.y₁ (P.c • x) * H (P.c • x) 0 + F.y₂ (P.c • x) * H (P.c • x) 1)) = 0 := by
        linear_combination c' - (F.y₁ (P.c • x) * H (P.c • x) 0 + F.y₂ (P.c • x) * H (P.c • x) 1) * hkK
      exact (mul_eq_zero.mp this).resolve_left hc2
    · have : P.κ * P.v ^ 2 * ((pd e₁ (fun y => H y 2) (P.c • x) + pd e₂ (fun y => H y 3) (P.c • x)) -
          (F.y₁ (P.c • x) * H (P.c • x) 1 - F.y₂ (P.c • x) * H (P.c • x) 0)) = 0 := by
        linear_combination f - (pd e₁ (fun y => H y 2) (P.c • x) + pd e₂ (fun y => H y 3) (P.c • x)) * hsc
      exact (mul_eq_zero.mp this).resolve_left hkv
  · rintro ⟨a, b, c', f⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (P.v * P.c) * a
    · linear_combination (P.v * P.c) * b
    · linear_combination (P.c * P.c) * c' + (F.y₁ (P.c • x) * H (P.c • x) 0 + F.y₂ (P.c • x) * H (P.c • x) 1) * hkK
    · linear_combination (P.κ * P.v ^ 2) * f + (pd e₁ (fun y => H y 2) (P.c • x) + pd e₂ (fun y => H y 3) (P.c • x)) * hsc

lemma zeroModes_scale {F : AHField} (hF : F.Smooth) :
    P.zeroModes (scale P.c P.v F) = F.zeroModes.map P.scaleVar.toLinearMap := by
  have hFr := hF.regular
  ext H
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨hs, hl, hq⟩
    refine ⟨P.scaleVar.symm H, ⟨P.scaleVar_symm_smooth hs, fun i => ?_, fun y => ?_⟩, by simp⟩
    · exact memLp_scaled (hl i) (contDiff_pi.mp hs i).continuous _ _ (inv_ne_zero P.hc.ne')
    · have h := (P.qlin_scale hFr (P.scaleVar_symm_smooth hs) (P.c⁻¹ • y)).mp
      rw [LinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ P.hc.ne', one_smul] at h
      exact h (hq _)
  · rintro ⟨H', ⟨hs, hl, hq⟩, rfl⟩
    refine ⟨P.scaleVar_smooth hs, fun i => ?_, fun x => ?_⟩
    · exact memLp_scaled (hl i) (contDiff_pi.mp hs i).continuous _ _ P.hc.ne'
    · exact (P.qlin_scale hFr hs x).mpr (hq _)

/-- **Zero modes of the critical vortex** (Paper IV, Thm. `defectexistence`), applying
Weinberg's index theorem: at a smooth finite-energy solution of the Bogomolny equations of the
charged plane with divisor `d`, the gauge-fixed linearized Bogomolny system has a real space of
zero modes of dimension `2|d|`. -/
theorem zero_modes_dim (hW : WeinbergIndex) (d : Multiset E2) {G : AHField} (hG : G.Smooth)
    (hE : Integrable (P.density G)) (hB : P.BogomolnyPlus G) (hd : (P.unscale G).HasDivisor d) :
    Module.finrank ℝ (P.zeroModes G) = 2 * Multiset.card d := by
  have hFs := P.smooth_unscale hG
  have hFr := hFs.regular
  have hGF := P.scale_unscale G
  have hFE : (P.unscale G).FiniteEnergy :=
    (P.integrable_scale_iff hFr).mp (by rw [hGF]; exact hE)
  have hFB : (P.unscale G).BogomolnyPlus := (P.bogomolny_scale hFr).mp (by rw [hGF]; exact hB)
  rw [← hGF, P.zeroModes_scale hFs, LinearEquiv.finrank_map_eq]
  exact hW d _ hFs hFE hFB hd

lemma compactSupport_unscale {H : AHField} (hH : H.CompactSupport) :
    (P.unscale H).CompactSupport := by
  obtain ⟨h1, h2, h3, h4⟩ := hH
  have hc := inv_ne_zero P.hc.ne'
  exact ⟨(h1.comp_smul hc).mul_left, (h2.comp_smul hc).mul_left, (h3.comp_smul hc).mul_left,
    (h4.comp_smul hc).mul_left⟩

/-- **Second variation of the critical vortex** (Paper IV, Thm. `bpsspectrum`(ii)): along every
smooth compactly supported variation `H` the energy of the charged plane is the quartic
`T(G + tH) = T(G) + κv² (t²/2 ‖LH'‖² + t³⟨LH', QH'⟩ + t⁴/2 ‖QH'‖²)` in the normalized chart
(`H' = unscale H`, `L` the linearized Bogomolny map); the Hessian form `κv²‖LH'‖²` is nonnegative
and vanishes exactly on the kernel of `L`. -/
theorem second_variation {G H : AHField} (hG : G.Smooth) (hE : Integrable (P.density G))
    (hB : P.BogomolnyPlus G) (hH : H.Smooth) (hc : H.CompactSupport) (t : ℝ) :
    let F := P.unscale G
    let H' := P.unscale H
    P.energy (G.add (H.smul t)) = P.energy G + P.κ * P.v ^ 2 *
      (t ^ 2 / 2 * (∫ x, (AHField.L1 F H' x ^ 2 + AHField.L2 F H' x ^ 2 + AHField.L3 F H' x ^ 2))
      + t ^ 3 * (∫ x, (AHField.L1 F H' x * AHField.Q1 H' x + AHField.L2 F H' x * AHField.Q2 H' x
          + AHField.L3 F H' x * AHField.Q3 H' x))
      + t ^ 4 / 2 * (∫ x, (AHField.Q1 H' x ^ 2 + AHField.Q2 H' x ^ 2 + AHField.Q3 H' x ^ 2))) ∧
    0 ≤ ∫ x, (AHField.L1 F H' x ^ 2 + AHField.L2 F H' x ^ 2 + AHField.L3 F H' x ^ 2) := by
  intro F H'
  have hFs : F.Smooth := P.smooth_unscale hG
  have hFr := hFs.regular
  have hHs : H'.Smooth := P.smooth_unscale hH
  have hHc : H'.CompactSupport := P.compactSupport_unscale hc
  have hGF : scale P.c P.v F = G := P.scale_unscale G
  have hHH : scale P.c P.v H' = H := P.scale_unscale H
  have hFE : F.FiniteEnergy := (P.integrable_scale_iff hFr).mp (by rw [hGF]; exact hE)
  have hFB : F.BogomolnyPlus := (P.bogomolny_scale hFr).mp (by rw [hGF]; exact hB)
  obtain ⟨-, hsv⟩ := AHField.second_variation hFs hFE hFB hHs hHc t
  have e : P.energy (G.add (H.smul t)) = P.κ * P.v ^ 2 * (F.add (H'.smul t)).energy 1 := by
    rw [← P.energy_scale (AHField.add_smooth hFs (AHField.smul_smooth hHs t)).regular,
      P.scale_add_smul, hGF, hHH]
  refine ⟨?_, ?_⟩
  · rw [e, hsv, ← hGF, P.energy_scale hFr]; ring
  · obtain ⟨c1, c2, c3, c4⟩ := hHc
    exact integral_nonneg fun x => by positivity

/-- **The flux class is preserved along paths** (Paper IV, Cor. `radialclasses`): if `G + sH` is
smooth of finite energy for every `s`, its flux does not depend on `s` (cited flux quantization). -/
theorem flux_constant_path (hJT : JaffeTaubesFlux) {G H : AHField}
    (hP : ∀ s : ℝ, (G.add (H.smul s)).Smooth ∧ Integrable (P.density (G.add (H.smul s))))
    (s : ℝ) : (G.add (H.smul s)).flux = G.flux := by
  set F := P.unscale G
  set H' := P.unscale H
  have hGF : scale P.c P.v F = G := P.scale_unscale G
  have hHH : scale P.c P.v H' = H := P.scale_unscale H
  have e : ∀ s, G.add (H.smul s) = scale P.c P.v (F.add (H'.smul s)) := by
    intro s; rw [P.scale_add_smul, hGF, hHH]
  have hU : ∀ s, P.unscale (G.add (H.smul s)) = F.add (H'.smul s) := by
    intro s
    have hc := P.hc.ne'; have hv := P.hv.ne'
    simp only [unscale, AHField.add, AHField.smul, F, H']
    congr 1 <;> funext x <;> ring
  have hP' : ∀ s : ℝ, (F.add (H'.smul s)).Smooth ∧ (F.add (H'.smul s)).FiniteEnergy := by
    intro s
    obtain ⟨hs, hi⟩ := hP s
    have hus := P.smooth_unscale hs
    rw [hU] at hus
    refine ⟨hus, (P.integrable_scale_iff hus.regular).mp ?_⟩
    rw [← e]; exact hi
  have := AHField.flux_constant hJT hP' s
  rw [e s, P.flux_scale (hP' s).1.regular, this]
  have h0 : F.add (H'.smul 0) = F := by
    simp only [AHField.add, AHField.smul, zero_mul, add_zero]
  rw [h0, ← P.flux_scale (P.smooth_unscale (hP 0).1 |> fun h => by
    have := P.smooth_unscale (hP 0).1; rw [hU, h0] at this; exact this.regular), hGF]

/-! ### Criticality from the static reflexive return (Paper I, Prop. 3.3) -/

/-- Riesz representative on the magnetic block of the record `r = v² - |Y|²`: the minimizer of
`K/2 B² - (κ/2) r B`. -/
noncomputable def rieszMag (K κ r : ℝ) : ℝ := κ / (2 * K) * r

/-- Reading of a field `B` at the storage port of the record: the minimizer of
`c₄ r'² - (κ/2) B r'`. -/
noncomputable def portRead (c₄ κ B : ℝ) : ℝ := κ / (4 * c₄) * B

lemma rieszMag_min {K κ r : ℝ} (hK : 0 < K) (B : ℝ) :
    K / 2 * rieszMag K κ r ^ 2 - κ / 2 * r * rieszMag K κ r ≤ K / 2 * B ^ 2 - κ / 2 * r * B := by
  unfold rieszMag
  have : K / 2 * B ^ 2 - κ / 2 * r * B - (K / 2 * (κ / (2 * K) * r) ^ 2 -
      κ / 2 * r * (κ / (2 * K) * r)) = K / 2 * (B - κ / (2 * K) * r) ^ 2 := by
    field_simp; ring
  nlinarith [sq_nonneg (B - κ / (2 * K) * r)]

lemma portRead_min {c₄ κ B : ℝ} (hc : 0 < c₄) (r : ℝ) :
    c₄ * portRead c₄ κ B ^ 2 - κ / 2 * B * portRead c₄ κ B ≤ c₄ * r ^ 2 - κ / 2 * B * r := by
  unfold portRead
  have : c₄ * r ^ 2 - κ / 2 * B * r - (c₄ * (κ / (4 * c₄) * B) ^ 2 -
      κ / 2 * B * (κ / (4 * c₄) * B)) = c₄ * (r - κ / (4 * c₄) * B) ^ 2 := by
    field_simp; ring
  nlinarith [sq_nonneg (r - κ / (4 * c₄) * B)]

/-- **Critical charged defect** (Paper IV, Prop. `hyp:critical`), derived from the static
reflexive return of Paper I: the record prepared at its storage port and read on the magnetic
block returns `λ_AH⁻¹` times itself (`portRead ∘ rieszMag = κ²/(8c₄K)`); the magnetic block is a
bare reading port (the pairing `κ/2 B q` is an exact identity), so Paper I's `static_return`
forces the return to be the identity, i.e. `8c₄K = κ²`. With `c₄ = 1/(8D)` this reads
`K = Dκ²`. -/
theorem critical_from_static_return {Γ : Type*} [Group Γ] [MulAction Γ ℝ] (S : QEG.Stage Γ)
    {K κ c₄ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c₄)
    (hrec : ∀ r : ℝ, QEG.Physical S r)
    (hbare : ∀ r, QEG.Congruent S (portRead c₄ κ (rieszMag K κ r)) r) :
    8 * c₄ * K = κ ^ 2 ∧ (∀ D : ℝ, 0 < D → c₄ = 1 / (8 * D) → K = D * κ ^ 2) := by
  have h := QEG.static_return_congruent S (fun r => portRead c₄ κ (rieszMag K κ r)) hrec hbare
  have h1 := congrFun h 1
  simp only [portRead, rieszMag, id, mul_one] at h1
  have hcrit : 8 * c₄ * K = κ ^ 2 := by
    field_simp at h1; linarith
  refine ⟨hcrit, fun D hD hcD => ?_⟩
  rw [hcD] at hcrit; field_simp at hcrit; linarith

/-- Critical data built from the derived criticality. -/
noncomputable def ofStaticReturn {Γ : Type*} [Group Γ] [MulAction Γ ℝ] (S : QEG.Stage Γ)
    {K κ c₄ v : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c₄) (hv : 0 < v)
    (hrec : ∀ r : ℝ, QEG.Physical S r)
    (hbare : ∀ r, QEG.Congruent S (portRead c₄ κ (rieszMag K κ r)) r) : CriticalData where
  K := K
  κ := κ
  c₄ := c₄
  v := v
  c := Real.sqrt (κ * v ^ 2 / K)
  hK := hK
  hκ := hκ
  hv := hv
  hc := Real.sqrt_pos.mpr (by positivity)
  hscale := by rw [Real.sq_sqrt (by positivity)]; field_simp
  hcrit := (critical_from_static_return S hK hκ hc hrec hbare).1

/-- **The kernel of the unit critical vortex is spanned by its two translations** (Paper IV, Thm.
`defectexistence`, `n = 1`), applying Weinberg's index theorem in the normalized chart. -/
theorem translation_modes_span (hW : WeinbergIndex) {G : AHField} (hG : G.Smooth)
    (hE : Integrable (P.density G)) (hB : P.BogomolnyPlus G) {p : E2}
    (hd : (P.unscale G).HasDivisor {p}) (hfl : G.flux ≠ 0) :
    P.zeroModes G = Submodule.span ℝ
      {P.scaleVar (P.unscale G).transMode1, P.scaleVar (P.unscale G).transMode2} := by
  set F := P.unscale G
  have hFs : F.Smooth := P.smooth_unscale hG
  have hFr := hFs.regular
  have hGF : scale P.c P.v F = G := P.scale_unscale G
  have hFE : F.FiniteEnergy := (P.integrable_scale_iff hFr).mp (by rw [hGF]; exact hE)
  have hFB : F.BogomolnyPlus := (P.bogomolny_scale hFr).mp (by rw [hGF]; exact hB)
  have hFfl : F.flux ≠ 0 := by rw [← P.flux_scale hFr, hGF]; exact hfl
  have hspan := AHField.transModes_span hW hFs hFE hFB hd hFfl
  have hF : F.zeroModes = Submodule.span ℝ {F.transMode1, F.transMode2} := by
    have := congrArg (Submodule.map F.zeroModes.subtype) hspan
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at this
    rw [← this]
    congr 1
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Set.image_pair]
    rfl
  rw [← hGF, P.zeroModes_scale hFs, hF, Submodule.map_span, Set.image_pair]
  rfl

/-- **The critical vortex approaches the vacuum exponentially** (Paper IV, Thm.
`defectexistence`), applying the cited decay of Jaffe–Taubes: in the QEG chart
`|v² - |Y|²| ≤ v²C e^{-(1-ε)c|x|}`, `|B| ≤ c²C e^{-(1-ε)c|x|}` and
`|DY|² ≤ v²c²(C e^{-(1-ε)c|x|})²`, i.e. every rate below `c = μ_b`. -/
theorem vortex_decay (hJD : JaffeTaubesDecay) {G : AHField} (hG : G.Smooth)
    (hE : Integrable (P.density G)) (hB : P.BogomolnyPlus G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ x : E2,
      |P.v ^ 2 - G.q x| ≤ P.v ^ 2 * C * Real.exp (-(1 - ε) * P.c * ‖x‖) ∧
      |G.B x| ≤ P.c ^ 2 * C * Real.exp (-(1 - ε) * P.c * ‖x‖) ∧
      G.D1r x ^ 2 + G.D1i x ^ 2 + G.D2r x ^ 2 + G.D2i x ^ 2 ≤
        P.v ^ 2 * P.c ^ 2 * (C * Real.exp (-(1 - ε) * P.c * ‖x‖)) ^ 2 := by
  set F := P.unscale G
  have hFs : F.Smooth := P.smooth_unscale hG
  have hFr := hFs.regular
  have hGF : scale P.c P.v F = G := P.scale_unscale G
  have hFE : F.FiniteEnergy := (P.integrable_scale_iff hFr).mp (by rw [hGF]; exact hE)
  have hFB : F.BogomolnyPlus := (P.bogomolny_scale hFr).mp (by rw [hGF]; exact hB)
  obtain ⟨C, hC⟩ := hJD F hFs hFE hFB ε hε hε1
  refine ⟨C, fun x => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := scale_parts P.c P.v F hFr x
  rw [hGF] at e1 e2 e3 e4 e5 e6
  obtain ⟨h1, h2, h3⟩ := hC (P.c • x)
  have hn : ‖P.c • x‖ = P.c * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.hc]
  rw [hn] at h1 h2 h3
  have ex : Real.exp (-(1 - ε) * (P.c * ‖x‖)) = Real.exp (-(1 - ε) * P.c * ‖x‖) := by ring_nf
  rw [ex] at h1 h2 h3
  have hv2 : 0 < P.v ^ 2 := by have := P.hv; positivity
  have hc2 : 0 < P.c ^ 2 := by have := P.hc; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [e6, show P.v ^ 2 - P.v ^ 2 * F.q (P.c • x) = P.v ^ 2 * (1 - F.q (P.c • x)) by ring,
      abs_mul, abs_of_pos hv2, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hv2.le
  · rw [e5, abs_mul, abs_of_pos hc2, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hc2.le
  · rw [e1, e2, e3, e4]
    have : (P.v * P.c * F.D1r (P.c • x)) ^ 2 + (P.v * P.c * F.D1i (P.c • x)) ^ 2 +
        (P.v * P.c * F.D2r (P.c • x)) ^ 2 + (P.v * P.c * F.D2i (P.c • x)) ^ 2 =
        P.v ^ 2 * P.c ^ 2 * (F.D1r (P.c • x) ^ 2 + F.D1i (P.c • x) ^ 2 + F.D2r (P.c • x) ^ 2 +
          F.D2i (P.c • x) ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

end CriticalData

end Vortex
end QEG.PaperIV
