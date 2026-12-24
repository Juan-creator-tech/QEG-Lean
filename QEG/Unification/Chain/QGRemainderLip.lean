module

public import QEG.Unification.Chain.QGRemainderCells
public import QEG.Unification.Chain.QGPoleExist

/-!
# Mass derivatives of the higher-order parts (Paper V, Supplement, proof of Prop. «Pole conditions fix the cell
quadratic coefficients», step «Higher-order parts», last part)

Transcription: «For complex masses within `1/8` of `[−1/4, 1/4]` the fast block is a perturbation of the real one with
relative bound below `1/2`, since every fast frequency obeys `ω² ≥ 5/8`; its ground energy stays isolated and analytic
in the masses [Kato, cited], and the estimate holds with the variance replaced by its modulus, at most
`𝔳(−3/8) < 0.43`. Cauchy's estimate on the disc of radius `1/8` then bounds the mass derivatives by `2.5·10⁻⁸⁹`.»
For larger real masses the variances only decrease, so the same holds there.

* `fastVarC`, `fastVarC_ofReal`: the cell variance at a complex mass, equal to `𝔳` on real masses `> −1`.
* `fastVarC_bound`: `|𝔳(z)| ≤ 0.43` within `1/8` of any real mass `x ≥ −1/4`.
* `freq_disc`: the fast frequencies obey `|1 + z| ≥ 5/8` there.
* `circle_bound`: the complex estimate gives `|r| ≤ 3.0·10⁻⁹⁰` on the circles.
* `lip_one`: Cauchy's estimate gives `|r(x) − r(y)| ≤ 2.4·10⁻⁸⁹|x − y|` for real masses `x, y ≥ −1/4`.
* `lip_two`, `remainders_of_sources`: the bounds of `Remainders` for the trace and shear remainders.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Complex Metric

/-- the cell variance at a complex mass (principal square roots) -/
noncomputable def fastVarC (z : ℂ) : ℂ :=
  (1 / 16) * (((3 : ℝ) : ℂ) / (((1 : ℝ) : ℂ) + z) ^ ((1 / 2 : ℝ) : ℂ) +
    ((3 : ℝ) : ℂ) / (((2 : ℝ) : ℂ) + z) ^ ((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) / (((3 : ℝ) : ℂ) + z) ^ ((1 / 2 : ℝ) : ℂ))

theorem cpow_half_ofReal {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) = ((Real.sqrt r : ℝ) : ℂ) := by
  rw [← Complex.ofReal_cpow hr, Real.sqrt_eq_rpow]

/-- **On real masses `x > −1` the complex variance is the cell variance `𝔳`.** -/
theorem fastVarC_ofReal {x : ℝ} (hx : -1 < x) : fastVarC x = (QEG.Gravity.CanonicalStep.fastVar x : ℂ) := by
  unfold fastVarC QEG.Gravity.CanonicalStep.fastVar
  have e1 : (((1 : ℝ) : ℂ) + (x : ℂ)) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
  have e2 : (((2 : ℝ) : ℂ) + (x : ℂ)) = ((2 + x : ℝ) : ℂ) := by push_cast; ring
  have e3 : (((3 : ℝ) : ℂ) + (x : ℂ)) = ((3 + x : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3, cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith)]
  push_cast; ring

/-- the modulus of `s + z` near a real mass -/
theorem norm_shift_ge {s x : ℝ} {z : ℂ} (hz : ‖z - x‖ ≤ 1 / 8) : s + x - 1 / 8 ≤ ‖(s : ℂ) + z‖ := by
  have hre : |z.re - x| ≤ 1 / 8 := by
    have := Complex.abs_re_le_norm (z - x)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have h1 : s + z.re ≤ ‖(s : ℂ) + z‖ := by
    have := Complex.re_le_norm ((s : ℂ) + z)
    simpa using this
  linarith [(abs_le.1 hre).1]

/-- **The fast frequencies stay away from zero on the disc**: `|1 + z| ≥ 5/8` within `1/8` of `x ≥ −1/4`, so every
`ω² = s + z` with `s ≥ 1` has modulus at least `5/8`. -/
theorem freq_disc {x : ℝ} (hx : -(1 / 4) ≤ x) {z : ℂ} (hz : ‖z - x‖ ≤ 1 / 8) : 5 / 8 ≤ ‖(1 : ℂ) + z‖ := by
  have := norm_shift_ge (s := 1) hz
  push_cast at this; linarith

theorem norm_inv_sqrt_le {s x : ℝ} (hs : 3 / 8 < s) (hx : -(1 / 4) ≤ x) {z : ℂ} (hz : ‖z - x‖ ≤ 1 / 8) (w : ℝ)
    (hw : 0 ≤ w) : ‖(w : ℂ) / ((s : ℂ) + z) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤ w / Real.sqrt (s - 3 / 8) := by
  have hge := norm_shift_ge (s := s) hz
  have hpos : 0 < s - 3 / 8 := by linarith
  have hge' : s - 3 / 8 ≤ ‖(s : ℂ) + z‖ := by linarith
  rw [norm_div, Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg hw, ← Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_left hw (Real.sqrt_pos.2 hpos) (Real.sqrt_le_sqrt hge')

/-- **The variance modulus on the disc**: `|𝔳(z)| ≤ 𝔳(−3/8) < 0.43` within `1/8` of any real mass `x ≥ −1/4`. -/
theorem fastVarC_bound {x : ℝ} (hx : -(1 / 4) ≤ x) {z : ℂ} (hz : ‖z - x‖ ≤ 1 / 8) : ‖fastVarC z‖ ≤ 0.43 := by
  have h1 := norm_inv_sqrt_le (s := 1) (by norm_num) hx hz 3 (by norm_num)
  have h2 := norm_inv_sqrt_le (s := 2) (by norm_num) hx hz 3 (by norm_num)
  have h3 := norm_inv_sqrt_le (s := 3) (by norm_num) hx hz 1 (by norm_num)
  have s1 : (0.79 : ℝ) ≤ Real.sqrt (1 - 3 / 8) := by
    rw [show (0.79 : ℝ) = Real.sqrt (0.79 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have s2 : (1.27 : ℝ) ≤ Real.sqrt (2 - 3 / 8) := by
    rw [show (1.27 : ℝ) = Real.sqrt (1.27 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have s3 : (1.62 : ℝ) ≤ Real.sqrt (3 - 3 / 8) := by
    rw [show (1.62 : ℝ) = Real.sqrt (1.62 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have b1 : 3 / Real.sqrt (1 - 3 / 8) ≤ 3 / 0.79 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) s1
  have b2 : 3 / Real.sqrt (2 - 3 / 8) ≤ 3 / 1.27 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) s2
  have b3 : 1 / Real.sqrt (3 - 3 / 8) ≤ 1 / 1.62 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) s3
  unfold fastVarC
  set A := ((3 : ℝ) : ℂ) / (((1 : ℝ) : ℂ) + z) ^ ((1 / 2 : ℝ) : ℂ)
  set B := ((3 : ℝ) : ℂ) / (((2 : ℝ) : ℂ) + z) ^ ((1 / 2 : ℝ) : ℂ)
  set C := ((1 : ℝ) : ℂ) / (((3 : ℝ) : ℂ) + z) ^ ((1 / 2 : ℝ) : ℂ)
  have t : ‖A + B + C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le A B])
  rw [norm_mul, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
  nlinarith [norm_nonneg (A + B + C)]

/-- **The bound on the circles** (the estimate with the variance replaced by its modulus `t ≤ 0.43`, `Δ₂ = 1`):
`γ(10368·480 t³ + 3888·√(48t²·5760t⁴)) ≤ 3.0·10⁻⁹⁰`. -/
theorem circle_bound {γ t : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (ht0 : 0 ≤ t) (ht : t ≤ 0.43) :
    γ * (10368 * (480 * t ^ 3) + 3888 * √((48 * t ^ 2) * (5760 * t ^ 4))) / 1 ≤ 3.0e-90 := by
  have hs : √((48 * t ^ 2) * (5760 * t ^ 4)) ≤ 526 * t ^ 3 := by
    rw [show (48 * t ^ 2) * (5760 * t ^ 4) = 276480 * (t ^ 3) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have : √(276480 : ℝ) ≤ 526 := by
      rw [show (526 : ℝ) = √(526 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have ht3 : t ^ 3 ≤ 0.0796 := by
    have := pow_le_pow_left₀ ht0 ht 3; norm_num at this ⊢; linarith
  have hnum : 10368 * (480 * t ^ 3) + 3888 * √((48 * t ^ 2) * (5760 * t ^ 4)) ≤ 559000 := by
    nlinarith [pow_nonneg ht0 3]
  rw [div_one]
  have := mul_le_mul hγ1 hnum (by positivity) (by norm_num)
  linarith

/-- **Cauchy's estimate on real masses** (`R = 1/8`, bound `3.0·10⁻⁹⁰` on the circles): for a continuation `F`
holomorphic on the closed discs of radius `1/8` around every real mass `≥ −1/4` and bounded by `3.0·10⁻⁹⁰` on their
circles, `‖F y − F x‖ ≤ 2.4·10⁻⁸⁹ |y − x|` for real `x, y ≥ −1/4`. -/
theorem lip_one {F : ℂ → ℂ} (hd : ∀ x : ℝ, -(1 / 4) ≤ x → DiffContOnCl ℂ F (ball (x : ℂ) (1 / 8)))
    (hB : ∀ x : ℝ, -(1 / 4) ≤ x → ∀ w ∈ sphere (x : ℂ) (1 / 8), ‖F w‖ ≤ 3.0e-90) {x y : ℝ}
    (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y) : ‖F y - F x‖ ≤ 2.4e-89 * |y - x| := by
  have hseg : ∀ z ∈ segment ℝ (x : ℂ) (y : ℂ), ∃ u : ℝ, -(1 / 4) ≤ u ∧ z = u := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    refine ⟨a * x + b * y, ?_, by simp [Complex.real_smul]⟩
    nlinarith
  have h := cauchy_lipschitz (f := F) (R := 1 / 8) (B := 3.0e-90) (by norm_num) (x := x) (y := y)
    (fun z hz => by obtain ⟨u, hu, rfl⟩ := hseg z hz; exact hd u hu)
    (fun z hz => by obtain ⟨u, hu, rfl⟩ := hseg z hz; exact hB u hu)
  rw [show (3.0e-90 : ℝ) / (1 / 8) = 2.4e-89 by norm_num, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

/-- **The continuation data of a remainder** in one mass, the other mass held real: `F` is holomorphic on the closed
discs of radius `1/8` around the real masses `≥ −1/4` (analytic perturbation of an isolated ground energy, Kato,
cited), agrees with the remainder on real masses, and obeys on the circles the complex estimate with the variance
replaced by its modulus (Paper V; the moments are polynomials in the variance and the second-order estimate is
the cited one): `‖F w‖ ≤ γ(10368·480 t³ + 3888√(48t²·5760t⁴))` for every `t` bounding `|𝔳(w)|` and the variance of
the real mass. The field `est` is a premise taken from Paper V (row V-rem of `AUDIT_CJP`), not a cited theorem. -/
structure Continuation (γ : ℝ) (vOther : ℝ) (r : ℝ → ℝ) where
  F : ℂ → ℂ
  hol : ∀ x : ℝ, -(1 / 4) ≤ x → DiffContOnCl ℂ F (ball (x : ℂ) (1 / 8))
  real : ∀ x : ℝ, -(1 / 4) ≤ x → F x = (r x : ℂ)
  est : ∀ x : ℝ, -(1 / 4) ≤ x → ∀ w ∈ sphere (x : ℂ) (1 / 8), ∀ t, ‖fastVarC w‖ ≤ t → vOther ≤ t → 0 ≤ t →
    ‖F w‖ ≤ γ * (10368 * (480 * t ^ 3) + 3888 * √((48 * t ^ 2) * (5760 * t ^ 4))) / 1

/-- **The derivative bound in one mass**: `|r(x) − r(y)| ≤ 2.4·10⁻⁸⁹ |x − y|` for real masses `x, y ≥ −1/4`. -/
theorem Continuation.lip {γ vO : ℝ} {r : ℝ → ℝ} (C : Continuation γ vO r) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96)
    (hvO : vO ≤ 0.43) {x y : ℝ} (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y) :
    |r x - r y| ≤ 2.4e-89 * |x - y| := by
  have hB : ∀ u : ℝ, -(1 / 4) ≤ u → ∀ w ∈ sphere (u : ℂ) (1 / 8), ‖C.F w‖ ≤ 3.0e-90 := by
    intro u hu w hw
    have hwz : ‖w - u‖ ≤ 1 / 8 := le_of_eq (by simpa [dist_eq_norm] using hw)
    exact (C.est u hu w hw 0.43 (fastVarC_bound hu hwz) hvO (by norm_num)).trans
      (circle_bound hγ hγ1 (by norm_num) le_rfl)
  have h := lip_one C.hol hB hx hy
  rw [C.real x hx, C.real y hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm y x] at h
  rw [abs_sub_comm x y]; rw [abs_sub_comm] at h
  simpa [abs_sub_comm] using h

end QEG.Unification.Chain

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperV.FastSector

/-- **The cell data of a remainder at one point of the flow domain** (the hypotheses of `remainder_bd`): the dressed
fast vacuum `P` of the eight cells, the cell weight `κ ∈ [0,3]`, the retained direction `e`, the least mass `m ≥ −1/4`,
a variance `v ≤ 𝔳(m)`, the Gaussian cell moments (Isserlis, cited) and the second-order estimate (cited). -/
structure CellData (γ r : ℝ) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  P : Measure Ω
  y : Ω → Fin 8 → Fin 6 → ℝ
  κ : ℝ
  h0 : 0 ≤ κ
  h3 : κ ≤ 3
  e : Fin 6 → ℝ
  he : e ⬝ᵥ e = 1
  m : ℝ
  v : ℝ
  hm : -(1 / 4) ≤ m
  hv0 : 0 ≤ v
  hv : v ≤ QEG.Gravity.CanonicalStep.fastVar m
  h4 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 2) P
  h6 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 3) P
  h8 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 4) P
  hM4 : ∀ c, ∫ ω, cellSq (y ω c) ^ 2 ∂P = 48 * v ^ 2
  hM6 : ∀ c, ∫ ω, cellSq (y ω c) ^ 3 ∂P = 480 * v ^ 3
  hM8 : ∀ c, ∫ ω, cellSq (y ω c) ^ 4 ∂P = 5760 * v ^ 4
  hpert : γ * |r| ≤ (16 * √(∫ ω, H1 κ γ e (y ω) ^ 2 ∂P) ^ 2 +
    8 * √(∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) * √(∫ ω, V0 κ γ (y ω) ^ 2 ∂P)) / 1

attribute [instance] CellData.ms

theorem CellData.bound {γ r : ℝ} (D : CellData γ r) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) : |r| ≤ 3.1e-90 :=
  remainder_bd D.P D.y D.κ γ D.h0 D.h3 hγ hγ1 D.e D.he D.hm D.hv0 D.hv D.h4 D.h6 D.h8 D.hM4
    D.hM6 D.hM8 r D.hpert

/-- the variance of a real mass in the flow domain is below `0.43` -/
theorem fastVar_le_043 {μ : ℝ} (hμ : -(1 / 4) ≤ μ) : QEG.Gravity.CanonicalStep.fastVar μ ≤ 0.43 :=
  (fastVar_quarter hμ).trans (by norm_num)

/-- **The remainders of the cell flow from their sources** (Paper V, step «Higher-order parts»): with the cell data at
every point of the flow domain and the continuations in each mass (the other held real), the trace and shear
remainders satisfy all the bounds of `Remainders`. -/
theorem remainders_of_sources {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (dτ : ∀ n a b, InDom a b → CellData γ (rτ n a b)) (dS : ∀ n a b, InDom a b → CellData γ (rS n a b))
    (cτa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → Σ' v, (v ≤ 0.43) ×' Continuation γ v (fun a => rτ n a b))
    (cτb : ∀ n a, -(1 / 4) ≤ a → Σ' v, (v ≤ 0.43) ×' Continuation γ v (fun b => rτ n a b))
    (cSa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → Σ' v, (v ≤ 0.43) ×' Continuation γ v (fun a => rS n a b))
    (cSb : ∀ n a, -(1 / 4) ≤ a → Σ' v, (v ≤ 0.43) ×' Continuation γ v (fun b => rS n a b)) :
    Remainders rτ rS := by
  have lip2 : ∀ (r : ℕ → ℝ → ℝ → ℝ),
      (∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → Σ' v, (v ≤ 0.43) ×' Continuation γ v (fun a => r n a b)) →
      (∀ n a, -(1 / 4) ≤ a → Σ' v, (v ≤ 0.43) ×' Continuation γ v (fun b => r n a b)) →
      ∀ n a b a' b', InDom a b → InDom a' b' → |r n a b - r n a' b'| ≤ 2.5e-89 * (|a - a'| + |b - b'|) := by
    intro r ca cb n a b a' b' h h'
    obtain ⟨va, hva, Ca⟩ := ca n b h.2.1 h.2.2
    obtain ⟨vb, hvb, Cb⟩ := cb n a' h'.1
    have e1 := Ca.lip hγ hγ1 hva h.1 h'.1
    have e2 := Cb.lip hγ hγ1 hvb h.2.1 h'.2.1
    have t := abs_sub_le (r n a b) (r n a' b) (r n a' b')
    have p1 := abs_nonneg (a - a')
    have p2 := abs_nonneg (b - b')
    nlinarith
  exact ⟨fun n a b h => (dτ n a b h).bound hγ hγ1, fun n a b h => (dS n a b h).bound hγ hγ1,
    fun n a b a' b' h h' _ _ => lip2 rτ cτa cτb n a b a' b' h h',
    fun n a b a' b' h h' _ _ => lip2 rS cSa cSb n a b a' b' h h',
    fun n a b a' b' h h' _ _ => lip2 rτ cτa cτb n a b a' b' h h',
    fun n a b a' b' h h' _ _ => lip2 rS cSa cSb n a b a' b' h h'⟩

end QEG.Unification.Chain
