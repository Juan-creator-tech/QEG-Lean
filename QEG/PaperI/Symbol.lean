module

public import QEG.PaperI.Spectral

/-!
# Paper I: symbols of translation-invariant forms

On the flat unmarked carrier the Hessian of the action is translation invariant and is
represented by a matrix symbol: `D²S(h, g) = ∫ ⟨𝓕h(k), 𝕂(k) 𝓕g(k)⟩ dk` on compactly supported
smooth fields. A continuous, polynomially bounded symbol is determined by its form (cited:
Plancherel and the density of Fourier transforms of test fields). From this:

* `fourier_dilation`: `𝓕(h ∘ δ_λ)(k) = λ^{-D} 𝓕h(k/λ)` (change of variables);
* `symbol_dilation`: if `D²S(h,g) = λ^p D²S(h∘δ_λ, g∘δ_λ)` then `𝕂(λk) = λ^{D−p} 𝕂(k)` (the step of
  Corollary «The scale-free primitive Hessian» from the dilation identity to the symbol);
* `symbol_annihilation`: if the form annihilates the image of a constant-coefficient operator with
  symbol `ℓ`, then `𝕂(k) ℓ(k) = 0` (the gauge identity of Theorem «Carrier-determined primitive
  tensor pole» on the symbol).
-/

@[expose] public section

namespace QEG.PaperI.Symbol

open MeasureTheory Matrix
open scoped FourierTransform RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Compactly supported smooth fields with `m` complex components. -/
def Test (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) : Set (V → Fin m → ℂ) :=
  {h | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ HasCompactSupport h}

/-- The Hermitian pairing of component vectors. -/
def pair {m : ℕ} (a b : Fin m → ℂ) : ℂ := ∑ i, star (a i) * b i

/-- Polynomially bounded symbols. -/
def PolyBounded {m m' : ℕ} (K : V → Matrix (Fin m) (Fin m') ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ k i j, ‖K k i j‖ ≤ C * (1 + ‖k‖) ^ N

/-- The form of a symbol on test fields. -/
noncomputable def formOf {m m' : ℕ} (K : V → Matrix (Fin m) (Fin m') ℂ) (h : V → Fin m → ℂ)
    (g : V → Fin m' → ℂ) : ℂ :=
  ∫ k, pair (𝓕 h k) (K k *ᵥ 𝓕 g k)

/-- `K` is the symbol of the bilinear form `D2` on test fields. -/
def HasSymbol {m m' : ℕ} (D2 : (V → Fin m → ℂ) → (V → Fin m' → ℂ) → ℂ)
    (K : V → Matrix (Fin m) (Fin m') ℂ) : Prop :=
  ∀ h ∈ Test V m, ∀ g ∈ Test V m', D2 h g = formOf K h g

/-- **Uniqueness of the symbol** (cited: Plancherel; the Fourier transforms of test fields are dense
in every weighted `L²`): two continuous, polynomially bounded symbols with the same form on test
fields coincide. -/
def Cited.SymbolUnique (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Prop :=
  ∀ (m m' : ℕ) (K K' : V → Matrix (Fin m) (Fin m') ℂ), Continuous K → Continuous K' →
    PolyBounded K → PolyBounded K' →
    (∀ h ∈ Test V m, ∀ g ∈ Test V m', formOf K h g = formOf K' h g) → K = K'

theorem test_comp_smul {m : ℕ} {h : V → Fin m → ℂ} (hh : h ∈ Test V m) {lam : ℝ} (hl : lam ≠ 0) :
    (fun v => h (lam • v)) ∈ Test V m := by
  refine ⟨hh.1.comp (contDiff_const_smul lam), ?_⟩
  have := hh.2.comp_homeomorph (Homeomorph.smulOfNeZero lam hl)
  exact this

/-- **Fourier transform of a dilated field.** -/
theorem fourier_dilation {m : ℕ} (h : V → Fin m → ℂ) {lam : ℝ} (hl : 0 < lam) (k : V) :
    𝓕 (fun v => h (lam • v)) k =
      ((lam ^ Module.finrank ℝ V)⁻¹ : ℝ) • 𝓕 h (lam⁻¹ • k) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  set F : V → Fin m → ℂ := fun u => Real.fourierChar (-⟪u, lam⁻¹ • k⟫) • h u
  have hF : (fun v => Real.fourierChar (-⟪v, k⟫) • h (lam • v)) = fun v => F (lam • v) := by
    funext v
    simp only [F, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    congr 3
    field_simp
  rw [hF, Measure.integral_comp_smul, abs_of_pos (by positivity)]

theorem pair_smul_smul {m m' : ℕ} (c : ℝ) (a : Fin m → ℂ) (M : Matrix (Fin m) (Fin m') ℂ)
    (b : Fin m' → ℂ) : pair (c • a) (M *ᵥ (c • b)) = ((c : ℂ) ^ 2) * pair a (M *ᵥ b) := by
  simp only [pair, Matrix.mulVec_smul, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.real_smul, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

theorem formOf_smul {m m' : ℕ} (s : ℂ) (K : V → Matrix (Fin m) (Fin m') ℂ) (h : V → Fin m → ℂ)
    (g : V → Fin m' → ℂ) : formOf (fun k => s • K k) h g = s * formOf K h g := by
  unfold formOf
  rw [← integral_const_mul]
  congr 1; funext k
  simp only [pair, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem polyBounded_comp_smul {m m' : ℕ} {K : V → Matrix (Fin m) (Fin m') ℂ} (hK : PolyBounded K)
    (s : ℂ) {lam : ℝ} (hl : 0 < lam) : PolyBounded fun k => s • K (lam • k) := by
  obtain ⟨C, N, hC⟩ := hK
  refine ⟨‖s‖ * |C| * (max 1 lam) ^ N, N, fun k i j => ?_⟩
  have h1 : 1 + ‖lam • k‖ ≤ max 1 lam * (1 + ‖k‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    nlinarith [le_max_left 1 lam, le_max_right 1 lam, norm_nonneg k]
  have h2 : (1 + ‖lam • k‖) ^ N ≤ (max 1 lam) ^ N * (1 + ‖k‖) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 N
  calc ‖(s • K (lam • k)) i j‖ = ‖s‖ * ‖K (lam • k) i j‖ := by
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    _ ≤ ‖s‖ * (|C| * (1 + ‖lam • k‖) ^ N) := by
        gcongr; exact (hC _ i j).trans (by gcongr; exact le_abs_self C)
    _ ≤ ‖s‖ * (|C| * ((max 1 lam) ^ N * (1 + ‖k‖) ^ N)) := by gcongr
    _ = ‖s‖ * |C| * (max 1 lam) ^ N * (1 + ‖k‖) ^ N := by ring

/-- The form of a symbol on dilated fields. -/
theorem formOf_dilation {m m' : ℕ} (K : V → Matrix (Fin m) (Fin m') ℂ) (h : V → Fin m → ℂ)
    (g : V → Fin m' → ℂ) {lam : ℝ} (hl : 0 < lam) :
    formOf K (fun v => h (lam • v)) (fun v => g (lam • v)) =
      (((lam ^ Module.finrank ℝ V)⁻¹ : ℝ) : ℂ) * formOf (fun k => K (lam • k)) h g := by
  unfold formOf
  simp_rw [fourier_dilation h hl, fourier_dilation g hl, pair_smul_smul]
  rw [integral_const_mul]
  set Φ : V → ℂ := fun u => pair (𝓕 h u) (K (lam • u) *ᵥ 𝓕 g u)
  have hΦ : (fun k => pair (𝓕 h (lam⁻¹ • k)) (K k *ᵥ 𝓕 g (lam⁻¹ • k))) = fun k => Φ (lam⁻¹ • k) := by
    funext k; simp only [Φ, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  rw [hΦ, Measure.integral_comp_smul, inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [Complex.real_smul, ← mul_assoc]
  congr 1
  push_cast
  field_simp

/-- **Corollary «The scale-free primitive Hessian», the symbol step.** If the form obeys
`D²S(h,g) = λ^p D²S(h∘δ_λ, g∘δ_λ)` for every `λ > 0`, its symbol is homogeneous:
`𝕂(λk) = λ^{D−p} 𝕂(k)`. -/
theorem symbol_dilation (hU : Cited.SymbolUnique V) {m m' : ℕ}
    (D2 : (V → Fin m → ℂ) → (V → Fin m' → ℂ) → ℂ) (K : V → Matrix (Fin m) (Fin m') ℂ)
    (hK : HasSymbol D2 K) (hKc : Continuous K) (hKb : PolyBounded K) (p : ℝ)
    (hscale : ∀ lam : ℝ, 0 < lam → ∀ h ∈ Test V m, ∀ g ∈ Test V m',
      D2 h g = ((lam ^ p : ℝ) : ℂ) * D2 (fun v => h (lam • v)) (fun v => g (lam • v)))
    {lam : ℝ} (hl : 0 < lam) (k : V) :
    K (lam • k) = ((lam ^ ((Module.finrank ℝ V : ℝ) - p) : ℝ) : ℂ) • K k := by
  set d := Module.finrank ℝ V
  set s : ℂ := ((lam ^ p / lam ^ d : ℝ) : ℂ)
  have hrep : K = fun k => s • K (lam • k) := by
    refine hU m m' K _ hKc ((hKc.comp (continuous_const_smul lam)).const_smul s) hKb
      (polyBounded_comp_smul hKb s hl) fun h hh g hg => ?_
    rw [formOf_smul, ← hK h hh g hg, hscale lam hl h hh g hg,
      hK _ (test_comp_smul hh hl.ne') _ (test_comp_smul hg hl.ne'), formOf_dilation K h g hl]
    simp only [s]; push_cast; ring
  have hk := congrFun hrep k
  have hs : s ≠ 0 := by simp only [s]; norm_cast; positivity
  rw [hk, smul_smul]
  have : ((lam ^ ((d : ℝ) - p) : ℝ) : ℂ) * s = 1 := by
    simp only [s]; norm_cast
    rw [Real.rpow_sub hl, Real.rpow_natCast]; field_simp
  rw [this, one_smul]

/-- **The gauge identity on the symbol.** If the form annihilates the image of a constant-coefficient
operator `L` with symbol `ℓ` (`𝓕(Lζ) = ℓ · 𝓕ζ`, `L` preserving test fields), then
`𝕂(k) ℓ(k) = 0` for every `k`. -/
theorem symbol_annihilation (hU : Cited.SymbolUnique V) {m m' m'' : ℕ}
    (D2 : (V → Fin m → ℂ) → (V → Fin m' → ℂ) → ℂ) (K : V → Matrix (Fin m) (Fin m') ℂ)
    (hK : HasSymbol D2 K) (hKc : Continuous K) (hKb : PolyBounded K)
    (L : (V → Fin m'' → ℂ) → V → Fin m' → ℂ) (ℓ : V → Matrix (Fin m') (Fin m'') ℂ)
    (hLt : ∀ ζ ∈ Test V m'', L ζ ∈ Test V m') (hLf : ∀ ζ ∈ Test V m'', ∀ k, 𝓕 (L ζ) k = ℓ k *ᵥ 𝓕 ζ k)
    (hℓc : Continuous ℓ) (hℓb : PolyBounded (fun k => K k * ℓ k))
    (hann : ∀ h ∈ Test V m, ∀ ζ ∈ Test V m'', D2 h (L ζ) = 0) (k : V) : K k * ℓ k = 0 := by
  have h0 : (fun k => K k * ℓ k) = fun _ => (0 : Matrix (Fin m) (Fin m'') ℂ) := by
    refine hU m m'' _ _ (hKc.matrix_mul hℓc) continuous_const hℓb ⟨0, 0, fun _ _ _ => by simp⟩
      fun h hh ζ hζ => ?_
    have e1 := hann h hh ζ hζ
    rw [hK h hh _ (hLt ζ hζ)] at e1
    unfold formOf at e1 ⊢
    simp only [Matrix.zero_mulVec, pair, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      integral_zero]
    rw [← e1]
    congr 1; funext k
    rw [hLf ζ hζ k, Matrix.mulVec_mulVec]; rfl
  exact congrFun h0 k

/-- **Corollary «The scale-free primitive Hessian is the local Fierz–Pauli form»**, block form.
On the primitive pole block the symbol is `Φ(q_G(k))·1` with `Φ(q) = q U(q)`, `U(0) ≠ 0`
(Proposition «analytic pole jet»). The dilation identity of the action (Lemma «Refinement dilation»,
exponent `p`) makes the symbol homogeneous of degree `D − p` (`symbol_dilation`); since
`q_G(λk) = λ² q_G(k)` and `q_G` takes every real value, `Φ(μ q) = μ^{(D−p)/2} Φ(q)`, so
(`scale_free_quadratic`) `D − p = 2`: the exponent is `p = D − 2` and `U` is constant. -/
theorem scale_free_hessian (hU : Cited.SymbolUnique V) {m : ℕ} [NeZero m]
    (D2 : (V → Fin m → ℂ) → (V → Fin m → ℂ) → ℂ) (qG : V → ℝ)
    (hq : ∀ (lam : ℝ) k, qG (lam • k) = lam ^ 2 * qG k) (hsurj : ∀ q, ∃ k, qG k = q)
    (Φ U : ℝ → ℝ) (hΦ : ∀ q, Φ q = q * U q) (hUc : ContinuousAt U 0) (hU0 : U 0 ≠ 0)
    (hK : HasSymbol D2 fun k => ((Φ (qG k) : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hKc : Continuous fun k => ((Φ (qG k) : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hKb : PolyBounded fun k => ((Φ (qG k) : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ)) (p : ℝ)
    (hscale : ∀ lam : ℝ, 0 < lam → ∀ h ∈ Test V m, ∀ g ∈ Test V m,
      D2 h g = ((lam ^ p : ℝ) : ℂ) * D2 (fun v => h (lam • v)) (fun v => g (lam • v))) :
    p = Module.finrank ℝ V - 2 ∧ ∀ q, q ≠ 0 → U q = U 0 := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hdil := fun (lam : ℝ) (hl : 0 < lam) (k : V) =>
    symbol_dilation hU D2 _ hK hKc hKb p hscale hl k
  have hhom : ∀ μ, 0 < μ → ∀ q, Φ (μ * q) = μ ^ ((d - p) / 2) * Φ q := by
    intro μ hμ q
    obtain ⟨k, rfl⟩ := hsurj q
    have h := congrFun (congrFun (hdil (Real.sqrt μ) (Real.sqrt_pos.mpr hμ) k) 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    rw [hq, Real.sq_sqrt hμ.le] at h
    have h' : Φ (μ * qG k) = Real.sqrt μ ^ (d - p) * Φ (qG k) := by exact_mod_cast h
    rw [h', Real.sqrt_eq_rpow, ← Real.rpow_mul hμ.le]
    ring_nf
  obtain ⟨hm, hconst⟩ := scale_free_quadratic Φ U hΦ hUc hU0 _ hhom
  exact ⟨by linarith, hconst⟩

end QEG.PaperI.Symbol

