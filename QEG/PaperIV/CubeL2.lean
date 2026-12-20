module

public import Mathlib
public import QEG.PaperIV.CubeGauss
public import QEG.PaperIV.Numerics

/-!
# Paper IV: the cube Gauss sectors on `L²(𝕋¹²)`

Theorem `thm:qegIVR0CubeGauss`(ii) in the character basis `χ_m = e^{i m·a}`, `m ∈ ℤ¹²`, of
`L²(𝕋¹²)` (Mathlib's `mFourierBasis`):

* `elec`, `gaussOp`, `gaussOp_eq`: `n̂_e χ_m = m_e χ_m` and `Ĝ = d₀ᵀ n̂`;
* `gaugeU`, `gauge_generator`: the gauge translations `e^{iθ·Ĝ}`, with `Ĝ_v` as generator;
* `faceVec`, `gauss_faceVec`, `ham`, `ham_gauge_comm`: the Kogut–Susskind Hamiltonian
  (eq. `qegIVR0CubeHamiltonian`) and its commutation with gauge translations (`d₁d₀ = 0`);
* `ground_gauge_fixed`, `ground_gauss_zero`, `charged_no_ground`: the simple ground state is fixed
  by gauge translations, `Ĝ_vψ₀ = 0`, and no charged state has the vacuum energy;
* `mFourierCoeff_translate`, `translate_eq_gauge`, `positive_coeff`: the coefficient model is the
  torus (translations act by the character phases; a positive continuous ground state has
  square-summable characters and `ψ̂₀(0) = ∫ψ₀ > 0`);
* `qeg_cube_neutral_ground`: the statement at the cube coupling `e² = 4πα` of the derived `α`.

The positive simple ground state (Perron–Frobenius) is cited.
-/

open MeasureTheory UnitAddTorus

@[expose] public section

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace QEG.PaperIV.CubeL2
open QEG.PaperIV.CubeGauss

/-- Integer face boundaries `b_p = d₁ᵀ δ_p` (rows of `CubeBlock.boundary`). -/
def faceVec (p : Fin 6) : Fin 12 → ℤ :=
  ![![1, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1],
    ![-1, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, -1],
    ![0, 1, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, -1, 0, 0, 1, 0]] p

theorem faceVec_cast (p : Fin 6) (e : Fin 12) :
    ((faceVec p e : ℤ) : ℚ) = QEG.PaperV.CubeBlock.boundary p e := by
  fin_cases p <;> fin_cases e <;> rfl

theorem gauss_faceVec (p : Fin 6) : gauss (faceVec p) = 0 := by
  ext v; fin_cases p <;> fin_cases v <;> decide

theorem gauss_apply (m : Fin 12 → ℤ) (v : Fin 8) : gauss m v = ∑ e, incidence e v * m e := by
  simp [gauss, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

theorem gauss_add (m m' : Fin 12 → ℤ) : gauss (m + m') = gauss m + gauss m' := by
  simp [gauss, Matrix.mulVec_add]

theorem gauss_sub (m m' : Fin 12 → ℤ) : gauss (m - m') = gauss m - gauss m' := by
  simp [gauss, Matrix.mulVec_sub]

/-- Coefficient space of `L²(𝕋¹²)` in the character basis `χ_m = e^{i m·a}`. -/
abbrev Coeff := (Fin 12 → ℤ) → ℂ

/-- Electric operator `n̂_e χ_m = m_e χ_m`. -/
def elec (e : Fin 12) : Coeff →ₗ[ℂ] Coeff where
  toFun c m := (m e : ℂ) * c m
  map_add' c c' := by funext m; simp [mul_add]
  map_smul' a c := by funext m; simp; ring

/-- Gauss operator `Ĝ_v = (d₀ᵀ n̂)_v`. -/
def gaussOp (v : Fin 8) : Coeff →ₗ[ℂ] Coeff where
  toFun c m := (gauss m v : ℂ) * c m
  map_add' c c' := by funext m; simp [mul_add]
  map_smul' a c := by funext m; simp; ring

theorem gaussOp_eq (v : Fin 8) (c : Coeff) :
    gaussOp v c = ∑ e, (incidence e v : ℂ) • elec e c := by
  funext m
  simp only [gaussOp, elec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp [gauss, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Gauge translation `a ↦ a + d₀θ`: the unitary `e^{iθ·Ĝ}`. -/
noncomputable def gaugeU (θ : Fin 8 → ℝ) : Coeff →ₗ[ℂ] Coeff where
  toFun c m := Complex.exp (Complex.I * ∑ v, (θ v : ℂ) * gauss m v) * c m
  map_add' c c' := by funext m; simp [mul_add]
  map_smul' a c := by funext m; simp; ring

/-- The Gauss operator is the generator of gauge translations. -/
theorem gauge_generator (v : Fin 8) (c : Coeff) (m : Fin 12 → ℤ) :
    HasDerivAt (fun t : ℝ => gaugeU (Pi.single v t) c m)
      (Complex.I * gaussOp v c m) 0 := by
  have hsum : ∀ t : ℝ, ∑ w, ((Pi.single v t : Fin 8 → ℝ) w : ℂ) * gauss m w
      = (t : ℂ) * gauss m v := by
    intro t
    rw [Finset.sum_eq_single v (fun w _ hw => by simp [hw]) (by simp)]
    simp
  simp only [gaugeU, gaussOp, LinearMap.coe_mk, AddHom.coe_mk, hsum]
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((t : ℂ) * gauss m v))
      (Complex.I * (1 * gauss m v)) 0 := by
    exact ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const _).const_mul _ |>.congr_deriv
      (by simp)
  have h2 := (h1.cexp).mul_const (c m)
  convert h2 using 1
  simp
  ring

/-- Kogut–Susskind Hamiltonian of the cube in the character basis. -/
noncomputable def ham (E e2 : ℝ) : Coeff →ₗ[ℂ] Coeff where
  toFun c m := (E : ℂ) * ((e2 : ℂ) / 2 * (∑ i, ((m i : ℂ)) ^ 2) * c m
      + (1 / (e2 : ℂ)) * ∑ p, (c m - c (m - faceVec p) / 2 - c (m + faceVec p) / 2))
  map_add' c c' := by
    funext m; simp only [Pi.add_apply]
    rw [show (∑ p, (c m + c' m - (c (m - faceVec p) + c' (m - faceVec p)) / 2
        - (c (m + faceVec p) + c' (m + faceVec p)) / 2))
        = (∑ p, (c m - c (m - faceVec p) / 2 - c (m + faceVec p) / 2))
          + ∑ p, (c' m - c' (m - faceVec p) / 2 - c' (m + faceVec p) / 2) from by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by ring]
    ring
  map_smul' a c := by
    funext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (∑ p, (a * c m - a * c (m - faceVec p) / 2 - a * c (m + faceVec p) / 2))
        = a * ∑ p, (c m - c (m - faceVec p) / 2 - c (m + faceVec p) / 2) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring]
    ring


theorem gauss_zero : gauss 0 = 0 := by simp [gauss]

/-- The phase of a gauge translation depends on `m` only through `d₀ᵀm`. -/
theorem gaugeU_apply (θ : Fin 8 → ℝ) (c : Coeff) (m : Fin 12 → ℤ) :
    gaugeU θ c m = Complex.exp (Complex.I * ∑ v, (θ v : ℂ) * gauss m v) * c m := rfl

theorem gaugeU_norm (θ : Fin 8 → ℝ) (c : Coeff) (m : Fin 12 → ℤ) : ‖gaugeU θ c m‖ = ‖c m‖ := by
  rw [gaugeU_apply, norm_mul]
  have : Complex.I * ∑ v, (θ v : ℂ) * gauss m v = ((∑ v, θ v * gauss m v : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Square-summable coefficient sequences: the image of `L²(𝕋¹²)` under the character basis. -/
def L2Coeff (c : Coeff) : Prop := Summable fun m => ‖c m‖ ^ 2

theorem L2Coeff_gauge {c : Coeff} (h : L2Coeff c) (θ : Fin 8 → ℝ) : L2Coeff (gaugeU θ c) := by
  unfold L2Coeff; simp_rw [gaugeU_norm]; exact h

/-- **Gauge translations commute with the Hamiltonian** (`d₁d₀ = 0`): each plaquette shift
`m ↦ m ± b_p` leaves `d₀ᵀm` unchanged, so it preserves the phase of `e^{iθ·Ĝ}`. -/
theorem ham_gauge_comm (E e2 : ℝ) (θ : Fin 8 → ℝ) (c : Coeff) :
    ham E e2 (gaugeU θ c) = gaugeU θ (ham E e2 c) := by
  funext m
  have hs : ∀ p, gauss (m - faceVec p) = gauss m := fun p => by
    rw [gauss_sub, gauss_faceVec, sub_zero]
  have ha : ∀ p, gauss (m + faceVec p) = gauss m := fun p => by
    rw [gauss_add, gauss_faceVec, add_zero]
  set Φ := Complex.exp (Complex.I * ∑ v, (θ v : ℂ) * gauss m v) with hΦ
  have hl : ∀ m', gauss m' = gauss m → gaugeU θ c m' = Φ * c m' := fun m' h => by
    rw [gaugeU_apply, h]
  rw [gaugeU_apply (c := ham E e2 c), ← hΦ]
  change (E : ℂ) * ((e2 : ℂ) / 2 * (∑ i, ((m i : ℂ)) ^ 2) * gaugeU θ c m
      + (1 / (e2 : ℂ)) * ∑ p, (gaugeU θ c m - gaugeU θ c (m - faceVec p) / 2
        - gaugeU θ c (m + faceVec p) / 2))
    = Φ * ((E : ℂ) * ((e2 : ℂ) / 2 * (∑ i, ((m i : ℂ)) ^ 2) * c m
      + (1 / (e2 : ℂ)) * ∑ p, (c m - c (m - faceVec p) / 2 - c (m + faceVec p) / 2)))
  simp_rw [hl m rfl, hl _ (hs _), hl _ (ha _)]
  rw [show (∑ p, (Φ * c m - Φ * c (m - faceVec p) / 2 - Φ * c (m + faceVec p) / 2))
      = Φ * ∑ p, (c m - c (m - faceVec p) / 2 - c (m + faceVec p) / 2) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring]
  ring

/-- **The neutral ground state is fixed by every gauge translation** (Thm. `thm:qegIVR0CubeGauss`
(ii)): `e^{iθ·Ĝ}ψ₀` is again a square-summable ground state, hence a multiple `aψ₀` of the simple
ground state; the `m = 0` coefficient carries no phase, and `ψ̂₀(0) = ∫ψ₀ ≠ 0` forces `a = 1`. -/
theorem ground_gauge_fixed (E e2 : ℝ) (E₀ : ℂ) (ψ : Coeff) (hL2 : L2Coeff ψ)
    (hψ : ham E e2 ψ = E₀ • ψ)
    (hsimple : ∀ φ, L2Coeff φ → ham E e2 φ = E₀ • φ → ∃ a : ℂ, φ = a • ψ) (h0 : ψ 0 ≠ 0)
    (θ : Fin 8 → ℝ) : gaugeU θ ψ = ψ := by
  obtain ⟨a, ha⟩ := hsimple (gaugeU θ ψ) (L2Coeff_gauge hL2 θ)
    (by rw [ham_gauge_comm, hψ, map_smul])
  have h00 := congrFun ha 0
  rw [gaugeU_apply, gauss_zero] at h00
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, Complex.exp_zero,
    one_mul, Pi.smul_apply, smul_eq_mul] at h00
  have ha1 : a = 1 := by
    have : (a - 1) * ψ 0 = 0 := by rw [sub_mul, ← h00]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  rw [ha, ha1, one_smul]

/-- **Passing to the generator: `Ĝ_v ψ₀ = 0`** (Thm. `thm:qegIVR0CubeGauss`(ii)): the orbit
`t ↦ e^{itĜ_v}ψ₀` is constant, so its derivative `iĜ_vψ₀` at `t = 0` vanishes. -/
theorem ground_gauss_zero (E e2 : ℝ) (E₀ : ℂ) (ψ : Coeff) (hL2 : L2Coeff ψ)
    (hψ : ham E e2 ψ = E₀ • ψ)
    (hsimple : ∀ φ, L2Coeff φ → ham E e2 φ = E₀ • φ → ∃ a : ℂ, φ = a • ψ) (h0 : ψ 0 ≠ 0)
    (v : Fin 8) : gaussOp v ψ = 0 := by
  funext m
  have hconst : (fun t : ℝ => gaugeU (Pi.single v t) ψ m) = fun _ => ψ m := by
    funext t; rw [ground_gauge_fixed E e2 E₀ ψ hL2 hψ hsimple h0]
  have hd := gauge_generator v ψ m
  rw [hconst] at hd
  have := hd.unique (hasDerivAt_const (0 : ℝ) (ψ m))
  simpa [Complex.I_ne_zero] using this

/-- **No charged state reaches the vacuum energy** (Thm. `thm:qegIVR0CubeGauss`(ii)): a
square-summable eigenvector of energy `E₀` in `ker(Ĝ - N)`, `N ≠ 0`, vanishes. -/
theorem charged_no_ground (E e2 : ℝ) (E₀ : ℂ) (ψ : Coeff) (hL2 : L2Coeff ψ)
    (hψ : ham E e2 ψ = E₀ • ψ)
    (hsimple : ∀ φ, L2Coeff φ → ham E e2 φ = E₀ • φ → ∃ a : ℂ, φ = a • ψ) (h0 : ψ 0 ≠ 0)
    (N : Fin 8 → ℤ) (hN : N ≠ 0) (φ : Coeff) (hφL2 : L2Coeff φ)
    (hφ : ∀ v, gaussOp v φ = (N v : ℂ) • φ) (hE : ham E e2 φ = E₀ • φ) : φ = 0 := by
  obtain ⟨a, rfl⟩ := hsimple φ hφL2 hE
  obtain ⟨v, hv⟩ : ∃ v, N v ≠ 0 := by
    by_contra h; push Not at h; exact hN (funext h)
  have := hφ v
  rw [map_smul, ground_gauss_zero E e2 E₀ ψ hL2 hψ hsimple h0 v, smul_zero] at this
  have hz : (N v : ℂ) ≠ 0 := by exact_mod_cast hv
  exact (smul_eq_zero.mp this.symm).resolve_left hz

end QEG.PaperIV.CubeL2

/-! ## The character model is `L²(𝕋¹²)` -/

namespace QEG.PaperIV.CubeL2
open QEG.PaperIV.CubeGauss

theorem mFourier_add_point {d : Type*} [Fintype d] (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add]

/-- Fourier coefficients of a translate pick up the character's phase. -/
theorem mFourierCoeff_translate {d : Type*} [Fintype d] (f : UnitAddTorus d → ℂ)
    (y : UnitAddTorus d) (n : d → ℤ) :
    mFourierCoeff (fun x => f (x + y)) n = mFourier n y * mFourierCoeff f n := by
  simp only [mFourierCoeff, smul_eq_mul]
  have key : ∀ t, mFourier (-n) t * f (t + y)
      = mFourier n y * (fun s => mFourier (-n) s * f s) (t + y) := by
    intro t
    simp only [mFourier_add_point]
    have : mFourier n y * mFourier (-n) y = 1 := by
      rw [← mFourier_add, add_neg_cancel, mFourier_zero]; rfl
    linear_combination (mFourier (-n) t * f (t + y)) * this.symm
  simp_rw [key]
  rw [integral_const_mul, integral_add_right_eq_self (fun s => mFourier (-n) s * f s) y]

theorem mFourier_coe {d : Type*} [Fintype d] (n : d → ℤ) (r : d → ℝ) :
    mFourier n (fun i => ((r i : ℝ) : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * r i) := by
  simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply, Finset.mul_sum,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1; push_cast; ring

/-- The point of the torus `ℝ¹²/ℤ¹²` reached by the gauge translation `a ↦ a + d₀θ` of the link
angles `a = 2πx`. -/
noncomputable def shift (θ : Fin 8 → ℝ) : UnitAddTorus (Fin 12) :=
  fun e => (((∑ v, (incidence e v : ℝ) * θ v) / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- **The coefficient-space gauge translation is the geometric one**: the characters of
`f(· + d₀θ)` are `e^{iθ·d₀ᵀm} f̂(m)`. -/
theorem translate_eq_gauge (f : UnitAddTorus (Fin 12) → ℂ) (θ : Fin 8 → ℝ) :
    mFourierCoeff (fun x => f (x + shift θ)) = gaugeU θ (mFourierCoeff f) := by
  funext m
  rw [mFourierCoeff_translate, gaugeU_apply]
  unfold shift
  rw [mFourier_coe]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg : ∀ v, ((gauss m v : ℤ) : ℂ) = ∑ e, ((incidence e v : ℤ) : ℂ) * ((m e : ℤ) : ℂ) :=
    fun v => by
      rw [gauss_apply]; push_cast; rfl
  simp_rw [hg]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => ?_
  field_simp

/-- A continuous strictly positive ground state has square-summable characters (Parseval) and a
nonvanishing constant mode `ψ̂₀(0) = ∫ψ₀ > 0`. -/
theorem positive_coeff (ψ₀ : UnitAddTorus (Fin 12) → ℝ) (hc : Continuous ψ₀)
    (hpos : ∀ x, 0 < ψ₀ x) :
    L2Coeff (mFourierCoeff fun x => (ψ₀ x : ℂ)) ∧ mFourierCoeff (fun x => (ψ₀ x : ℂ)) 0 ≠ 0 := by
  constructor
  · let F : C(UnitAddTorus (Fin 12), ℂ) := ⟨fun x => (ψ₀ x : ℂ), by fun_prop⟩
    have h := (hasSum_sq_mFourierCoeff (F.toLp 2 volume ℂ)).summable
    simp_rw [mFourierCoeff_toLp] at h
    exact h
  · have hint : Integrable ψ₀ := hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hI : 0 < ∫ x, ψ₀ x := by
      rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hint]
      have : Function.support ψ₀ = Set.univ := Set.eq_univ_of_forall fun x => (hpos x).ne'
      rw [this]; simp
    have : mFourierCoeff (fun x => (ψ₀ x : ℂ)) 0 = ((∫ x, ψ₀ x : ℝ) : ℂ) := by
      simp [mFourierCoeff, mFourier_zero, integral_complex_ofReal]
    rw [this]; exact_mod_cast hI.ne'

end QEG.PaperIV.CubeL2

namespace QEG.PaperIV.CubeL2
open QEG.PaperIV.CubeGauss

/-- **Neutral ground state and charged gap on `L²(𝕋¹²)`** (Thm. `thm:qegIVR0CubeGauss`(ii)),
at the cube coupling `e² = 4πα` of the derived `α`: let `ψ₀` be the continuous, strictly positive
ground state of the Kogut–Susskind Hamiltonian, with simple ground eigenspace (Perron–Frobenius,
cited in `QEG.Cited.PerronFrobeniusGround`), and `ψ̂₀` its characters. Then `ψ₀` is invariant under
every gauge translation `a ↦ a + d₀θ`, `Ĝ_vψ̂₀ = 0` for every vertex, and no square-summable state
of a sector `ker(Ĝ - N)`, `N ≠ 0`, has the vacuum energy. -/
theorem qeg_cube_neutral_ground (E : ℝ) (E₀ : ℂ) (ψ₀ : UnitAddTorus (Fin 12) → ℝ)
    (hc : Continuous ψ₀) (hpos : ∀ x, 0 < ψ₀ x)
    (hψ : ham E (4 * Real.pi / QEG.PaperIV.alphaInvRet) (mFourierCoeff fun x => (ψ₀ x : ℂ))
      = E₀ • mFourierCoeff fun x => (ψ₀ x : ℂ))
    (hsimple : ∀ φ, L2Coeff φ → ham E (4 * Real.pi / QEG.PaperIV.alphaInvRet) φ = E₀ • φ →
      ∃ a : ℂ, φ = a • mFourierCoeff fun x => (ψ₀ x : ℂ)) :
    0 < 4 * Real.pi / QEG.PaperIV.alphaInvRet ∧
    (∀ θ, mFourierCoeff (fun x => (ψ₀ (x + shift θ) : ℂ)) = mFourierCoeff fun x => (ψ₀ x : ℂ)) ∧
    (∀ v, gaussOp v (mFourierCoeff fun x => (ψ₀ x : ℂ)) = 0) ∧
    (∀ N : Fin 8 → ℤ, N ≠ 0 → ∀ φ, L2Coeff φ → (∀ v, gaussOp v φ = (N v : ℂ) • φ) →
      ham E (4 * Real.pi / QEG.PaperIV.alphaInvRet) φ = E₀ • φ → φ = 0) := by
  obtain ⟨hL2, h0⟩ := positive_coeff ψ₀ hc hpos
  refine ⟨div_pos (by positivity) (by linarith [QEG.PaperIV.alphaInvRet_window.1]),
    fun θ => ?_, ground_gauss_zero _ _ E₀ _ hL2 hψ hsimple h0,
    fun N hN φ hφL2 hφ hE => charged_no_ground _ _ E₀ _ hL2 hψ hsimple h0 N hN φ hφL2 hφ hE⟩
  rw [translate_eq_gauge (fun x => (ψ₀ x : ℂ)) θ]
  exact ground_gauge_fixed _ _ E₀ _ hL2 hψ hsimple h0 θ

end QEG.PaperIV.CubeL2
