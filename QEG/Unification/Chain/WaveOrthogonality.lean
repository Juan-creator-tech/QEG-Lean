module

public import QEG.Unification.Chain.CarrierFlux

/-!
# Waves of different momenta do not pair (Theorem 6.1 (iv))

**Starting points**: `current_mean` and `carrierOmega` (`CarrierFlux`).

The form of the carrier on the waves of a finite family of momenta is the flux of the symplectic current of the joint
action, normalized by the volume. The current is conserved, so its flux does not depend on the hypersurface, and it is
the mean over the cubes `(0, T]ⁿ` of the coordinates of the carrier, as `T → ∞` (the Bohr mean). A real wave of momentum
`k` is a plane wave of phase `k·x`.

* `cubeMean_exp_zero`, `cubeMean_cos_zero`, `cubeMean_sin_zero`: the mean of a plane wave `e^{i q·x}`, `q ≠ 0`, tends
  to `0` (the integral over the cube is the product of the one-dimensional integrals, and one factor is bounded).
* `pair_eq`, `pair_cross`, `pair_diag`: the product of two waves is a sum of plane waves of wave vectors `p ∓ q`; for
  `p ≠ ±q` its mean tends to `0`, for `p = q ≠ 0` to the phase mean.
* `total_current_mean`: the mean of the total current of two configurations, with any couplings `A i j` between the
  momenta, tends to `−½ Σᵢ waveForm (Aᵢᵢ + Aᵢᵢᵀ)`: the cross terms vanish.
* `carrierOmega_mean`: with the per-momentum forms of the joint action (`carrier_form`), the mean current through the
  opposite conormal is `carrierOmega`; that waves of different momenta do not pair is derived, not defined.
* `coupling_of_flux`, `carrierOmega_family`: the coupling of each momentum with itself is half the flux of the joint
  action (clause 7, `carrier_form`), and on any family of distinct future null momenta the mean current is `carrierOmega`.
* `joint_family_form`: from the postulate through `carrier_form`, for every family of distinct future null momenta.
* `future_momenta`, `future_family`: for distinct future momenta `k ≠ 0`, `kᵢ − kⱼ ≠ 0` and `kᵢ + kⱼ ≠ 0`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Filter Topology MeasureTheory Matrix Module QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperII QEG.Unification.Joint

noncomputable section


abbrev cubeμ (n : ℕ) (T : ℝ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc (0:ℝ) T)

instance (n : ℕ) (T : ℝ) : IsFiniteMeasure (cubeμ n T) := by unfold cubeμ; infer_instance

/-- the mean over the cube `(0, T]ⁿ` of the hypersurface -/
def cubeMean (n : ℕ) (f : (Fin n → ℝ) → ℝ) (T : ℝ) : ℝ := (∫ x, f x ∂cubeμ n T) / T ^ n

def waveDot {n : ℕ} (q x : Fin n → ℝ) : ℝ := ∑ l, q l * x l

theorem continuous_dot {n : ℕ} (q : Fin n → ℝ) : Continuous (waveDot q) := by unfold waveDot; fun_prop

theorem integrable_cont {n : ℕ} {T : ℝ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f (cubeμ n T) :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

theorem cubeMean_const {n : ℕ} {T : ℝ} (hT : 0 < T) (a : ℝ) : cubeMean n (fun _ => a) T = a := by
  unfold cubeMean cubeμ
  rw [integral_const, smul_eq_mul, Measure.real, Measure.pi_univ]
  simp [Real.volume_Ioc, ENNReal.toReal_prod, hT.le]
  field_simp

theorem int_exp_bound {q : ℝ} (hq : q ≠ 0) (T : ℝ) :
    ‖∫ x in (0:ℝ)..T, Complex.exp (Complex.I * q * x)‖ ≤ 2 / |q| := by
  have hq' : (Complex.I * q) ≠ 0 := by simp [hq]
  have e := integral_exp_mul_complex (a := 0) (b := T) hq'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at e
  rw [e, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg q)
  calc ‖Complex.exp (Complex.I * q * T) - 1‖ ≤ ‖Complex.exp (Complex.I * q * T)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
      have : Complex.I * q * T = ((q * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]; norm_num

theorem int_exp_bound_T (q : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ x in (0:ℝ)..T, Complex.exp (Complex.I * q * x)‖ ≤ T := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := 1)
    (f := fun x : ℝ => Complex.exp (Complex.I * q * x)) (fun x _ => by
      have : Complex.I * q * x = ((q * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I])
  simpa [abs_of_nonneg hT] using this

/-- the complex mean over the cube -/
noncomputable def cubeMeanC (n : ℕ) (f : (Fin n → ℝ) → ℂ) (T : ℝ) : ℂ :=
  (∫ x, f x ∂(Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc (0:ℝ) T))) / (T : ℂ) ^ n

theorem cube_factor {n : ℕ} (q : Fin n → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ x, Complex.exp (Complex.I * ∑ l, (q l : ℂ) * x l) ∂(Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc (0:ℝ) T))) =
      ∏ l, ∫ x in (0:ℝ)..T, Complex.exp (Complex.I * q l * x) := by
  have e : (fun x : Fin n → ℝ => Complex.exp (Complex.I * ∑ l, (q l : ℂ) * x l)) =
      fun x => ∏ l, (fun (l : Fin n) (y : ℝ) => Complex.exp (Complex.I * q l * y)) l (x l) := by
    funext x; rw [Finset.mul_sum, Complex.exp_sum]; simp only [mul_assoc]
  rw [e]
  refine (integral_fintype_prod_eq_prod (𝕜 := ℂ) (E := fun _ => ℝ) (fun (l : Fin n) (y : ℝ) => Complex.exp (Complex.I * q l * y))).trans ?_
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_of_le hT]

/-- **Orthogonality of plane waves on the hypersurface**: the cube mean of `e^{i q·x}` tends to `0` for `q ≠ 0`. -/
theorem cubeMean_exp_zero {n : ℕ} {q : Fin n → ℝ} (hq : q ≠ 0) :
    Tendsto (fun T => cubeMeanC n (fun x => Complex.exp (Complex.I * ∑ l, (q l : ℂ) * x l)) T) atTop (𝓝 0) := by
  obtain ⟨l0, hl0⟩ : ∃ l, q l ≠ 0 := by by_contra h; push Not at h; exact hq (funext h)
  have hn : 0 < n := Fin.pos l0
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := 2 / |q l0|)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [cubeMeanC, cube_factor q hT.le, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT,
    norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l0)]
  have hrest : ∏ l ∈ Finset.univ.erase l0, ‖∫ x in (0:ℝ)..T, Complex.exp (Complex.I * q l * x)‖ ≤ T ^ (n - 1) := by
    calc _ ≤ ∏ l ∈ Finset.univ.erase l0, T := by
          gcongr with l
          exact int_exp_bound_T _ hT.le
      _ = T ^ (n - 1) := by simp [Finset.card_erase_of_mem]
  have hTn : T ^ n = T * T ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hTn, id, div_le_div_iff₀ (by positivity) hT]
  have h1 := int_exp_bound hl0 T
  have h2 : 0 ≤ ∏ l ∈ Finset.univ.erase l0, ‖∫ x in (0:ℝ)..T, Complex.exp (Complex.I * q l * x)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have h3 := mul_le_mul h1 hrest h2 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h3 hT.le]

theorem exp_dot {n : ℕ} (q x : Fin n → ℝ) :
    Complex.exp (Complex.I * ∑ l, (q l : ℂ) * x l) = Complex.exp ((waveDot q x : ℝ) * Complex.I) := by
  unfold waveDot; push_cast; ring_nf

theorem integrable_exp {n : ℕ} {T : ℝ} (q : Fin n → ℝ) :
    Integrable (fun x : Fin n → ℝ => Complex.exp (Complex.I * ∑ l, (q l : ℂ) * x l)) (cubeμ n T) := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun x => ?_)
  rw [exp_dot, Complex.norm_exp_ofReal_mul_I]

theorem cubeMean_cos_zero {n : ℕ} {q : Fin n → ℝ} (hq : q ≠ 0) :
    Tendsto (fun T => cubeMean n (fun x => Real.cos (waveDot q x)) T) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (cubeMean_exp_zero hq)
  simp only [Complex.zero_re] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp, cubeMeanC, cubeMean]
  have hi := _root_.integral_re (integrable_exp (T := T) q)
  simp only [RCLike.re_to_complex] at hi
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
  change (∫ x, Complex.exp (Complex.I * ∑ l, (q l : ℂ) * x l) ∂cubeμ n T).re / _ = _
  rw [← hi]
  congr 2; funext x; rw [exp_dot, Complex.exp_ofReal_mul_I_re]

theorem cubeMean_sin_zero {n : ℕ} {q : Fin n → ℝ} (hq : q ≠ 0) :
    Tendsto (fun T => cubeMean n (fun x => Real.sin (waveDot q x)) T) atTop (𝓝 0) := by
  have h := (Complex.continuous_im.tendsto 0).comp (cubeMean_exp_zero hq)
  simp only [Complex.zero_im] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp, cubeMeanC, cubeMean]
  have hi := _root_.integral_im (integrable_exp (T := T) q)
  simp only [RCLike.im_to_complex] at hi
  rw [← Complex.ofReal_pow, Complex.div_ofReal_im]
  change (∫ x, Complex.exp (Complex.I * ∑ l, (q l : ℂ) * x l) ∂cubeμ n T).im / _ = _
  rw [← hi]
  congr 2; funext x; rw [exp_dot, Complex.exp_ofReal_mul_I_im]


theorem integrable_cos {n : ℕ} {T : ℝ} (q : Fin n → ℝ) : Integrable (fun x => Real.cos (waveDot q x)) (cubeμ n T) :=
  integrable_cont (by have := continuous_dot q; fun_prop) fun x => Real.abs_cos_le_one _

theorem integrable_sin {n : ℕ} {T : ℝ} (q : Fin n → ℝ) : Integrable (fun x => Real.sin (waveDot q x)) (cubeμ n T) :=
  integrable_cont (by have := continuous_dot q; fun_prop) fun x => Real.abs_sin_le_one _

theorem cubeMean_add {n : ℕ} {T : ℝ} {f g : (Fin n → ℝ) → ℝ} (hf : Integrable f (cubeμ n T)) (hg : Integrable g (cubeμ n T)) :
    cubeMean n (fun x => f x + g x) T = cubeMean n f T + cubeMean n g T := by
  unfold cubeMean; rw [integral_add hf hg, add_div]

theorem cubeMean_sub {n : ℕ} {T : ℝ} {f g : (Fin n → ℝ) → ℝ} (hf : Integrable f (cubeμ n T)) (hg : Integrable g (cubeμ n T)) :
    cubeMean n (fun x => f x - g x) T = cubeMean n f T - cubeMean n g T := by
  unfold cubeMean; rw [integral_sub hf hg, sub_div]

theorem cubeMean_mul {n : ℕ} {T : ℝ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    cubeMean n (fun x => c * f x) T = c * cubeMean n f T := by
  unfold cubeMean; rw [integral_const_mul, mul_div_assoc]

theorem cubeMean_sum {n : ℕ} {T : ℝ} {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) (cubeμ n T)) :
    cubeMean n (fun x => ∑ i ∈ s, f i x) T = ∑ i ∈ s, cubeMean n (f i) T := by
  unfold cubeMean; rw [integral_finsetSum s hf, Finset.sum_div]

theorem dot_sub {n : ℕ} (p q x : Fin n → ℝ) : waveDot (p - q) x = waveDot p x - waveDot q x := by
  unfold waveDot; simp [sub_mul, Finset.sum_sub_distrib]

theorem dot_add {n : ℕ} (p q x : Fin n → ℝ) : waveDot (p + q) x = waveDot p x + waveDot q x := by
  unfold waveDot; simp [add_mul, Finset.sum_add_distrib]

/-- the value at the point `x` of the hypersurface of the field of a real wave of amplitudes `a` and wave vector `q`,
and of its derivative along the phase -/
def wavePos {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (a : V × V) (q x : Fin n → ℝ) : V :=
  Real.cos (waveDot q x) • a.1 + Real.sin (waveDot q x) • a.2
def waveVel {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (a : V × V) (q x : Fin n → ℝ) : V :=
  -Real.sin (waveDot q x) • a.1 + Real.cos (waveDot q x) • a.2

/-- the product of two waves is a sum of plane waves of wave vectors `p − q` and `p + q` -/
theorem pair_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b : V × V) (p q x : Fin n → ℝ) :
    B (waveVel a p x) (wavePos b q x) =
      (B a.2 b.1 - B a.1 b.2) / 2 * Real.cos (waveDot (p - q) x) + (B a.2 b.1 + B a.1 b.2) / 2 * Real.cos (waveDot (p + q) x) +
      (-B a.1 b.1 - B a.2 b.2) / 2 * Real.sin (waveDot (p - q) x) + (B a.2 b.2 - B a.1 b.1) / 2 * Real.sin (waveDot (p + q) x) := by
  rw [dot_sub, dot_add, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  simp only [waveVel, wavePos, map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
  ring

theorem integrable_pair {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} {T : ℝ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b : V × V) (p q : Fin n → ℝ) :
    Integrable (fun x => B (waveVel a p x) (wavePos b q x)) (cubeμ n T) := by
  simp_rw [pair_eq]
  exact ((((integrable_cos _).const_mul _).add ((integrable_cos _).const_mul _)).add ((integrable_sin _).const_mul _)).add
    ((integrable_sin _).const_mul _)

/-- the mean of a sum of four plane waves -/
theorem cubeMean_four {n : ℕ} {T : ℝ} (α β γ δ : ℝ) (u v : Fin n → ℝ) :
    cubeMean n (fun x => α * Real.cos (waveDot u x) + β * Real.cos (waveDot v x) + γ * Real.sin (waveDot u x) + δ * Real.sin (waveDot v x)) T =
      α * cubeMean n (fun x => Real.cos (waveDot u x)) T + β * cubeMean n (fun x => Real.cos (waveDot v x)) T +
      γ * cubeMean n (fun x => Real.sin (waveDot u x)) T + δ * cubeMean n (fun x => Real.sin (waveDot v x)) T := by
  have i1 := (integrable_cos (T := T) u).const_mul α
  have i2 := (integrable_cos (T := T) v).const_mul β
  have i3 := (integrable_sin (T := T) u).const_mul γ
  have i4 := (integrable_sin (T := T) v).const_mul δ
  have i12 : Integrable (fun x => α * Real.cos (waveDot u x) + β * Real.cos (waveDot v x)) (cubeμ n T) := i1.add i2
  have i123 : Integrable (fun x => α * Real.cos (waveDot u x) + β * Real.cos (waveDot v x) + γ * Real.sin (waveDot u x)) (cubeμ n T) :=
    i12.add i3
  rw [cubeMean_add i123 i4, cubeMean_add i12 i3, cubeMean_add i1 i2,
    cubeMean_mul, cubeMean_mul, cubeMean_mul, cubeMean_mul]

/-- **Waves of different wave vectors do not pair**: for `p ≠ ±q` the mean of the product tends to `0`. -/
theorem pair_cross {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b : V × V) {p q : Fin n → ℝ}
    (h1 : p - q ≠ 0) (h2 : p + q ≠ 0) :
    Tendsto (fun T => cubeMean n (fun x => B (waveVel a p x) (wavePos b q x)) T) atTop (𝓝 0) := by
  have e : (fun x => B (waveVel a p x) (wavePos b q x)) = _ := funext (pair_eq B a b p q)
  rw [e]; simp_rw [cubeMean_four]
  have := ((((tendsto_const_nhds (x := (B a.2 b.1 - B a.1 b.2) / 2)).mul (cubeMean_cos_zero h1)).add
    ((tendsto_const_nhds (x := (B a.2 b.1 + B a.1 b.2) / 2)).mul (cubeMean_cos_zero h2))).add
    ((tendsto_const_nhds (x := (-B a.1 b.1 - B a.2 b.2) / 2)).mul (cubeMean_sin_zero h1))).add
    ((tendsto_const_nhds (x := (B a.2 b.2 - B a.1 b.1) / 2)).mul (cubeMean_sin_zero h2))
  simpa using this

/-- **A wave pairs with itself by the phase mean**: for `p ≠ 0` the mean tends to `(B(a₂,b₁) − B(a₁,b₂))/2`. -/
theorem pair_diag {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b : V × V) {p : Fin n → ℝ}
    (hp : p ≠ 0) :
    Tendsto (fun T => cubeMean n (fun x => B (waveVel a p x) (wavePos b p x)) T) atTop (𝓝 ((B a.2 b.1 - B a.1 b.2) / 2)) := by
  have h2 : p + p ≠ 0 := by
    intro h; apply hp; funext l; have := congrFun h l; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
  have e : (fun x => B (waveVel a p x) (wavePos b p x)) = _ := funext (pair_eq B a b p p)
  rw [e]; simp_rw [cubeMean_four]
  have c0 : ∀ T, 0 < T → cubeMean n (fun x => Real.cos (waveDot (p - p) x)) T = 1 := fun T hT => by
    have : (fun x => Real.cos (waveDot (p - p) x)) = fun _ => (1 : ℝ) := by funext x; simp [waveDot]
    rw [this, cubeMean_const hT]
  have s0 : ∀ T, cubeMean n (fun x => Real.sin (waveDot (p - p) x)) T = 0 := fun T => by
    have : (fun x => Real.sin (waveDot (p - p) x)) = fun _ => (0 : ℝ) := by funext x; simp [waveDot]
    rw [this]; simp [cubeMean]
  have := (((tendsto_const_nhds (x := (B a.2 b.1 - B a.1 b.2) / 2)).add
    ((tendsto_const_nhds (x := (B a.2 b.1 + B a.1 b.2) / 2)).mul (cubeMean_cos_zero h2))).add (tendsto_const_nhds (x := (0:ℝ)))).add
    ((tendsto_const_nhds (x := (B a.2 b.2 - B a.1 b.1) / 2)).mul (cubeMean_sin_zero h2))
  simp only [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [c0 T hT, s0 T]; ring


/-- **The total current of two configurations**: with couplings `A i j` between the waves of the momenta `i`, `j`, the
mean over the hypersurface of `Σᵢⱼ A i j (∂xᵢ, yⱼ) − A i j (∂yᵢ, xⱼ)` tends to the sum over the momenta of the phase
means of the diagonal terms. -/
theorem total_current_mean {V : Type*} [AddCommGroup V] [Module ℝ V] {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (A : κ → κ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (q : κ → Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (hd : ∀ i j, i ≠ j → q i - q j ≠ 0 ∧ q i + q j ≠ 0) (x y : κ → V × V) :
    Tendsto (fun T => cubeMean n (fun ξ => ∑ i, ∑ j, (A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ) -
        A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ))) T) atTop
      (𝓝 (∑ i, ((A i i (x i).2 (y i).1 - A i i (x i).1 (y i).2) / 2 - (A i i (y i).2 (x i).1 - A i i (y i).1 (x i).2) / 2))) := by
  have hint : ∀ T i j, Integrable (fun ξ => A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ) -
      A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ)) (cubeμ n T) := fun T i j =>
    (integrable_pair _ _ _ _ _).sub (integrable_pair _ _ _ _ _)
  have e : ∀ T, cubeMean n (fun ξ => ∑ i, ∑ j, (A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ) -
      A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ))) T =
      ∑ i, ∑ j, (cubeMean n (fun ξ => A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ)) T -
        cubeMean n (fun ξ => A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ)) T) := fun T => by
    rw [cubeMean_sum _ fun i _ => integrable_finsetSum _ fun j _ => hint T i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cubeMean_sum _ fun j _ => hint T i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact cubeMean_sub (integrable_pair _ _ _ _ _) (integrable_pair _ _ _ _ _)
  simp_rw [e]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hlim : ∀ j, Tendsto (fun T => cubeMean n (fun ξ => A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ)) T -
      cubeMean n (fun ξ => A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ)) T) atTop
      (𝓝 (if j = i then (A i i (x i).2 (y i).1 - A i i (x i).1 (y i).2) / 2 - (A i i (y i).2 (x i).1 - A i i (y i).1 (x i).2) / 2 else 0)) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [if_true]
      exact (pair_diag _ _ _ (hq j)).sub (pair_diag _ _ _ (hq j))
    · simp only [hj, if_false]
      obtain ⟨h1, h2⟩ := hd i j (Ne.symm hj)
      simpa using (pair_cross (A i j) (x i) (y j) h1 h2).sub (pair_cross (A i j) (y i) (x j) h1 h2)
  have := tendsto_finsetSum (Finset.univ : Finset κ) fun j _ => hlim j
  simpa [Finset.sum_ite_eq'] using this

/-- **The form of the carrier is the mean current** (Theorem 6.1 (iv)): if at every momentum the symmetrized diagonal
coupling is the form of the joint action, `Aᵢᵢ + Aᵢᵢᵀ = 2 wᵢ ⟨·,·⟩_{c₂ᵢ, c₁ᵢ}` (`carrier_form`, `actionOmega`), the mean
current through the opposite conormal tends to `carrierOmega`. Waves of different momenta do not pair: the cross
couplings `A i j`, `i ≠ j`, whatever they are, leave no trace. -/
theorem carrierOmega_mean {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : κ → κ → Rad →ₗ[ℝ] Rad →ₗ[ℝ] ℝ)
    (q : κ → Fin n → ℝ) (hq : ∀ i, q i ≠ 0) (hd : ∀ i j, i ≠ j → q i - q j ≠ 0 ∧ q i + q j ≠ 0)
    (w c₂ c₁ : κ → ℝ) (hA : ∀ i u v, A i i u v + A i i v u = 2 * (w i * radForm (c₂ i) (c₁ i) u v)) (x y : Waves κ) :
    Tendsto (fun T => cubeMean n (fun ξ => -∑ i, ∑ j, (A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ) -
        A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ))) T) atTop (𝓝 (carrierOmega w c₂ c₁ x y)) := by
  have h := (total_current_mean A q hq hd x y).neg
  have e : ∀ T, cubeMean n (fun ξ => -∑ i, ∑ j, (A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ) -
      A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ))) T = -cubeMean n (fun ξ => ∑ i, ∑ j,
      (A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ) - A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ))) T := fun T => by
    rw [show (fun ξ => -∑ i, ∑ j, (A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ) -
      A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ))) = fun ξ => (-1) * ∑ i, ∑ j, (A i j (waveVel (x i) (q i) ξ) (wavePos (y j) (q j) ξ) -
      A i j (waveVel (y i) (q i) ξ) (wavePos (x j) (q j) ξ)) from funext fun _ => by ring, cubeMean_mul]; ring
  simp_rw [e]
  convert h using 2
  rw [carrierOmega_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := hA i (x i).2 (y i).1
  have h2 := hA i (x i).1 (y i).2
  have s1 := radForm_symm (c₂ i) (c₁ i) (x i).2 (y i).1
  linarith

/-- **Distinct future momenta pair only with themselves**: for momenta with positive energy `k₀ > 0`, `k ≠ 0` and
`k + k' ≠ 0`, so the hypotheses of `total_current_mean` hold for any family of distinct future momenta. -/
theorem future_momenta {m : ℕ} {k k' : Fin (m + 1) → ℝ} (h0 : 0 < k 0) (h0' : 0 < k' 0) :
    k ≠ 0 ∧ k + k' ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrFun h 0; simp at this; linarith
  · have := congrFun h 0; simp at this; linarith

/-- the hypotheses of `carrierOmega_mean` for a family of distinct future momenta -/
theorem future_family {κ : Type*} {m : ℕ} (k : κ → Fin (m + 1) → ℝ) (hk : Function.Injective k) (h0 : ∀ i, 0 < k i 0) :
    (∀ i, k i ≠ 0) ∧ ∀ i j, i ≠ j → k i - k j ≠ 0 ∧ k i + k j ≠ 0 :=
  ⟨fun i => (future_momenta (h0 i) (h0 i)).1, fun i j hij =>
    ⟨sub_ne_zero.2 fun h => hij (hk h), (future_momenta (h0 i) (h0 j)).2⟩⟩

/-- **The coupling of a momentum with itself, from the flux of the joint action**: on the radiative kernel `V` the flux
of the joint action is `W · radForm c₂ c₁ (T x) (T y)` (clause 7 of `gravity_electromagnetism`, `carrier_form`); pulled
back by a linear section `S` of `T`, half of it is a coupling on the transverse parts whose symmetrization is
`2 (W/2) radForm c₂ c₁`, as `carrierOmega_mean` asks. -/
theorem coupling_of_flux {V : Submodule ℝ (Conf (Fin 4))} (T : V →ₗ[ℝ] Rad) (hT : Function.Surjective T)
    (Φ : Conf (Fin 4) → Conf (Fin 4) → ℝ) (Wc c₂ c₁ : ℝ) (hΦ : ∀ x y : V, Φ x.1 y.1 = Wc * radForm c₂ c₁ (T x) (T y)) :
    ∃ (S : Rad →ₗ[ℝ] V) (A : Rad →ₗ[ℝ] Rad →ₗ[ℝ] ℝ), (∀ u, T (S u) = u) ∧ (∀ u v, A u v = Φ (S u).1 (S v).1 / 2) ∧
      ∀ u v, A u v + A v u = 2 * (Wc / 2 * radForm c₂ c₁ u v) := by
  obtain ⟨S, hS⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hT)
  have hTS : ∀ u, T (S u) = u := fun u => by simpa using LinearMap.congr_fun hS u
  let A : Rad →ₗ[ℝ] Rad →ₗ[ℝ] ℝ := (Wc / 2) • radForm c₂ c₁
  refine ⟨S, A, hTS, fun u v => ?_, fun u v => ?_⟩
  · rw [hΦ, hTS, hTS]; simp [A]; ring
  · simp only [A, LinearMap.smul_apply, smul_eq_mul]; rw [radForm_symm c₂ c₁ v u]; ring

/-- **The form of the joint action on a family of distinct future null momenta is `carrierOmega`** (Theorem 6.1 (iv)):
at each momentum `kᵢ` the coupling of the waves with themselves is half the flux of the joint action through `m`
(`coupling_of_flux`, from clause 7), the couplings between different momenta are whatever the action gives, and the
mean of the current through the opposite conormal tends to `carrierOmega` with the weights `Wᵢ/2`. -/
theorem carrierOmega_family {κ : Type} [Fintype κ] [DecidableEq κ] (k : κ → Fin 4 → ℝ) (hk : Function.Injective k)
    (h0 : ∀ i, 0 < k i 0) (V : κ → Submodule ℝ (Conf (Fin 4))) (T : ∀ i, V i →ₗ[ℝ] Rad) (hT : ∀ i, Function.Surjective (T i))
    (Φ : κ → Conf (Fin 4) → Conf (Fin 4) → ℝ) (Wc : κ → ℝ) (c₂ c₁ : ℝ)
    (hΦ : ∀ i (x y : V i), Φ i x.1 y.1 = Wc i * radForm c₂ c₁ (T i x) (T i y))
    (Across : κ → κ → Rad →ₗ[ℝ] Rad →ₗ[ℝ] ℝ) (x y : Waves κ) :
    ∃ A : κ → κ → Rad →ₗ[ℝ] Rad →ₗ[ℝ] ℝ, (∀ i j, i ≠ j → A i j = Across i j) ∧
      (∀ i, ∃ S : Rad →ₗ[ℝ] V i, (∀ u, T i (S u) = u) ∧ ∀ u v, A i i u v = Φ i (S u).1 (S v).1 / 2) ∧
      Tendsto (fun R => cubeMean 4 (fun ξ => -∑ i, ∑ j, (A i j (waveVel (x i) (k i) ξ) (wavePos (y j) (k j) ξ) -
        A i j (waveVel (y i) (k i) ξ) (wavePos (x j) (k j) ξ))) R) atTop
        (𝓝 (carrierOmega (fun i => Wc i / 2) (fun _ => c₂) (fun _ => c₁) x y)) := by
  have hc := fun i => coupling_of_flux (T i) (hT i) (Φ i) (Wc i) c₂ c₁ (hΦ i)
  choose S Ad hTS hAd hsym using hc
  let A : κ → κ → Rad →ₗ[ℝ] Rad →ₗ[ℝ] ℝ := fun i j => if i = j then Ad i else Across i j
  have hAi : ∀ i, A i i = Ad i := fun i => by simp [A]
  obtain ⟨hq, hd⟩ := future_family k hk h0
  refine ⟨A, fun i j hij => by simp [A, hij], fun i => ⟨S i, hTS i, fun u v => by rw [hAi]; exact hAd i u v⟩, ?_⟩
  exact carrierOmega_mean A k hq hd _ _ _ (fun i u v => by rw [hAi]; exact hsym i u v) x y

/-- **The form of the joint action on a family of momenta** (Theorem 6.1 (iv)), from the postulate through
`carrier_form`: for every finite family of distinct future null momenta `kᵢ` and every conormal `m`, with the coupling
of each momentum with itself half the flux of the joint action and any couplings between different momenta, the mean
current through the opposite conormal tends to `carrierOmega` with the weights `−√|G| (kᵢ·G⁻¹m)/2` and the constants
`c`, `8sz` of the joint action. -/
theorem joint_family_form {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel} {𝒲 : World}
    (h𝒲 : 𝒲.SingleSubstrate) (R : HistoryRealization hODE M n) (e : Idx n ≃ Fin 4) (J : JointCarrier 𝒲 R.toFlatRealization e)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    {s c z θ : ℝ} (hs2 : s ^ 2 = 1) (hflat : OnSheet s (flatG R.toFlatRealization e)) (hsel : Selected J.𝓛 s c z θ)
    (hc : c ≠ 0) (hz : z ≠ 0) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (k : κ → Fin 4 → ℝ), Function.Injective k → (∀ i, 0 < k i 0) →
        (∀ i, k2 (flatG R.toFlatRealization e)⁻¹ (k i) = 0) → ∀ (m : Fin 4 → ℝ) (Across : κ → κ → Rad →ₗ[ℝ] Rad →ₗ[ℝ] ℝ)
        (x y : Waves κ), ∃ (V : κ → Submodule ℝ (Conf (Fin 4))) (T : ∀ i, V i →ₗ[ℝ] Rad) (A : κ → κ → Rad →ₗ[ℝ] Rad →ₗ[ℝ] ℝ),
          (∀ i, Function.Surjective (T i)) ∧ (∀ i j, i ≠ j → A i j = Across i j) ∧
          (∀ i, ∃ S : Rad →ₗ[ℝ] V i, (∀ u, T i (S u) = u) ∧
            ∀ u v, A i i u v = fluxOf (carrierSym R.toFlatRealization e cd z) (k i) m (S u).1 (S v).1 / 2) ∧
          Tendsto (fun r => cubeMean 4 (fun ξ => -∑ i, ∑ j, (A i j (waveVel (x i) (k i) ξ) (wavePos (y j) (k j) ξ) -
            A i j (waveVel (y i) (k i) ξ) (wavePos (x j) (k j) ξ))) r) atTop
            (𝓝 (carrierOmega (fun i => -(Real.sqrt |(flatG R.toFlatRealization e).det| *
              (k i ⬝ᵥ (flatG R.toFlatRealization e)⁻¹ *ᵥ m)) / 2) (fun _ => c) (fun _ => 8 * s * z) x y)) := by
  obtain ⟨cd, hcd, hk⟩ := carrier_form h𝒲 R e J hFFT hU hs2 hflat hsel hc hz
  refine ⟨cd, hcd, fun {κ} _ _ k hinj h0 hnull m Across x y => ?_⟩
  have hne : ∀ i, k i ≠ 0 := (future_family k hinj h0).1
  have hdat := fun i => hk (k i) (hne i) (hnull i)
  choose V T L hL hV hT hT0 hfin hrot hform using hdat
  obtain ⟨A, hA1, hA2, hlim⟩ := carrierOmega_family k hinj h0 V T hT
    (fun i => fluxOf (carrierSym R.toFlatRealization e cd z) (k i) m)
    (fun i => -(Real.sqrt |(flatG R.toFlatRealization e).det| * (k i ⬝ᵥ (flatG R.toFlatRealization e)⁻¹ *ᵥ m))) c (8 * s * z)
    (fun i x y => (hform i).2 m x y) Across x y
  exact ⟨V, T, A, hT, hA1, hA2, hlim⟩

end

end QEG.Unification.Chain
