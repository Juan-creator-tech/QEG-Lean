module

public import QEG.PaperV.SupplementI
public import QEG.PaperV.Partials2

/-!
# Exact shear-dominated core profile (Paper V, Supplement, Thm S1.51)

For the source-supported axial-shear energy `E_q[s] = ∫ [Z/2 s'² + K/2 s² + Λ/4 s⁴] − q s(0)` with
`Z, K, Λ > 0`:

* `half_var`, `even_var`: the first variation of `E_q` at an even profile `s(x) = P(|x|)` whose half profile solves
  `Z P'' = K P + Λ P³` on `[0, R]`, in a direction `h` vanishing at `±R`, is `(−2Z P'(0) − q) h(0)`; so stationarity
  is the ODE off the source plus the jump condition `q = −2Z P'(0)` (`jump_of_stationary`);
* `csch_stationary`: the csch profile `A csch((|x| + x₀)/ξ)` with `A² = 2K/Λ`, `ξ² = Z/K`,
  `x₀ = ξ arsinh(A/s₀)` is stationary for `q = 2√(ZK) s₀ √(1 + Λs₀²/(2K))` (the source–core law), positive, even
  and decaying; `law_surj`: every `q > 0` is reached by exactly one `s₀ > 0`;
* `profile_unique_stationary`: every positive decaying stationary profile, `C²` on `[0, ∞)` with the ODE there and
  derivative tending to zero, equals the csch profile on `[0, ∞)`.
-/

@[expose] public section

namespace QEG.PaperVN.ShearProfile

open Real Filter Topology Set intervalIntegral QEG.PaperV QEG.PaperV.Partials

/-- **Half-line first variation**: with `Z P'' = K P + Λ P³` on `[0, R]` and `h(R) = 0`,
`∫₀ᴿ [Z P' h' + (K P + Λ P³) h] = −Z P'(0) h(0)`. -/
theorem half_var {Z K Λ R : ℝ} {P P' P'' h h' : ℝ → ℝ}
    (hP : ∀ x ∈ uIcc 0 R, HasDerivAt P (P' x) x) (hP' : ∀ x ∈ uIcc 0 R, HasDerivAt P' (P'' x) x)
    (hh : ∀ x ∈ uIcc 0 R, HasDerivAt h (h' x) x)
    (cP'' : ContinuousOn P'' (uIcc 0 R)) (ch' : ContinuousOn h' (uIcc 0 R))
    (ode : ∀ x ∈ uIcc 0 R, Z * P'' x = K * P x + Λ * P x ^ 3) (hRz : h R = 0) :
    ∫ x in (0 : ℝ)..R, (Z * P' x * h' x + (K * P x + Λ * P x ^ 3) * h x) = -(Z * P' 0 * h 0) := by
  have cP : ContinuousOn P (uIcc 0 R) := fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have cP' : ContinuousOn P' (uIcc 0 R) := fun x hx => (hP' x hx).continuousAt.continuousWithinAt
  have ch : ContinuousOn h (uIcc 0 R) := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable (fun x => Z * P' x * h' x) MeasureTheory.volume 0 R :=
    ((continuousOn_const.mul cP').mul ch').intervalIntegrable
  have i2 : IntervalIntegrable (fun x => (K * P x + Λ * P x ^ 3) * h x) MeasureTheory.volume 0 R :=
    (((continuousOn_const.mul cP).add (continuousOn_const.mul (cP.pow 3))).mul ch).intervalIntegrable
  rw [integral_add i1 i2]
  have ibp := integral_mul_deriv_eq_deriv_mul hP' hh (cP''.intervalIntegrable) (ch'.intervalIntegrable)
  have e1 : ∫ x in (0 : ℝ)..R, Z * P' x * h' x = Z * ∫ x in (0 : ℝ)..R, P' x * h' x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x in (0 : ℝ)..R, (K * P x + Λ * P x ^ 3) * h x = Z * ∫ x in (0 : ℝ)..R, P'' x * h x := by
    rw [← integral_const_mul]
    refine integral_congr fun x hx => ?_
    rw [← ode x hx]; ring
  rw [e1, e2, ibp, hRz]; ring

/-- **First variation at an even profile** `s(x) = P(|x|)` (derivative `P'(x)` on `x > 0`, `−P'(−x)` on `x < 0`)
in a direction `h` with `h(±R) = 0`: it equals `(−2Z P'(0) − q) h(0)`. -/
noncomputable def evenVar (Z K Λ q : ℝ) (P P' h h' : ℝ → ℝ) (R : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..R, (Z * P' x * h' x + (K * P x + Λ * P x ^ 3) * h x)) +
    (∫ x in (-R)..0, (Z * (-P' (-x)) * h' x + (K * P (-x) + Λ * P (-x) ^ 3) * h x)) - q * h 0

theorem even_var {Z K Λ q R : ℝ} {P P' P'' h h' : ℝ → ℝ}
    (hP : ∀ x ∈ uIcc 0 R, HasDerivAt P (P' x) x) (hP' : ∀ x ∈ uIcc 0 R, HasDerivAt P' (P'' x) x)
    (hh : ∀ x, HasDerivAt h (h' x) x) (cP'' : ContinuousOn P'' (uIcc 0 R)) (ch' : Continuous h')
    (ode : ∀ x ∈ uIcc 0 R, Z * P'' x = K * P x + Λ * P x ^ 3) (hR1 : h R = 0) (hR2 : h (-R) = 0) :
    evenVar Z K Λ q P P' h h' R = (-(2 * Z * P' 0) - q) * h 0 := by
  unfold evenVar
  rw [half_var hP hP' (fun x _ => hh x) cP'' ch'.continuousOn ode hR1]
  -- reflect the left half
  have hk : ∀ x, HasDerivAt (fun y => h (-y)) (-h' (-x)) x := fun x => by
    have := (hh (-x)).comp x (hasDerivAt_neg x)
    convert this using 1 <;> first | rfl | ring
  have hl := half_var (h := fun y => h (-y)) (h' := fun y => -h' (-y)) hP hP' (fun x _ => hk x) cP''
    (ch'.comp continuous_neg).neg.continuousOn ode (by simpa using hR2)
  have e : ∫ x in (-R)..0, (Z * (-P' (-x)) * h' x + (K * P (-x) + Λ * P (-x) ^ 3) * h x) =
      ∫ x in (0 : ℝ)..R, (Z * P' x * (-h' (-x)) + (K * P x + Λ * P x ^ 3) * h (-x)) := by
    have := integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun x => Z * (-P' (-x)) * h' x + (K * P (-x) + Λ * P (-x) ^ 3) * h x)
    simp only [neg_neg, neg_zero] at this
    rw [← this]; congr 1; funext x; ring
  rw [e, hl]; simp only [neg_zero]; ring

/-- **The jump condition**: a stationary even profile (`evenVar = 0` for every admissible direction) has
`q = −2Z P'(0)`; the test direction is `1 − x²/R²`. -/
theorem jump_of_stationary {Z K Λ q R : ℝ} (hR : 0 < R) {P P' P'' : ℝ → ℝ}
    (hP : ∀ x ∈ uIcc 0 R, HasDerivAt P (P' x) x) (hP' : ∀ x ∈ uIcc 0 R, HasDerivAt P' (P'' x) x)
    (cP'' : ContinuousOn P'' (uIcc 0 R)) (ode : ∀ x ∈ uIcc 0 R, Z * P'' x = K * P x + Λ * P x ^ 3)
    (hst : ∀ h h' : ℝ → ℝ, (∀ x, HasDerivAt h (h' x) x) → Continuous h' → h R = 0 → h (-R) = 0 →
      evenVar Z K Λ q P P' h h' R = 0) :
    q = -(2 * Z * P' 0) := by
  have hd : ∀ x, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / R ^ 2) (-(2 * x / R ^ 2)) x := fun x => by
    have := ((hasDerivAt_pow 2 x).div_const (R ^ 2)).const_sub 1
    convert this using 1; push_cast; ring
  have hc : Continuous fun x : ℝ => -(2 * x / R ^ 2) := by fun_prop
  have h0 := hst _ _ hd hc (by field_simp; ring) (by field_simp; ring)
  rw [even_var hP hP' hd cP'' hc ode (by field_simp; ring) (by field_simp; ring)] at h0
  simp at h0; linarith

/-- The source–core law. -/
noncomputable def law (Z K Λ s : ℝ) : ℝ := 2 * Real.sqrt (Z * K) * s * Real.sqrt (1 + Λ / (2 * K) * s ^ 2)

/-- **Every source fixes one core amplitude**: for `q > 0` there is exactly one `s₀ > 0` with `law s₀ = q`. -/
theorem law_surj {Z K Λ q : ℝ} (hZ : 0 < Z) (hK : 0 < K) (hΛ : 0 ≤ Λ) (hq : 0 < q) :
    ∃ s₀, 0 < s₀ ∧ law Z K Λ s₀ = q ∧ ∀ t, 0 < t → law Z K Λ t = q → t = s₀ := by
  have hc : 0 < 2 * Real.sqrt (Z * K) := by positivity
  set b := q / (2 * Real.sqrt (Z * K)) with hb
  have hb0 : 0 < b := by positivity
  have cont : ContinuousOn (law Z K Λ) (Icc 0 b) := by unfold law; fun_prop
  have h0 : law Z K Λ 0 = 0 := by simp [law]
  have hbq : q ≤ law Z K Λ b := by
    unfold law
    have : 1 ≤ Real.sqrt (1 + Λ / (2 * K) * b ^ 2) := by
      have h1 : (1 : ℝ) ≤ 1 + Λ / (2 * K) * b ^ 2 := by
        have : 0 ≤ Λ / (2 * K) := by positivity
        nlinarith [sq_nonneg b]
      simpa using Real.sqrt_le_sqrt h1
    have e : 2 * Real.sqrt (Z * K) * b = q := by rw [hb]; field_simp
    nlinarith
  obtain ⟨s₀, hs, hls⟩ := intermediate_value_Icc hb0.le cont ⟨by rw [h0]; exact hq.le, hbq⟩
  have hs0 : 0 < s₀ := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, h0] at hls; linarith
    · exact h
  refine ⟨s₀, hs0, hls, fun t ht htq => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := source_law_injective hZ hK hΛ ht hs0 h
    simp only [law] at htq hls; linarith
  · have := source_law_injective hZ hK hΛ hs0 ht h
    simp only [law] at htq hls; linarith

/-- The csch core data `A = √(2K/Λ)`, `ξ = √(Z/K)`, `x₀ = ξ arsinh(A/s₀)`. -/
structure CoreData (Z K Λ s₀ A ξ : ℝ) : Prop where
  hZ : 0 < Z
  hK : 0 < K
  hΛ : 0 < Λ
  hs : 0 < s₀
  hA : 0 < A
  hξ : 0 < ξ
  hA2 : A ^ 2 = 2 * K / Λ
  hξ2 : ξ ^ 2 = Z / K

theorem CoreData.x0_pos {Z K Λ s₀ A ξ : ℝ} (D : CoreData Z K Λ s₀ A ξ) : 0 < ξ * arsinh (A / s₀) :=
  mul_pos D.hξ (arsinh_pos_iff.2 (div_pos D.hA D.hs))

theorem CoreData.sinh_pos {Z K Λ s₀ A ξ : ℝ} (D : CoreData Z K Λ s₀ A ξ) {x : ℝ} (hx : 0 ≤ x) :
    0 < sinh ((x + ξ * arsinh (A / s₀)) / ξ) :=
  sinh_pos_iff.2 (div_pos (by linarith [D.x0_pos]) D.hξ)

/-- **The csch profile is a positive, decaying, stationary profile with the source–core law**: on `[0, ∞)` it solves
`Z P'' = K P + Λ P³`, `P(0) = s₀`, `P > 0`, `P → 0`, `P' < 0`, and the even profile `P(|x|)` is stationary for `E_q`
exactly when `q = law s₀`. -/
theorem csch_stationary {Z K Λ s₀ A ξ : ℝ} (D : CoreData Z K Λ s₀ A ξ) :
    let x₀ := ξ * arsinh (A / s₀)
    let P := cschProfile A ξ x₀
    let P' := cschProfile' A ξ x₀
    let P'' := cschProfile'' A ξ x₀
    (∀ x, 0 ≤ x → HasDerivAt P (P' x) x ∧ HasDerivAt P' (P'' x) x ∧ Z * P'' x = K * P x + Λ * P x ^ 3 ∧
      0 < P x ∧ P' x < 0) ∧
    P 0 = s₀ ∧ -(2 * Z * P' 0) = law Z K Λ s₀ ∧ Tendsto P atTop (𝓝 0) ∧
    ∀ q R, 0 < R → (∀ h h' : ℝ → ℝ, (∀ x, HasDerivAt h (h' x) x) → Continuous h' → h R = 0 → h (-R) = 0 →
      (evenVar Z K Λ q P P' h h' R = 0 ↔ h 0 = 0 ∨ q = law Z K Λ s₀)) := by
  intro x₀ P P' P''
  have hsp := fun x (hx : 0 ≤ x) => D.sinh_pos hx
  have pt : ∀ x, 0 ≤ x → HasDerivAt P (P' x) x ∧ HasDerivAt P' (P'' x) x ∧
      Z * P'' x = K * P x + Λ * P x ^ 3 ∧ 0 < P x ∧ P' x < 0 := by
    intro x hx
    have hs := (hsp x hx).ne'
    refine ⟨csch_deriv hs, csch_deriv2 D.hξ.ne' hs, ?_, ?_, ?_⟩
    · have := (shear_profile D.hξ D.hK D.hΛ D.hA2 D.hξ2 hs).1; linarith
    · exact div_pos D.hA (hsp x hx)
    · show -(A * cosh ((x + x₀) / ξ)) / (ξ * sinh ((x + x₀) / ξ) ^ 2) < 0
      apply div_neg_of_neg_of_pos
      · have := mul_pos D.hA (cosh_pos ((x + x₀) / ξ)); linarith
      · exact mul_pos D.hξ (pow_pos (hsp x hx) 2)
  have hcl := source_core_law D.hξ D.hK D.hΛ D.hZ D.hA D.hs D.hA2 D.hξ2
  obtain ⟨hP0, hlaw⟩ := hcl
  have hP'0 := (pt 0 le_rfl).2.2.2.2
  have hlaw' : -(2 * Z * P' 0) = law Z K Λ s₀ := by
    unfold law; rw [← hlaw, abs_of_neg hP'0]; ring
  have cP'' : ∀ R, 0 ≤ R → ContinuousOn P'' (uIcc 0 R) := by
    intro R hR x hx
    rw [uIcc_of_le hR] at hx
    have hs := (hsp x hx.1).ne'
    show ContinuousWithinAt (fun y => A * (sinh ((y + x₀) / ξ) ^ 2 + 2) / (ξ ^ 2 * sinh ((y + x₀) / ξ) ^ 3)) _ x
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact mul_ne_zero (pow_ne_zero _ D.hξ.ne') (pow_ne_zero _ hs)
  refine ⟨pt, hP0, hlaw', ?_, fun q R hR h h' hh ch' h1 h2 => ?_⟩
  · have ht : Tendsto (fun x => sinh ((x + x₀) / ξ)) atTop atTop := by
      have hlin : Tendsto (fun x => (x + x₀) / ξ) atTop atTop :=
        (tendsto_atTop_add_const_right _ x₀ tendsto_id).atTop_div_const D.hξ
      refine tendsto_atTop_mono' atTop ?_ hlin
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      exact self_le_sinh_iff.2 (div_nonneg (by linarith [D.x0_pos]) D.hξ.le)
    exact ht.const_div_atTop A
  · have hRu : ∀ x ∈ uIcc 0 R, 0 ≤ x := fun x hx => by rw [uIcc_of_le hR.le] at hx; exact hx.1
    rw [even_var (fun x hx => (pt x (hRu x hx)).1) (fun x hx => (pt x (hRu x hx)).2.1) hh (cP'' R hR.le) ch'
      (fun x hx => (pt x (hRu x hx)).2.2.1) h1 h2, hlaw']
    constructor
    · intro e
      rcases mul_eq_zero.1 e with e | e
      · right; linarith
      · left; exact e
    · rintro (e | e)
      · rw [e]; ring
      · rw [e]; ring

theorem antitone_Ici {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x)
    (hn : ∀ x, a ≤ x → f' x ≤ 0) : AntitoneOn f (Ici a) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  · intro x hx; rw [interior_Ici] at hx; exact (hf x (le_of_lt hx)).hasDerivWithinAt
  · intro x hx; rw [interior_Ici] at hx; exact hn x (le_of_lt hx)

theorem monotone_Ici {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x)
    (hn : ∀ x, a ≤ x → 0 ≤ f' x) : MonotoneOn f (Ici a) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  · intro x hx; rw [interior_Ici] at hx; exact (hf x (le_of_lt hx)).hasDerivWithinAt
  · intro x hx; rw [interior_Ici] at hx; exact hn x (le_of_lt hx)

/-- The rescaled first integral: `Z√(K/Z + Λs²/(2Z)) = √(ZK)√(1 + Λs²/(2K))`. -/
theorem field_law {Z K Λ s : ℝ} (hZ : 0 < Z) (hK : 0 < K) (hΛ : 0 ≤ Λ) :
    Z * Real.sqrt (K / Z + Λ / (2 * Z) * s ^ 2) = Real.sqrt (Z * K) * Real.sqrt (1 + Λ / (2 * K) * s ^ 2) := by
  have h1 : 0 ≤ K / Z + Λ / (2 * Z) * s ^ 2 := by positivity
  have h2 : 0 ≤ 1 + Λ / (2 * K) * s ^ 2 := by positivity
  calc Z * Real.sqrt (K / Z + Λ / (2 * Z) * s ^ 2)
      = Real.sqrt (Z ^ 2) * Real.sqrt (K / Z + Λ / (2 * Z) * s ^ 2) := by rw [Real.sqrt_sq hZ.le]
    _ = Real.sqrt (Z ^ 2 * (K / Z + Λ / (2 * Z) * s ^ 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt (Z * K * (1 + Λ / (2 * K) * s ^ 2)) := by congr 1; field_simp
    _ = _ := Real.sqrt_mul (by positivity) _

/-- **Uniqueness** (Thm S1.51): a profile `f` on `[0, ∞)`, `C²` there with `Z f'' = K f + Λ f³`, positive, with
`f, f' → 0`, whose even extension is stationary for `E_q` (`q > 0`), is the csch profile of the core amplitude
`s₀ = f(0)`, and `law s₀ = q`. -/
theorem profile_unique_stationary {Z K Λ q A ξ : ℝ} (hZ : 0 < Z) (hK : 0 < K) (hΛ : 0 < Λ)
    (hA : 0 < A) (hξ : 0 < ξ) (hA2 : A ^ 2 = 2 * K / Λ) (hξ2 : ξ ^ 2 = Z / K)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x) (hf' : ∀ x, 0 ≤ x → HasDerivAt f' (f'' x) x)
    (ode : ∀ x, 0 ≤ x → Z * f'' x = K * f x + Λ * f x ^ 3) (pos : ∀ x, 0 ≤ x → 0 < f x)
    (dec : Tendsto f atTop (𝓝 0)) (dec' : Tendsto f' atTop (𝓝 0))
    (hst : ∀ R, 0 < R → ∀ h h' : ℝ → ℝ, (∀ x, HasDerivAt h (h' x) x) → Continuous h' → h R = 0 → h (-R) = 0 →
      evenVar Z K Λ q f f' h h' R = 0) :
    0 < f 0 ∧ law Z K Λ (f 0) = q ∧ ∀ x, 0 ≤ x → f x = cschProfile A ξ (ξ * arsinh (A / f 0)) x := by
  set α := K / Z
  set β := Λ / (2 * Z)
  have hα : 0 < α := by positivity
  have hβ : 0 ≤ β := by positivity
  -- the jump condition
  have hu1 : ∀ x ∈ uIcc (0 : ℝ) 1, 0 ≤ x := fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx; exact hx.1
  have cf'' : ContinuousOn f'' (uIcc 0 1) := by
    have cf : ContinuousOn f (uIcc 0 1) := fun x hx => (hf x (hu1 x hx)).continuousAt.continuousWithinAt
    have : ContinuousOn (fun x => (K * f x + Λ * f x ^ 3) / Z) (uIcc 0 1) := by
      exact ((continuousOn_const.mul cf).add (continuousOn_const.mul (cf.pow 3))).div_const Z
    refine this.congr fun x hx => ?_
    have := ode x (hu1 x hx); field_simp; linarith
  have hjump := jump_of_stationary zero_lt_one (fun x hx => hf x (hu1 x hx)) (fun x hx => hf' x (hu1 x hx)) cf''
    (fun x hx => ode x (hu1 x hx)) (hst 1 zero_lt_one)
  -- the first integral
  set Fi := fun x => Z / 2 * f' x ^ 2 - K / 2 * f x ^ 2 - Λ / 4 * f x ^ 4
  have hFd : ∀ x, 0 ≤ x → HasDerivAt Fi 0 x := by
    intro x hx
    have h := ((((hf' x hx).pow 2).const_mul (Z / 2)).sub (((hf x hx).pow 2).const_mul (K / 2))).sub
      (((hf x hx).pow 4).const_mul (Λ / 4))
    convert h using 1
    have := ode x hx
    push_cast
    linear_combination (-(f' x)) * this
  have hFc : ∀ x, 0 ≤ x → Fi x = Fi 0 := by
    intro x hx
    exact constant_of_has_deriv_right_zero (a := 0) (b := x)
      (fun y hy => (hFd y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (hFd y hy.1).hasDerivWithinAt) x ⟨hx, le_rfl⟩
  have hF0 : Fi 0 = 0 := by
    have hlim : Tendsto Fi atTop (𝓝 (Z / 2 * 0 ^ 2 - K / 2 * 0 ^ 2 - Λ / 4 * 0 ^ 4)) :=
      (((dec'.pow 2).const_mul _).sub ((dec.pow 2).const_mul _)).sub ((dec.pow 4).const_mul _)
    have hc : Tendsto Fi atTop (𝓝 (Fi 0)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      exact (hFc y hy).symm
    have := tendsto_nhds_unique hc hlim
    simpa using this
  have hsq : ∀ x, 0 ≤ x → f' x ^ 2 = f x ^ 2 * (α + β * f x ^ 2) := by
    intro x hx
    have h := hFc x hx; rw [hF0] at h
    simp only [Fi] at h
    simp only [α, β]; field_simp; linarith
  -- the sign of f'
  have hne : ∀ x, 0 ≤ x → f' x ≠ 0 := by
    intro x hx h0
    have := hsq x hx; rw [h0] at this
    have hp := pos x hx
    have : 0 < f x ^ 2 * (α + β * f x ^ 2) := by positivity
    linarith
  have hneg : ∀ x, 0 ≤ x → f' x < 0 := by
    intro x1 hx1
    by_contra hc; push_neg at hc
    have hp1 : 0 < f' x1 := lt_of_le_of_ne hc (hne x1 hx1).symm
    have hall : ∀ y, x1 ≤ y → 0 ≤ f' y := by
      intro y hy
      by_contra hy'; push_neg at hy'
      have cont : ContinuousOn f' (Icc x1 y) := fun z hz =>
        (hf' z (le_trans hx1 hz.1)).continuousAt.continuousWithinAt
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy cont ⟨hy'.le, hp1.le⟩
      exact hne z (le_trans hx1 hz.1) hz0
    have hmono := monotone_Ici (fun x hx => hf x (le_trans hx1 hx)) hall
    have hpf := pos x1 hx1
    have ev1 : ∀ᶠ y in atTop, f y < f x1 := dec (Iio_mem_nhds hpf)
    obtain ⟨y, hy1, hy2⟩ := (ev1.and (eventually_ge_atTop x1)).exists
    have := hmono (self_mem_Ici) hy2 hy2
    linarith
  -- the first-order equation and the core amplitude
  have hfirst : ∀ x, 0 ≤ x → f' x = profileField α β (f x) := fun x hx =>
    profile_first_order hα hβ (pos x hx).le (hsq x hx) (hneg x hx).le
  have hs0 := pos 0 le_rfl
  have hq : law Z K Λ (f 0) = q := by
    rw [hjump, hfirst 0 le_rfl]
    unfold law profileField
    have := field_law (s := f 0) hZ hK hΛ.le
    simp only [α, β]
    calc 2 * Real.sqrt (Z * K) * f 0 * Real.sqrt (1 + Λ / (2 * K) * f 0 ^ 2)
        = 2 * f 0 * (Real.sqrt (Z * K) * Real.sqrt (1 + Λ / (2 * K) * f 0 ^ 2)) := by ring
      _ = 2 * f 0 * (Z * Real.sqrt (K / Z + Λ / (2 * Z) * f 0 ^ 2)) := by rw [this]
      _ = _ := by ring
  refine ⟨hs0, hq, fun x hx => ?_⟩
  -- comparison with the csch profile
  have D : CoreData Z K Λ (f 0) A ξ := ⟨hZ, hK, hΛ, hs0, hA, hξ, hA2, hξ2⟩
  obtain ⟨pt, hP0, -, -, -⟩ := csch_stationary D
  set x₀ := ξ * arsinh (A / f 0)
  have hPfirst : ∀ y, 0 ≤ y → cschProfile' A ξ x₀ y = profileField α β (cschProfile A ξ x₀ y) := by
    intro y hy
    have hs := (D.sinh_pos hy).ne'
    have h2 := (shear_profile hξ hK hΛ hA2 hξ2 hs).2
    refine profile_first_order hα hβ (pt y hy).2.2.2.1.le ?_ (pt y hy).2.2.2.2.le
    simp only [α, β]; field_simp; linarith
  have hfle : ∀ y, 0 ≤ y → f y ∈ Icc (-f 0) (f 0) := fun y hy =>
    ⟨by linarith [pos y hy, hs0], antitone_Ici hf (fun z hz => (hneg z hz).le) self_mem_Ici hy hy⟩
  have hPle : ∀ y, 0 ≤ y → cschProfile A ξ x₀ y ∈ Icc (-f 0) (f 0) := fun y hy =>
    ⟨by linarith [(pt y hy).2.2.2.1, hs0], by
      rw [← hP0]
      exact antitone_Ici (fun z hz => (pt z hz).1) (fun z hz => (pt z hz).2.2.2.2.le) self_mem_Ici hy hy⟩
  have key := profile_unique (T := x) hα hβ hs0.le
    (fun y hy => (hf y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => ((pt y hy.1).1).continuousAt.continuousWithinAt)
    (fun t ht => by rw [← hfirst t ht.1]; exact (hf t ht.1).hasDerivWithinAt)
    (fun t ht => by rw [← hPfirst t ht.1]; exact ((pt t ht.1).1).hasDerivWithinAt)
    (fun t ht => hfle t ht.1) (fun t ht => hPle t ht.1) hP0.symm
  exact key ⟨hx, le_rfl⟩

/-- **Thm S1.51** (exact shear-dominated core profile): for every `q > 0` there is exactly one core amplitude
`s₀ > 0` with `q = 2√(ZK) s₀ √(1 + Λs₀²/(2K))`; the even csch profile `A csch((|x| + x₀)/ξ)`,
`x₀ = ξ arsinh(A/s₀)`, is positive, decaying and stationary for `E_q`; and every positive decaying stationary profile
(`C²` on `[0, ∞)`, derivative tending to zero) coincides with it on `[0, ∞)`. -/
theorem shear_core_profile {Z K Λ q A ξ : ℝ} (hZ : 0 < Z) (hK : 0 < K) (hΛ : 0 < Λ) (hq : 0 < q)
    (hA : 0 < A) (hξ : 0 < ξ) (hA2 : A ^ 2 = 2 * K / Λ) (hξ2 : ξ ^ 2 = Z / K) :
    ∃ s₀, 0 < s₀ ∧ law Z K Λ s₀ = q ∧
      (let P := cschProfile A ξ (ξ * arsinh (A / s₀))
       P 0 = s₀ ∧ (∀ x, 0 ≤ x → 0 < P x) ∧ Tendsto P atTop (𝓝 0) ∧
       ∀ R, 0 < R → ∀ h h' : ℝ → ℝ, (∀ x, HasDerivAt h (h' x) x) → Continuous h' → h R = 0 → h (-R) = 0 →
         evenVar Z K Λ q P (cschProfile' A ξ (ξ * arsinh (A / s₀))) h h' R = 0) ∧
      ∀ f f' f'' : ℝ → ℝ, (∀ x, 0 ≤ x → HasDerivAt f (f' x) x) → (∀ x, 0 ≤ x → HasDerivAt f' (f'' x) x) →
        (∀ x, 0 ≤ x → Z * f'' x = K * f x + Λ * f x ^ 3) → (∀ x, 0 ≤ x → 0 < f x) →
        Tendsto f atTop (𝓝 0) → Tendsto f' atTop (𝓝 0) →
        (∀ R, 0 < R → ∀ h h' : ℝ → ℝ, (∀ x, HasDerivAt h (h' x) x) → Continuous h' → h R = 0 → h (-R) = 0 →
          evenVar Z K Λ q f f' h h' R = 0) →
        ∀ x, 0 ≤ x → f x = cschProfile A ξ (ξ * arsinh (A / s₀)) x := by
  obtain ⟨s₀, hs0, hlaw, huniq⟩ := law_surj hZ hK hΛ.le hq
  have D : CoreData Z K Λ s₀ A ξ := ⟨hZ, hK, hΛ, hs0, hA, hξ, hA2, hξ2⟩
  obtain ⟨pt, hP0, -, hdec, hvar⟩ := csch_stationary D
  refine ⟨s₀, hs0, hlaw, ⟨hP0, fun x hx => (pt x hx).2.2.2.1, hdec, fun R hR h h' hh ch' h1 h2 =>
    (hvar q R hR h h' hh ch' h1 h2).2 (Or.inr hlaw.symm)⟩, fun f f' f'' hf hf' ode pos dec dec' hst x hx => ?_⟩
  obtain ⟨hf0, hfl, heq⟩ := profile_unique_stationary hZ hK hΛ hA hξ hA2 hξ2 hf hf' ode pos dec dec' hst
  have : f 0 = s₀ := huniq _ hf0 hfl
  rw [heq x hx, this]

end QEG.PaperVN.ShearProfile
