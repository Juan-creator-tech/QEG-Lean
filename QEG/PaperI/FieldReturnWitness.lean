module

public import QEG.PaperI.FieldReturnToMode

/-!
# Paper I: a return of the field block (consistency of `FieldReturn`)

The configuration chart is the space of the finite sums of homogeneous modes `e^{iξ} ⊗ w`, with `ξ` transverse and
`w` in the (complexified) block `W_ξ`. On each block the return is the rotation of the text (l. 3093-3096),
`R(s) w = cos(ω_ξ s) w + sin(ω_ξ s) J_ξ w`.

* `Turn G ds`: a quarter turn `J_ξ` on every transverse block, uniformly bounded and natural up to its sign;
* `fieldReturn`: the return of the field block determined by a `Turn` and frequencies `ω_ξ`;
* `fieldReturn_mode`: its value on a mode.
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock

open Matrix QEG.TT QEG.PaperI
open scoped DirectSum

variable {n : ℕ}

namespace RetWitness

/-- a continuous one-parameter group of linear maps is a `BlockReturn` -/
theorem ofGroup {Bearer : Type} [Unique Bearer] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : ℝ → E →L[ℝ] E) (h0 : U 0 = 1)
    (ha : ∀ s t, U (s + t) = U s * U t) (hc : ∀ w, Continuous fun s => U s w) :
    ∃ BR : BlockReturn Bearer E, ∀ a w b, BR.hist a w b = U (b - a) w := by
  have hst : ∀ (a : ℝ) (w : E), U (a - a) w = w := fun a w => by rw [sub_self, h0]; rfl
  have hj : ∀ (a b : ℝ) (w : E), (fun c => U (c - b) (U (b - a) w)) = fun c => U (c - a) w := fun a b w => funext fun c => by
    rw [show c - a = (c - b) + (b - a) by ring, ha]; rfl
  have hcc : ∀ w, Continuous fun p : ℝ × ℝ => U (p.2 - p.1) w := fun w => (hc w).comp (continuous_snd.sub continuous_fst)
  refine ⟨⟨fun a w b => U (b - a) w, hst, hj, hcc, fun a b => ⟨U (b - a), fun _ => rfl⟩, ?_⟩, fun _ _ _ => rfl⟩
  refine World.singleSubstrate_iff.2 ⟨⟨(default : Bearer), fun x : Bearer => Unique.eq_default x⟩, ?_⟩
  intro (r : ℝ) (x : ℝ) (y : ℝ) _
  have key : ∀ x : ℝ, ∃ σ ∈ (HistoryReturn.ofHistories (fun a w b => U (b - a) w) hst hj hcc).preserving, σ r = x := fun x => by
    refine ⟨OrderIso.addRight (x - r), fun a b => ?_, by simp⟩
    ext w
    show U ((b + (x - r)) - (a + (x - r))) w = U (b - a) w
    rw [add_sub_add_right_eq_sub]
  simp only [positionWorld]
  rw [ite_eq_left (key x), ite_eq_left (key y)]

variable (G : Matrix (Idx n) (Idx n) ℝ) (ds : Idx n → ℝ)

/-- the transverse covectors -/
abbrev Xi := {ξ : Idx n → ℝ // Transverse G ds ξ}

/-- complex tensors -/
abbrev TC (n : ℕ) := Idx n × Idx n → ℂ
def reT (w : TC n) : TI n := WithLp.toLp 2 fun p => (w p).re
def imT (w : TC n) : TI n := WithLp.toLp 2 fun p => (w p).im
/-- a real tensor as a complex one -/
def cT (w : TI n) : TC n := fun p => ((w p : ℝ) : ℂ)

/-- the complexified block `W_ξ ⊗ ℂ` -/
def polC (Gi : Matrix (Idx n) (Idx n) ℝ) (ds ξ : Idx n → ℝ) : Submodule ℂ (TC n) where
  carrier := {w | reT w ∈ polT Gi ds ξ ∧ imT w ∈ polT Gi ds ξ}
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    refine ⟨?_, ?_⟩
    · convert (polT Gi ds ξ).add_mem a1 b1 using 1; ext p; simp [reT]
    · convert (polT Gi ds ξ).add_mem a2 b2 using 1; ext p; simp [imT]
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · convert (polT Gi ds ξ).zero_mem using 1; ext p; simp [reT]
    · convert (polT Gi ds ξ).zero_mem using 1; ext p; simp [imT]
  smul_mem' := by
    rintro c a ⟨a1, a2⟩
    refine ⟨?_, ?_⟩
    · have := (polT Gi ds ξ).sub_mem ((polT Gi ds ξ).smul_mem c.re a1) ((polT Gi ds ξ).smul_mem c.im a2)
      convert this using 1; ext p; simp [reT, imT]
    · have := (polT Gi ds ξ).add_mem ((polT Gi ds ξ).smul_mem c.re a2) ((polT Gi ds ξ).smul_mem c.im a1)
      convert this using 1; ext p; simp [reT, imT]

theorem cT_mem {Gi : Matrix (Idx n) (Idx n) ℝ} {ds ξ : Idx n → ℝ} {w : TI n} (h : w ∈ polT Gi ds ξ) :
    cT w ∈ polC Gi ds ξ := by
  refine ⟨?_, ?_⟩
  · convert h using 1; ext p; simp [reT, cT]
  · convert (polT Gi ds ξ).zero_mem using 1; ext p; simp [imT, cT]

/-- left multiplication by a real matrix -/
noncomputable def lm (J : Matrix (Idx n) (Idx n) ℝ) : TC n →ₗ[ℂ] TC n where
  toFun w := fun p => ∑ k, ((J p.1 k : ℝ) : ℂ) * w (k, p.2)
  map_add' a b := by funext p; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- the same on real tensors -/
def lmR (J : Matrix (Idx n) (Idx n) ℝ) (w : TI n) : TI n := WithLp.toLp 2 fun p => (J * mI w) p.1 p.2

theorem reT_lm (J : Matrix (Idx n) (Idx n) ℝ) (w : TC n) : reT (lm J w) = lmR J (reT w) := by
  ext p; simp [reT, lm, lmR, mI, Matrix.mul_apply]

theorem imT_lm (J : Matrix (Idx n) (Idx n) ℝ) (w : TC n) : imT (lm J w) = lmR J (imT w) := by
  ext p; simp [imT, lm, lmR, mI, Matrix.mul_apply]

theorem lm_cT (J : Matrix (Idx n) (Idx n) ℝ) (w : TI n) : lm J (cT w) = cT (lmR J w) := by
  funext p; simp [cT, lm, lmR, mI, Matrix.mul_apply]

/-- **A quarter turn on every transverse block**, `J_ξ² = -1` on `W_ξ`, uniformly bounded, and natural up to its sign
under the isometries that fix `ds` and `ξ`. -/
structure Turn where
  J : Xi G ds → Matrix (Idx n) (Idx n) ℝ
  mem : ∀ ξ : Xi G ds, ∀ w ∈ polT G⁻¹ ds ξ.1, lmR (J ξ) w ∈ polT G⁻¹ ds ξ.1
  sq : ∀ ξ : Xi G ds, ∀ w ∈ polT G⁻¹ ds ξ.1, lmR (J ξ) (lmR (J ξ) w) = -w
  c : ℝ
  bdd : ∀ ξ i j, |J ξ i j| ≤ c
  nat : ∀ ξ : Xi G ds, ∀ Λ : Matrix (Idx n) (Idx n) ℝ, Λᵀ * G * Λ = G → Λᵀ *ᵥ ds = ds → Λᵀ *ᵥ ξ.1 = ξ.1 →
    (∀ w, lmR (J ξ) (act Λ w) = act Λ (lmR (J ξ) w)) ∨ ∀ w, lmR (J ξ) (act Λ w) = -act Λ (lmR (J ξ) w)

variable {G ds} (t : Turn G ds) (ω : Xi G ds → ℝ)

/-- `J_ξ` on the complexified block -/
noncomputable def Turn.jc (ξ : Xi G ds) : polC G⁻¹ ds ξ.1 →ₗ[ℂ] polC G⁻¹ ds ξ.1 :=
  (lm (t.J ξ)).restrict fun w hw => ⟨by rw [reT_lm]; exact t.mem ξ _ hw.1, by rw [imT_lm]; exact t.mem ξ _ hw.2⟩

theorem Turn.jc_sq (ξ : Xi G ds) (w : polC G⁻¹ ds ξ.1) : t.jc ξ (t.jc ξ w) = -w := by
  refine Subtype.ext ?_
  show lm (t.J ξ) (lm (t.J ξ) w.1) = -w.1
  have h1 := t.sq ξ _ w.2.1
  have h2 := t.sq ξ _ w.2.2
  rw [← reT_lm, ← reT_lm] at h1
  rw [← imT_lm, ← imT_lm] at h2
  funext p
  exact Complex.ext (by simpa [reT] using congrFun (congrArg WithLp.ofLp h1) p)
    (by simpa [imT] using congrFun (congrArg WithLp.ofLp h2) p)

/-- the rotation of one block -/
noncomputable def Turn.fib (s : ℝ) (ξ : Xi G ds) : polC G⁻¹ ds ξ.1 →ₗ[ℂ] polC G⁻¹ ds ξ.1 :=
  ((Real.cos (s * ω ξ) : ℝ) : ℂ) • LinearMap.id + ((Real.sin (s * ω ξ) : ℝ) : ℂ) • t.jc ξ

theorem Turn.fib_apply (s : ℝ) (ξ : Xi G ds) (w) : t.fib ω s ξ w =
    ((Real.cos (s * ω ξ) : ℝ) : ℂ) • w + ((Real.sin (s * ω ξ) : ℝ) : ℂ) • t.jc ξ w := rfl

theorem Turn.fib_add (s r : ℝ) (ξ : Xi G ds) (w) : t.fib ω (s + r) ξ w = t.fib ω s ξ (t.fib ω r ξ w) := by
  simp only [t.fib_apply, map_add, map_smul, t.jc_sq, add_mul, Real.cos_add, Real.sin_add]
  push_cast
  module

theorem Turn.fib_bound (s : ℝ) (ξ : Xi G ds) (w : polC G⁻¹ ds ξ.1) :
    ‖t.fib ω s ξ w‖ ≤ (1 + Fintype.card (Idx n) * t.c) * ‖w‖ := by
  have h1 : ‖((Real.cos (s * ω ξ) : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact Real.abs_cos_le_one _
  have h2 : ‖((Real.sin (s * ω ξ) : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact Real.abs_sin_le_one _
  have h3 : ‖t.jc ξ w‖ ≤ Fintype.card (Idx n) * t.c * ‖w‖ := by
    have hc : 0 ≤ t.c := (abs_nonneg _).trans (t.bdd ξ (.inl 0) (.inl 0))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    show ‖∑ k, ((t.J ξ p.1 k : ℝ) : ℂ) * w.1 (k, p.2)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _k : Idx n, t.c * ‖w‖ := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (t.bdd ξ _ _) (norm_le_pi_norm w.1 _) (norm_nonneg _) hc
      _ = _ := by simp [mul_assoc]
  rw [t.fib_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, one_mul]
  refine add_le_add ?_ ?_
  · exact mul_le_of_le_one_left (norm_nonneg _) h1
  · exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h3

/-! ### the chart: finite sums of modes -/
open Classical in
/-- finite sums of modes -/
abbrev Sums (G : Matrix (Idx n) (Idx n) ℝ) (ds : Idx n → ℝ) := Π₀ ξ : Xi G ds, polC G⁻¹ ds ξ.1

open Classical in
/-- the bounded family of the amplitudes -/
noncomputable def amp : Sums G ds →ₗ[ℂ] lp (fun ξ : Xi G ds => polC G⁻¹ ds ξ.1) ⊤ where
  toFun u := ⟨fun ξ => u ξ, memℓp_infty ((((u.support : Finset (Xi G ds)).finite_toSet.image fun ξ => ‖u ξ‖).union
    (Set.finite_singleton 0)).bddAbove.mono (by
      rintro _ ⟨ξ, rfl⟩
      by_cases h : u ξ = 0
      · right; simp [h]
      · left; exact ⟨ξ, by simpa using h, rfl⟩))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem amp_apply (u : Sums G ds) (ξ : Xi G ds) : (amp u).1 ξ = u ξ := rfl

theorem amp_inj : Function.Injective (amp (G := G) (ds := ds)) := fun u v h => by
  refine DFinsupp.ext fun ξ => ?_
  rw [← amp_apply, ← amp_apply, h]

noncomputable instance : NormedAddCommGroup (Sums G ds) := NormedAddCommGroup.induced _ _ amp amp_inj
noncomputable instance : NormedSpace ℂ (Sums G ds) := NormedSpace.induced ℂ _ _ amp

theorem norm_def (u : Sums G ds) : ‖u‖ = ‖amp u‖ := rfl

theorem norm_le {u : Sums G ds} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ξ, ‖u ξ‖ ≤ c) : ‖u‖ ≤ c := by
  rw [norm_def]; exact lp.norm_le_of_forall_le hc h

theorem apply_le (u : Sums G ds) (ξ) : ‖u ξ‖ ≤ ‖u‖ := by
  rw [norm_def]; exact lp.norm_apply_le_norm (by simp) (amp u) ξ

/-- the return of the chart -/
noncomputable def Turn.U (s : ℝ) : Sums G ds →L[ℂ] Sums G ds :=
  (DFinsupp.mapRange.linearMap (t.fib ω s)).mkContinuous (1 + Fintype.card (Idx n) * t.c) fun u => by
    have hc : 0 ≤ t.c ∨ IsEmpty (Xi G ds) := by
      by_cases h : IsEmpty (Xi G ds)
      · exact Or.inr h
      · obtain ⟨ξ⟩ := not_isEmpty_iff.1 h
        exact Or.inl ((abs_nonneg _).trans (t.bdd ξ (.inl 0) (.inl 0)))
    rcases hc with hc | hE
    · refine norm_le (by positivity) fun ξ => ?_
      rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]
      exact (t.fib_bound ω s ξ _).trans (mul_le_mul_of_nonneg_left (apply_le u ξ) (by positivity))
    · have : u = 0 := DFinsupp.ext fun ξ => (hE.false ξ).elim
      rw [this]; simp

theorem Turn.U_apply (s : ℝ) (u : Sums G ds) (ξ) : t.U ω s u ξ = t.fib ω s ξ (u ξ) := by
  show DFinsupp.mapRange.linearMap (t.fib ω s) u ξ = _
  rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]

open Classical in
theorem Turn.U_single (s : ℝ) (ξ) (w) : t.U ω s (DFinsupp.single ξ w) = DFinsupp.single ξ (t.fib ω s ξ w) := by
  show DFinsupp.mapRange.linearMap (t.fib ω s) _ = _
  rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]

open Classical in
theorem Turn.U_cont (u : Sums G ds) : Continuous fun s => t.U ω s u := by
  induction u using DFinsupp.induction with
  | h0 => simpa using continuous_const
  | ha ξ w f _ _ hf =>
    simp only [map_add]
    refine Continuous.add ?_ hf
    have e : ∀ s, t.U ω s (DFinsupp.single ξ w) = ((Real.cos (s * ω ξ) : ℝ) : ℂ) • (DFinsupp.single ξ w : Sums G ds) +
        ((Real.sin (s * ω ξ) : ℝ) : ℂ) • (DFinsupp.single ξ (t.jc ξ w) : Sums G ds) := fun s => by
      rw [t.U_single, t.fib_apply, DFinsupp.single_add, DFinsupp.single_smul, DFinsupp.single_smul]
    simp only [e]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.mul continuous_const))).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.mul continuous_const))).smul continuous_const)

theorem Turn.exists_return (Bearer : Type) [Unique Bearer] : ∃ BR : BlockReturn Bearer (Sums G ds), ∀ a u b, BR.hist a u b = t.U ω (b - a) u := by
  obtain ⟨BR, h⟩ := ofGroup (Bearer := Bearer) (fun s => (t.U ω s).restrictScalars ℝ)
    (ContinuousLinearMap.ext fun u => DFinsupp.ext fun ξ => by
      show t.U ω 0 u ξ = u ξ
      rw [t.U_apply, t.fib_apply]; simp)
    (fun s r => ContinuousLinearMap.ext fun u => DFinsupp.ext fun ξ => by
      show t.U ω (s + r) u ξ = t.U ω s (t.U ω r u) ξ
      rw [t.U_apply, t.U_apply, t.U_apply, t.fib_add])
    (fun u => t.U_cont ω u)
  exact ⟨BR, h⟩

/-! ### evaluation -/
theorem chr_add (ξ x y : Idx n → ℝ) : chr ξ (x + y) = chr ξ x * chr ξ y := by
  simp only [chr, ← Complex.exp_add, dotProduct_add]; congr 1; push_cast; ring

/-- the character of the slice -/
noncomputable def chS (ds ξ : Idx n → ℝ) : Multiplicative (slice ds) →* ℂ where
  toFun x := chr ξ (Multiplicative.toAdd x : slice ds)
  map_one' := by simp [chr]
  map_mul' x y := chr_add ξ _ _

/-- transverse covectors are separated by their characters on the slice -/
theorem chS_inj (hq : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hs : G⁻¹ᵀ = G⁻¹) : Function.Injective fun ξ : Xi G ds => chS ds ξ.1 := by
  intro ξ η h
  have h1 : ∀ y : slice ds, (ξ.1 - η.1) ⬝ᵥ (y : Idx n → ℝ) = 0 := by
    intro y
    have h2 : ∀ r : ℝ, chr ξ.1 (r • (y : Idx n → ℝ)) = chr η.1 (r • (y : Idx n → ℝ)) := fun r =>
      congrArg (fun f : Multiplicative (slice ds) →* ℂ => f (Multiplicative.ofAdd (r • y))) h
    have d : ∀ ζ : Idx n → ℝ, HasDerivAt (fun r : ℝ => chr ζ (r • (y : Idx n → ℝ)))
        (Complex.I * ((ζ ⬝ᵥ (y : Idx n → ℝ) : ℝ) : ℂ)) 0 := fun ζ => by
      have h3 : HasDerivAt (fun r : ℝ => Complex.I * ((r * (ζ ⬝ᵥ (y : Idx n → ℝ)) : ℝ) : ℂ))
          (Complex.I * ((ζ ⬝ᵥ (y : Idx n → ℝ) : ℝ) : ℂ)) 0 := by
        have := (((hasDerivAt_id (0:ℝ)).mul_const (ζ ⬝ᵥ (y : Idx n → ℝ))).ofReal_comp).const_mul Complex.I
        simpa using this
      have h4 := h3.cexp
      simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h4
      refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      simp [chr, dotProduct_smul]
    have h5 := (d ξ.1).unique ((d η.1).congr_of_eventuallyEq (Filter.Eventually.of_forall h2))
    have h6 := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h5)
    rw [sub_dotProduct, h6, sub_self]
  set δ := ξ.1 - η.1 with hδ
  have hsy : ∀ a b : Idx n → ℝ, a ⬝ᵥ (G⁻¹ *ᵥ b) = b ⬝ᵥ (G⁻¹ *ᵥ a) := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have h0 : ds ⬝ᵥ (G⁻¹ *ᵥ δ) = 0 := by rw [hδ, mulVec_sub, dotProduct_sub, ξ.2.1, η.2.1, sub_zero]
  have h7 : ∀ v : Idx n → ℝ, δ ⬝ᵥ v = 0 := by
    intro v
    have hy : ds ⬝ᵥ (v - ((ds ⬝ᵥ v) / (ds ⬝ᵥ (G⁻¹ *ᵥ ds))) • (G⁻¹ *ᵥ ds)) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hq, sub_self]
    have := h1 ⟨_, hy⟩
    rw [dotProduct_sub, dotProduct_smul, hsy δ ds, h0, smul_zero, sub_zero] at this
    exact this
  refine Subtype.ext (sub_eq_zero.1 ?_)
  funext i
  have h8 : δ i = 0 := by simpa using h7 (Pi.single i 1)
  exact h8

open Classical in
/-- the field of a finite sum of modes -/
noncomputable def evS : Sums G ds →ₗ[ℂ] (slice ds → Idx n × Idx n → ℂ) :=
  DFinsupp.lsum ℕ fun ξ : Xi G ds =>
    { toFun := fun w x p => chr ξ.1 x * w.1 p
      map_add' := fun a b => by funext x p; simp [mul_add]
      map_smul' := fun c a => by funext x p; simp; ring }

open Classical in
theorem evS_apply (u : Sums G ds) (x : slice ds) (p) : evS u x p = ∑ ξ ∈ u.support, chr ξ.1 x * (u ξ).1 p := by
  rw [evS, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum, Finset.sum_apply, Finset.sum_apply]
  rfl

open Classical in
theorem evS_single (ξ : Xi G ds) (w) (x : slice ds) (p) : evS (DFinsupp.single ξ w : Sums G ds) x p = chr ξ.1 x * w.1 p := by
  rw [evS, DFinsupp.lsum_single]; rfl

open Classical in
theorem evS_inj (hq : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hs : G⁻¹ᵀ = G⁻¹) : Function.Injective (evS (G := G) (ds := ds)) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => DFinsupp.ext fun ξ => Subtype.ext (funext fun p => ?_)
  have hL : LinearIndependent ℂ fun ξ : Xi G ds => (chS ds ξ.1 : Multiplicative (slice ds) → ℂ) :=
    (linearIndependent_monoidHom (Multiplicative (slice ds)) ℂ).comp _ (chS_inj hq hs)
  by_cases hξ : ξ ∈ u.support
  · refine (linearIndependent_iff'.1 hL) u.support (fun η => (u η).1 p) ?_ ξ hξ
    funext x
    have := congrFun (congrFun hu (Multiplicative.toAdd x)) p
    rw [evS_apply] at this
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun η _ => ?_) this
    exact mul_comm _ _
  · rw [DFinsupp.notMem_support_iff.1 hξ]; rfl

open Classical in
/-- translation along the slice -/
noncomputable def tr (y : slice ds) : Sums G ds → Sums G ds :=
  DFinsupp.mapRange.linearMap fun ξ : Xi G ds => (chr ξ.1 y) • (LinearMap.id : polC G⁻¹ ds ξ.1 →ₗ[ℂ] _)

open Classical in
theorem tr_apply (y : slice ds) (u : Sums G ds) (ξ) : tr y u ξ = chr ξ.1 y • u ξ := by
  rw [tr, DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]; rfl

open Classical in
theorem evS_tr (y : slice ds) (u : Sums G ds) (x) : evS (tr y u) x = evS u (x + y) := by
  induction u using DFinsupp.induction with
  | h0 =>
    have : tr y (0 : Sums G ds) = 0 := map_zero (DFinsupp.mapRange.linearMap _)
    rw [this, map_zero]; rfl
  | ha ξ w f _ _ hf =>
    have : tr y (DFinsupp.single ξ w + f : Sums G ds) = DFinsupp.single ξ (chr ξ.1 y • w) + tr y f := by
      refine (map_add (DFinsupp.mapRange.linearMap _) _ _).trans ?_
      congr 1
      rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]; rfl
    rw [this, map_add, map_add, Pi.add_apply, Pi.add_apply, hf]
    congr 1
    funext p
    rw [evS_single, evS_single, Submodule.coe_add, chr_add]
    simp; ring

open Classical in
/-- a mode of the chart is the single mode of its covector -/
theorem mode_single (hq : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hs : G⁻¹ᵀ = G⁻¹) (ξ : Xi G ds) (w : TI n) (u : Sums G ds)
    (h : IsMode ξ.1 w (evS u)) : ∃ hw : cT w ∈ polC G⁻¹ ds ξ.1, u = DFinsupp.single ξ ⟨cT w, hw⟩ := by
  have hL : LinearIndependent ℂ fun ξ : Xi G ds => (chS ds ξ.1 : Multiplicative (slice ds) → ℂ) :=
    (linearIndependent_monoidHom (Multiplicative (slice ds)) ℂ).comp _ (chS_inj hq hs)
  have key : ∀ η p, (u η).1 p = if η = ξ then cT w p else 0 := by
    intro η p
    have h1 := (linearIndependent_iff'.1 hL) (insert ξ (insert η u.support))
      (fun η => (u η).1 p - if η = ξ then cT w p else 0) (by
        funext x
        have h2 := h (Multiplicative.toAdd x) p
        rw [evS_apply] at h2
        have h3 : ∑ η ∈ insert ξ (insert η u.support), chr η.1 (Multiplicative.toAdd x : slice ds) * (u η).1 p =
            chr ξ.1 (Multiplicative.toAdd x : slice ds) * cT w p := by
          rw [← show _ = chr ξ.1 (Multiplicative.toAdd x : slice ds) * cT w p from h2]
          refine (Finset.sum_subset (fun a ha => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)) fun a _ ha => ?_).symm
          rw [DFinsupp.notMem_support_iff.1 ha]; simp
        rw [Finset.sum_apply]
        have h4 : ∀ a : Xi G ds, (((u a).1 p - if a = ξ then cT w p else 0) • (chS ds a.1 : Multiplicative (slice ds) → ℂ)) x =
            chr a.1 (Multiplicative.toAdd x : slice ds) * (u a).1 p -
              if a = ξ then chr ξ.1 (Multiplicative.toAdd x : slice ds) * cT w p else 0 := by
          intro a
          have h5 : (chS ds a.1 : Multiplicative (slice ds) → ℂ) x = chr a.1 (Multiplicative.toAdd x : slice ds) := rfl
          rw [Pi.smul_apply, h5, smul_eq_mul]
          split_ifs with h6
          · subst h6; ring
          · ring
        simp only [h4]
        rw [Finset.sum_sub_distrib, h3, Finset.sum_ite_eq' _ ξ, ite_eq_left (Finset.mem_insert_self _ _), sub_self]
        rfl) η (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact sub_eq_zero.1 h1
  have h0 : (u ξ).1 = cT w := funext fun p => by rw [key, ite_eq_left rfl]
  refine ⟨h0 ▸ (u ξ).2, DFinsupp.ext fun η => ?_⟩
  by_cases h1 : η = ξ
  · subst h1
    rw [DFinsupp.single_eq_same]; exact Subtype.ext h0
  · rw [DFinsupp.single_eq_of_ne h1]
    exact Subtype.ext (funext fun p => by rw [key, ite_eq_right h1]; rfl)

/-- the rotation of the block `W_ξ` -/
noncomputable def Turn.R (s : ℝ) (ξ : Xi G ds) (w : TI n) : TI n :=
  Real.cos (s * ω ξ) • w + Real.sin (s * ω ξ) • lmR (t.J ξ) w

theorem Turn.R_mem (s : ℝ) (ξ : Xi G ds) {w : TI n} (h : w ∈ polT G⁻¹ ds ξ.1) : t.R ω s ξ w ∈ polT G⁻¹ ds ξ.1 :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ (t.mem ξ w h))

/-- the return on a mode -/
theorem Turn.U_mode (hq : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hs : G⁻¹ᵀ = G⁻¹) (s : ℝ) (ξ : Xi G ds) (w : TI n) (u : Sums G ds)
    (h : IsMode ξ.1 w (evS u)) : IsMode ξ.1 (t.R ω s ξ w) (evS (t.U ω s u)) := by
  obtain ⟨hw, rfl⟩ := mode_single hq hs ξ w u h
  intro x p
  rw [t.U_single, evS_single]
  congr 1
  rw [t.fib_apply]
  show ((Real.cos (s * ω ξ) : ℝ) : ℂ) * cT w p + ((Real.sin (s * ω ξ) : ℝ) : ℂ) * lm (t.J ξ) (cT w) p = _
  rw [lm_cT]
  simp [cT, Turn.R]

theorem act_smul_add (Λ : Matrix (Idx n) (Idx n) ℝ) (a b : ℝ) (v w : TI n) :
    act Λ (a • v + b • w) = a • act Λ v + b • act Λ w := by
  ext p
  have e : mI (a • v + b • w) = a • mI v + b • mI w := rfl
  simp [act, e, Matrix.mul_add, Matrix.add_mul]

/-- **A return of the field block**, with configurations the finite sums of modes. -/
noncomputable def fieldReturn (Bearer : Type) [Unique Bearer] (hq : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hs : G⁻¹ᵀ = G⁻¹) : FieldReturn Bearer G ds :=
  have hBR : ∀ a u b, (t.exists_return ω Bearer).choose.toFieldBR.hist a u b = t.U ω (b - a) u :=
    (t.exists_return ω Bearer).choose_spec
  { E := Sums G ds
    ev := evS
    ev_inj := evS_inj hq hs
    T := tr
    ev_T := evS_tr
    mode := fun ξ hξ w hw => by
      classical
      exact ⟨DFinsupp.single ⟨ξ, hξ⟩ ⟨cT w, cT_mem hw⟩, fun x p => evS_single _ _ _ _⟩
    tt := fun ξ hξ w u h => by
      obtain ⟨hw, -⟩ := mode_single hq hs ⟨ξ, hξ⟩ w u h
      convert hw.1 using 1; ext p; simp [reT, cT]
    BR := (t.exists_return ω Bearer).choose.toFieldBR
    linC := fun a b c u => by rw [hBR, hBR, map_smul]
    nat_T := fun y => Or.inl fun a b u => by
      rw [hBR, hBR]
      refine DFinsupp.ext fun ξ => ?_
      rw [t.U_apply, tr_apply, tr_apply, t.U_apply, map_smul]
    real := fun ξ hξ w u h a b p => by
      rw [hBR, t.U_mode ω hq hs _ ⟨ξ, hξ⟩ w u h]
      simp [chr]
    nat_rot := fun ξ hξ Λ h1 h2 h3 => by
      have hu : ∀ {a b w u w₁}, IsMode ξ w (evS u) → IsMode ξ w₁ (evS ((t.exists_return ω Bearer).choose.toFieldBR.hist a u b)) →
          w₁ = t.R ω (b - a) ⟨ξ, hξ⟩ w := fun {a b w u w₁} h h' => by
        rw [hBR] at h'; exact mode_uniq h' (t.U_mode ω hq hs _ ⟨ξ, hξ⟩ w u h)
      rcases t.nat ⟨ξ, hξ⟩ Λ h1 h2 h3 with hJ | hJ
      · left; intro a b w u w₁ u' hw hw' hw₁
        rw [hu hw hw₁, hBR]
        have := t.U_mode ω hq hs (b - a) ⟨ξ, hξ⟩ _ u' hw'
        rwa [Turn.R, hJ, ← act_smul_add] at this
      · right; intro a b w u w₁ u' hw hw' hw₁
        rw [hu hw hw₁, hBR]
        have := t.U_mode ω hq hs (b - a) ⟨ξ, hξ⟩ _ u' hw'
        rw [Turn.R, hJ, smul_neg, ← neg_smul, ← act_smul_add] at this
        rw [Turn.R, show (a - b) * ω ⟨ξ, hξ⟩ = -((b - a) * ω ⟨ξ, hξ⟩) by ring, Real.cos_neg, Real.sin_neg]
        exact this }

/-- the return of the block `W_ξ` -/
theorem fieldReturn_mode (Bearer : Type) [Unique Bearer] (hq : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hs : G⁻¹ᵀ = G⁻¹) (ξ : Idx n → ℝ) (hξ : Transverse G ds ξ)
    (a b : ℝ) (w : polT G⁻¹ ds ξ) :
    (((fieldReturn t ω Bearer hq hs).retBlock ξ hξ).hist a w b : TI n) = t.R ω (b - a) ⟨ξ, hξ⟩ w := by
  classical
  let R := fieldReturn t ω Bearer hq hs
  have h0 : IsMode ξ w.1 (R.ev (DFinsupp.single ⟨ξ, hξ⟩ ⟨cT w.1, cT_mem w.2⟩ : Sums G ds)) := fun x p => evS_single _ _ _ _
  have h1 := R.retBlock_mode ξ hξ a b w _ h0
  have h2 := t.U_mode ω hq hs (b - a) ⟨ξ, hξ⟩ _ _ h0
  rw [← (t.exists_return ω Bearer).choose_spec] at h2
  exact mode_uniq h1 h2

end RetWitness
end QEG.PaperI.FieldBlock
