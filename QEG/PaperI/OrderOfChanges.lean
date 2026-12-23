module

public import QEG.PaperI.HomogAnalytic
public import QEG.PaperI.FirstCause
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The order of changes on a response (Paper I, Proposition «Consequences of the single substrate» (c))

Clause (c): a structure is composed of the changes that produce it, so a response is described by
what it records at each finite order of change; and Definition «Regular analytic carrier response»
excludes «a contribution of no finite order … a term of noninteger order, such as `|q|^α`, or a flat
term, such as `e^{-1/q}`: … it would be a response not composed of the changes that produce it».

* `homog_line_deriv`: on a line, the derivatives at `0` of a germ homogeneous of degree `s` for
  positive dilations vanish except at order `s`, where the `s`-th derivative is `s!` times the value
  at `1`.
* `homog_diag`: the same for the diagonal values of `D^N f(0)` of a homogeneous `f`.
* `orderWorld`: the reading of a response `K`. Its presentations are the amplitudes `c` of the
  response `c • K`; the description of `c • K` is what it records at each finite order of change, its
  Taylor data `k ↦ D^N(c • K)(0)(k, …, k)` at every order `N` at which it has them; the quantity read
  at a covector `k` is the value `c K(k)`.
* `poly_of_order`: with the postulate, a homogeneous response is zero or a homogeneous polynomial.
  The reading is used on homogeneous symbols, where the response is a single contribution; a sum of
  contributions would be read contribution by contribution, each with its own amplitude.
  Otherwise its Taylor data vanish at every order at which they exist, so `K` and `2K` would be one
  description with different values.
-/

@[expose] public section

open Filter Topology

namespace QEG.PaperI

/-- **A homogeneous germ on the line has derivatives only at its own order.** -/
theorem homog_line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (s : ℝ)
    (A : E) (hhom : ∀ t, 0 < t → g t = t ^ s • A) (j : ℕ) (hC : ContDiffAt ℝ j g 0) :
    iteratedDeriv j g 0 = if (j : ℝ) = s then (j.factorial : ℝ) • A else 0 := by
  -- continuity of the `j`-th derivative at `0`
  obtain ⟨u, hu, hCu⟩ := hC.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hCb : ContDiffOn ℝ j g (Metric.ball 0 ε) := hCu.mono hball
  have hcont : ContinuousAt (iteratedDeriv j g) 0 := by
    have h1 := hCb.continuousOn_iteratedDerivWithin le_rfl (Metric.isOpen_ball.uniqueDiffOn)
    have h2 : Set.EqOn (iteratedDerivWithin j g (Metric.ball 0 ε)) (iteratedDeriv j g) (Metric.ball 0 ε) :=
      fun x hx => iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx
    exact ((h1.congr fun x hx => (h2 hx).symm).continuousAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hε)))
  -- the derivatives on `t > 0`
  set a : ℝ := (descPochhammer ℝ j).eval s
  have hpos : ∀ t : ℝ, 0 < t → iteratedDeriv j g t = (a * t ^ (s - j)) • A := by
    intro t ht
    have hev : g =ᶠ[𝓝 t] fun t => t ^ s • A := by
      filter_upwards [Ioi_mem_nhds ht] with x hx using hhom x hx
    rw [hev.iteratedDeriv_eq, iteratedDeriv_smul_const (Real.contDiffAt_rpow_const (Or.inl ht.ne')),
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  have hlim : Tendsto (fun t => (a * t ^ (s - j)) • A) (𝓝[>] 0) (𝓝 (iteratedDeriv j g 0)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using hpos t ht
  rcases lt_trichotomy (j : ℝ) s with hlt | heq | hgt
  · -- below the order: `t^{s-j} → 0`
    rw [if_neg hlt.ne]
    have h0 : Tendsto (fun t : ℝ => t ^ (s - j)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (s - j) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun t => (a * t ^ (s - j)) • A) (𝓝[>] 0) (𝓝 ((a * 0) • A)) :=
      ((h0.const_mul a).smul_const A)
    rw [mul_zero, zero_smul] at h1
    exact tendsto_nhds_unique hlim h1
  · -- at the order: the value at `1`, times `s!`
    rw [if_pos heq]
    have hc : ∀ t : ℝ, 0 < t → (a * t ^ (s - j)) • A = (j.factorial : ℝ) • A := by
      intro t _
      rw [← heq, sub_self, Real.rpow_zero, mul_one]
      congr 1
      simp only [a, ← heq, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
    have h1 : Tendsto (fun t => (a * t ^ (s - j)) • A) (𝓝[>] 0) (𝓝 ((j.factorial : ℝ) • A)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (hc t ht).symm
    exact tendsto_nhds_unique hlim h1
  · -- above the order: either the coefficient vanishes or the value does
    rw [if_neg hgt.ne']
    by_cases ha : a = 0
    · have h1 : Tendsto (fun t => (a * t ^ (s - j)) • A) (𝓝[>] 0) (𝓝 0) := by
        simp only [ha, zero_mul, zero_smul]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim h1
    by_cases hA : A = 0
    · have h1 : Tendsto (fun t => (a * t ^ (s - j)) • A) (𝓝[>] 0) (𝓝 0) := by
        simp only [hA, smul_zero]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim h1
    exfalso
    have hinf : Tendsto (fun t : ℝ => t ^ (s - j)) (𝓝[>] 0) atTop := by
      have h2 := (tendsto_rpow_atTop (show 0 < (j : ℝ) - s by linarith)).comp tendsto_inv_nhdsGT_zero
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_apply]
      rw [Real.inv_rpow (le_of_lt ht), ← Real.rpow_neg (le_of_lt ht), neg_sub]
    have hnorm : Tendsto (fun t => ‖(a * t ^ (s - j)) • A‖) (𝓝[>] 0) atTop := by
      have h3 := hinf.const_mul_atTop (show 0 < |a| * ‖A‖ by positivity)
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos ht _)]
      ring
    exact not_tendsto_atTop_of_tendsto_nhds hlim.norm hnorm

/-- The derivatives of a composite with a continuous linear map, at a point. -/
theorem iteratedFDeriv_comp_clm_at {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] E) {f : E → F} {x : G} {N : ℕ} (hf : ContDiffAt ℝ N f (L x)) :
    iteratedFDeriv ℝ N (f ∘ L) x = (iteratedFDeriv ℝ N f (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨u, hu, hCu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, htu, ht, hxt⟩ := mem_nhds_iff.1 hu
  have hpre : IsOpen (L ⁻¹' t) := ht.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right (hCu.mono htu) ht.uniqueDiffOn hpre.uniqueDiffOn hxt le_rfl
  rwa [iteratedFDerivWithin_of_isOpen N hpre (show x ∈ L ⁻¹' t from hxt),
    iteratedFDerivWithin_of_isOpen N ht hxt] at e

/-- **The Taylor data of a homogeneous germ.** If `f(tk) = t^s f(k)` for `t > 0` and `f` is `C^N` at
`0`, the diagonal values of `D^N f(0)` vanish unless `N = s`, and then they are `N!` times `f`. -/
theorem homog_diag {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : V → E) (s : ℝ) (hhom : ∀ t : ℝ, 0 < t → ∀ k, f (t • k) = t ^ s • f k)
    {N : ℕ} (hC : ContDiffAt ℝ N f 0) (k : V) :
    iteratedFDeriv ℝ N f 0 (fun _ => k) = if (N : ℝ) = s then (N.factorial : ℝ) • f k else 0 := by
  set L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight k
  have hL : ∀ t, L t = t • k := fun t => rfl
  have hL0 : L 0 = 0 := by simp [hL]
  have hC' : ContDiffAt ℝ N f (L 0) := by rwa [hL0]
  have hg : ContDiffAt ℝ N (f ∘ L) 0 := hC'.comp 0 L.contDiff.contDiffAt
  have e1 := homog_line_deriv (f ∘ L) s (f k) (fun t ht => by simp [hL, hhom t ht]) N hg
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_clm_at L hC'] at e1
  simpa [hL, hL0] using e1

/-- **The reading of a response by the order of changes.** Presentations: the amplitudes `c` of the
response `c • K`. Description: the Taylor data of `c • K` at every finite order at which it has them.
Quantities: the real and imaginary parts of the value `c K(k)` at each covector `k`. -/
noncomputable def orderWorld (Bearer : Type) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : V → ℂ) : World := by
  classical
  exact
  { B := Bearer
    ι := V × Bool
    X _ := ℝ
    D _ := ℕ → Option (V → ℂ)
    desc _ c := fun N => if ContDiffAt ℝ N (fun k => c • K k) 0 then
      some (fun k => iteratedFDeriv ℝ N (fun k => c • K k) 0 (fun _ => k)) else none
    O i c := if i.2 then (c • K i.1).re else (c • K i.1).im }

/-- **The response is determined by its finite orders**: two amplitudes with one description give the
same values. This is the content of the postulate on `orderWorld` (`order_determined`). -/
def OrderDetermined {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : V → ℂ) : Prop :=
  ∀ (i : V × Bool) (x y : ℝ), (orderWorld Unit K).desc i x = (orderWorld Unit K).desc i y →
    (orderWorld Unit K).O i x = (orderWorld Unit K).O i y

/-- The postulate, on the reading of a response, makes it determined by its finite orders. -/
theorem order_determined {Bearer V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : V → ℂ}
    (h : (orderWorld Bearer K).SingleSubstrate) : OrderDetermined K :=
  fun i _ _ hd => World.no_uncaused_difference h i hd

theorem contDiffAt_smul_iff {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : V → E) {c : ℝ} (hc : c ≠ 0) {N : ℕ} :
    ContDiffAt ℝ N (fun k => c • K k) 0 ↔ ContDiffAt ℝ N K 0 := by
  refine ⟨fun h => ?_, fun h => h.const_smul c⟩
  have := h.const_smul c⁻¹
  simpa [smul_smul, inv_mul_cancel₀ hc] using this

/-- **Clause (c) on a homogeneous response: no contribution of no finite order.** With the postulate,
a response homogeneous of degree `s` is zero, or `s` is a natural number `N` and the response is the
homogeneous polynomial `k ↦ (N!)⁻¹ D^N K(0)(k, …, k)`. -/
theorem poly_of_order {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : V → ℂ} (h : OrderDetermined K)
    (s : ℝ) (hhom : ∀ t : ℝ, 0 < t → ∀ k, K (t • k) = t ^ s • K k) :
    (∀ k, K k = 0) ∨ ∃ N : ℕ, (N : ℝ) = s ∧
      ∀ k, K k = ((N.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ N K 0 (fun _ => k) := by
  classical
  by_contra H
  push Not at H
  obtain ⟨⟨k0, hk0⟩, hno⟩ := H
  have hhc : ∀ c : ℝ, ∀ t : ℝ, 0 < t → ∀ k, (fun k => c • K k) (t • k) = t ^ s • (fun k => c • K k) k :=
    fun c t ht k => by simp only [hhom t ht k, smul_comm c]
  -- the Taylor data of `c • K` vanish at every order at which they exist
  have hzero : ∀ c : ℝ, c ≠ 0 → ∀ N : ℕ, ContDiffAt ℝ N (fun k => c • K k) 0 →
      (fun k => iteratedFDeriv ℝ N (fun k => c • K k) 0 (fun _ => k)) = fun _ => 0 := by
    intro c hc N hN
    have hKN : ContDiffAt ℝ N K 0 := (contDiffAt_smul_iff K hc).1 hN
    by_cases hNs : (N : ℝ) = s
    · exfalso
      obtain ⟨k, hk⟩ := hno N hNs
      apply hk
      rw [homog_diag K s hhom hKN k, if_pos hNs, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos N).ne'), one_smul]
    · funext k
      rw [homog_diag _ s (hhc c) hN k, if_neg hNs]
  have hdesc : ∀ i, (orderWorld Unit K).desc i (1 : ℝ) = (orderWorld Unit K).desc i (2 : ℝ) := by
    intro i
    funext N
    simp only [orderWorld]
    by_cases h1 : ContDiffAt ℝ N (fun k => (1 : ℝ) • K k) 0
    · have h2 : ContDiffAt ℝ N (fun k => (2 : ℝ) • K k) 0 :=
        (contDiffAt_smul_iff K two_ne_zero).2 ((contDiffAt_smul_iff K one_ne_zero).1 h1)
      rw [if_pos h1, if_pos h2, hzero 1 one_ne_zero N h1, hzero 2 two_ne_zero N h2]
    · have h2 : ¬ ContDiffAt ℝ N (fun k => (2 : ℝ) • K k) 0 := fun h2 =>
        h1 ((contDiffAt_smul_iff K one_ne_zero).2 ((contDiffAt_smul_iff K two_ne_zero).1 h2))
      rw [if_neg h1, if_neg h2]
  have hre := h (k0, true) 1 2 (hdesc _)
  have him := h (k0, false) 1 2 (hdesc _)
  simp only [orderWorld, if_true, Bool.false_eq_true, if_false] at hre him
  apply hk0
  apply Complex.ext
  · have : (K k0).re = 2 * (K k0).re := by simpa using hre
    simp; linarith
  · have : (K k0).im = 2 * (K k0).im := by simpa using him
    simp; linarith

/-- **A homogeneous polynomial response is determined by its finite orders**: its Taylor data at its
own order are `N!` times its values. -/
theorem order_determined_of_poly {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : V → ℂ} (N : ℕ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ k, K (t • k) = t ^ (N : ℝ) • K k) (hC : ContDiffAt ℝ N K 0) :
    OrderDetermined K := by
  classical
  intro i x y hd
  have hN := congrFun hd N
  simp only [orderWorld] at hN
  rw [if_pos (hC.const_smul x), if_pos (hC.const_smul y)] at hN
  have hv := congrFun (Option.some.inj hN) i.1
  have hhc : ∀ c : ℝ, ∀ t : ℝ, 0 < t → ∀ k, (fun k => c • K k) (t • k) = t ^ (N : ℝ) • (fun k => c • K k) k :=
    fun c t ht k => by simp only [hhom t ht k, smul_comm c]
  rw [homog_diag _ _ (hhc x) (hC.const_smul x), homog_diag _ _ (hhc y) (hC.const_smul y), if_pos rfl,
    if_pos rfl] at hv
  have hf : ((N.factorial : ℝ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have e : x • K i.1 = y • K i.1 := smul_right_injective ℂ hf hv
  simp only [orderWorld, e]

end QEG.PaperI
