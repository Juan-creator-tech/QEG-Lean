module

public import QEG.PaperVN.CoupledClosedN
public import QEG.PaperVN.PoleRunningQN

/-!
# The pole remainders as functions of the block parameters (Paper V, Supplement, Prop. S1.30, step «Higher-order
parts»; the coupled fixed point)

The higher-order part of a pole condition is `γ₄ r_A = E₀'' − ⟨0|H''|0⟩`: the second derivative, along the unit
retained direction `e_A` (trace or shear), of the ground energy `E₀` of the fast block at frozen retained
coordinates, minus that of its Gaussian expectation.

* `realPart_iteratedDeriv`: for a function holomorphic on a disc around `0`, the derivatives of its real part along
  the real axis are the real parts of its complex derivatives;
* `rPole`: the higher-order part at real block parameters, defined from the variational ground energy `E_gs` and the
  vacuum expectation `⟨0|V|0⟩` of the step (`FastVariational`, `FastFeshbach`);
* `rPoleC`: the holomorphic function `−γ⁻¹ ∂ₛ²T(p, s e_A)|₀` of the family at complex block parameters.
-/

@[expose] public section

namespace QEG.PaperVN.FastPoleRem

open Complex Metric QEG.PaperVN.FastParam QEG.PaperVN.FastParamSet QEG.PaperVN.FastParamRem
  QEG.PaperVN.FastParamReal QEG.PaperVN.FastParamStep QEG.PaperVN.FastFock QEG.PaperVN.FastLadder
  QEG.PaperVN.FastCell QEG.PaperVN.FastHermite QEG.PaperVN.FastMult QEG.PaperVN.FastFeshbach
  QEG.PaperVN.FastVariational QEG.PaperVN.EtaRemainder QEG.PaperVN.FastComplex QEG.PaperVN.FastStep
  QEG.PaperVN.FastComplexBound

/-- **Derivatives of the real part along the real axis.** -/
theorem realPart_iteratedDeriv {f : ℂ → ℂ} {r : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 r)) (n : ℕ) :
    ∀ t : ℝ, |t| < r → iteratedDeriv n (fun x : ℝ => (f x).re) t = (iteratedDeriv n f t).re := by
  have hmem : ∀ t : ℝ, |t| < r → (t : ℂ) ∈ ball (0 : ℂ) r := fun t ht => by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hga : AnalyticOnNhd ℂ (iteratedDeriv n f) (ball 0 r) := by
      rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv n
    have hev : iteratedDeriv n (fun x : ℝ => (f x).re) =ᶠ[nhds t]
        fun x : ℝ => (iteratedDeriv n f x).re := by
      have ho : IsOpen {x : ℝ | |x| < r} := isOpen_lt continuous_abs continuous_const
      filter_upwards [ho.mem_nhds ht] with x hx using ih x hx
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    exact ((hga _ (hmem t ht)).differentiableAt.hasDerivAt.real_of_complex).deriv

/-- the canonical basis of the occupation coordinates of the vacuum of `μ`, where it exists -/
theorem exists_basis_of {μτ μS : ℝ} (hH : HermiteONB μτ μS) (hμ : -(1 / 4) ≤ min μτ μS) :
    ∃ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS ∧ Rec b := by
  obtain ⟨b, hb0, hr, -⟩ := QEG.PaperVN.FastSecond.second_order_field hH hμ 0 0 0
  exact ⟨b, hb0, hr⟩

open Classical in
/-- **The higher-order part of a pole condition at real block parameters**: `r_A = γ⁻¹ ∂ₜ²(E_gs − ⟨0|V|0⟩)(t e_A)|₀`,
for the chart coordinates `u` and the masses `μ`, along the unit retained direction `e`. -/
noncomputable def rPole (γ : ℝ) (e : Fin 6 → ℝ) (u : Fin 3 → ℝ) (μτ μS : ℝ) : ℝ :=
  if h : ∃ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS ∧ Rec b then
    iteratedDeriv 2 (fun t : ℝ => Egs (Classical.choose h) (u 0) (u 1) (u 2) (t • e) -
      (v0 (Classical.choose h) (Classical.choose_spec h).1 (Classical.choose_spec h).2 (u 0) (u 1) (u 2)
        (cpx (t • e))).re) 0 / γ
  else 0

variable {γ : ℝ} (b₀ : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ (m0S γ))) (hb0₀ : b₀ 0 = vacOne m0τ (m0S γ))
  (hr₀ : Rec b₀)

/-- **The pole remainder of the family at complex block parameters**: `−γ⁻¹ ∂ₛ² T(p, s e)|₀`. -/
noncomputable def rPoleC (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock) (e : Fin 6 → ℝ)
    (p : Fin 5 → ℂ) : ℂ :=
  -(1 / (γ : ℂ)) * iteratedDeriv 2 (fun s : ℂ => TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) p (s • cpx e)) 0

include hb0₀ hr₀ in
/-- **At real points of `UP γ` the higher-order part is the real part of the family's pole remainder.** -/
theorem rPole_real (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {c : ℝ}
    {G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock} (hout : FeshbachOut b₀ hb0₀ hr₀ (UP γ) c G)
    (hfix : IsFixP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (UP γ)) {x : Fin 5 → ℝ} (hx : pR x ∈ UP γ)
    (hb : ∃ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac (x 3) (x 4)), b 0 = vacOne (x 3) (x 4) ∧ Rec b)
    (A : Fin 3) :
    rPole γ (dir A) ![x 0, x 1, x 2] (x 3) (x 4) = (rPoleC b₀ hb0₀ hr₀ G (dir A) (pR x)).re := by
  obtain ⟨h0, ha⟩ := pos_of_UP hγ hγ1 hx
  set b := Classical.choose hb with hbdef
  have hb0 : b 0 = vacOne (x 3) (x 4) := (Classical.choose_spec hb).1
  have hr : Rec b := (Classical.choose_spec hb).2
  have hT := hout.2.2.2.1 _ hfix (dir A)
  have hvar := hout.2.2.2.2.2
  set Tl : ℂ → ℂ := fun s => TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (pR x) (s • cpx (dir A)) with hTl
  have han : AnalyticOnNhd ℂ Tl (ball 0 1) := by
    intro s hs
    have hs' : ‖s‖ < 1 := by simpa using hs
    have h := hT (pR x, s) ⟨hx, hs'⟩
    have hi : AnalyticAt ℂ (fun t : ℂ => ((pR x, t) : (Fin 5 → ℂ) × ℂ)) s := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := fun ps : (Fin 5 → ℂ) × ℂ => TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) ps.1
      (ps.2 • cpx (dir A))) (f := fun t : ℂ => ((pR x, t) : (Fin 5 → ℂ) × ℂ)) h hi
  have hline : ∀ t : ℝ, |t| < 1 →
      Egs b (x 0) (x 1) (x 2) (t • dir A) - (v0 b hb0 hr (x 0) (x 1) (x 2) (cpx (t • dir A))).re =
        -(Tl t).re := by
    intro t ht
    have hn : nc (cpx (t • dir A)) ≤ 1 := by
      rw [← QEG.PaperVN.FastTerm.real_smul, nc_line]; simp; exact ht.le
    have hE := hvar _ hfix x hx (t • dir A) hn
    have hF := (hfix (pR x) hx (cpx (t • dir A)) hn).2
    have e1 := EgsP_real b₀ hb0₀ hr₀ b hb0 hr h0 ha (t • dir A)
    have e2 := v0P_real b₀ hb0₀ hr₀ b hb0 hr h0 ha (cpx (t • dir A))
    have hTt : Tl t = TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (pR x) (cpx (t • dir A)) := by
      simp only [hTl, QEG.PaperVN.FastTerm.real_smul]
    rw [hTt, ← e1, ← e2]
    have hE' : EfixP b₀ hb0₀ hr₀ G (pR x) (cpx (t • dir A)) = (EgsP b₀ x (t • dir A) : ℂ) := hE
    have : TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (pR x) (cpx (t • dir A)) =
        v0P b₀ hb0₀ hr₀ (pR x) (cpx (t • dir A)) - (EgsP b₀ x (t • dir A) : ℂ) := by
      rw [← hE', hF]; ring
    rw [this, Complex.sub_re, Complex.ofReal_re]; ring
  have hev : (fun t : ℝ => Egs b (x 0) (x 1) (x 2) (t • dir A) -
      (v0 b hb0 hr (x 0) (x 1) (x 2) (cpx (t • dir A))).re) =ᶠ[nhds (0 : ℝ)] fun t => -(Tl t).re := by
    have ho : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds (by simp)] with t ht using hline t ht
  have hd := realPart_iteratedDeriv han 2 0 (by simp)
  have hu : (![x 0, x 1, x 2] : Fin 3 → ℝ) 0 = x 0 ∧ (![x 0, x 1, x 2] : Fin 3 → ℝ) 1 = x 1 ∧
      (![x 0, x 1, x 2] : Fin 3 → ℝ) 2 = x 2 := ⟨rfl, rfl, rfl⟩
  unfold rPole
  rw [dif_pos hb]
  simp only [hu.1, hu.2.1, hu.2.2]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_neg]
  simp only [Complex.ofReal_zero] at hd
  rw [hd]
  unfold rPoleC
  rw [← hTl]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, one_div, Complex.inv_re, Complex.inv_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  rcases eq_or_ne γ 0 with hg | hg
  · simp [hg]
  · field_simp
    ring

include hb0₀ hr₀ in
/-- **The pole remainder of the family is holomorphic on `UP γ`.** -/
theorem rPoleC_analytic {c : ℝ} {G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock}
    (hout : FeshbachOut b₀ hb0₀ hr₀ (UP γ) c G) (hfix : IsFixP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (UP γ))
    (e : Fin 6 → ℝ) : AnalyticOnNhd ℂ (rPoleC b₀ hb0₀ hr₀ G e) (UP γ) := by
  have hT := hout.2.2.2.1 _ hfix e
  have h := coeff_analytic (isOpen_dom (isOpen_UP γ)) hT (isOpen_UP γ) (fun p hp => ⟨hp, by simp⟩) 2
  exact analyticOnNhd_const.mul h

set_option allowUnsafeReducibility true in
attribute [local irreducible] REP REPa psiP phiP v0P S2P TofP EfixP vertP in
include hb0₀ hr₀ in
/-- **The pole remainder of the family is bounded on `UP γ`**: `|r| ≤ 3.72·10⁷γ`. -/
theorem rPoleC_bound (hχ : ChiSq6) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96)
    {G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock}
    (hout : FeshbachOut b₀ hb0₀ hr₀ (UP γ) (1e7 * γ) G)
    (hfix : IsFixP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (UP γ)) (A : Fin 3) {p : Fin 5 → ℂ} (hp : p ∈ UP γ) :
    ‖rPoleC b₀ hb0₀ hr₀ G (dir A) p‖ ≤ 3.72e7 * γ := by
  have hγ0 : 0 ≤ γ := by linarith
  have hT := hout.2.2.2.1 _ hfix (dir A)
  have hnum := hout.1
  set Tl : ℂ → ℂ := fun s => TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) p (s • cpx (dir A)) with hTl
  have han : ∀ s : ℂ, ‖s‖ < 1 → AnalyticAt ℂ Tl s := by
    intro s hs
    have h := hT (p, s) ⟨hp, hs⟩
    have hi : AnalyticAt ℂ (fun t : ℂ => ((p, t) : (Fin 5 → ℂ) × ℂ)) s := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := fun ps : (Fin 5 → ℂ) × ℂ => TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) ps.1
      (ps.2 • cpx (dir A))) (f := fun t : ℂ => ((p, t) : (Fin 5 → ℂ) × ℂ)) h hi
  have hdc : DiffContOnCl ℂ Tl (ball 0 (9 / 10)) := by
    refine DifferentiableOn.diffContOnCl fun s hs => (han s ?_).differentiableAt.differentiableWithinAt
    rw [closure_ball _ (by norm_num), mem_closedBall, dist_zero_right] at hs
    linarith
  have hK : ∀ s ∈ sphere (0 : ℂ) (9 / 10), ‖Tl s‖ ≤ 1.67 * (3e3 * γ) ^ 2 := by
    intro s hs
    rw [mem_sphere, dist_zero_right] at hs
    have hn : nc (s • cpx (dir A)) ≤ 1 := by rw [nc_line, hs]; norm_num
    obtain ⟨a1, a2, -, -⟩ := QEG.PaperVN.FastParamVac.vacP_bounds b₀ hb0₀ hr₀ p _ (vacP_UP hχ hγ0 hγ1 hp hn)
      (by positivity)
    obtain ⟨hE4, -⟩ := hfix p hp _ hn
    have hG := GP_norm (by linarith : 1e7 * γ ≤ 0.01) _ hE4 (hnum p hp _ hn _ hE4)
    show ‖TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) p (s • cpx (dir A))‖ ≤ _
    unfold TofP
    calc _ ≤ ‖psiP b₀ hb0₀ hr₀ p (s • cpx (dir A))‖ *
          ‖G p (s • cpx (dir A)) (EfixP b₀ hb0₀ hr₀ G p (s • cpx (dir A))) (phiP b₀ hb0₀ hr₀ p (s • cpx (dir A)))‖ :=
          norm_inner_le_norm _ _
      _ ≤ (3e3 * γ) * (1.67 * (3e3 * γ)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hG a2 (norm_nonneg _) (by norm_num))
      _ = 1.67 * (3e3 * γ) ^ 2 := by ring
  have hC := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num) hdc hK
  have e2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [e2] at hC
  unfold rPoleC
  rw [← hTl, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ0]
  have hg : 0 < γ := by linarith
  calc 1 / γ * ‖iteratedDeriv 2 Tl 0‖ ≤ 1 / γ * (2 * (1.67 * (3e3 * γ) ^ 2) / (9 / 10) ^ 2) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
    _ = (2 * 1.67 * 9e6 / (9 / 10) ^ 2) * γ := by field_simp; ring
    _ ≤ 3.72e7 * γ := mul_le_mul_of_nonneg_right (by norm_num) hγ0

section Factors

open QEG.PaperVN.CoupledOrbit QEG.PaperVN.Coupled QEG.PaperVN.FastParamChart

/-- the factors clamped to the flow window `[7/9 − 10⁻²⁴, 1 + 10⁻²⁴]` -/
noncomputable def clampF (t : ℝ) : ℝ := max (7 / 9 - 1e-24) (min (1 + 1e-24) t)

theorem clampF_mem (t : ℝ) : 7 / 9 - 1e-24 ≤ clampF t ∧ clampF t ≤ 1 + 1e-24 := by
  unfold clampF
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampF_lip (s t : ℝ) : |clampF s - clampF t| ≤ |s - t| := by
  unfold clampF
  have h1 : |min (1 + 1e-24) s - min (1 + 1e-24) t| ≤ |s - t| := abs_min_sub_min_le_max _ _ _ _ |>.trans
    (by simp)
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) h1)

/-- the chart coordinates of step `n` from the clamped factors -/
noncomputable def uq {N : ℕ} (γ : ℝ) (x : Fac N) (n : ℕ) : Fin 3 → ℝ := fun i => clampF (ext x i n) * src γ i

/-- **The pole remainders of the factor sequence** (`A = 0` trace, `A = 1` shear). -/
noncomputable def rTc {N : ℕ} (γ : ℝ) (A : Fin 3) (x : Fac N) (n : ℕ) (a b : ℝ) : ℝ :=
  rPole γ (dir A) (uq γ x n) a b

end Factors

section Lip

open QEG.PaperVN.CoupledOrbit QEG.PaperVN.Coupled QEG.PaperVN.FastParamChart

theorem ext_dist {N : ℕ} (x y : Fac N) (i : Fin 3) (n : ℕ) : |ext x i n - ext y i n| ≤ dist x y := by
  have h1 := dist_le_pi_dist x y ⟨min n N, by omega⟩
  have h2 := dist_le_pi_dist (x ⟨min n N, by omega⟩) (y ⟨min n N, by omega⟩) i
  rw [Real.dist_eq] at h2
  exact h2.trans h1

/-- the parameters of a pole remainder lie in the box -/
theorem par_box {N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (x : Fac N) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hb1 : -(5 * γ) < b) (hb2 : b ≤ 0) :
    ∀ j, loB γ j ≤ par (uq γ x n) a b j ∧ par (uq γ x n) a b j ≤ hiB γ a j := by
  have c := fun i => clampF_mem (ext x i n)
  intro j
  fin_cases j <;> simp only [par, loB, hiB, uq, src, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  · obtain ⟨c1, c2⟩ := c 0; constructor <;> nlinarith
  · obtain ⟨c1, c2⟩ := c 1; constructor <;> nlinarith
  · obtain ⟨c1, c2⟩ := c 2; constructor <;> nlinarith
  · exact ⟨ha, le_rfl⟩
  · exact ⟨hb1.le, hb2⟩

set_option maxHeartbeats 2000000 in
include hb0₀ hr₀ in
/-- **The pole remainders are Lipschitz in the factor sequence** on the orbit region, with constant `6·10⁻¹²`. -/
theorem rTc_lip (hχ : ChiSq6) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96)
    (hONB : ∀ μτ μS, HermiteONB μτ μS) {G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock}
    (hout : FeshbachOut b₀ hb0₀ hr₀ (UP γ) (1e7 * γ) G)
    (hfix : IsFixP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (UP γ)) (A : Fin 3) {N : ℕ} (x y : Fac N) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb1 : -(5 * γ) < b) (hb2 : b ≤ 0) :
    |rTc γ A x n a b - rTc γ A y n a b| ≤ dist x y := by
  have hγ0 : 0 ≤ γ := by linarith
  have hg : 0 < γ := by linarith
  set X := par (uq γ x n) a b with hX
  set Y := par (uq γ y n) a b with hY
  have hXb := par_box hγ0 x n ha hb1 hb2
  have hYb := par_box hγ0 y n ha hb1 hb2
  have hmem : ∀ Z : Fin 5 → ℝ, (∀ j, loB γ j ≤ Z j ∧ Z j ≤ hiB γ a j) → ∀ j,
      ∀ w ∈ closedBall (Z j : ℂ) (radB γ j), Function.update (cpxN Z) j w ∈ UP γ := by
    intro Z hZ j w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    exact disc_mem hγ hγ1 hZ j hw
  have hpt : ∀ Z : Fin 5 → ℝ, (∀ j, loB γ j ≤ Z j ∧ Z j ≤ hiB γ a j) → pR Z ∈ UP γ := by
    intro Z hZ
    have := hmem Z hZ 0 (Z 0 : ℂ) (by simp [radB]; positivity)
    rwa [show ((Z 0 : ℝ) : ℂ) = cpxN Z 0 from rfl, Function.update_eq_self] at this
  have hbas : ∃ bb : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac a b), bb 0 = vacOne a b ∧ Rec bb :=
    exists_basis_of (hONB a b) (le_min (by linarith) (by linarith))
  have eX : rTc γ A x n a b = (rPoleC b₀ hb0₀ hr₀ G (dir A) (pR X)).re := by
    have := rPole_real b₀ hb0₀ hr₀ hγ0 hγ1 hout hfix (hpt X hXb) hbas A
    have hu : (![X 0, X 1, X 2] : Fin 3 → ℝ) = uq γ x n := by
      funext i; fin_cases i <;> rfl
    rw [hu] at this
    exact this
  have eY : rTc γ A y n a b = (rPoleC b₀ hb0₀ hr₀ G (dir A) (pR Y)).re := by
    have := rPole_real b₀ hb0₀ hr₀ hγ0 hγ1 hout hfix (hpt Y hYb) hbas A
    have hu : (![Y 0, Y 1, Y 2] : Fin 3 → ℝ) = uq γ y n := by
      funext i; fin_cases i <;> rfl
    rw [hu] at this
    exact this
  have han := rPoleC_analytic b₀ hb0₀ hr₀ hout hfix (dir A)
  have hR : ∀ j, 0 < radB γ j := fun j => by fin_cases j <;> simp [radB] <;> positivity
  have hupd : ∀ (Z : Fin 5 → ℝ) (j : Fin 5), Differentiable ℂ (fun w : ℂ => Function.update (cpxN Z) j w) :=
    fun Z j => (contDiff_update 1 (cpxN Z) j).differentiable (by norm_num)
  have hbl := QEG.PaperVN.Coupled.box_lip (F := rPoleC b₀ hb0₀ hr₀ G (dir A)) (B := 3.72e7 * γ) hR
    (fun Z hZ j => ⟨DifferentiableOn.diffContOnCl fun w hw => by
        rw [closure_ball _ (hR j).ne'] at hw
        exact ((han _ (hmem Z hZ j w hw)).differentiableAt.comp w (hupd Z j w)).differentiableWithinAt,
      fun w hw => rPoleC_bound b₀ hb0₀ hr₀ hχ hγ hγ1 hout hfix A
        (hmem Z hZ j w (sphere_subset_closedBall hw))⟩) X Y hXb hYb
  rw [eX, eY, abs_sub_comm]
  refine (le_trans (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _) hbl).trans ?_
  rw [Fin.sum_univ_five]
  have d0 : |Y 0 - X 0| ≤ 9 * γ * dist x y := by
    show |clampF (ext y 0 n) * (9 * γ) - clampF (ext x 0 n) * (9 * γ)| ≤ _
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 9 * γ), mul_comm]
    exact mul_le_mul_of_nonneg_left ((clampF_lip _ _).trans (by rw [abs_sub_comm]; exact ext_dist x y 0 n))
      (by positivity)
  have d1 : |Y 1 - X 1| ≤ 6 * γ * dist x y := by
    show |clampF (ext y 1 n) * (6 * γ) - clampF (ext x 1 n) * (6 * γ)| ≤ _
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * γ), mul_comm]
    exact mul_le_mul_of_nonneg_left ((clampF_lip _ _).trans (by rw [abs_sub_comm]; exact ext_dist x y 1 n))
      (by positivity)
  have d2 : |Y 2 - X 2| ≤ γ * dist x y := by
    show |clampF (ext y 2 n) * γ - clampF (ext x 2 n) * γ| ≤ _
    rw [← sub_mul, abs_mul, abs_of_nonneg hγ0, mul_comm]
    exact mul_le_mul_of_nonneg_left ((clampF_lip _ _).trans (by rw [abs_sub_comm]; exact ext_dist x y 2 n)) hγ0
  have d3 : |Y 3 - X 3| = 0 := by show |a - a| = 0; simp
  have d4 : |Y 4 - X 4| = 0 := by show |b - b| = 0; simp
  have r0 : radB γ 0 = 1e20 * γ ^ 2 := rfl
  have r1 : radB γ 1 = 1e20 * γ ^ 2 := rfl
  have r2 : radB γ 2 = 1e20 * γ ^ 2 := rfl
  rw [d3, d4, r0, r1, r2, mul_zero, mul_zero, add_zero, add_zero]
  have hq : 3.72e7 * γ / (1e20 * γ ^ 2) = 3.72e-13 / γ := by field_simp; ring
  rw [hq]
  have hdist := dist_nonneg (x := x) (y := y)
  have k0 := mul_le_mul_of_nonneg_left d0 (by positivity : (0 : ℝ) ≤ 3.72e-13 / γ)
  have k1 := mul_le_mul_of_nonneg_left d1 (by positivity : (0 : ℝ) ≤ 3.72e-13 / γ)
  have k2 := mul_le_mul_of_nonneg_left d2 (by positivity : (0 : ℝ) ≤ 3.72e-13 / γ)
  have e : 3.72e-13 / γ * (9 * γ * dist x y) + 3.72e-13 / γ * (6 * γ * dist x y) +
      3.72e-13 / γ * (γ * dist x y) = 3.72e-13 * 16 * dist x y := by field_simp; ring
  nlinarith

end Lip

section Closed

open QEG.PaperVN.CoupledOrbit QEG.PaperVN.Coupled QEG.PaperVN.FastParamChart QEG.PaperVN.CoupledClosed
  QEG.UnifN QEG.Unification.Chain QEG.PaperVN.PoleFinite QEG.PaperVN.PoleRunning QEG.PaperVN.QuarticWindow

/-- **The coupled fixed point with the block step and the pole remainders derived** (Prop. S1.30 with Thm. S1.43
on `n ≤ n_*`). The pole remainders are the higher-order parts `r_A = γ⁻¹(E₀'' − ⟨0|H''|0⟩)` of the step quartic
(`rTc`), whose dressed-vacuum bounds `RemaindersW` are the estimate of the step «Higher-order parts»; their Lipschitz
dependence on the factors is derived (`rTc_lip`). -/
theorem coupled_orbit_poles {γ ν : ℝ} (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (hν : 2.19e-52 ≤ ν)
    {N : ℕ} (hN : N = nstar γ)
    (hrW : ∀ x : Fac N, RemaindersW (rTc γ 0 x) (rTc γ 1 x))
    (hONB : ∀ μτ μS, HermiteONB μτ μS) (hχ : ChiSq6) (hW : QEG.PaperVN.FastWick.StdWick)
    (hSQ : ∀ μτ μS (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)), b 0 = vacOne μτ μS → Rec b → SecondQuant b)
    (hF : ∀ (u : Fin 3 → ℝ) (μτ μS : ℝ) (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS)
      (hr : Rec b) (hμ : -(1 / 4) ≤ min μτ μS),
      QEG.PaperVN.FastResolvent.FeshbachFamily b hb0 hr (u 0) (u 1) (u 2) hμ (7.6e5 * γ))
    (hFP : ∀ (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ (m0S γ))) (hb0 : b 0 = vacOne m0τ (m0S γ)) (hr : Rec b),
      FeshbachFamilyP b hb0 hr (UP γ) (1e7 * γ)) :
    ∃ Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ,
      (∀ n, ∀ v μτ μS, StepDom γ v μτ μS → StepRealization γ v (Blk n v μτ μS) μτ μS) ∧
      let hγ0 : 0 < γ := by linarith
      let Φ : Fac N → Fac N := fun x => Qm γ N Blk (Pm γ ν N (rTc γ 0) (rTc γ 1) hrW hν hγ0 (by linarith) x)
      ∃ x ∈ Sset N, Φ x = x ∧ ∀ y ∈ Sset N, Φ y = y → y = x := by
  have hμ0 : -(1 / 4) ≤ min m0τ (m0S γ) := by unfold m0τ m0S; refine le_min ?_ ?_ <;> nlinarith
  obtain ⟨b₀, hb0₀, hr₀, -⟩ := QEG.PaperVN.FastSecond.second_order_field (hONB m0τ (m0S γ)) hμ0 0 0 0
  obtain ⟨G, hout, hfix, -⟩ := chart_discs b₀ hb0₀ hr₀ hχ hγ hγ1 0 (hFP b₀ hb0₀ hr₀)
  exact coupled_orbit_closed hγ hγ1 hν hN (rTc γ 0) (rTc γ 1) hrW
    (fun x y n a b ha hb1 hb2 => ⟨rTc_lip b₀ hb0₀ hr₀ hχ hγ hγ1 hONB hout hfix 0 x y n ha hb1 hb2,
      rTc_lip b₀ hb0₀ hr₀ hχ hγ hγ1 hONB hout hfix 1 x y n ha hb1 hb2⟩) hONB hχ hW hSQ hF hFP

/-- **The coupled fixed point with the pole remainders realized by the fast block at the quartic of each step**:
`coupled_orbit_poles` with the dressed bounds of the concrete remainders obtained from their point data at the cell
quartic `Qd x n` of each step (`remaindersW_runningQ`), as in `pole_running_Q`. -/
theorem coupled_orbit_poles_Q {γ ν : ℝ} (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (hν : 2.19e-52 ≤ ν)
    {N : ℕ} (hN : N = nstar γ) (q : Fac N → ℕ → ℝ) (hq : ∀ x n, 0 < q x n ∧ q x n ≤ 5.228e-96)
    (Qd : ∀ x n, QEG.PaperVN.QuarticData.QuarticData (q x n))
    (lτa : ∀ x n b, -(1 / 4) ≤ b → b ≤ 1 / 4 →
      QEG.PaperVN.RemGen.LineSourcesQ (Qd x n) (fun a => rTc γ 0 x n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ x n a, -(1 / 4) ≤ a →
      QEG.PaperVN.RemGen.LineSourcesQ (Qd x n) (fun b => rTc γ 0 x n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ x n b, -(1 / 4) ≤ b → b ≤ 1 / 4 →
      QEG.PaperVN.RemGen.LineSourcesQ (Qd x n) (fun a => rTc γ 1 x n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ x n a, -(1 / 4) ≤ a →
      QEG.PaperVN.RemGen.LineSourcesQ (Qd x n) (fun b => rTc γ 1 x n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (hONB : ∀ μτ μS, HermiteONB μτ μS) (hχ : ChiSq6) (hW : QEG.PaperVN.FastWick.StdWick)
    (hSQ : ∀ μτ μS (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)), b 0 = vacOne μτ μS → Rec b → SecondQuant b)
    (hF : ∀ (u : Fin 3 → ℝ) (μτ μS : ℝ) (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS)
      (hr : Rec b) (hμ : -(1 / 4) ≤ min μτ μS),
      QEG.PaperVN.FastResolvent.FeshbachFamily b hb0 hr (u 0) (u 1) (u 2) hμ (7.6e5 * γ))
    (hFP : ∀ (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ (m0S γ))) (hb0 : b 0 = vacOne m0τ (m0S γ)) (hr : Rec b),
      FeshbachFamilyP b hb0 hr (UP γ) (1e7 * γ)) :
    ∃ (hrW : ∀ x : Fac N, RemaindersW (rTc γ 0 x) (rTc γ 1 x)) (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ),
      (∀ n, ∀ v μτ μS, StepDom γ v μτ μS → StepRealization γ v (Blk n v μτ μS) μτ μS) ∧
      let hγ0 : 0 < γ := by linarith
      let Φ : Fac N → Fac N := fun x => Qm γ N Blk (Pm γ ν N (rTc γ 0) (rTc γ 1) hrW hν hγ0 (by linarith) x)
      ∃ x ∈ Sset N, Φ x = x ∧ ∀ y ∈ Sset N, Φ y = y → y = x := by
  have hrW : ∀ x : Fac N, RemaindersW (rTc γ 0 x) (rTc γ 1 x) := fun x =>
    QEG.PaperVN.RemGen.remaindersW_runningQ (q x) (hq x) (Qd x) (rTc γ 0 x) (rTc γ 1 x)
      (lτa x) (lτb x) (lSa x) (lSb x)
  exact ⟨hrW, coupled_orbit_poles hγ hγ1 hν hN hrW hONB hχ hW hSQ hF hFP⟩

end Closed

end QEG.PaperVN.FastPoleRem
