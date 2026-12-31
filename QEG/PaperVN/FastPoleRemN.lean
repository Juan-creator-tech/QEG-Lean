module

public import QEG.PaperVN.CoupledClosedN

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

end QEG.PaperVN.FastPoleRem
