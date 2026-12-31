module

public import QEG.PaperVN.FastTermN

/-!
# The realization of the block step on the concrete fast block (Paper V, Supplement, Lemma S1.44)

Part 1: the vectors of the fast block on complex lines through real directions.

* `vertC_wz_line`, `Vl_line`, `psi_line`, `phi_line`: on the line `s·X` the vectors `V(u)|0⟩`, `ψ`, `φ` are those of
  the vertex `vfun` of `FastSecondN`;
* `S2C`, `S2_line`: the free second Feshbach term `⟨ψ(u), R₀φ(u)⟩` is, on every such line, a polynomial in `s`;
* `nc_dir`: the three directions of the lemma have unit norm;
* `psi_deg`: `ψ` has at most four quanta on the lines.
-/

@[expose] public section

namespace QEG.PaperVN.FastStep

open MeasureTheory Matrix QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite
  QEG.PaperVN.FastCell QEG.PaperVN.FastMult QEG.PaperVN.FastComplex QEG.PaperVN.FastComplexBound
  QEG.PaperVN.FastVertex QEG.N.Gravity.QuarticBeta QEG.PaperVN.EtaRemainder QEG.PaperVN.FastFeshbach
  QEG.PaperVN.FastVariational QEG.PaperVN.FastResolvent QEG.PaperVN.FastWick QEG.PaperVN.FastRot
  QEG.PaperVN.FastTerm QEG.PaperVN.FastSecond QEG.PaperVN.FastRE QEG.PaperVN.FastPoly QEG.PaperVN.QuarticStep

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
  (u0 u1 u2 : ℝ)

theorem vertC_wz_line (X : Fin 6 → ℝ) (s : ℂ) :
    vertC (Lam u0 u1 u2) (wz (s • cpx X)) = vfun u0 u1 u2 ((1 / Real.sqrt 8) • X) s := by
  funext y; rw [wz_line, vertC_line]

theorem Vl_line (X : Fin 6 → ℝ) (s : ℂ) :
    Vl b hb0 hr u0 u1 u2 (s • cpx X) = (memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) s).toLp _ := by
  unfold Vl
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by rw [vertC_wz_line])

theorem psi_line (X : Fin 6 → ℝ) (s : ℂ) :
    psi b hb0 hr u0 u1 u2 (s • cpx X) =
      b.repr ((memLp_conj (memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) s)).toLp _) := by
  unfold psi
  congr 1
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by simp only [vertC_wz_line])

theorem phi_line (X : Fin 6 → ℝ) (s : ℂ) :
    phi b hb0 hr u0 u1 u2 (s • cpx X) =
      b.repr ((memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) s).toLp _ -
        inner ℂ (vacOne μτ μS) ((memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) s).toLp _) •
          vacOne μτ μS) := by
  unfold phi v0
  rw [Vl_line]

/-- the free second Feshbach term `⟨ψ(u), R₀φ(u)⟩` -/
noncomputable def S2C (hμ : -(1 / 4) ≤ min μτ μS) (z : Fin 6 → ℂ) : ℂ :=
  inner ℂ (psi b hb0 hr u0 u1 u2 z)
    (R0 (QEG.UnifN.fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS) (phi b hb0 hr u0 u1 u2 z))

theorem S2C_line (hμ : -(1 / 4) ≤ min μτ μS) (X : Fin 6 → ℝ) :
    (fun s : ℂ => S2C b hb0 hr u0 u1 u2 hμ (s • cpx X)) =
      fun s => inner ℂ (b.repr ((memLp_conj (memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) s)).toLp _))
        (R0 (QEG.UnifN.fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS)
          (b.repr ((memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) s).toLp _ -
            inner ℂ (vacOne μτ μS) ((memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) s).toLp _) •
              vacOne μτ μS))) := by
  funext s
  unfold S2C
  rw [psi_line, phi_line]

/-- **On every line the free second Feshbach term is a polynomial.** -/
theorem S2C_poly (hμ : -(1 / 4) ≤ min μτ μS) (X : Fin 6 → ℝ) :
    ∃ W : Fin 5 → Fock, (fun s : ℂ => S2C b hb0 hr u0 u1 u2 hμ (s • cpx X)) =
      fun s => ∑ m : Fin 5, ∑ n : Fin 5, inner ℂ (W m) (R0 (QEG.UnifN.fastFreq μτ μS) (sqrt_pos_of_mass hμ)
        (freq_min μτ μS) (W n)) * s ^ ((m : ℕ) + n) := by
  obtain ⟨W, -, -, -, hW⟩ := vord_rep b hb0 hr (Lam u0 u1 u2) ((1 / Real.sqrt 8) • X)
  refine ⟨W, ?_⟩
  rw [S2C_line]
  funext s
  exact S2_poly b u0 u1 u2 _ hb0 hW (memLp_vfun b hb0 hr u0 u1 u2 _) _ _ _ s

theorem S2C_diff (hμ : -(1 / 4) ≤ min μτ μS) (X : Fin 6 → ℝ) :
    Differentiable ℂ (fun s : ℂ => S2C b hb0 hr u0 u1 u2 hμ (s • cpx X)) := by
  obtain ⟨W, hW⟩ := S2C_poly b hb0 hr u0 u1 u2 hμ X
  rw [hW]; fun_prop

theorem S2C_contDiff (hμ : -(1 / 4) ≤ min μτ μS) (X : Fin 6 → ℝ) :
    ContDiffAt ℂ 4 (fun s : ℂ => S2C b hb0 hr u0 u1 u2 hμ (s • cpx X)) 0 := by
  obtain ⟨W, hW⟩ := S2C_poly b hb0 hr u0 u1 u2 hμ X
  rw [hW]; fun_prop

/-- **The field `8c₄(S₂) = −zp`** for the free second Feshbach term. -/
theorem S2C_c4 (hμ : -(1 / 4) ≤ min μτ μS) (X : Fin 6 → ℝ) :
    8 * c4 (fun s : ℂ => S2C b hb0 hr u0 u1 u2 hμ (s • cpx X)) = -zp u0 u1 u2 μτ μS X := by
  rw [S2C_line]
  exact c4_second_zp b hb0 hr u0 u1 u2 X _ _ _

/-- **`ψ` has at most four quanta on the lines.** -/
theorem psi_deg (X : Fin 6 → ℝ) (s : ℂ) : HasDeg 4 (psi b hb0 hr u0 u1 u2 (s • cpx X)) := by
  obtain ⟨c, hc, he⟩ := vac_vector_quanta b hb0 hr (memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X)
    ((starRingEnd ℂ) s))
  have e : (memLp_conj (memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) s)).toLp _ =
      (memLp_vfun b hb0 hr u0 u1 u2 ((1 / Real.sqrt 8) • X) ((starRingEnd ℂ) s)).toLp _ :=
    MemLp.toLp_congr _ _ (ae_of_all _ fun y => (vfun_conj u0 u1 u2 _ s y).symm)
  rw [psi_line, e, he, LinearIsometryEquiv.apply_symm_apply]
  exact hc

theorem nrm_pt (x t : ℝ) : nrm (QEG.PaperVN.QuarticStep.pt x t) = Real.sqrt (x ^ 2 + t ^ 2) := by
  unfold nrm; congr 1
  simp [QEG.PaperVN.QuarticStep.pt, dotProduct, Fin.sum_univ_six, sq]

/-- the three directions of the lemma -/
noncomputable def dir : Fin 3 → Fin 6 → ℝ := ![QEG.PaperVN.QuarticStep.pt 1 0, QEG.PaperVN.QuarticStep.pt 0 1,
  QEG.PaperVN.QuarticStep.pt (1 / Real.sqrt 2) (1 / Real.sqrt 2)]

theorem nc_dir (e : Fin 3) : nc (cpx (dir e)) = 1 := by
  rw [nc_cpx]
  fin_cases e <;> simp only [dir, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, nrm_pt]
  · norm_num
  · norm_num
  · rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num

theorem nc_line (s : ℂ) (e : Fin 3) : nc (s • cpx (dir e)) = ‖s‖ := by
  rw [nc_smul_c, nc_dir, mul_one]

/-! ## Part 2: the realization -/

theorem nc_zero : nc (0 : Fin 6 → ℂ) = 0 := by
  have := nc_cpx 0
  rw [show cpx 0 = 0 from funext fun a => by simp [cpx]] at this
  rw [this]; unfold nrm; simp

theorem Qf_Lam_sub (a0 a1 a2 c0 c1 c2 : ℝ) (X : Fin 6 → ℝ) :
    Qf (Lam (a0 - c0) (a1 - c1) (a2 - c2)) X = Qf (Lam a0 a1 a2) X - Qf (Lam c0 c1 c2) X := by
  simp only [Qf, Lam, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

/-- a function analytic at `s₀ X` is analytic along the line of `X` at `s₀` -/
theorem line_analytic {f : (Fin 6 → ℂ) → ℂ} (X : Fin 6 → ℝ) (s0 : ℂ) (hf : AnalyticAt ℂ f (s0 • cpx X)) :
    AnalyticAt ℂ (fun s : ℂ => f (s • cpx X)) s0 := by
  have h2 : AnalyticAt ℂ (fun s : ℂ => s • cpx X) s0 := analyticAt_id.smul analyticAt_const
  exact AnalyticAt.comp (g := f) (f := fun s : ℂ => s • cpx X) hf h2

open QEG.N.Gravity.CanonicalStep in
/-- **Lemma S1.44 on the concrete fast block.** In the window of the step (`9γ/2 ≤ u_ττ ≤ 18γ`, `3γ ≤ u_τS ≤ 12γ`,
`γ/2 ≤ u_SS ≤ 2γ`) and for masses with `min μτ μS ≥ −10⁻⁸⁰`, the fast block of the step realizes `StepRealization`
with the new chart coordinates `v = u − ρ`, `ρ` the chart coordinates of the quartic part of the Feshbach term. The
cited inputs are the standard facts of `CITED.md`: the product Hermite basis, the chi-square and Gaussian moments, the
second quantization of a rotation, and the interacting resolvent of the fast block (Kato, Feshbach–Schur). -/
theorem step_exists {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (u : Fin 3 → ℝ)
    (l0 : 9 * γ / 2 ≤ u 0) (l1 : 6 * γ / 2 ≤ u 1) (l2 : γ / 2 ≤ u 2)
    (h0 : |u 0| ≤ 9 * (2 * γ)) (h1 : |u 1| ≤ 6 * (2 * γ)) (h2 : |u 2| ≤ 2 * γ)
    (hμ80 : -(1 / 10 ^ 80) ≤ min μτ μS) (hH : HermiteONB μτ μS) (hχ : ChiSq6) (hW : StdWick)
    (hSQ : ∀ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS → Rec b → SecondQuant b)
    (hF : ∀ (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
      (hμ : -(1 / 4) ≤ min μτ μS), FeshbachFamily b hb0 hr (u 0) (u 1) (u 2) hμ (7.6e5 * γ)) :
    ∃ (v : Fin 3 → ℝ) (r : (Fin 6 → ℂ) → ℂ) (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))
      (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (hμ : -(1 / 4) ≤ min μτ μS),
      StepRealizationWith γ u v μτ μS r ∧
      ∀ Y : Fin 6 → ℝ, nc (cpx Y) ≤ 1 → r (cpx Y) = S2C b hb0 hr (u 0) (u 1) (u 2) hμ (cpx Y) -
        v0 b hb0 hr (u 0) (u 1) (u 2) (cpx Y) + (Egs b (u 0) (u 1) (u 2) Y : ℂ) := by
  have hμ : -(1 / 4) ≤ min μτ μS := le_trans (by norm_num) hμ80
  obtain ⟨b, hb0, hr, -, -⟩ := second_order_field hH hμ (u 0) (u 1) (u 2)
  have hlow : ∀ z, nc z ≤ 1 → ∀ y, -(7.6e5 * γ) ≤ (vertC (Lam (u 0) (u 1) (u 2)) (wz z) y).re :=
    fun z hz y => re_vertC_lower hγ l0 l1 l2 h0 h1 h2 (nc_wz hz) y
  obtain ⟨G, hnum, hres, hres2, hholo, hvar⟩ := hF b hb0 hr hμ hlow
  have hc : 7.6e5 * γ ≤ 0.01 := by linarith
  have hg : (0 : ℝ) ≤ 2 * γ := by linarith
  have hw0 : 0 ≤ fastVar (min μτ μS) := QEG.PaperVN.PoleCells.fastVar_nonneg _
  have hw1 : fastVar (min μτ μS) ≤ 0.357 := by linarith [QEG.UnifN.fastVar_le hμ80]
  have haeq : aconst μτ μS (2 * γ) = 36 * γ * Real.sqrt (64 * (5760 * fastVar (min μτ μS) ^ 4 +
      24 * fastVar (min μτ μS) ^ 2 + 1 / 16)) := by
    unfold aconst; exact vac_const_eq hγ
  have ha : aconst μτ μS (2 * γ) ≤ 3e3 * γ := by
    rw [haeq]; exact (vacuum_const _ γ hw0 hw1 hγ).2
  have hfix := Efix_spec b hb0 hr (u 0) (u 1) (u 2) hμ hχ hγ hγ1 hg h0 h1 h2 ha hc G hnum hres
  set Ef := Efix b hb0 hr (u 0) (u 1) (u 2) G with hEf
  set T := Tof b hb0 hr (u 0) (u 1) (u 2) G Ef with hT
  obtain ⟨hTan, hTcont⟩ := hholo Ef hfix
  have hT0 : AnalyticAt ℂ T 0 := hTan 0 (by rw [nc_zero]; norm_num)
  have hTline : ∀ X : Fin 6 → ℝ, ContDiffAt ℂ 4 (fun s : ℂ => T (s • cpx X)) 0 := fun X =>
    (line_analytic X 0 (by rw [zero_smul]; exact hT0)).contDiffAt
  obtain ⟨ρ, hρ⟩ := T_chart b hb0 hr (u 0) (u 1) (u 2) (hSQ b hb0 hr) hμ hfix (hvar Ef hfix) hT0
  set S2 := S2C b hb0 hr (u 0) (u 1) (u 2) hμ with hS2
  set Ve := Vexp (u 0) (u 1) (u 2) μτ μS with hVe
  obtain ⟨hsum, hWm, hVl⟩ := Vexp_line hW (u 0) (u 1) (u 2) μτ μS
  have hVpoly : ∀ X, ∃ p0 p2 : ℂ, ∀ s : ℂ, Ve (s • cpx X) =
      p0 + p2 * s ^ 2 + ((1 / 24 * Qf (Lam (u 0) (u 1) (u 2)) X / 8 : ℝ) : ℂ) * s ^ 4 := by
    intro X
    obtain ⟨p0, p2, hp⟩ := tree_running (by simp) (u 0) (u 1) (u 2) X fastEmb hsum hWm
    exact ⟨p0, p2, fun s => by rw [hVe, hVl, hp]⟩
  refine ⟨![u 0 - ρ 0, u 1 - ρ 1, u 2 - ρ 2], fun z => S2 z - T z, b, hb0, hr, hμ, ⟨?_, ?_, ?_,
    fun z => Ve z - T z, Ve, S2, fun z => by ring, fun X => S2C_contDiff b hb0 hr _ _ _ hμ X, ?_, ?_,
    fun X => S2C_c4 b hb0 hr _ _ _ hμ X⟩, ?_⟩
  · -- holomorphy along the three directions
    intro e
    show DiffContOnCl ℂ (fun s : ℂ => S2 (s • cpx (dir e)) - T (s • cpx (dir e))) (Metric.ball 0 1)
    refine ⟨(S2C_diff b hb0 hr _ _ _ hμ (dir e)).differentiableOn.sub fun s hs => ?_, ?_⟩
    · have hs' : nc (s • cpx (dir e)) < 1 := by
        rw [nc_line]; simpa using hs
      exact (line_analytic (dir e) s (hTan _ hs')).differentiableAt.differentiableWithinAt
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      refine (S2C_diff b hb0 hr _ _ _ hμ (dir e)).continuous.continuousOn.sub ?_
      refine hTcont.comp (by fun_prop) fun s hs => ?_
      show nc (s • cpx (dir e)) ≤ 1
      rw [nc_line]; simpa using hs
  · -- the data on the unit circle
    intro e z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    set z' := z • cpx (dir e) with hz'
    have hnz : nc z' ≤ 1 := by rw [hz', nc_line, hz1]
    obtain ⟨hψ, hφ, hv0, -⟩ := vac_bounds b hb0 hr (u 0) (u 1) (u 2) hμ hχ hg h0 h1 h2 hnz
    obtain ⟨hE4, hfixz⟩ := hfix z' hnz
    have hvdir : nrm ((1 / Real.sqrt 8) • dir e) ≤ 1 / Real.sqrt 8 := by
      have := nc_cpx ((1 / Real.sqrt 8) • dir e)
      rw [← this, ← real_smul, nc_smul_c, nc_dir, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    obtain ⟨c', χ, hae, hχ, -, -, hχn⟩ := chi_bound b hr hμ hg h0 h1 h2 hvdir (le_of_eq hz1) hE4
      (psi_deg b hb0 hr (u 0) (u 1) (u 2) (dir e) z)
    set a := aconst μτ μS (2 * γ)
    set K : ℝ := 36 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hK0 : 0 ≤ K := by positivity
    refine ⟨Fock, inferInstance, inferInstance, psi b hb0 hr (u 0) (u 1) (u 2) z',
      phi b hb0 hr (u 0) (u 1) (u 2) z', χ,
      R0 (QEG.UnifN.fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS), REs hμ (Ef z') hE4, G z' (Ef z'),
      Ef z', v0 b hb0 hr (u 0) (u 1) (u 2) z', a, K * a, rfl, ha0, ha,
      mul_nonneg hK0 ha0, le_refl _, hψ, hφ, ?_, hv0, hE4, hfixz, fun y => le_trans (by nlinarith [sq_nonneg ‖G z' (Ef z') y‖, pow_nonneg (norm_nonneg (G z' (Ef z') y)) 2]) (hnum z' hnz _ hE4 y), ?_, fun y => le_trans (by nlinarith [sq_nonneg ‖R0 (QEG.UnifN.fastFreq μτ μS) (sqrt_pos_of_mass hμ) (freq_min μτ μS) y‖, QEG.UnifN.flow_gap hμ]) ((R0_step hμ).1 y), ?_, ?_⟩
    · calc ‖χ‖ ≤ 18 * (2 * γ) * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 *
            ‖psi b hb0 hr (u 0) (u 1) (u 2) z'‖ := hχn
        _ = K * ‖psi b hb0 hr (u 0) (u 1) (u 2) z'‖ := by simp only [K]; ring
        _ ≤ K * a := mul_le_mul_of_nonneg_left hψ hK0
    · have hg86 : (0.86 : ℝ) ≤ Real.sqrt (1 + min μτ μS) := QEG.UnifN.flow_gap hμ
      exact fun y => le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        (RE_numrange (sqrt_pos_of_mass hμ) (freq_min μτ μS) _ y)
    · exact hres2 (dir e) z hnz (Ef z') hE4 c' χ hae hχ
    · exact RE_sub (sqrt_pos_of_mass hμ) (freq_min μτ μS) _
  · -- regularity along every real line
    intro X
    exact (S2C_contDiff b hb0 hr _ _ _ hμ X).sub (hTline X)
  · -- the tree term minus the Feshbach term in the chart
    intro X
    obtain ⟨p0, p2, hp⟩ := hVpoly X
    have hVf : (fun s : ℂ => Ve (s • cpx X)) = fun s => p0 + p2 * s ^ 2 +
        ((1 / 24 * Qf (Lam (u 0) (u 1) (u 2)) X / 8 : ℝ) : ℂ) * s ^ 4 := funext hp
    have hVc : ContDiffAt ℂ 4 (fun s : ℂ => Ve (s • cpx X)) 0 := by rw [hVf]; fun_prop
    rw [show (fun s : ℂ => Ve (s • cpx X) - T (s • cpx X)) =
      fun s => (fun s : ℂ => Ve (s • cpx X)) s - (fun s : ℂ => T (s • cpx X)) s from rfl,
      c4_sub hVc (hTline X), hVf, c4_even_quartic, Complex.ofReal_re, mul_sub, hρ X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [Qf_Lam_sub]
    ring
  · -- the tree term
    exact ⟨Fin 42 → ℝ, inferInstance, vac μτ μS, inferInstance, fastEmb, hsum, hWm, fun X s => hVl X s⟩
  · -- the remainder on the real chart
    intro Y hY
    have h1 := (hfix (cpx Y) hY).2
    have h2 := hvar Ef hfix Y hY
    show S2 (cpx Y) - T (cpx Y) = _
    rw [← h2]
    have : T (cpx Y) = v0 b hb0 hr (u 0) (u 1) (u 2) (cpx Y) - Ef (cpx Y) := by
      rw [h1]; simp only [hT]; ring
    rw [this]; ring

/-- the realization alone -/
theorem step_exists' {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (u : Fin 3 → ℝ)
    (l0 : 9 * γ / 2 ≤ u 0) (l1 : 6 * γ / 2 ≤ u 1) (l2 : γ / 2 ≤ u 2)
    (h0 : |u 0| ≤ 9 * (2 * γ)) (h1 : |u 1| ≤ 6 * (2 * γ)) (h2 : |u 2| ≤ 2 * γ)
    (hμ80 : -(1 / 10 ^ 80) ≤ min μτ μS) (hH : HermiteONB μτ μS) (hχ : ChiSq6) (hW : StdWick)
    (hSQ : ∀ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS → Rec b → SecondQuant b)
    (hF : ∀ (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
      (hμ : -(1 / 4) ≤ min μτ μS), FeshbachFamily b hb0 hr (u 0) (u 1) (u 2) hμ (7.6e5 * γ)) :
    ∃ v : Fin 3 → ℝ, StepRealization γ u v μτ μS := by
  obtain ⟨v, r, -, -, -, -, h, -⟩ := step_exists hγ hγ1 u l0 l1 l2 h0 h1 h2 hμ80 hH hχ hW hSQ hF
  exact ⟨v, ⟨r, h⟩⟩

end QEG.PaperVN.FastStep
