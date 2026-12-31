module

public import QEG.PaperVN.FastParamRealN

/-!
# The block step at real parameters and the chart remainder of the family (Paper V, Supplement, Lemma S1.44, step
«Dependence on the block parameters», fourteenth part)

* `c4_congr_real`: two functions holomorphic at `0` that agree on a real segment have the same quartic coefficient;
* `rP_real`: on the real chart the remainder of the family at a real point equals `S₂ − ⟨0|V|0⟩ + E_gs` of the step;
* `point_step`: at every real point of the window the step is realized, and at the points of `UP γ` its chart
  remainder is the real part of the chart remainder `FP` of the family.
-/

@[expose] public section

namespace QEG.PaperVN.FastParamStep

open MeasureTheory Complex QEG.PaperVN.FastParam QEG.PaperVN.FastParamSet QEG.PaperVN.FastParamRem
  QEG.PaperVN.FastParamReal QEG.PaperVN.FastStd QEG.PaperVN.FastCell QEG.PaperVN.FastHermite QEG.PaperVN.FastMult
  QEG.PaperVN.FastComplex QEG.PaperVN.EtaRemainder QEG.PaperVN.FastFeshbach QEG.PaperVN.FastFock
  QEG.PaperVN.FastLadder QEG.PaperVN.FastStep QEG.PaperVN.FastVariational QEG.PaperVN.FastComplexBound
  QEG.Unification.Chain

/-- **Agreement on a real segment fixes the quartic coefficient.** -/
theorem c4_congr_real {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, |t| < ε → φ t = ψ t) : c4 φ = c4 ψ := by
  have hfr : ∃ᶠ s in nhdsWithin (0 : ℂ) {0}ᶜ, φ s = ψ s := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    set t : ℝ := min (δ / 2) (ε / 2)
    have ht : 0 < t := by positivity
    refine ⟨(t : ℂ), hball ⟨?_, ?_⟩, h t ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; exact ht.ne'
    · rw [abs_of_pos ht]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hE : φ =ᶠ[nhds (0 : ℂ)] ψ := (hφ.frequently_eq_iff_eventually_eq hψ).mp hfr
  unfold c4
  rw [hE.iteratedDeriv_eq]

/-- a function `C⁴` at `0` in the complex sense is holomorphic there -/
theorem analyticAt_of_contDiffAt {f : ℂ → ℂ} (hf : ContDiffAt ℂ 4 f 0) : AnalyticAt ℂ f 0 := by
  have h := hf.eventually (by norm_num)
  refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
  filter_upwards [h] with s hs
  exact hs.differentiableAt (by norm_num)

section Point

variable {γ : ℝ} (b₀ : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ (m0S γ))) (hb0₀ : b₀ 0 = vacOne m0τ (m0S γ))
  (hr₀ : Rec b₀)

/-- positivity of the squared frequencies at a real point of `UP γ` -/
theorem pos_of_UP (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {x : Fin 5 → ℝ} (hx : pR x ∈ UP γ) :
    (∀ j, 0 < a0 m0τ (m0S γ) j) ∧ ∀ j, 0 < fastS j + QEG.UnifN.fastM (x 3) (x 4) j := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := (aC_props hγ hγ1 hx j).1; linarith
  · obtain ⟨h1, h2, -⟩ := aC_props hγ hγ1 hx j
    rw [aC_real, ofReal_re] at h2; linarith

include hb0₀ hr₀ in
/-- **The remainder of the family on the real chart at a real point** is `S₂ − ⟨0|V|0⟩ + E_gs` of the step. -/
theorem rP_real (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {c : ℝ}
    {G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock} (hout : FeshbachOut b₀ hb0₀ hr₀ (UP γ) c G)
    (hfix : IsFixP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (UP γ)) {x : Fin 5 → ℝ} (hx : pR x ∈ UP γ)
    (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac (x 3) (x 4))) (hb0 : b 0 = vacOne (x 3) (x 4)) (hr : Rec b)
    (hμ : -(1 / 4) ≤ min (x 3) (x 4)) {Y : Fin 6 → ℝ} (hY : nc (cpx Y) ≤ 1) :
    rP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (pR x) (cpx Y) =
      S2C b hb0 hr (x 0) (x 1) (x 2) hμ (cpx Y) - v0 b hb0 hr (x 0) (x 1) (x 2) (cpx Y) +
        (Egs b (x 0) (x 1) (x 2) Y : ℂ) := by
  obtain ⟨h0, ha⟩ := pos_of_UP hγ hγ1 hx
  obtain ⟨-, -, -, -, -, hvar⟩ := hout
  have hE := hvar _ hfix x hx Y hY
  have hF := (hfix (pR x) hx (cpx Y) hY).2
  have hT : TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (pR x) (cpx Y) =
      v0P b₀ hb0₀ hr₀ (pR x) (cpx Y) - EfixP b₀ hb0₀ hr₀ G (pR x) (cpx Y) := by
    rw [hF]; ring
  have hE' : EfixP b₀ hb0₀ hr₀ G (pR x) (cpx Y) = (EgsP b₀ x Y : ℂ) := hE
  unfold rP
  rw [hT, hE', S2P_real b₀ hb0₀ hr₀ b hb0 hr h0 ha hμ, v0P_real b₀ hb0₀ hr₀ b hb0 hr h0 ha,
    EgsP_real b₀ hb0₀ hr₀ b hb0 hr h0 ha]
  ring

end Point

section Step

variable {γ : ℝ} (b₀ : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ (m0S γ))) (hb0₀ : b₀ 0 = vacOne m0τ (m0S γ))
  (hr₀ : Rec b₀)

include hb0₀ hr₀ in
/-- **The block step at a real point, and its chart remainder.** At every real point of the window the step is
realized; at the points of `UP γ` its chart remainder is the real part of the chart remainder `FP` of the family. -/
theorem point_step (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {c : ℝ}
    {G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock} (hout : FeshbachOut b₀ hb0₀ hr₀ (UP γ) c G)
    (hfix : IsFixP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (UP γ)) (u : Fin 3 → ℝ) {μτ μS : ℝ}
    (l0 : 9 * γ / 2 ≤ u 0) (l1 : 6 * γ / 2 ≤ u 1) (l2 : γ / 2 ≤ u 2)
    (h0 : |u 0| ≤ 9 * (2 * γ)) (h1 : |u 1| ≤ 6 * (2 * γ)) (h2 : |u 2| ≤ 2 * γ)
    (hμ80 : -(1 / 10 ^ 80) ≤ min μτ μS) (hH : HermiteONB μτ μS) (hχ : ChiSq6) (hW : QEG.PaperVN.FastWick.StdWick)
    (hSQ : ∀ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS → Rec b → SecondQuant b)
    (hF : ∀ (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
      (hμ : -(1 / 4) ≤ min μτ μS), QEG.PaperVN.FastResolvent.FeshbachFamily b hb0 hr (u 0) (u 1) (u 2) hμ
        (7.6e5 * γ)) :
    ∃ w : Fin 3 → ℝ, StepRealization γ u w μτ μS ∧
      (pR (QEG.PaperVN.Coupled.par u μτ μS) ∈ UP γ → ∀ i,
        rem u w μτ μS i = (FP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) i (pR (QEG.PaperVN.Coupled.par u μτ μS))).re) := by
  obtain ⟨w, r, b, hb0, hr, hμ, hWr, hrr⟩ := step_exists hγ hγ1 u l0 l1 l2 h0 h1 h2 hμ80 hH hχ hW hSQ hF
  refine ⟨w, ⟨r, hWr⟩, fun hx i => ?_⟩
  set x := QEG.PaperVN.Coupled.par u μτ μS with hxdef
  have hT := hout.2.2.2.1 _ hfix
  have hS := hout.2.2.2.2.1
  have hcd : ∀ e : Fin 3, c4 (fun s => r (s • cpx (dir e))) = (cP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) e (pR x)).re := by
    intro e
    have hφ : AnalyticAt ℂ (fun s : ℂ => r (s • cpx (dir e))) 0 := analyticAt_of_contDiffAt (hWr.2.2.1 (dir e))
    have hψ : AnalyticAt ℂ (fun s : ℂ => rP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (pR x) (s • cpx (pdir e))) 0 := by
      have h := ((hS (pdir e)).sub (hT (pdir e))) (pR x, 0) ⟨hx, by simp⟩
      have hi : AnalyticAt ℂ (fun t : ℂ => ((pR x, t) : (Fin 5 → ℂ) × ℂ)) 0 := analyticAt_const.prod analyticAt_id
      exact AnalyticAt.comp (g := fun ps : (Fin 5 → ℂ) × ℂ => S2P b₀ hb0₀ hr₀ ps.1 (ps.2 • cpx (pdir e)) -
        TofP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) ps.1 (ps.2 • cpx (pdir e)))
        (f := fun t : ℂ => ((pR x, t) : (Fin 5 → ℂ) × ℂ)) h hi
    have heq := c4_congr_real hφ hψ (ε := 1) one_pos (fun t ht => by
      have hd : pdir e = dir e := rfl
      have hn : nc (cpx (t • dir e)) ≤ 1 := by
        rw [← QEG.PaperVN.FastTerm.real_smul, nc_line]; simp; exact ht.le
      show r ((t : ℂ) • cpx (dir e)) = rP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) (pR x) ((t : ℂ) • cpx (pdir e))
      rw [hd, QEG.PaperVN.FastTerm.real_smul, hrr _ hn,
        rP_real b₀ hb0₀ hr₀ hγ hγ1 hout hfix hx b hb0 hr hμ hn]
      rfl)
    rw [heq]; rfl
  obtain ⟨e0, e1, e2⟩ := rem_with hWr
  have d0 : dir 0 = QEG.PaperVN.QuarticStep.pt 1 0 := rfl
  have d1 : dir 1 = QEG.PaperVN.QuarticStep.pt 0 1 := rfl
  have d2 : dir 2 = QEG.PaperVN.QuarticStep.pt (1 / Real.sqrt 2) (1 / Real.sqrt 2) := rfl
  have c0 := hcd 0; have c1 := hcd 1; have c2 := hcd 2
  rw [d0] at c0; rw [d1] at c1; rw [d2] at c2
  fin_cases i
  · show rem u w μτ μS 0 = (32 * cP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) 0 (pR x)).re
    rw [e0, c0]; simp
  · show rem u w μτ μS 1 = (32 * (4 * cP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) 2 (pR x) -
      cP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) 0 (pR x) - cP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) 1 (pR x))).re
    rw [e1, c0, c1, c2]; simp
  · show rem u w μτ μS 2 = (32 * cP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) 1 (pR x)).re
    rw [e2, c1]; simp

end Step

end QEG.PaperVN.FastParamStep
