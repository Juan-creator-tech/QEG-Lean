module

public import QEG.PaperVN.FastParamStepN

/-!
# The coupled fixed point with the block step derived (Paper V, Supplement, Lemma S1.30 with S1.44, step «Dependence
on the block parameters», closure)

`coupled_orbit_closed`: the coupled fixed point of the poles and the quartic flow, with the block step `Blk`, the chart
remainder `F` and its holomorphy and bound on discs around the box all derived: `Blk` is the realized block step
(`point_step`), `F` the chart remainder of the fast block at complex block parameters (`FP`), and the hypotheses `hH`,
`hreal`, `hremF` of `coupled_orbit` hold. The remaining inputs are the cited statements of the fast block (Hermite basis,
χ² moments, standard Wick moments, second quantization of the shear rotations, the interacting resolvent at real and
at complex block parameters) and the pole remainders of `coupled_orbit`.
-/

@[expose] public section

namespace QEG.PaperVN.CoupledClosed

open Metric Complex QEG.PaperVN.FastParam QEG.PaperVN.FastParamSet QEG.PaperVN.FastParamRem
  QEG.PaperVN.FastParamChart QEG.PaperVN.FastParamReal QEG.PaperVN.FastParamStep QEG.PaperVN.Coupled
  QEG.PaperVN.CoupledOrbit QEG.PaperVN.EtaRemainder QEG.PaperVN.FastCell QEG.PaperVN.FastHermite
  QEG.PaperVN.FastMult QEG.PaperVN.FastVariational QEG.UnifN QEG.Unification.Chain QEG.PaperVN.PoleFinite
  QEG.PaperVN.PoleRunning QEG.PaperVN.QuarticWindow

/-- the window and mass conditions of a block step -/
def StepDom (γ : ℝ) (v : Fin 3 → ℝ) (μτ μS : ℝ) : Prop :=
  (∀ i, src γ i / 2 ≤ v i ∧ v i ≤ 2 * src γ i) ∧ -(5 * γ) ≤ μτ ∧ -(5 * γ) ≤ μS

theorem stepDom_bounds {γ : ℝ} (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {v : Fin 3 → ℝ} {μτ μS : ℝ} (h : StepDom γ v μτ μS) :
    9 * γ / 2 ≤ v 0 ∧ 6 * γ / 2 ≤ v 1 ∧ γ / 2 ≤ v 2 ∧ |v 0| ≤ 9 * (2 * γ) ∧ |v 1| ≤ 6 * (2 * γ) ∧
      |v 2| ≤ 2 * γ ∧ -(1 / 10 ^ 80) ≤ min μτ μS := by
  obtain ⟨hw, h3, h4⟩ := h
  obtain ⟨a0, b0⟩ := hw 0; obtain ⟨a1, b1⟩ := hw 1; obtain ⟨a2, b2⟩ := hw 2
  simp only [src, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at a0 b0 a1 b1 a2 b2
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · have : -(1 / 10 ^ 80 : ℝ) ≤ -(5 * γ) := by norm_num; linarith
    exact le_min (by linarith) (by linarith)

/-- **The coupled fixed point with the block step derived.** -/
theorem coupled_orbit_closed {γ ν : ℝ} (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (hν : 2.19e-52 ≤ ν)
    {N : ℕ} (hN : N = nstar γ)
    (rT rS : Fac N → ℕ → ℝ → ℝ → ℝ) (hrW : ∀ x, RemaindersW (rT x) (rS x))
    (hrLip : ∀ x y : Fac N, ∀ n a b, 0 ≤ a → -(5 * γ) < b → b ≤ 0 →
      |rT x n a b - rT y n a b| ≤ dist x y ∧ |rS x n a b - rS y n a b| ≤ dist x y)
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
      let Φ : Fac N → Fac N := fun x => Qm γ N Blk (Pm γ ν N rT rS hrW hν hγ0 (by linarith) x)
      ∃ x ∈ Sset N, Φ x = x ∧ ∀ y ∈ Sset N, Φ y = y → y = x := by
  have hγ0 : 0 ≤ γ := by linarith
  have hμ0 : -(1 / 4) ≤ min m0τ (m0S γ) := by unfold m0τ m0S; refine le_min ?_ ?_ <;> nlinarith
  obtain ⟨b₀, hb0₀, hr₀, -⟩ := QEG.PaperVN.FastSecond.second_order_field (hONB m0τ (m0S γ)) hμ0 0 0 0
  obtain ⟨G, hout, hfix, hHd⟩ := chart_discs b₀ hb0₀ hr₀ hχ hγ hγ1 (4 ^ N * (3 * ν)) (hFP b₀ hb0₀ hr₀)
  have hps : ∀ (v : Fin 3 → ℝ) (μτ μS : ℝ), ∃ w : Fin 3 → ℝ, StepDom γ v μτ μS →
      StepRealization γ v w μτ μS ∧ (pR (par v μτ μS) ∈ UP γ → ∀ i,
        rem v w μτ μS i = (FP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G) i (pR (par v μτ μS))).re) := by
    intro v μτ μS
    by_cases h : StepDom γ v μτ μS
    · obtain ⟨l0, l1, l2, h0, h1, h2, h80⟩ := stepDom_bounds hγ hγ1 h
      obtain ⟨w, hw1, hw2⟩ := point_step b₀ hb0₀ hr₀ hγ0 hγ1 hout hfix v l0 l1 l2 h0 h1 h2 h80
        (hONB μτ μS) hχ hW (hSQ μτ μS) (hF v μτ μS)
      exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose Blk' hBlk using hps
  refine ⟨fun _ => Blk', fun n v μτ μS h => (hBlk v μτ μS h).1, ?_⟩
  intro hγ0' Φ
  refine coupled_orbit hγ hγ1 hν hN rT rS hrW hrLip (fun _ => Blk')
    (fun n _ v μτ μS hw h3 h4 => (hBlk v μτ μS ⟨hw, h3, h4⟩).1) (loB γ) (hiB γ (4 ^ N * (3 * ν)))
    (1e19 * γ ^ 3) (by positivity) le_rfl (fun _ => FP b₀ hb0₀ hr₀ G (EfixP b₀ hb0₀ hr₀ G))
    (fun _ i x hx j => hHd i x hx j) ?_ ?_
  · intro v μτ μS hv h3 h3' h4 h4' j
    have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2
    simp only [src, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hv0 hv1 hv2
    fin_cases j <;> simp [loB, hiB, par] <;> constructor <;> linarith
  · intro n _ v μτ μS hx i
    have hv : ∀ i, src γ i / 2 ≤ v i ∧ v i ≤ 2 * src γ i := by
      intro i
      have a0 := hx 0; have a1 := hx 1; have a2 := hx 2
      simp only [loB, hiB, par, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at a0 a1 a2
      fin_cases i <;> simp only [src, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> constructor <;> linarith
    have a3 := hx 3; have a4 := hx 4
    simp only [loB, hiB, par, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons] at a3 a4
    have hdom : StepDom γ v μτ μS := ⟨hv, by linarith [a3.1], by linarith [a4.1]⟩
    have hmem : pR (par v μτ μS) ∈ UP γ := by
      have := disc_mem (M := 4 ^ N * (3 * ν)) hγ hγ1 hx 0 (w := ((par v μτ μS 0 : ℝ) : ℂ))
        (by simp [radB]; positivity)
      rw [show ((par v μτ μS 0 : ℝ) : ℂ) = cpxN (par v μτ μS) 0 from rfl, Function.update_eq_self] at this
      exact this
    exact ((hBlk v μτ μS hdom).2 hmem i).symm

end QEG.PaperVN.CoupledClosed
