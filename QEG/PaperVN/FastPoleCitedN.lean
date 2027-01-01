module

public import QEG.PaperVN.FastPoleRemN

/-!
# The pole remainders from the Gaussian realization of the fast block (Paper V, Supplement, Prop. S1.30, step
«Higher-order parts»)

The higher-order part of a pole condition is `γ₄ r_A = E₀'' − ⟨0|H''|0⟩`. The remainder `rPole` is defined from the
Feshbach ground energy `E_gs` of the fast block in the occupation basis; the dressed estimate of the supplement works
in the Gaussian realization of the same block. The passage between the two is standard and cited
(`PoleRealization`, CITED.md): Feshbach–Schur isospectrality, analytic perturbation of a gapped ground state
(Kato), the ground-state representation with Feynman–Kac–Prékopa, Brascamp–Lieb and Hargé, the Gaussian moments and
the mass derivative of a Gaussian vacuum.

* `PoleRealization`: the cited entry, for the running cell quartic of any step in the fine window and any masses of
  the flow domain;
* `rPole_size`, `rPole_slope`: the size `|r| ≤ 3.1·10⁻⁹⁰` and the mass slope `≤ 0.1` of the concrete remainders,
  from the linear dressed bound `|r| ≤ 139500 q` and the slope `≤ 1/11` at the scale `q = γ(1 + 10⁻²⁴)` of the step;
* `remaindersW_rTc`: the bounds `RemaindersW` of the pole remainders of every factor sequence;
* `coupled_orbit_poles_R`: the coupled fixed point of S1.30 with these remainders.
-/

@[expose] public section

open Complex Metric QEG.PaperVN.FastParam QEG.PaperVN.FastParamSet QEG.PaperVN.FastParamRem QEG.UnifN
  QEG.PaperVN.FastParamReal QEG.PaperVN.FastParamStep QEG.PaperVN.FastFock QEG.PaperVN.FastLadder
  QEG.PaperVN.FastCell QEG.PaperVN.FastHermite QEG.PaperVN.FastMult QEG.PaperVN.FastFeshbach
  QEG.PaperVN.FastVariational QEG.PaperVN.EtaRemainder QEG.PaperVN.FastComplex
  QEG.PaperVN.FastComplexBound QEG.Unification.Chain QEG.PaperVN.PoleFinite QEG.PaperVN.QuarticWindow
  QEG.PaperVN.CoupledOrbit QEG.PaperVN.Coupled QEG.PaperVN.FastParamChart QEG.PaperVN.CoupledClosed
  QEG.PaperVN.FastPoleRem QEG.PaperVN.RemGen QEG.PaperVN.PoleRunning QEG.PaperVN.FastStep

namespace QEG.PaperVN.FastPoleCited

/-- the chart coordinates of a step with factors `(A, B, C)` -/
def chartOf (γ A B C : ℝ) : Fin 3 → ℝ := ![9 * γ * A, 6 * γ * B, γ * C]

/-- **The Fock vertex of a cell is the running cell quartic**: at the chart coordinates `chartOf γ A B C`,
`(1/24) Λ(v, v, v, v) = (γ/4) q_{A,B,C}(v)`; so the quartic of `stepData A B C γ` is the quartic of the fast block
whose Feshbach ground energy defines `rPole`. -/
theorem vertex_running (γ A B C : ℝ) (v : Fin 6 → ℝ) :
    (1 / 24 : ℝ) * QEG.PaperVN.FastSector.T4 (QEG.N.Gravity.QuarticBeta.Lam (chartOf γ A B C 0) (chartOf γ A B C 1)
      (chartOf γ A B C 2)) v v v v = γ / 4 * QEG.PaperVN.RunningQuartic.qcell A B C 1 v := by
  rw [QEG.PaperVN.FastSector.T4_Lam]
  simp only [chartOf, QEG.PaperVN.FastSector.Ppair, QEG.PaperVN.FastSector.sh, QEG.PaperVN.RunningQuartic.qcell,
    QEG.PaperVN.RunningQuartic.shearSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **CITED (Feshbach–Schur; analytic perturbation; ground-state representation, Feynman–Kac–Prékopa,
Brascamp–Lieb, Hargé; Gaussian moments; mass derivative of a Gaussian vacuum).** For the running cell quartic of a
step with factors `(A, B, C)` in the fine window and masses `μ_τ ≥ −1/4`, `|μ_S| ≤ 1/4`, the fast block has a
Gaussian form realization at these masses whose ground energy is the Feshbach ground energy `E_gs`; so the
higher-order part along the unit retained direction `e_k`, `rPole`, is `(E₂ − ⟨Ω₀, H₂Ω₀⟩)/γ`, and it is
differentiable in each mass with derivative `(E₂μ − 2⟨Ω₀μ, H₂Ω₀⟩)/γ`. At the scale `q = γM`, `M = 1 + 10⁻²⁴`, of the
quartic data `stepData`, these are the point data of `r/M` and `D/M`. -/
def PoleRealization (γ : ℝ) : Prop :=
  ∀ (A B C : ℝ) (ha : 7 / 9 - 1e-24 ≤ A) (ha1 : A ≤ 1 + 1e-24) (hb : 7 / 9 - 1e-24 ≤ B) (hb1 : B ≤ 1 + 1e-24)
    (hc : 7 / 9 - 1e-24 ≤ C) (hc1 : C ≤ 1 + 1e-24) (hγ : 0 < γ) (k : Fin 3) (μτ μS : ℝ),
    -(1 / 4) ≤ μτ → -(1 / 4) ≤ μS → μS ≤ 1 / 4 →
    (∃ D, HasDerivAt (fun a => rPole γ (dir k) (chartOf γ A B C) a μS) D μτ ∧
      ∃ F : FastPointDataQ (stepData A B C γ ha ha1 hb hb1 hc hc1 hγ)
        (rPole γ (dir k) (chartOf γ A B C) μτ μS / (1 + 1e-24)) (D / (1 + 1e-24)),
        F.e = dir k ∧ F.mτ = μτ ∧ F.mS = μS) ∧
    (∃ D, HasDerivAt (fun b => rPole γ (dir k) (chartOf γ A B C) μτ b) D μS ∧
      ∃ F : FastPointDataQ (stepData A B C γ ha ha1 hb hb1 hc hc1 hγ)
        (rPole γ (dir k) (chartOf γ A B C) μτ μS / (1 + 1e-24)) (D / (1 + 1e-24)),
        F.e = dir k ∧ F.mτ = μτ ∧ F.mS = μS)

/-- the size of a remainder from its point data at the scale `γM` -/
theorem rPole_size_of {γ r D : ℝ} {Qd : QEG.PaperVN.QuarticData.QuarticData (γ * (1 + 1e-24))}
    (F : FastPointDataQ Qd (r / (1 + 1e-24)) D) (hγ : 0 < γ) (hγM : γ * (1 + 1e-24) ≤ 5.228e-96) :
    |r| ≤ 3.1e-90 := by
  have h := F.size_lin (by positivity) hγM
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1e-24), div_le_iff₀ (by norm_num)] at h
  nlinarith

/-- the slope of a remainder from its point data at the scale `γM` -/
theorem rPole_slope_of {γ r D : ℝ} {Qd : QEG.PaperVN.QuarticData.QuarticData (γ * (1 + 1e-24))}
    (F : FastPointDataQ Qd r (D / (1 + 1e-24))) (hγ : 0 < γ) (hγM : γ * (1 + 1e-24) ≤ 5.228e-96) :
    |D| ≤ 0.1 := by
  have h := F.slope11 (by positivity) hγM
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1e-24), div_le_iff₀ (by norm_num)] at h
  linarith

theorem uq_eq {N : ℕ} (γ : ℝ) (x : Fac N) (n : ℕ) :
    uq γ x n = chartOf γ (clampF (ext x 0 n)) (clampF (ext x 1 n)) (clampF (ext x 2 n)) := by
  funext i
  fin_cases i <;> simp [uq, chartOf, src] <;> ring

/-- **The bounds `RemaindersW` of the pole remainders of every factor sequence**, from the cited realization. -/
theorem remaindersW_rTc {γ : ℝ} (hγ : 0 < γ) (hγM : γ * (1 + 1e-24) ≤ 5.228e-96) (hPR : PoleRealization γ)
    {N : ℕ} (x : Fac N) : RemaindersW (rTc γ 0 x) (rTc γ 1 x) := by
  have c := fun i n => clampF_mem (ext x i n)
  -- the two families of point data of step `n`
  have hpt : ∀ (k : Fin 3) n a b, -(1 / 4) ≤ a → -(1 / 4) ≤ b → b ≤ 1 / 4 →
      (∃ D, HasDerivAt (fun a => rTc γ k x n a b) D a ∧ |D| ≤ 0.1) ∧
      (∃ D, HasDerivAt (fun b => rTc γ k x n a b) D b ∧ |D| ≤ 0.1) ∧ |rTc γ k x n a b| ≤ 3.1e-90 := by
    intro k n a b ha hb hb1
    obtain ⟨⟨D1, hD1, F1, -⟩, ⟨D2, hD2, F2, -⟩⟩ := hPR _ _ _ (c 0 n).1 (c 0 n).2 (c 1 n).1 (c 1 n).2
      (c 2 n).1 (c 2 n).2 hγ k a b ha hb hb1
    have e : ∀ a b, rTc γ k x n a b = rPole γ (dir k) (chartOf γ (clampF (ext x 0 n)) (clampF (ext x 1 n))
        (clampF (ext x 2 n))) a b := fun a b => by unfold rTc; rw [uq_eq]
    refine ⟨⟨D1, ?_, rPole_slope_of F1 hγ hγM⟩, ⟨D2, ?_, rPole_slope_of F2 hγ hγM⟩, ?_⟩
    · simpa only [e] using hD1
    · simpa only [e] using hD2
    · rw [e]; exact rPole_size_of F1 hγ hγM
  -- the Lipschitz bound along one mass, then in two steps
  have lipa : ∀ (k : Fin 3) n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → ∀ a a', -(1 / 4) ≤ a → -(1 / 4) ≤ a' →
      |rTc γ k x n a b - rTc γ k x n a' b| ≤ 0.1 * |a - a'| := by
    intro k n b hb hb1 a a' ha ha'
    have h := (convex_Ici (-(1 / 4) : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a => rTc γ k x n a b) (C := 0.1)
      (f' := fun z => if hz : -(1 / 4) ≤ z then Classical.choose (hpt k n z b hz hb hb1).1 else 0)
      (fun z hz => by
        have hz' : -(1 / 4) ≤ z := hz
        rw [dif_pos hz']
        exact (Classical.choose_spec (hpt k n z b hz' hb hb1).1).1.hasDerivWithinAt)
      (fun z hz => by
        have hz' : -(1 / 4) ≤ z := hz
        rw [dif_pos hz', Real.norm_eq_abs]
        exact (Classical.choose_spec (hpt k n z b hz' hb hb1).1).2) (Set.mem_Ici.2 ha') (Set.mem_Ici.2 ha)
    simpa [Real.norm_eq_abs] using h
  have lipb : ∀ (k : Fin 3) n a, -(1 / 4) ≤ a → ∀ b b', -(1 / 4) ≤ b → b ≤ 1 / 4 → -(1 / 4) ≤ b' → b' ≤ 1 / 4 →
      |rTc γ k x n a b - rTc γ k x n a b'| ≤ 0.1 * |b - b'| := by
    intro k n a ha b b' hb hb1 hb' hb1'
    have h := (convex_Icc (-(1 / 4) : ℝ) (1 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun b => rTc γ k x n a b) (C := 0.1)
      (f' := fun z => if hz : -(1 / 4) ≤ z ∧ z ≤ 1 / 4 then Classical.choose (hpt k n a z ha hz.1 hz.2).2.1
        else 0)
      (fun z hz => by
        have hz' : -(1 / 4) ≤ z ∧ z ≤ 1 / 4 := hz
        rw [dif_pos hz']
        exact (Classical.choose_spec (hpt k n a z ha hz.1 hz.2).2.1).1.hasDerivWithinAt)
      (fun z hz => by
        have hz' : -(1 / 4) ≤ z ∧ z ≤ 1 / 4 := hz
        rw [dif_pos hz', Real.norm_eq_abs]
        exact (Classical.choose_spec (hpt k n a z ha hz.1 hz.2).2.1).2) ⟨hb', hb1'⟩ ⟨hb, hb1⟩
    simpa [Real.norm_eq_abs] using h
  have lip2 : ∀ k : Fin 3, ∀ n a b a' b', InDom a b → InDom a' b' →
      |rTc γ k x n a b - rTc γ k x n a' b'| ≤ 0.1 * (|a - a'| + |b - b'|) := by
    intro k n a b a' b' h h'
    have e1 := lipa k n b h.2.1 h.2.2 a a' h.1 h'.1
    have e2 := lipb k n a' h'.1 b b' h.2.1 h.2.2 h'.2.1 h'.2.2
    have t := abs_sub_le (rTc γ k x n a b) (rTc γ k x n a' b) (rTc γ k x n a' b')
    linarith
  exact ⟨fun n a b h => (hpt 0 n a b h.1 h.2.1 h.2.2).2.2, fun n a b h => (hpt 1 n a b h.1 h.2.1 h.2.2).2.2,
    lip2 0, lip2 1⟩

/-- **Proposition S1.30, coupled fixed point, with the pole remainders of the fast block**: the remainders are the
concrete `rTc` (the higher-order parts of the step quartic read off the Feshbach ground energy), and their bounds
come from the cited Gaussian realization (`PoleRealization`). -/
theorem coupled_orbit_poles_R {γ ν : ℝ} (hγ : 5.227e-96 ≤ γ) (hγM : γ * (1 + 1e-24) ≤ 5.228e-96)
    (hν : 5.4e-53 ≤ ν) {N : ℕ} (hN : N = nstar γ) (hPR : PoleRealization γ)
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
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ ≤ 5.228e-96 := by nlinarith
  have hrW : ∀ x : Fac N, RemaindersW (rTc γ 0 x) (rTc γ 1 x) := fun x => remaindersW_rTc hγ0 hγM hPR x
  exact ⟨hrW, coupled_orbit_poles hγ hγ1 hν hN hrW hONB hχ hW hSQ hF hFP⟩

/-- on the factor window the clamp is the identity, so the pole remainder of a window sequence is the higher-order
part of the running quartic with exactly its factors -/
theorem rTc_window {γ : ℝ} {N : ℕ} {x : Fac N} (hx : x ∈ Sset N) (k : Fin 3) (n : ℕ) (a b : ℝ) :
    rTc γ k x n a b = rPole γ (dir k) (chartOf γ (ext x 0 n) (ext x 1 n) (ext x 2 n)) a b := by
  have hc : ∀ i, clampF (ext x i n) = ext x i n := fun i => by
    obtain ⟨h1, h2, -⟩ := hx ⟨min n N, by omega⟩ i
    unfold clampF CoupledOrbit.ext at *
    rw [min_eq_right h2, max_eq_right h1]
  unfold rTc
  rw [uq_eq, hc 0, hc 1, hc 2]

/-- `n_* ≥ 100` at a scale `γ ≤ 5.228·10⁻⁹⁶` -/
theorem nstar_ge {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 5.228e-96) : 100 ≤ nstar γ := by
  unfold nstar
  refine Nat.le_floor ?_
  rw [le_div_iff₀ (by positivity)]
  push_cast
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Proposition S1.30 (finite range, coupled), at the derived `γ₄`, `ν`, `N = n_*`**: there is a factor sequence
`x` in the window and a realization `Blk` of the block steps such that the pole orbit `μ` of `x` (with the concrete
pole remainders `rTc x`) obeys the pole flow with `μ_{S,N} = 0`, `μ_{τ,N} = 4ᴺ·3ν`, the bounds
`0 ≤ μ_{τ,n} ≤ 4ⁿ·3ν`, `−5γ₄ < μ_{S,n} ≤ 0`, uniqueness and sensitivity `≤ (1/4)·2⁻ᴺ` among the orbits of the
same factors, and drives a quartic flow whose factors are exactly `x`; `x` is the only such fixed point. -/
theorem pole_coupled (hPR : PoleRealization QEG.N.Principle.gammaQEG)
    (hONB : ∀ μτ μS, HermiteONB μτ μS) (hχ : ChiSq6) (hW : QEG.PaperVN.FastWick.StdWick)
    (hSQ : ∀ μτ μS (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)), b 0 = vacOne μτ μS → Rec b → SecondQuant b)
    (hF : ∀ (u : Fin 3 → ℝ) (μτ μS : ℝ) (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS)
      (hr : Rec b) (hμ : -(1 / 4) ≤ min μτ μS),
      QEG.PaperVN.FastResolvent.FeshbachFamily b hb0 hr (u 0) (u 1) (u 2) hμ (7.6e5 * QEG.N.Principle.gammaQEG))
    (hFP : ∀ (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ (m0S QEG.N.Principle.gammaQEG)))
      (hb0 : b 0 = vacOne m0τ (m0S QEG.N.Principle.gammaQEG)) (hr : Rec b),
      FeshbachFamilyP b hb0 hr (UP QEG.N.Principle.gammaQEG) (1e7 * QEG.N.Principle.gammaQEG)) :
    let γ := QEG.N.Principle.gammaQEG
    let ν := QEG.N.Principle.nuQEG
    let N := nstar γ
    ∃ (hrW : ∀ x : Fac N, RemaindersW (rTc γ 0 x) (rTc γ 1 x)) (hν : 5.4e-53 ≤ ν / 4) (hγ0 : 0 < γ)
      (hγ1 : γ ≤ 5.228e-96) (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ),
      (∀ n, ∀ v μτ μS, StepDom γ v μτ μS → StepRealization γ v (Blk n v μτ μS) μτ μS) ∧
      ∃ x ∈ Sset N,
        let μ := Pm γ (ν / 4) N (rTc γ 0) (rTc γ 1) hrW hν hγ0 hγ1 x
        (CellFlowR γ N (ext x 0) (ext x 1) (ext x 2) μ.1 μ.2 (fun n => rTc γ 0 x n (μ.1 n) (μ.2 n))
          (fun n => rTc γ 1 x n (μ.1 n) (μ.2 n)) ∧ μ.1 N = 4 ^ N * (3 * (ν / 4)) ∧ μ.2 N = 0) ∧
        (∀ n ≤ N, 0 ≤ μ.1 n ∧ μ.1 n ≤ 4 ^ n * (3 * (ν / 4)) ∧ -(5 * γ) < μ.2 n ∧ μ.2 n ≤ 0) ∧
        (∀ μτ' μS' : ℕ → ℝ,
          CellFlowR γ N (ext x 0) (ext x 1) (ext x 2) μτ' μS' (fun n => rTc γ 0 x n (μτ' n) (μS' n))
            (fun n => rTc γ 1 x n (μτ' n) (μS' n)) → μτ' N = 4 ^ N * (3 * (ν / 4)) →
          |μ.1 0 - μτ' 0| + |μ.2 0 - μS' 0| ≤ 1 / 4 * (1 / 2) ^ N ∧
            (μS' N = 0 → μτ' 0 = μ.1 0 ∧ μS' 0 = μ.2 0)) ∧
        (-1.1324035e-43 < μ.2 0 / ν ∧ μ.2 0 / ν < -1.1324025e-43 ∧
          1.5853635e-43 < 1 / 4 - μ.1 0 / (3 * ν) ∧ 1 / 4 - μ.1 0 / (3 * ν) < 1.5853645e-43) ∧
        (∀ μτ' μS' rτ' rS' : ℕ → ℝ, CellFlowR γ N (ext x 0) (ext x 1) (ext x 2) μτ' μS' rτ' rS' → μS' 0 = 0 →
          (∀ k < N, 0 ≤ μτ' k) → (∀ k < N, μτ' k ≤ 4 ^ k * (3 * ν)) →
          1.1324025e-43 * ν < (1 / 4 : ℝ) ^ N * μS' N ∧ (1 / 4 : ℝ) ^ N * μS' N < 1.1324035e-43 * ν) ∧
        (∀ (k : Fin 3) n a b, rTc γ k x n a b = rPole γ (dir k) (chartOf γ (ext x 0 n) (ext x 1 n) (ext x 2 n)) a b) ∧
        Qm γ N Blk μ = x ∧
        ∀ y ∈ Sset N, Qm γ N Blk (Pm γ (ν / 4) N (rTc γ 0) (rTc γ 1) hrW hν hγ0 hγ1 y) = y → y = x := by
  intro γ ν N
  obtain ⟨g1, -⟩ := QEG.PaperVN.WindowDigits.gamma_fine
  obtain ⟨-, hγM⟩ := stepData_scale
  obtain ⟨ν1, -⟩ := QEG.N.Gravity.CarrierInputs.nu_range
  have hν : (5.4e-53 : ℝ) ≤ ν / 4 := by simp only [ν]; unfold QEG.N.Principle.nuQEG; linarith
  have hγ : (5.227e-96 : ℝ) ≤ γ := by simp only [γ]; linarith
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ ≤ 5.228e-96 := by simp only [γ]; nlinarith
  obtain ⟨hrW, Blk, hBlk, hx⟩ := coupled_orbit_poles_R hγ hγM hν (N := N) rfl hPR hONB hχ hW hSQ hF hFP
  obtain ⟨x, hxS, hfix, huniq⟩ := hx
  refine ⟨hrW, hν, hγ0, hγ1, Blk, hBlk, x, hxS, ?_⟩
  intro μ
  have FW := factorWin_ext hxS
  obtain ⟨F, hτN, hSN⟩ := Pm_spec (hrW := hrW) (hν := hν) (hγ0 := hγ0) (hγ := hγ1) hxS
  have hN100 : 100 ≤ N := nstar_ge hγ0 hγ1
  refine ⟨⟨F, hτN, hSN⟩, finite_boundsR FW hν hγ0 hγ1 F hτN hSN, fun μτ' μS' F' hτ' => ⟨?_, fun hS' => ?_⟩,
    cell_digits_R FW hN100 F hτN hSN, fun μτ' μS' rτ' rS' F' h0 h1 h2 => free_shear_R FW hN100 F' h0 h1 h2,
    fun k n a b => rTc_window hxS k n a b, hfix, huniq⟩
  · exact finite_sensitivityR FW hγ0 hγ1 (hrW x) F F' (by rw [hτN, hτ']) hSN
  · obtain ⟨a, b⟩ := finite_uniqueR FW hγ0 hγ1 (hrW x) F F' (by rw [hτN, hτ']) (by rw [hSN, hS'])
    exact ⟨a.symm, b.symm⟩

/-- **Prop. S1.31 (resolution check on the exact block-map domain)**: along the pole orbit of the finite range at
the derived `γ₄`, `ν` (in particular the coupled orbit of `pole_coupled`), `μ_{τ,n} = 4ⁿμ_{τ,0} + O(4ⁿγ₄)`
(`|μ_{τ,n} − 4ⁿμ_{τ,0}| ≤ 46·4ⁿγ₄`), `|μ_{S,n}| < 5γ₄`, so the physical shear scale `|2μ_{S,n}|^{1/2}/ℓ_n` is at
most `√(10γ₄)·2⁻ⁿ/ℓ_UV`, and the physical trace pole with `ℓ_n = 2ⁿℓ_UV` satisfies
`|√(2μ_{τ,n})/ℓ_n − √(2μ_{τ,0})/ℓ_UV| ≤ 4·10⁻⁴³·√(2μ_{τ,0})/ℓ_UV` (trace target `3ν/4` of the volume weight
`c₂ = ρ_vac/8`). -/
theorem pole_resolution {fa fb fc : ℕ → ℝ} (FW : FactorWin fa fb fc) {N : ℕ} {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlowR QEG.N.Principle.gammaQEG N fa fb fc μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * (QEG.N.Principle.nuQEG / 4))) (hSN : μS N = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ n ≤ N, |μτ n - 4 ^ n * μτ 0| ≤ 4 ^ n * (46 * QEG.N.Principle.gammaQEG) ∧
      |μS n| < 5 * QEG.N.Principle.gammaQEG ∧
      Real.sqrt (|2 * μS n|) / (2 ^ n * ℓ) ≤ Real.sqrt (10 * QEG.N.Principle.gammaQEG) * (1 / 2) ^ n / ℓ ∧
      |Real.sqrt (2 * μτ n) / (2 ^ n * ℓ) - Real.sqrt (2 * μτ 0) / ℓ| ≤ 4e-43 * (Real.sqrt (2 * μτ 0) / ℓ) := by
  set γ := QEG.N.Principle.gammaQEG with hγdef
  set ν := QEG.N.Principle.nuQEG with hνdef
  obtain ⟨g1, g2⟩ := QEG.PaperVN.WindowDigits.gamma_fine
  obtain ⟨ν1, ν2⟩ : 2.1922e-52 ≤ ν ∧ ν ≤ 2.1923e-52 := QEG.N.Gravity.CarrierInputs.nu_range
  have hν : (5.4e-53 : ℝ) ≤ ν / 4 := by linarith
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ ≤ 5.228e-96 := by linarith
  have B := finite_boundsR_lo FW hν hγ0 hγ1 F hτN hSN
  obtain ⟨b0l, b0u, -, -⟩ := B 0 (Nat.zero_le _)
  rw [pow_zero, one_mul] at b0l b0u
  intro n hn
  obtain ⟨bl, bu, bS1, bS2⟩ := B n hn
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h4p : (0 : ℝ) < 4 ^ n := by positivity
  have h2p : (0 : ℝ) < 2 ^ n := by positivity
  have h22 : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left b0l h4p.le, mul_le_mul_of_nonneg_left b0u h4p.le]
  · rw [abs_lt]; constructor <;> linarith
  · -- the shear scale
    have hS : |2 * μS n| ≤ 10 * γ := by rw [abs_le]; constructor <;> linarith
    have hsq := Real.sqrt_le_sqrt hS
    have e : Real.sqrt (10 * γ) * (1 / 2 : ℝ) ^ n / ℓ = Real.sqrt (10 * γ) / (2 ^ n * ℓ) := by
      rw [one_div_pow]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  · -- the trace pole
    obtain ⟨A, hA⟩ : ∃ A, A = μτ n / 4 ^ n := ⟨_, rfl⟩
    have hA' : μτ n = 4 ^ n * A := by rw [hA]; field_simp
    have hAl : 3 * (ν / 4) - 4 / 3 * (17 * γ) ≤ A := by
      rw [hA, le_div_iff₀ h4p]
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 / 3 * (17 * γ))]
    have hAu : A ≤ 3 * (ν / 4) := by rw [hA, div_le_iff₀ h4p]; linarith
    set c := 3 * (ν / 4) - 4 / 3 * (17 * γ) with hc
    have hc0 : 0 < c := by rw [hc]; nlinarith
    have hsn : Real.sqrt (2 * μτ n) = 2 ^ n * Real.sqrt (2 * A) := by
      rw [hA', show 2 * (4 ^ n * A) = (2 ^ n) ^ 2 * (2 * A) by rw [← h22]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq h2p.le]
    have e1 : 2 ^ n * Real.sqrt (2 * A) / (2 ^ n * ℓ) = Real.sqrt (2 * A) / ℓ := by field_simp
    rw [hsn, e1, ← sub_div, abs_div, abs_of_pos hℓ,
      show 4e-43 * (Real.sqrt (2 * μτ 0) / ℓ) = (4e-43 * Real.sqrt (2 * μτ 0)) / ℓ by ring,
      div_le_div_iff_of_pos_right hℓ]
    -- `|√(2A) − √(2B)|(√(2A) + √(2B)) = 2|A − B|`
    set a := Real.sqrt (2 * A)
    set b := Real.sqrt (2 * μτ 0)
    have ha2 : a ^ 2 = 2 * A := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = 2 * μτ 0 := Real.sq_sqrt (by linarith)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hac : 2 * c ≤ a ^ 2 := by rw [ha2]; linarith
    have hbc : 2 * c ≤ b ^ 2 := by rw [hb2]; linarith
    have hdiff : |a ^ 2 - b ^ 2| ≤ 2 * (4 / 3 * (17 * γ)) := by
      rw [ha2, hb2, abs_le]; constructor <;> linarith
    have hlam : 4 / 3 * (17 * γ) ≤ 8e-43 * c := by rw [hc]; nlinarith
    -- `a, b ≥ √(2c)`
    set d := Real.sqrt (2 * c)
    have hd2 : d ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
    have hd0 : 0 < d := Real.sqrt_pos.2 (by linarith)
    have had : d ≤ a := Real.sqrt_le_sqrt (by linarith)
    have hbd : d ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hfac : |a - b| * (a + b) = |a ^ 2 - b ^ 2| := by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    have key : |a - b| * (2 * d) ≤ 4e-43 * b * (2 * d) := by
      have h1 : |a - b| * (2 * d) ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h2 : 2 * (4 / 3 * (17 * γ)) ≤ 8e-43 * d ^ 2 := by rw [hd2]; linarith
      have h3 : 8e-43 * d ^ 2 ≤ 4e-43 * b * (2 * d) := by
        have := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ 8e-43 * d)
        nlinarith
      linarith
    exact le_of_mul_le_mul_right key (by linarith)

set_option maxHeartbeats 2000000 in
/-- **Cor. S1.33 (concrete contraction margin and metrological reading of the gap)**: at the carrier point of
S1.30 (`cell_digits_R`: `μ_{S,0}/ν ∈ (−1.1324035, −1.1324025)·10⁻⁴³`, `1/4 − μ_{τ,0}/(3ν) ∈ (1.5853635, 1.5853645)·10⁻⁴³`)
and `κ_V = 1`, the one-step mass shifts of Thm S1.29 are `δμ_τ/μ_τ = γ₄(3Θ + 18v_τ)/μ_{τ,0} ∈ (4.75606, 4.75610)·10⁻⁴³`
and `δμ_S/ν = γ₄(Θ + 2v_S)/ν ∈ (8.493015, 8.493025)·10⁻⁴⁴`; the normalized Schur remainder at `N = 0` is at most
`B₀² ≤ 4.41·10⁻⁹¹` (`schur_window`, `window_margin`); and the least fast frequency is
`Δ₂/E_* = √(1 + μ_{S,0}) ∈ (1 − 1.25·10⁻⁹⁵, 1 − 1.15·10⁻⁹⁵)`, which with `E_* = 20.8194332709… GeV`
(`si_cell_representative`) is `20.82 GeV` to four digits. -/
theorem carrier_margin {μτ0 μS0 K : ℝ}
    (hS1 : -1.1324035e-43 < μS0 / QEG.N.Principle.nuQEG) (hS2 : μS0 / QEG.N.Principle.nuQEG < -1.1324025e-43)
    (hT1 : 1.5853635e-43 < 1 / 4 - μτ0 / (3 * QEG.N.Principle.nuQEG))
    (hT2 : 1 / 4 - μτ0 / (3 * QEG.N.Principle.nuQEG) < 1.5853645e-43) (hK0 : 0 ≤ K) (hK : K ≤ 9.0001) :
    let γ := QEG.N.Principle.gammaQEG
    let ν := QEG.N.Principle.nuQEG
    let vτ := QEG.N.Gravity.CanonicalStep.fastVar μτ0
    let vS := QEG.N.Gravity.CanonicalStep.fastVar μS0
    let Θ := 3 * vτ + 5 * vS
    (4.75606e-43 < γ * (3 * Θ + 18 * vτ) / μτ0 ∧ γ * (3 * Θ + 18 * vτ) / μτ0 < 4.75610e-43) ∧
      (8.493015e-44 < γ * (Θ + 2 * vS) / ν ∧ γ * (Θ + 2 * vS) / ν < 8.493025e-44) ∧
      QEG.PaperVN.WindowMargin.BNcar K γ 0 ^ 2 ≤ 4.41e-91 ∧
      (1 - 1.25e-95 < Real.sqrt (1 + μS0) ∧ Real.sqrt (1 + μS0) < 1 - 1.15e-95) ∧
      (20.8194 < Real.sqrt (1 + μS0) * 20.8194332709 ∧ Real.sqrt (1 + μS0) * 20.8194332710 < 20.8195) := by
  intro γ ν vτ vS Θ
  obtain ⟨ν1, ν2⟩ : 2.1922e-52 ≤ ν ∧ ν ≤ 2.1923e-52 := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨l1, l2⟩ := QEG.PaperVN.PoleCells.lambdaQEG_fine
  obtain ⟨z1, z2⟩ := QEG.PaperVN.PoleCells.fastVar_zero
  have hν0 : 0 < ν := by linarith
  have hγ : γ = ν * QEG.N.Principle.lambdaQEG := rfl
  -- the carrier masses
  have hS : -1.1324035e-43 * ν < μS0 ∧ μS0 < -1.1324025e-43 * ν := by
    rw [div_lt_iff₀ hν0] at hS2; rw [lt_div_iff₀ hν0] at hS1; exact ⟨hS1, hS2⟩
  set a := μτ0 / (3 * ν) with ha
  have hτ : μτ0 = 3 * ν * a := by rw [ha]; field_simp
  have ha1 : 1 / 4 - 1.5853645e-43 < a := by linarith
  have ha2 : a < 1 / 4 - 1.5853635e-43 := by linarith
  -- the variances at the carrier masses
  have hlτ := QEG.UnifN.fastVar_lip (x := μτ0) (y := 0) (by nlinarith) (by norm_num)
  have hlS := QEG.UnifN.fastVar_lip (x := μS0) (y := 0) (by nlinarith) (by norm_num)
  rw [sub_zero, abs_le] at hlτ hlS
  have hτ0 : 0 ≤ μτ0 := by rw [hτ]; nlinarith
  have hτ1 : μτ0 ≤ 1e-50 := by rw [hτ]; nlinarith
  have habsτ : |μτ0| ≤ 1e-50 := by rw [abs_le]; constructor <;> linarith
  have habsS : |μS0| ≤ 1e-90 := by rw [abs_le]; constructor <;> nlinarith
  have vt1 : 0.35616690 ≤ vτ := by simp only [vτ]; nlinarith [hlτ.1]
  have vt2 : vτ ≤ 0.35616693 := by simp only [vτ]; nlinarith [hlτ.2]
  have vs1 : 0.35616690 ≤ vS := by simp only [vS]; nlinarith [hlS.1]
  have vs2 : vS ≤ 0.35616693 := by simp only [vS]; nlinarith [hlS.2]
  set lam := QEG.N.Principle.lambdaQEG
  have hW0 : 0 ≤ 27 * vτ + 15 * vS := by linarith
  have hP1 : 2.38456239e-44 * (42 * 0.35616690) ≤ lam * (27 * vτ + 15 * vS) :=
    mul_le_mul l1 (by linarith) (by norm_num) (by linarith)
  have hP2 : lam * (27 * vτ + 15 * vS) ≤ 2.38456241e-44 * (42 * 0.35616693) :=
    mul_le_mul l2 (by linarith) hW0 (by norm_num)
  have hQ1 : 2.38456239e-44 * (10 * 0.35616690) ≤ lam * (3 * vτ + 7 * vS) :=
    mul_le_mul l1 (by linarith) (by norm_num) (by linarith)
  have hQ2 : lam * (3 * vτ + 7 * vS) ≤ 2.38456241e-44 * (10 * 0.35616693) :=
    mul_le_mul l2 (by linarith) (by linarith) (by norm_num)
  have ha0 : 0 < a := by linarith
  have e1 : γ * (3 * Θ + 18 * vτ) / μτ0 = lam * (27 * vτ + 15 * vS) / (3 * a) := by
    rw [hτ, hγ]; simp only [Θ]; field_simp; ring
  have e2 : γ * (Θ + 2 * vS) / ν = lam * (3 * vτ + 7 * vS) := by
    rw [hγ]; simp only [Θ]; field_simp; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e1, lt_div_iff₀ (by linarith)]; nlinarith
  · rw [e1, div_lt_iff₀ (by linarith)]; nlinarith
  · rw [e2]; linarith
  · rw [e2]; linarith
  · obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
    have hB := (QEG.PaperVN.WindowMargin.window_margin γ K g1 g2 hK0 hK).1
    have hγ0 : 0 ≤ γ := by linarith
    have hB0 : 0 ≤ QEG.PaperVN.WindowMargin.BNcar K γ 0 := by
      unfold QEG.PaperVN.WindowMargin.BNcar QEG.N.Gravity.Mixing.BN QEG.N.Gravity.Mixing.U2
      positivity
    nlinarith
  · have hx1 : 1 - 2.5e-95 ≤ 1 + μS0 := by nlinarith
    have hx2 : 1 + μS0 ≤ 1 - 2.3e-95 := by nlinarith
    constructor
    · rw [show (1 - 1.25e-95 : ℝ) = Real.sqrt ((1 - 1.25e-95) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    · rw [show (1 - 1.15e-95 : ℝ) = Real.sqrt ((1 - 1.15e-95) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
  · have hx1 : 1 - 2.5e-95 ≤ 1 + μS0 := by nlinarith
    have hx2 : 1 + μS0 ≤ 1 := by nlinarith
    have hs1 : 1 - 2.5e-95 ≤ Real.sqrt (1 + μS0) := by
      refine Real.le_sqrt_of_sq_le ?_; nlinarith
    have hs2 : Real.sqrt (1 + μS0) ≤ 1 := Real.sqrt_le_one.mpr hx2 |>.trans le_rfl
    constructor <;> nlinarith

end QEG.PaperVN.FastPoleCited
