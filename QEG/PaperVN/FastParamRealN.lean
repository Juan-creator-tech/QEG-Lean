module

public import QEG.PaperVN.FastParamChartN

/-!
# The family at real block parameters is the fast block of the step (Paper V, Supplement, Lemma S1.44, step
«Dependence on the block parameters», thirteenth part)

At a real point `x` of the block parameters, with masses `μ = (x₃, x₄)`, the mode amplitudes relative to the reference
masses are real, `κ_j = (a_j(μ₀)/a_j(μ))^{1/4}`, and rescale the reference amplitudes to the amplitudes of `μ`:
`σ_j(μ₀) κ_j = σ_j(μ)` (`sig_kap`). Hence the vertex of the family on the reference vacuum, read on standard
coordinates, is the vertex of the step on the vacuum of `μ` (`vertP_sc`), and two functions on the two vacua that
agree on standard coordinates have the same occupation coordinates in the canonical bases (`repr_transport`, from the
uniqueness of the Hermite basis, `bStd_eq`).
-/

@[expose] public section

namespace QEG.PaperVN.FastParamReal

open MeasureTheory Complex QEG.PaperVN.FastParam QEG.PaperVN.FastParamSet QEG.PaperVN.FastStd
  QEG.PaperVN.FastCell QEG.PaperVN.FastHermite QEG.PaperVN.FastMult QEG.PaperVN.FastComplex
  QEG.PaperVN.FastComplexS QEG.PaperVN.EtaRemainder QEG.Unification.Chain QEG.PaperVN.FastFeshbach

/-- the complex block parameters of a real point -/
def pR (x : Fin 5 → ℝ) : Fin 5 → ℂ := fun k => (x k : ℂ)

theorem modeVar_pos {μτ μS : ℝ} (h : ∀ j, 0 < fastS j + QEG.UnifN.fastM μτ μS j) (j : Fin 42) :
    0 < modeVar μτ μS j := by
  unfold modeVar QEG.UnifN.oscVar
  have : 0 < QEG.UnifN.fastFreq μτ μS j := Real.sqrt_pos.mpr (h j)
  exact_mod_cast Real.toNNReal_pos.mpr (by positivity)

theorem aC_real (x : Fin 5 → ℝ) (j : Fin 42) :
    aC (pR x) j = ((fastS j + QEG.UnifN.fastM (x 3) (x 4) j : ℝ) : ℂ) := by
  unfold aC pR QEG.UnifN.fastM; split_ifs <;> push_cast <;> rfl

/-- **The amplitudes at a real point are real.** -/
theorem kapP_real {m0τ' m0S' : ℝ} (x : Fin 5 → ℝ) (j : Fin 42)
    (h0 : 0 < a0 m0τ' m0S' j) (ha : 0 < fastS j + QEG.UnifN.fastM (x 3) (x 4) j) :
    kapP m0τ' m0S' (pR x) j = ((Real.exp (-(Real.log (fastS j + QEG.UnifN.fastM (x 3) (x 4) j) -
      Real.log (a0 m0τ' m0S' j)) / 4) : ℝ) : ℂ) := by
  unfold kapP
  rw [aC_real, ofReal_exp, ← ofReal_log ha.le, ← ofReal_log h0.le]
  push_cast; ring_nf

/-- **The amplitudes rescale the reference vacuum to the vacuum of `μ`.** -/
theorem sig_kap {m0τ' m0S' μτ μS : ℝ} (j : Fin 42) (h0 : 0 < a0 m0τ' m0S' j)
    (ha : 0 < fastS j + QEG.UnifN.fastM μτ μS j) :
    sig m0τ' m0S' j * Real.exp (-(Real.log (fastS j + QEG.UnifN.fastM μτ μS j) -
      Real.log (a0 m0τ' m0S' j)) / 4) = sig μτ μS j := by
  set a := fastS j + QEG.UnifN.fastM μτ μS j
  set b := a0 m0τ' m0S' j
  have hb : b = fastS j + QEG.UnifN.fastM m0τ' m0S' j := rfl
  have hsig : ∀ (c d : ℝ) (hc : 0 < fastS j + QEG.UnifN.fastM c d j), sig c d j =
      Real.exp (-(Real.log 2) / 2 - Real.log (fastS j + QEG.UnifN.fastM c d j) / 4) := by
    intro c d hc
    unfold sig modeVar QEG.UnifN.oscVar QEG.UnifN.fastFreq
    have hs : 0 < Real.sqrt (fastS j + QEG.UnifN.fastM c d j) := Real.sqrt_pos.mpr hc
    rw [Real.coe_toNNReal _ (by positivity)]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.exp_log (by positivity : (0 : ℝ) < 1 / (2 * _)),
      ← Real.exp_mul]
    congr 1
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hc]
    ring
  rw [hsig μτ μS ha, hsig m0τ' m0S' (by rw [← hb]; exact h0), ← Real.exp_add, ← hb]
  congr 1; ring

/-- **The vertex of the family at a real point, on standard coordinates, is the vertex of the step.** -/
theorem vertP_sc {m0τ' m0S' : ℝ} (x : Fin 5 → ℝ) (h0 : ∀ j, 0 < a0 m0τ' m0S' j)
    (ha : ∀ j, 0 < fastS j + QEG.UnifN.fastM (x 3) (x 4) j) (z : Fin 6 → ℂ) (g : Fin 42 → ℝ) :
    vertP m0τ' m0S' (pR x) z (sc m0τ' m0S' g) =
      vertC (QEG.N.Gravity.QuarticBeta.Lam (x 0) (x 1) (x 2)) (QEG.PaperVN.FastFeshbach.wz z) (sc (x 3) (x 4) g) := by
  unfold vertP
  rw [QEG.PaperVN.FastParamVac.vertS_sc]
  have hre : (fun j => (kapP m0τ' m0S' (pR x) j).re * sig m0τ' m0S' j) = fun j => sig (x 3) (x 4) j := by
    funext j; rw [kapP_real x j (h0 j) (ha j), ofReal_re, mul_comm]; exact sig_kap j (h0 j) (ha j)
  have him : (fun j => (kapP m0τ' m0S' (pR x) j).im * sig m0τ' m0S' j) = fun _ => 0 := by
    funext j; rw [kapP_real x j (h0 j) (ha j), ofReal_im, zero_mul]
  rw [hre, him]
  unfold vertS vertC xiS
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 : amp (fun _ : Fin 42 => (0 : ℝ)) g = 0 := by funext j; simp [amp]
  have e2 : amp (fun j => sig (x 3) (x 4) j) g = sc (x 3) (x 4) g := by funext j; simp [amp, sc]
  have e3 : fastEmb (0 : Fin 42 → ℝ) c = 0 := by funext i; simp [fastEmb]
  have e4 : ∀ k : Fin 3, (uP (pR x) k).re = ![x 0, x 1, x 2] k ∧ (uP (pR x) k).im = 0 := by
    intro k; fin_cases k <;> simp [uP, pR]
  have hL : QEG.N.Gravity.QuarticBeta.Lam 0 0 0 = fun _ _ _ _ => 0 := by
    funext a b c d; simp [QEG.N.Gravity.QuarticBeta.Lam]
  simp only [e1, e2, e3, (e4 0).1, (e4 1).1, (e4 2).1, (e4 0).2, (e4 1).2, (e4 2).2, hL]
  simp [T4c, cpx]

/-- an almost-everywhere statement on a free vacuum, read on standard coordinates -/
theorem ae_sc {μτ μS : ℝ} {P : ((Fin 42 → ℝ)) → Prop} (h : ∀ᵐ z ∂vac μτ μS, P z) :
    ∀ᵐ g ∂stdVac, P (sc μτ μS g) :=
  (mpSc μτ μS).quasiMeasurePreserving.ae h

/-- **Occupation coordinates do not depend on the vacuum**: functions on the vacua of `μ₀` and of `μ` that agree on
standard coordinates have the same coordinates in the canonical bases. -/
theorem repr_transport {μτ₀ μS₀ μτ μS : ℝ} (hσ₀ : ∀ j, 0 < modeVar μτ₀ μS₀ j) (hσ : ∀ j, 0 < modeVar μτ μS j)
    {b₀ : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ₀ μS₀)} (hb0₀ : b₀ 0 = vacOne μτ₀ μS₀) (hr₀ : Rec b₀)
    {b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)} (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
    (f₀ : L2vac μτ₀ μS₀) (f : L2vac μτ μS)
    (h : ∀ᵐ g ∂stdVac, (f₀ : (Fin 42 → ℝ) → ℂ) (sc μτ₀ μS₀ g) = (f : (Fin 42 → ℝ) → ℂ) (sc μτ μS g)) :
    b₀.repr f₀ = b.repr f := by
  rw [← bStd_repr hσ₀ b₀ f₀, ← bStd_repr hσ b f, bStd_eq hσ₀ hσ hb0₀ hr₀ hb0 hr]
  congr 1
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [Ustd_ae hσ₀ f₀, Ustd_ae hσ f, h] with g h1 h2 h3
  rw [h1, h2]; exact h3

/-- the same for functions given pointwise -/
theorem repr_transport_fun {μτ₀ μS₀ μτ μS : ℝ} (hσ₀ : ∀ j, 0 < modeVar μτ₀ μS₀ j)
    (hσ : ∀ j, 0 < modeVar μτ μS j)
    {b₀ : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ₀ μS₀)} (hb0₀ : b₀ 0 = vacOne μτ₀ μS₀) (hr₀ : Rec b₀)
    {b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)} (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
    {F₀ F : (Fin 42 → ℝ) → ℂ} (h₀ : MemLp F₀ 2 (vac μτ₀ μS₀)) (h₁ : MemLp F 2 (vac μτ μS))
    (h : ∀ g, F₀ (sc μτ₀ μS₀ g) = F (sc μτ μS g)) :
    b₀.repr (h₀.toLp F₀) = b.repr (h₁.toLp F) := by
  refine repr_transport hσ₀ hσ hb0₀ hr₀ hb0 hr _ _ ?_
  filter_upwards [ae_sc h₀.coeFn_toLp, ae_sc h₁.coeFn_toLp] with g h1 h2
  rw [h1, h2]; exact h g

section Identities

open QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastStep QEG.PaperVN.FastVariational
  QEG.PaperVN.FastComplexRE QEG.PaperVN.FastComplexFreq QEG.PaperVN.FastRE

variable {m0τ' m0S' : ℝ} {x : Fin 5 → ℝ}
  (b₀ : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ' m0S')) (hb0₀ : b₀ 0 = vacOne m0τ' m0S') (hr₀ : Rec b₀)
  (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac (x 3) (x 4))) (hb0 : b 0 = vacOne (x 3) (x 4)) (hr : Rec b)
  (h0 : ∀ j, 0 < a0 m0τ' m0S' j) (ha : ∀ j, 0 < fastS j + QEG.UnifN.fastM (x 3) (x 4) j)

include h0 ha in
theorem hσ₀ : ∀ j, 0 < modeVar m0τ' m0S' j := modeVar_pos h0

include ha in
theorem hσx : ∀ j, 0 < modeVar (x 3) (x 4) j := modeVar_pos ha

include hb0₀ hr₀ hb0 hr h0 ha in
/-- `ψ` of the family at a real point is `ψ` of the step. -/
theorem psiP_real (z : Fin 6 → ℂ) :
    psiP b₀ hb0₀ hr₀ (pR x) z = psi b hb0 hr (x 0) (x 1) (x 2) z := by
  unfold psiP psi
  exact repr_transport_fun (modeVar_pos h0) (modeVar_pos ha) hb0₀ hr₀ hb0 hr _ _
    (fun g => by simp only [vertP_sc x h0 ha z g])

include hb0₀ hr₀ hb0 hr h0 ha in
theorem VlP_repr (z : Fin 6 → ℂ) :
    b₀.repr (VlP b₀ hb0₀ hr₀ (pR x) z) = b.repr (Vl b hb0 hr (x 0) (x 1) (x 2) z) := by
  unfold VlP Vl
  exact repr_transport_fun (modeVar_pos h0) (modeVar_pos ha) hb0₀ hr₀ hb0 hr _ _
    (fun g => vertP_sc x h0 ha z g)

include hb0₀ hr₀ hb0 hr h0 ha in
/-- `⟨0|V|0⟩` of the family at a real point is that of the step. -/
theorem v0P_real (z : Fin 6 → ℂ) :
    v0P b₀ hb0₀ hr₀ (pR x) z = v0 b hb0 hr (x 0) (x 1) (x 2) z := by
  unfold v0P v0
  rw [← hb0₀, ← hb0, ← b₀.repr_apply_apply, ← b.repr_apply_apply, VlP_repr b₀ hb0₀ hr₀ b hb0 hr h0 ha]

include hb0₀ hr₀ hb0 hr h0 ha in
/-- `φ` of the family at a real point is `φ` of the step. -/
theorem phiP_real (z : Fin 6 → ℂ) :
    phiP b₀ hb0₀ hr₀ (pR x) z = phi b hb0 hr (x 0) (x 1) (x 2) z := by
  unfold phiP phi
  rw [map_sub, map_sub, map_smul, map_smul, VlP_repr b₀ hb0₀ hr₀ b hb0 hr h0 ha,
    v0P_real b₀ hb0₀ hr₀ b hb0 hr h0 ha, ← hb0₀, ← hb0, HilbertBasis.repr_self, HilbertBasis.repr_self]

include ha in
/-- the frequencies at a real point are the frequencies of the step -/
theorem omgP_real (j : Fin 42) : omgP (pR x) j = ((QEG.UnifN.fastFreq (x 3) (x 4) j : ℝ) : ℂ) := by
  unfold omgP QEG.UnifN.fastFreq
  rw [aC_real, omegaC_ofReal (ha j)]

include ha in
/-- **The free reduced resolvent of the family at a real point is `R₀` of the step.** -/
theorem REP_real (hμ : -(1 / 4) ≤ min (x 3) (x 4)) :
    REP (pR x) 0 = R0 (QEG.UnifN.fastFreq (x 3) (x 4)) (sqrt_pos_of_mass hμ) (freq_min (x 3) (x 4)) := by
  have hg : (0.86 : ℝ) ≤ Real.sqrt (1 + min (x 3) (x 4)) := QEG.UnifN.flow_gap hμ
  have hω : ∀ j, (0.86 : ℝ) ≤ (omgP (pR x) j).re := by
    intro j; rw [omgP_real ha, ofReal_re]; exact hg.trans (freq_min (x 3) (x 4) j)
  have h00 : ‖(0 : ℂ)‖ < 0.86 := by norm_num
  rw [QEG.PaperVN.FastParamRem.REP_eq hω h00]
  ext y k
  rw [REc_apply, R0_apply]
  congr 1
  unfold reC r0d levelC level
  split_ifs
  · simp
  · simp only [omgP_real ha, sub_zero]; push_cast; rfl

include hb0₀ hr₀ hb0 hr h0 ha in
/-- **The free second Feshbach term of the family at a real point is that of the step.** -/
theorem S2P_real (hμ : -(1 / 4) ≤ min (x 3) (x 4)) (z : Fin 6 → ℂ) :
    S2P b₀ hb0₀ hr₀ (pR x) z = S2C b hb0 hr (x 0) (x 1) (x 2) hμ z := by
  unfold S2P S2C
  rw [psiP_real b₀ hb0₀ hr₀ b hb0 hr h0 ha, phiP_real b₀ hb0₀ hr₀ b hb0 hr h0 ha, REP_real ha hμ]

/-- an integral over a free vacuum, on standard coordinates -/
theorem integral_vac {μτ μS : ℝ} {H : (Fin 42 → ℝ) → ℝ} (hH : AEStronglyMeasurable H (vac μτ μS)) :
    ∫ z, H z ∂vac μτ μS = ∫ g, H (sc μτ μS g) ∂stdVac := by
  rw [vac_eq_map] at hH ⊢
  exact integral_map (sc_measurable μτ μS).aemeasurable hH

include hb0₀ hr₀ hb0 hr h0 ha in
/-- the same Fock vector on the two vacua, on standard coordinates -/
theorem symm_transport (y : Fock) :
    ∀ᵐ g ∂stdVac, (b₀.repr.symm y : (Fin 42 → ℝ) → ℂ) (sc m0τ' m0S' g) =
      (b.repr.symm y : (Fin 42 → ℝ) → ℂ) (sc (x 3) (x 4) g) := by
  have hσ0 := modeVar_pos h0
  have hσ1 := modeVar_pos ha
  have e : Ustd hσ0 (b₀.repr.symm y) = Ustd hσ1 (b.repr.symm y) := by
    apply (bStd hσ1 b).repr.injective
    rw [bStd_repr, ← bStd_eq hσ0 hσ1 hb0₀ hr₀ hb0 hr, bStd_repr]
    simp
  filter_upwards [Ustd_ae hσ0 (b₀.repr.symm y), Ustd_ae hσ1 (b.repr.symm y)] with g h1 h2
  rw [← h1, ← h2, e]

include hb0₀ hr₀ hb0 hr h0 ha in
/-- **The variational form of the family at a real point is the form of the step.** -/
theorem EformP_real (X : Fin 6 → ℝ) (y : Fock) :
    EformP b₀ x X y = Eform b (x 0) (x 1) (x 2) X y := by
  unfold EformP Eform
  congr 1
  have hm1 : AEStronglyMeasurable (fun g => (vertP m0τ' m0S' (fun k => (x k : ℂ)) (cpx X) g).re *
      ‖(b₀.repr.symm y : (Fin 42 → ℝ) → ℂ) g‖ ^ 2) (vac m0τ' m0S') :=
    ((Complex.measurable_re.comp (QEG.PaperVN.FastComplexVac.vertS_measurable _ _ _ _)).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hm2 : AEStronglyMeasurable (fun g => (vertC (QEG.N.Gravity.QuarticBeta.Lam (x 0) (x 1) (x 2))
      (cpx ((1 / Real.sqrt 8) • X)) g).re * ‖(b.repr.symm y : (Fin 42 → ℝ) → ℂ) g‖ ^ 2) (vac (x 3) (x 4)) :=
    ((memLp_vertC b hb0 hr _ _).aestronglyMeasurable.re).mul ((Lp.aestronglyMeasurable _).norm.pow 2)
  rw [integral_vac hm1, integral_vac hm2]
  refine integral_congr_ae ?_
  filter_upwards [symm_transport b₀ hb0₀ hr₀ b hb0 hr h0 ha y] with g hg
  have hv := vertP_sc x h0 ha (cpx X) g
  have hw : QEG.PaperVN.FastFeshbach.wz (cpx X) = cpx ((1 / Real.sqrt 8) • X) := by
    unfold QEG.PaperVN.FastFeshbach.wz; exact QEG.PaperVN.FastTerm.real_smul _ _
  rw [hw] at hv
  rw [show (fun k => (x k : ℂ)) = pR x from rfl, hv, hg]

include hb0₀ hr₀ hb0 hr h0 ha in
/-- **The variational ground energy of the family at a real point is that of the step.** -/
theorem EgsP_real (X : Fin 6 → ℝ) : EgsP b₀ x X = Egs b (x 0) (x 1) (x 2) X := by
  unfold EgsP Egs
  simp only [EformP_real b₀ hb0₀ hr₀ b hb0 hr h0 ha]

end Identities

end QEG.PaperVN.FastParamReal
