module

public import QEG.Unification.Chain.WeylFour
public import QEG.Unification.Chain.Signature

/-!
# Theorem 5.1: one closure for both fields

**Starting points**: `refine_sq` (`Selection`), `joint_form` (`JointForm`), `exists_sheet` and `sheet_open` (`Signature`), and the curvature
identities of `Curvature`.

`einstein_maxwell`: there are one sign `s` and three constants `c ≠ 0`, `z`, `θ` of the carrier such that on every metric field `G` of its signature
and every phase connection `a`

`𝓛(G, a) √|G| = (c R[G] + z f_{μν} f^{μν}) √|G| + θ ε^{μνρσ} f_{μν} f_{ρσ}`,

and the joint action is the integral of this density. There is no cosmological term, no curvature-squared term and no mixed term.
`phase_read`: if the response distinguishes two phase connections at fixed metric in the bulk, `z ≠ 0`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperII Filter Topology

variable {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "X" => (Fin 4 → ℝ)

/-- `f_{μν} f^{μν}` on the metric `G`. -/
noncomputable def fSq (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) : ℝ :=
  ∑ μ, ∑ ν, ∑ α, ∑ β, (G x)⁻¹ μ α * (G x)⁻¹ ν β * (curv a μ ν x * curv a α β x)

/-- `ε^{μνρσ} f_{μν} f_{ρσ}`. -/
noncomputable def fDual (a : Fin 4 → X → ℝ) (x : X) : ℝ :=
  ∑ μ, ∑ ν, ∑ α, ∑ β, QEG.Unification.Grading.eps μ ν α β * (curv a μ ν x * curv a α β x)

/-- **A metric field of the carrier's signature.** -/
structure SheetField (s : ℝ) (G : X → M4) : Prop where
  smooth : ∀ i j, ContDiff ℝ 2 fun x => G x i j
  sheet : ∀ x, OnSheet s (G x)

theorem Con_ff_jpt {N : ℕ} (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) : Con (G x)⁻¹ (ff (jF (jpt N G a x).jets)) = fSq G a x := rfl
theorem Eps_ff_jpt {N : ℕ} (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) : Eps (ff (jF (jpt N G a x).jets)) = fDual a x := rfl

theorem curv_zero (μ ν : Fin 4) (x : X) : curv (0 : Fin 4 → X → ℝ) μ ν x = 0 := by
  show fderiv ℝ (fun _ => (0 : ℝ)) x _ - fderiv ℝ (fun _ => (0 : ℝ)) x _ = 0
  simp

theorem fSq_zero (G : X → M4) (x : X) : fSq G 0 x = 0 := by simp [fSq, curv_zero]
theorem fDual_zero (x : X) : fDual 0 x = 0 := by simp [fDual, curv_zero]

/-- the joint action over the density with the volume factor -/
theorem jointAction_congr {N : ℕ} {𝓛 : JPt N → ℝ} {G : X → M4} {a : Fin 4 → X → ℝ} {d : X → ℝ}
    (h : ∀ x, 𝓛 (jpt N G a x) * Real.sqrt |(G x).det| = d x) : jointAction 𝓛 G a = ∫ x, d x :=
  integral_congr_ae (Eventually.of_forall h)

/-- **Theorem 5.1, the joint density of the carrier.** -/
theorem einstein_maxwell {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (R : HistoryRealization hODE M n) (e : Idx n ≃ Fin 4)
    (J : JointCarrier 𝒲 R.toFlatRealization e) (hSF : PaperI.Cited.SchurFrobenius) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (W n)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ OnSheet s (flatG R.toFlatRealization e) ∧ ∃ c z θ : ℝ, c ≠ 0 ∧
      ∀ G a, SheetField s G →
        (∀ x, J.𝓛 (jpt J.N G a x) * Real.sqrt |(G x).det| =
          (c * QEG.Connection.scalar G x + z * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x) ∧
        jointAction J.𝓛 G a = ∫ x, ((c * QEG.Connection.scalar G x + z * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x) := by
  obtain ⟨s, hs, hflat⟩ := exists_sheet R hSF hFFT hU e
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hreg : ContDiffAt ℝ 2 (fun j => J.𝓛 ⟨s • eta, 0, 0, j⟩) 0 := J.regular h𝒲 hFFT hU (by
    rw [det_smul, eta_det, Fintype.card_fin]; rcases hs with h | h <;> rw [h] <;> norm_num)
  obtain ⟨c, z, θ, hform⟩ := joint_form (J.single h𝒲) hs2 hreg (J.refine_sq h𝒲 hFFT hU) weyl_rank_four
  have hden : ∀ G a, SheetField s G → ∀ x, J.𝓛 (jpt J.N G a x) * Real.sqrt |(G x).det| =
      (c * QEG.Connection.scalar G x + z * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x := by
    intro G a hG x
    have hd : ∀ y, (G y).det ≠ 0 := fun y => (hG.sheet y).det_ne hs2
    have hsy : ∀ y, (G y)ᵀ = G y := fun y => (hG.sheet y).symm
    have h1 := hform (jpt J.N G a x) (hG.sheet x) (jF_antisymm G a x) (lowR_algCurv hG.smooth hsy hd x)
    have hr : Real.sqrt |(G x).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (hd x))).ne'
    have h2 : J.𝓛 (jpt J.N G a x) = c * QEG.Connection.scalar G x + z * fSq G a x + θ * ((Real.sqrt |(G x).det|)⁻¹ * fDual a x) := by
      rw [h1, ← Con_lowR G x (hsy x) (hd x)]; rfl
    rw [h2]; field_simp
  refine ⟨s, hs, hflat, c, z, θ, ?_, fun G a hG => ⟨hden G a hG, jointAction_congr (hden G a hG)⟩⟩
  -- the coefficient of the curvature is not zero
  rintro rfl
  obtain ⟨H, h1, h2, h3, h4⟩ := J.exists_field h𝒲 hU
  apply h4
  have hc : Continuous fun p : ℝ × X => flatG R.toFlatRealization e + p.1 • H p.2 := by
    refine continuous_const.add (continuous_fst.smul ?_)
    exact (continuous_pi fun i => continuous_pi fun j => (h1 i j).continuous).comp continuous_snd
  have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, OnSheet s (flatG R.toFlatRealization e + t • H x) := by
    have h5 : ∀ x ∈ tsupport H, ∀ᶠ p : ℝ × X in 𝓝 (0, x), OnSheet s (flatG R.toFlatRealization e + p.1 • H p.2) := by
      intro x _
      have h6 : Tendsto (fun p : ℝ × X => flatG R.toFlatRealization e + p.1 • H p.2) (𝓝 (0, x)) (𝓝 (flatG R.toFlatRealization e)) := by
        have := hc.tendsto ((0 : ℝ), x)
        simpa using this
      filter_upwards [h6.eventually (sheet_open hs2 hflat)] with p hp
      exact hp (by rw [transpose_add, transpose_smul, h3, hflat.symm])
    filter_upwards [h2.isCompact.eventually_forall_of_forall_eventually (P := fun t x => OnSheet s (flatG R.toFlatRealization e + t • H x)) h5] with t ht x
    by_cases hx : x ∈ tsupport H
    · exact ht x hx
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero]; exact hflat
  have hz : (fun t : ℝ => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + t • H x) 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hopen] with t ht
    have hG : SheetField s fun x => flatG R.toFlatRealization e + t • H x :=
      ⟨fun i j => contDiff_const.add (contDiff_const.mul (contDiff_infty.1 (h1 i j) 2)), ht⟩
    rw [jointAction_congr (hden _ 0 hG)]
    simp [fSq_zero, fDual_zero]
  unfold secVar
  have h7 : deriv (fun t : ℝ => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + t • H x) 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hz.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq]; simp
  rw [h7.deriv_eq]; simp

end QEG.Unification.Chain
