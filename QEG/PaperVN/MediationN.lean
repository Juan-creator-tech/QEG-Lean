module

public import Mathlib
public import QEG.PaperI.Reciprocity

/-!
# Regional mediation of the infinitesimal QEG response (Paper V, Corollary 14.12)

The infinitesimal response of a finite-range Hamiltonian at a site is a sum of contributions of the terms that meet
the site; each term depends only on the data on its support, and every support meeting the site lies within the
interaction range `R` of it. Hence (`finite_range_mediation`): if two configurations agree on the ball of radius `R`
around the site (the collar of the text), their responses at the site agree. This is regional mediation in the sense
of a previous manuscript of the author (Paper I, Definition 4.11, `QEG.PaperI.Reciprocity.RegionalMediation`); its
Theorem 4.12 (`mediation_germ_local`, `mediation_finite_order`, Paper I row 2017, F) then gives germ locality and the
locally finite-order continuum representative.
-/

@[expose] public section

namespace QEG.PaperVN.Mediation

variable {V D R' : Type*} [AddCommMonoid R']

/-- **Regional mediation of a finite-range response.** Let `T` be a finite family of term supports, `φ X G` the
contribution of the term on `X`, depending only on `G` on `X`, and suppose every support meeting `v` lies in the
set `B` (the collar around `v`). Two configurations agreeing on `B` have the same response at `v`. -/
theorem finite_range_mediation (T : Finset (Set V)) (φ : Set V → (V → D) → R') (v : V) (B : Set V)
    (hloc : ∀ X ∈ T, ∀ G G' : V → D, (∀ y ∈ X, G y = G' y) → φ X G = φ X G')
    (hrange : ∀ X ∈ T, v ∈ X → X ⊆ B) [DecidablePred (fun X : Set V => v ∈ X)] {G G' : V → D}
    (hGG' : ∀ y ∈ B, G y = G' y) :
    ∑ X ∈ T.filter (fun X => v ∈ X), φ X G = ∑ X ∈ T.filter (fun X => v ∈ X), φ X G' := by
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Finset.mem_filter] at hX
  exact hloc X hX.1 G G' fun y hy => hGG' y (hrange X hX.1 hX.2 hy)

/-- **Bridge to regional mediation on a continuum chart** (Cor 14.12, Paper I Def. 4.11): if the response at
resolution `ℓ` depends only on the carrier in the ball of radius `R ℓ` around the point (the collar is the uniform term
diameter in units of the resolution, `finite_range_mediation`), and the continuum response is the limit of the
resolved responses as `ℓ → 0⁺`, then the continuum response is regionally mediated. -/
theorem mediation_of_scaling_limit {X M N : Type*} [MetricSpace X] [TopologicalSpace N] [T2Space N]
    (𝓡ℓ : ℝ → (X → M) → X → N) (𝓡 : (X → M) → X → N) {R : ℝ} (hR : 0 < R)
    (hloc : ∀ ℓ > 0, ∀ x G G', (∀ y ∈ Metric.ball x (R * ℓ), G y = G' y) → 𝓡ℓ ℓ G x = 𝓡ℓ ℓ G' x)
    (hlim : ∀ G x, Filter.Tendsto (fun ℓ => 𝓡ℓ ℓ G x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (𝓡 G x))) :
    QEG.PaperI.RegionalMediation 𝓡 := by
  intro U hU x hx G G' hGG'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hev : ∀ᶠ ℓ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 𝓡ℓ ℓ G x = 𝓡ℓ ℓ G' x := by
    have hpos : Set.Ioo (0 : ℝ) (ε / R) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (div_pos hε hR)
    filter_upwards [hpos] with ℓ hℓ
    refine hloc ℓ hℓ.1 x G G' fun y hy => hGG' y (hball ?_)
    have h1 : R * ℓ < ε := by
      have := hℓ.2; rw [lt_div_iff₀ hR] at this; linarith
    exact Metric.ball_subset_ball h1.le hy
  exact tendsto_nhds_unique ((hlim G x).congr' hev) (hlim G' x)

/-- **Germ locality of the continuum response** (Cor 14.12 with Paper I Thm 4.12, first half). -/
theorem germ_local_of_scaling_limit {X M N : Type*} [MetricSpace X] [TopologicalSpace N] [T2Space N]
    (𝓡ℓ : ℝ → (X → M) → X → N) (𝓡 : (X → M) → X → N) {R : ℝ} (hR : 0 < R)
    (hloc : ∀ ℓ > 0, ∀ x G G', (∀ y ∈ Metric.ball x (R * ℓ), G y = G' y) → 𝓡ℓ ℓ G x = 𝓡ℓ ℓ G' x)
    (hlim : ∀ G x, Filter.Tendsto (fun ℓ => 𝓡ℓ ℓ G x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (𝓡 G x))) :
    QEG.PaperI.GermLocal 𝓡 :=
  QEG.PaperI.mediation_germ_local (mediation_of_scaling_limit 𝓡ℓ 𝓡 hR hloc hlim)

end QEG.PaperVN.Mediation
