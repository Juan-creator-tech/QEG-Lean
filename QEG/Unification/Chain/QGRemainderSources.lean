module

public import QEG.Unification.Chain.QGRemainderMass
public import QEG.Unification.Chain.QGPoleExistW

/-!
# The remainders of the cell flow from their sources, with the slope derived (Paper V, route B)

`FastPointData γ r D` collects, at one point of the flow domain and for one of the two masses, the realization of the
dressed and free fast vacua (exactly the inputs of `remainder_dressed` and `mass_lip_point`), the higher-order part
`γ r = E₂ − ⟨Ω₀,BΩ₀⟩` and its mass derivative `γ D = ∂_μE₂ − 2⟨Ω₀μ,BΩ₀⟩`. From it:
`|r| ≤ 3.1·10⁻⁹⁰` (`FastPointData.size`, by `remainder_dressed`) and `|D| ≤ 1/10` (`FastPointData.slope`, by
`mass_lip_point`).

`LineSources γ F I`: along one mass (the other held fixed) the higher-order part `F` has the mass derivative `D`
(analytic perturbation theory of the isolated ground energy and of the Gaussian vacuum, Kato, cited) and point data
at every point. With the mean value theorem on the convex flow domain, `remaindersW_of_sources` gives `RemaindersW`
(size `3.1·10⁻⁹⁰`, Lipschitz `1/10`): no estimate enters as a premise.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix RealInnerProductSpace QEG.PaperV.FastSector QEG.PaperV.GroundPerturbation
open QEG.PaperV.Partials QEG.PaperV.FastRealization

/-! ## The mass operators: convexity and parity of their squares -/

theorem massT_convex : ConvexOn ℝ Set.univ massT := by
  have h : massT = fun y => (1 / 2 : ℝ) • ∑ c ∈ Finset.univ, (coordL c 0 y) ^ 2 := by
    funext y; simp [massT, coordL]
  rw [h]
  exact (convexOn_finsum _ _ fun c => convexOn_sq_linear _).smul (by norm_num)

theorem massS_convex : ConvexOn ℝ Set.univ massS := by
  have h : massS = fun y => (1 / 2 : ℝ) • ∑ c ∈ Finset.univ,
      ∑ i ∈ Finset.univ.erase (0 : Fin 6), (coordL c i y) ^ 2 := by
    funext y; simp [massS, coordL]
  rw [h]
  exact (convexOn_finsum _ _ fun c => convexOn_finsum _ _ fun i => convexOn_sq_linear _).smul (by norm_num)

theorem massT_nonneg (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ massT y := by
  unfold massT; have : 0 ≤ ∑ c, y c 0 ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _; positivity

theorem massS_nonneg (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ massS y := by
  unfold massS
  have : 0 ≤ ∑ c, ∑ i ∈ Finset.univ.erase (0 : Fin 6), y c i ^ 2 :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  positivity

theorem massT_even (y : Fin 8 → Fin 6 → ℝ) : massT (-y) = massT y := by simp [massT]
theorem massS_even (y : Fin 8 → Fin 6 → ℝ) : massS (-y) = massS y := by simp [massS]

/-- the inputs of `mass_lip_point` on the mass operator, for either mass -/
theorem mass_op_facts {Nf : (Fin 8 → Fin 6 → ℝ) → ℝ} (hNf : Nf = massT ∨ Nf = massS) :
    (∀ y, |Nf y| ≤ 1 / 2 * QEG.PaperV.FastRealization.Ysq y) ∧ ConvexOn ℝ Set.univ (fun y => Nf y ^ 2) ∧
      ∀ y, Nf (-y) ^ 2 = Nf y ^ 2 := by
  rcases hNf with rfl | rfl
  · exact ⟨fun y => by simpa using massT_dom y, massT_convex.pow (fun y _ => massT_nonneg y) 2,
      fun y => by rw [massT_even]⟩
  · exact ⟨fun y => by simpa using massS_dom y, massS_convex.pow (fun y _ => massS_nonneg y) 2,
      fun y => by rw [massS_even]⟩

/-- the second-order Taylor data are part of the mixed ones -/
theorem _root_.QEG.PaperV.GroundPerturbation.Taylor2.toTaylor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H A B N : E →ₗ[ℝ] E}
    {Ω Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ : E} {Eg E₁ Eμ E₂ Exμ E₂μ : ℝ}
    (T : Taylor2 H A B N Ω Eg Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ E₁ Eμ E₂ Exμ E₂μ) : Taylor H A B Ω Eg Ω₁ Ω₂ E₁ E₂ where
  symmH := T.symmH
  symmA := T.symmA
  unit := T.unit
  eigen := T.eigen
  order1 := by
    have h := T.o10; rw [← sub_eq_zero, ← h]; module
  order2 := by
    have h := T.o20; rw [← sub_eq_zero, ← h]; module
  norm1 := T.n10

/-! ## The data at one point -/

/-- **The fast vacua at one point of the flow domain, along one mass** (inputs of `remainder_dressed` and
`mass_lip_point`; all cited rows are listed there), with the higher-order part `r` and its mass derivative `D`. -/
structure FastPointData (γ r D : ℝ) where
  E : Type
  [nag : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  R : FormRealization E
  Ω₀ : E
  Ω : E
  Ω₁ : E
  Ωμ : E
  Ω₂ : E
  Ωxμ : E
  Ω₂μ : E
  Ω₀μ : E
  Δ : ℝ
  Eg : ℝ
  E₁ : ℝ
  Eμ : ℝ
  E₂ : ℝ
  Exμ : ℝ
  E₂μ : ℝ
  Nbar : ℝ
  Δ' : ℝ
  κ : ℝ
  h0 : 0 ≤ κ
  h3 : κ ≤ 3
  e : Fin 6 → ℝ
  he : e ⬝ᵥ e = 1
  Nf : (Fin 8 → Fin 6 → ℝ) → ℝ
  hNf : Nf = massT ∨ Nf = massS
  ρ : (Fin 8 → Fin 6 → ℝ) → ℝ
  G : Gapped R.H₀ Ω₀ R.e₀ Δ
  Gr : Ground R.H₀ (R.mul (V0 κ γ)) Ω Eg
  T : Taylor2 (R.H₀ + R.mul (V0 κ γ)) (R.mul (H1 κ γ e)) (R.mul (H2 κ γ e)) (R.mul Nf) Ω Eg Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ
    E₁ Eμ E₂ Exμ E₂μ
  hgap : ∀ χ, ⟪χ, Ω⟫ = 0 → Δ' * ‖χ‖ ^ 2 ≤ ⟪χ, (R.H₀ + R.mul (V0 κ γ)) χ - Eg • χ⟫
  m : ℝ
  v : ℝ
  hm : -(1 / 4) ≤ m
  hv0 : 0 ≤ v
  hv : v ≤ QEG.Gravity.CanonicalStep.fastVar m
  hΔm : √(1 + m) ≤ Δ
  hΔm' : √(1 + m) ≤ Δ'
  hcY : R.cY = 2 / (1 + m)
  hsY : R.sY = 42 / √(1 + m)
  hpos : 0 ≤ ⟪Ω₀, Ω⟫
  h0μ : R.H₀ Ω₀μ - R.e₀ • Ω₀μ + (R.mul Nf Ω₀ - Nbar • Ω₀) = 0
  hNbar : Nbar = ⟪Ω₀, R.mul Nf Ω₀⟫
  hn0 : ⟪Ω₀, Ω₀μ⟫ = 0
  hΩ₀μ : Ω₀μ = R.mul ρ Ω₀
  hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m))
  S : Type
  [ms : MeasurableSpace S]
  P : Measure S
  Q : Measure S
  y : S → Fin 8 → Fin 6 → ℝ
  h4 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 2) P
  h6 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 3) P
  h8 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 4) P
  hM4 : ∀ c, ∫ s, cellSq (y s c) ^ 2 ∂P = 48 * v ^ 2
  hM6 : ∀ c, ∫ s, cellSq (y s c) ^ 3 ∂P = 480 * v ^ 3
  hM8 : ∀ c, ∫ s, cellSq (y s c) ^ 4 ∂P = 5760 * v ^ 4
  hAΩ : ‖R.mul (H1 κ γ e) Ω‖ ^ 2 = ∫ s, H1 κ γ e (y s) ^ 2 ∂Q
  hBΩ : ‖R.mul (H2 κ γ e) Ω‖ ^ 2 = ∫ s, H2 κ γ e (y s) ^ 2 ∂Q
  hBΩ₀ : ‖R.mul (H2 κ γ e) Ω₀‖ ^ 2 = ∫ s, H2 κ γ e (y s) ^ 2 ∂P
  hVΩ₀ : ‖R.mul (V0 κ γ) Ω₀‖ ^ 2 = ∫ s, V0 κ γ (y s) ^ 2 ∂P
  hNΩ : ‖R.mul Nf Ω‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂Q
  hNΩ₀ : ‖R.mul Nf Ω₀‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂P
  hBρ : ‖R.mul (H2 κ γ e) (R.mul ρ Ω₀)‖ ^ 2 = ∫ s, (H2 κ γ e (y s) * ρ (y s)) ^ 2 ∂P
  hVρ : ⟪R.mul ρ Ω₀, R.mul (V0 κ γ) (R.mul ρ Ω₀)⟫ = ∫ s, V0 κ γ (y s) * ρ (y s) ^ 2 ∂P
  hHarge : ∀ g : (Fin 8 → Fin 6 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ z, g (-z) = g z) →
    Integrable (fun s => g (y s)) Q → Integrable (fun s => g (y s)) P → ∫ s, g (y s) ∂Q ≤ ∫ s, g (y s) ∂P
  hQ6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) Q
  hQB : Integrable (fun s => H2 κ γ e (y s) ^ 2) Q
  hPB : Integrable (fun s => H2 κ γ e (y s) ^ 2) P
  hQN : Integrable (fun s => Nf (y s) ^ 2) Q
  hPN : Integrable (fun s => Nf (y s) ^ 2) P
  hr : γ * r = E₂ - ⟪Ω₀, R.mul (H2 κ γ e) Ω₀⟫
  hD : γ * D = E₂μ - 2 * ⟪Ω₀μ, R.mul (H2 κ γ e) Ω₀⟫

attribute [instance] FastPointData.nag FastPointData.ips FastPointData.ms

/-- **the size of the higher-order part** (`remainder_dressed`) -/
theorem FastPointData.size {γ r D : ℝ} (F : FastPointData γ r D) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) :
    |r| ≤ 3.1e-90 :=
  remainder_dressed F.G F.Gr F.T.toTaylor F.T.symmB F.hgap F.P F.Q F.y F.κ γ F.h0 F.h3 hγ hγ1 F.e F.he F.hm F.hv0
    F.hv F.hΔm F.hΔm' F.h4 F.h6 F.h8 F.hM4 F.hM6 F.hM8 F.hAΩ F.hBΩ F.hBΩ₀ F.hVΩ₀ F.hHarge F.hQ6 F.hQB F.hPB r F.hr

/-- **the slope of the higher-order part** (`mass_lip_point`) -/
theorem FastPointData.slope {γ r D : ℝ} (F : FastPointData γ r D) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) :
    |D| ≤ 0.1 := by
  obtain ⟨hNdom, hNconv, hNeven⟩ := mass_op_facts F.hNf
  have h := mass_lip_point F.R F.κ γ F.h0 F.h3 hγ hγ1 F.e F.he F.Nf F.ρ hNdom hNconv hNeven F.G F.Gr F.T F.hgap
    F.hm F.hv0 F.hv F.hΔm F.hΔm' F.hcY F.hsY F.hpos F.h0μ F.hNbar F.hn0 F.hΩ₀μ F.hρ F.P F.Q F.y F.h4 F.h6 F.h8
    F.hM4 F.hM6 F.hM8 F.hAΩ F.hBΩ F.hBΩ₀ F.hVΩ₀ F.hNΩ F.hNΩ₀ F.hBρ F.hVρ F.hHarge F.hQ6 F.hQB F.hPB F.hQN F.hPN
  rw [← F.hD, abs_mul, abs_of_pos hγ] at h
  have : γ * |D| ≤ γ * 0.1 := by linarith
  exact le_of_mul_le_mul_left this hγ

/-! ## Along one mass -/

/-- **The higher-order part along one mass**: its mass derivative (analytic perturbation theory of the isolated
ground energy and of the Gaussian vacuum: Kato, cited) and the point data. -/
structure LineSources (γ : ℝ) (F : ℝ → ℝ) (I : Set ℝ) where
  D : ℝ → ℝ
  deriv : ∀ x ∈ I, HasDerivAt F (D x) x
  pt : ∀ x ∈ I, FastPointData γ (F x) (D x)

/-- the mean value theorem along one mass -/
theorem LineSources.lip {γ : ℝ} {F : ℝ → ℝ} {I : Set ℝ} (L : LineSources γ F I) (hI : Convex ℝ I)
    (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) {x x' : ℝ} (hx : x ∈ I) (hx' : x' ∈ I) :
    |F x - F x'| ≤ 0.1 * |x - x'| := by
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := L.D) (C := 0.1)
    (fun z hz => (L.deriv z hz).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs]; exact (L.pt z hz).slope hγ hγ1) hx' hx
  simpa [Real.norm_eq_abs] using h

/-- **The remainders of the cell flow from their sources, slope derived** (Paper V, step «Higher-order parts»):
along each mass, the other held in the flow domain, the higher-order parts have derivatives and point data; then
they satisfy `RemaindersW`. -/
theorem remaindersW_of_sources {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    RemaindersW rτ rS := by
  have lip2 : ∀ r : ℕ → ℝ → ℝ → ℝ,
      (∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => r n a b) (Set.Ici (-(1 / 4)))) →
      (∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => r n a b) (Set.Icc (-(1 / 4)) (1 / 4))) →
      ∀ n a b a' b', InDom a b → InDom a' b' → |r n a b - r n a' b'| ≤ 0.1 * (|a - a'| + |b - b'|) := by
    intro r la lb n a b a' b' h h'
    have e1 := (la n b h.2.1 h.2.2).lip (convex_Ici _) hγ hγ1 (Set.mem_Ici.2 h.1) (Set.mem_Ici.2 h'.1)
    have e2 := (lb n a' h'.1).lip (convex_Icc _ _) hγ hγ1 ⟨h.2.1, h.2.2⟩ ⟨h'.2.1, h'.2.2⟩
    have t := abs_sub_le (r n a b) (r n a' b) (r n a' b')
    linarith
  refine ⟨fun n a b h => ((lτa n b h.2.1 h.2.2).pt a (Set.mem_Ici.2 h.1)).size hγ hγ1,
    fun n a b h => ((lSa n b h.2.1 h.2.2).pt a (Set.mem_Ici.2 h.1)).size hγ hγ1,
    lip2 rτ lτa lτb, lip2 rS lSa lSb⟩

/-- **Exactly one pair of cell orbits obeys the two pole conditions, from the sources of the remainders** (Paper V,
Proposition «Pole conditions» (i), (ii)): the conclusion of `pole_orbit_exists_unique_W`, with the remainders given
by their sources along each mass (size and slope derived). -/
theorem pole_orbit_from_sources {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96)
    (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources γ (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n a, -(1 / 4) ≤ a → LineSources γ (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    ∃ μτ μS : ℕ → ℝ,
      CellFlow γ μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μS 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS (fun n => rS n (μτ n) (μS n)) k = 0 ∧
      μτ 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS (fun n => rτ n (μτ n) (μS n)) k = 3 * ν ∧
      ∀ μτ' μS' : ℕ → ℝ,
        CellFlow γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)) →
        μS' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k = 0 →
        μτ' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k = 3 * ν →
        μτ' = μτ ∧ μS' = μS :=
  pole_orbit_exists_unique_W hν hγ0 hγ rτ rS (remaindersW_of_sources hγ0 hγ rτ rS lτa lτb lSa lSb)

end QEG.Unification.Chain
