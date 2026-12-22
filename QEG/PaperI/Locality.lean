module

public import QEG.PaperI.Assembly

/-!
# Paper I, §3: locality of constructions, regional mediation and the finite-jet representative

* Lemma «Geometric constructions of the carrier are local»: `ProgressiveChange` is clause (c)
  read at a point (a difference read at `x` is reached from differences at its immediate
  neighbours); `construction_local` is the lemma on every open region.
* `helmholtz_from_reciprocity`: on every two-parameter family of configurations the closed
  returns make the response reciprocal (`reciprocity`), which is the Helmholtz condition of the
  Euler operator in Gateaux form.
* `Cited.PeetreSlovak`, `Cited.LocalInverseProblem` and Prop. «Finite-jet action representative
  under regional mediation» (`finite_jet_representative`).
-/

@[expose] public section

namespace QEG.PaperI

open Filter Topology MeasureTheory

/-! ## Locality of constructions -/

section Constructions

variable {X : Type*} [TopologicalSpace X] {M N : Type*}

/-- **Clause (c), progressive change, at a point.** A difference read at a point `x` is reached
from differences at its immediate neighbours: every neighbourhood of `x` contains a difference of
the carrier. -/
def ProgressiveChange (Nc : (X → M) → X → N) : Prop :=
  ∀ x (G G' : X → M), Nc G x ≠ Nc G' x → ∀ V ∈ 𝓝 x, ∃ y ∈ V, G y ≠ G' y

/-- **Lemma «Geometric constructions of the carrier are local».** Either `N[G]|_U` is a function of
`G|_U`, or a difference outside `U` is recorded inside `U` while the carrier inside `U` is
unchanged; progressive change at each point of `U` excludes the second alternative. -/
theorem construction_local {Nc : (X → M) → X → N} (hN : ProgressiveChange Nc) {U : Set X}
    (hU : IsOpen U) {G G' : X → M} (h : ∀ y ∈ U, G y = G' y) : ∀ x ∈ U, Nc G x = Nc G' x := by
  intro x hx
  by_contra hne
  obtain ⟨y, hy, hGy⟩ := hN x G G' hne U (hU.mem_nhds hx)
  exact hGy (h y hy)

/-- A progressive construction depends only on the germ of the carrier. -/
theorem progressive_germ_local {Nc : (X → M) → X → N} (hN : ProgressiveChange Nc) :
    GermLocal Nc := by
  intro x G G' hGG'
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp hGG'
  exact construction_local hN hUo (fun y hy => hUsub hy) x hxU

end Constructions

/-! ## Clause (c) read on the carrier: readings reached from immediate neighbours -/

section Reached

variable {X M : Type} [TopologicalSpace X]

/-- **Clause (c), progressive change, as the generation of a reading of the carrier.** A reading
of the carrier configuration `G : X → M` is reached in finitely many steps, each of which uses only
what is at a point or what is reached from its immediate neighbours: a value read at the point
(`point`), a combination of readings at the same point (`comb`), or the limit, at the point, of a
comparison of a reading at the point with the same reading at its neighbours (`limit`; difference
quotients, hence derivatives, connections and curvatures, are of this kind). -/
inductive Reached : {β : Type} → ((X → M) → X → β) → Prop
  | point {β : Type} (f : X → M → β) : Reached fun G x => f x (G x)
  | comb {β γ δ : Type} {A : (X → M) → X → β} {B : (X → M) → X → γ} (h : X → β → γ → δ) :
      Reached A → Reached B → Reached fun G x => h x (A G x) (B G x)
  | limit {β γ : Type} [TopologicalSpace γ] [Nonempty γ] {A : (X → M) → X → β}
      (k : X → X → β → β → γ) :
      Reached A → Reached fun G x => limUnder (𝓝[≠] x) fun y => k x y (A G y) (A G x)

/-- **Lemma «Geometric constructions of the carrier are local», germ form.** A reading reached
from immediate neighbours (clause (c)) depends only on the germ of the carrier at each point. -/
theorem Reached.germLocal {β : Type} {A : (X → M) → X → β} (hA : Reached A) : GermLocal A := by
  induction hA with
  | point f =>
    intro x G G' h
    simp only [h.self_of_nhds]
  | comb h _ _ ihA ihB =>
    intro x G G' hGG'
    simp only [ihA x G G' hGG', ihB x G G' hGG']
  | @limit β γ _ _ A k _ ih =>
    intro x G G' hGG'
    obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp hGG'
    have hU : ∀ y ∈ U, A G y = A G' y := fun y hy =>
      ih y G G' (Filter.eventually_of_mem (hUo.mem_nhds hy) fun z hz => hUsub hz)
    have heq : (fun y => k x y (A G y) (A G x)) =ᶠ[𝓝[≠] x]
        fun y => k x y (A G' y) (A G' x) :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hxU)) fun y hy => by
        simp only [hU y hy, hU x hxU]
    simp only [limUnder, Filter.map_congr heq]

/-- **Lemma «Geometric constructions of the carrier are local».** For a reading reached from
immediate neighbours and every open region `U`, `N[G]|_U` depends only on `G|_U`. -/
theorem Reached.local {β : Type} {A : (X → M) → X → β} (hA : Reached A) {U : Set X}
    (hU : IsOpen U) {G G' : X → M} (h : ∀ y ∈ U, G y = G' y) : ∀ x ∈ U, A G x = A G' x :=
  fun x hx => hA.germLocal x G G' (Filter.eventually_of_mem (hU.mem_nhds hx) h)

/-- The first-order reading of a real carrier, the difference quotient at a point, is reached from
immediate neighbours (the order-one constructions of the natural connection are of this kind). -/
theorem reached_difference_quotient :
    Reached (X := ℝ) (M := ℝ) fun G x => limUnder (𝓝[≠] x) fun y => (y - x)⁻¹ * (G y - G x) :=
  Reached.limit (A := fun G x => G x) (fun x y a b => (y - x)⁻¹ * (a - b))
    (Reached.point fun _ m => m)

/-- **The excluded type.** A construction that reads at `x` the carrier at a separated point `z₀`
(as `Δ_G⁻¹` and the mean `R̄` read the carrier outside `U`) is not local, hence is not reached from
immediate neighbours. -/
theorem distant_reading_not_reached [T1Space X] {x z₀ : X} (hxz : x ≠ z₀) {a b : M}
    (hab : a ≠ b) : ¬ Reached (X := X) (M := M) fun G _ => G z₀ := by
  intro hR
  classical
  have h := hR.germLocal x (fun _ => a) (Function.update (fun _ => a) z₀ b)
    (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hxz) fun y hy => by
      rw [Function.update_of_ne hy])
  simp at h
  exact hab h

end Reached


/-! ## The Helmholtz condition from the closed returns -/

/-- The response on the plane of configurations `G + a h + b k`. -/
noncomputable def planeResponse {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ] (𝓔 : Φ → Φ → ℝ)
    (G h k : Φ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (𝓔 (G + p.1 • h + p.2 • k) h) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (𝓔 (G + p.1 • h + p.2 • k) k) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- **The Helmholtz condition from reciprocity.** On the plane of configurations `G + a h + b k`
the response is continuous, its closed triangular circulations vanish (closed returns,
`carrier_circulation_zero`), and it is differentiable at `0`; then the Gateaux derivatives are
symmetric: `∂_k 𝓔(G)[h] = ∂_h 𝓔(G)[k]`. -/
theorem helmholtz_from_reciprocity {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ] (𝓔 : Φ → Φ → ℝ)
    (G h k : Φ) (hc : Continuous (planeResponse 𝓔 G h k))
    (hcirc : ∀ a b c, triCirc (planeResponse 𝓔 G h k) (a, b, c) = 0)
    {e' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hd : HasFDerivAt (planeResponse 𝓔 G h k) e' 0) :
    e' (1, 0) (0, 1) = e' (0, 1) (1, 0) :=
  reciprocity isOpen_univ (starConvex_univ 0) (Set.mem_univ _) _ hc.continuousOn
    (fun a b c _ _ _ => hcirc a b c) (Set.mem_univ 0) hd (1, 0) (0, 1)

/-- The two mixed derivatives of `helmholtz_from_reciprocity` are the Gateaux derivatives
`∂_h 𝓔(G)[k]` and `∂_k 𝓔(G)[h]`. -/
theorem planeResponse_mixed {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ] (𝓔 : Φ → Φ → ℝ)
    (G h k : Φ) {e' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hd : HasFDerivAt (planeResponse 𝓔 G h k) e' 0)
    {dhk dkh : ℝ} (hhk : HasDerivAt (fun t : ℝ => 𝓔 (G + t • h) k) dhk 0)
    (hkh : HasDerivAt (fun t : ℝ => 𝓔 (G + t • k) h) dkh 0) :
    e' (1, 0) (0, 1) = dhk ∧ e' (0, 1) (1, 0) = dkh := by
  have line : ∀ v : ℝ × ℝ, HasDerivAt (fun t : ℝ => planeResponse 𝓔 G h k (t • v)) (e' v) 0 := by
    intro v
    have hp : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp)
  constructor
  · have h1 := (line (1, 0)).clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (1 : ℝ)))
    have e : (fun t : ℝ => (planeResponse 𝓔 G h k (t • ((1 : ℝ), (0 : ℝ)))) ((0 : ℝ), (1 : ℝ))) =
        fun t : ℝ => 𝓔 (G + t • h) k := by
      funext t; simp [planeResponse]
    simp only [map_zero, add_zero] at h1
    rw [e] at h1
    exact h1.unique hhk
  · have h1 := (line (0, 1)).clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : ℝ)))
    have e : (fun t : ℝ => (planeResponse 𝓔 G h k (t • ((0 : ℝ), (1 : ℝ)))) ((1 : ℝ), (0 : ℝ))) =
        fun t : ℝ => 𝓔 (G + t • k) h := by
      funext t; simp [planeResponse]
    simp only [map_zero, add_zero] at h1
    rw [e] at h1
    exact h1.unique hkh

/-! ## Peetre–Slovák and the local inverse problem -/

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Regular smooth dependence (Slovák): smooth families of configurations give smooth families of
responses. -/
def RegularOp (𝓡 : (E → F) → E → N) : Prop :=
  ∀ Gt : ℝ → E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Gt) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × E => 𝓡 (Gt p.1) p.2)

/-- **The Peetre–Slovák theorem** (cited): a germ-local regular operator has locally finite order:
near every point and every smooth configuration `G₀` its value depends only on a finite jet. -/
def Cited.PeetreSlovak [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] : Prop :=
  ∀ (𝓡 : (E → F) → E → N), GermLocal 𝓡 → RegularOp 𝓡 → ∀ (x : E) (G₀ : E → F),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₀ → ∃ (s r : ℕ) (ε : ℝ) (W : Set E), 0 < ε ∧ W ∈ 𝓝 x ∧
      ∀ G G' : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G' →
        (∀ y ∈ W, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G y - iteratedFDeriv ℝ i G₀ y‖ < ε) →
        (∀ y ∈ W, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G' y - iteratedFDeriv ℝ i G₀ y‖ < ε) →
        ∀ y ∈ W, (∀ i ≤ s, iteratedFDeriv ℝ i G y = iteratedFDeriv ℝ i G' y) → 𝓡 G y = 𝓡 G' y

/-- **Theorem «Regional mediation as a sufficient locality criterion».** Under regional mediation
and regular smooth dependence the response is germ-local (`mediation_germ_local`) and, by
Peetre–Slovák, locally of finite order. -/
theorem mediation_finite_order [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hPS : Cited.PeetreSlovak (E := E) (F := F) (N := N))
    {𝓡 : (E → F) → E → N} (hmed : RegionalMediation 𝓡) (hreg : RegularOp 𝓡) (x : E)
    (G₀ : E → F) (hG₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₀) :
    ∃ (s r : ℕ) (ε : ℝ) (W : Set E), 0 < ε ∧ W ∈ 𝓝 x ∧
      ∀ G G' : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G' →
        (∀ y ∈ W, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G y - iteratedFDeriv ℝ i G₀ y‖ < ε) →
        (∀ y ∈ W, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G' y - iteratedFDeriv ℝ i G₀ y‖ < ε) →
        ∀ y ∈ W, (∀ i ≤ s, iteratedFDeriv ℝ i G y = iteratedFDeriv ℝ i G' y) → 𝓡 G y = 𝓡 G' y :=
  hPS 𝓡 (mediation_germ_local hmed) hreg x G₀ hG₀

/-- The `r`-jet of a configuration at a point. -/
noncomputable def jet (r : ℕ) (G : E → F) (y : E) :
    (i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F :=
  fun i => iteratedFDeriv ℝ i G y

variable [MeasurableSpace E] (μ : Measure E)

/-- The Euler operator of a finite-order source density `Δ` on a chart `Ω`:
`𝓔_Δ(G)(h) = ∫_Ω Δ(y, j^r G(y))(h(y)) dy`. -/
noncomputable def eulerOf (r : ℕ) (Ω : Set E)
    (Δ : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → F →L[ℝ] ℝ)
    (G h : E → F) : ℝ :=
  ∫ y in Ω, Δ y (jet r G y) (h y) ∂μ

/-- Helmholtz condition (symmetry of the second variation) for compactly supported variations in
`Ω`, at smooth configurations. -/
def Helmholtz (Ω : Set E) (𝓔 : (E → F) → (E → F) → ℝ) : Prop :=
  ∀ G h k : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k →
    HasCompactSupport h → HasCompactSupport k → tsupport h ⊆ Ω → tsupport k ⊆ Ω →
    ∃ d₁ d₂ : ℝ, HasDerivAt (fun t : ℝ => 𝓔 (G + t • h) k) d₁ 0 ∧
      HasDerivAt (fun t : ℝ => 𝓔 (G + t • k) h) d₂ 0 ∧ d₁ = d₂

/-- **The local inverse problem of the calculus of variations** (cited: Vainberg, Tonti,
Anderson–Duchamp). Let `Ω` be a bounded open chart and `Δ` a smooth source density of order `r`.
If its Euler operator satisfies the Helmholtz condition, it is the first variation of a local
action of the same order: there is a smooth density `L` with
`d/dt ∫_Ω L(y, j^r(G + t h)(y)) dy |₀ = 𝓔_Δ(G)(h)` for compactly supported variations `h` in `Ω`
(Vainberg–Tonti homotopy Lagrangian `L(y, J) = ∫₀¹ Δ(y, tJ)(J₀) dt`). -/
def Cited.LocalInverseProblem [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E]
    [μ.IsAddHaarMeasure] : Prop :=
  ∀ (r : ℕ) (Ω : Set E)
    (Δ : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → F →L[ℝ] ℝ),
    IsOpen Ω → Bornology.IsBounded Ω → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Δ) →
    Helmholtz Ω (eulerOf μ r Ω Δ) →
    ∃ L : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry L) ∧
      ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
        tsupport h ⊆ Ω →
        HasDerivAt (fun t : ℝ => ∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) (eulerOf μ r Ω Δ G h) 0

/-- **Prop. «Finite-jet action representative under regional mediation».** On a bounded chart
`Ω` where the Euler operator is of finite order `r` (`h𝓔`: it is the Euler operator of a smooth
density of order `r`, the output of `mediation_finite_order`), the exactness of the reconstructed
response gives the Helmholtz condition, and the local inverse problem supplies a finite-order
action density. -/
theorem finite_jet_representative [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hLIP : Cited.LocalInverseProblem (E := E) (F := F) μ) (r : ℕ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (𝓔 : (E → F) → (E → F) → ℝ)
    (Δ : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → F →L[ℝ] ℝ)
    (hΔ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Δ)) (h𝓔 : 𝓔 = eulerOf μ r Ω Δ)
    (hHelm : Helmholtz Ω 𝓔) :
    ∃ L : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry L) ∧
      ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
        tsupport h ⊆ Ω →
        HasDerivAt (fun t : ℝ => ∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0 := by
  subst h𝓔
  exact hLIP r Ω Δ hΩ hb hΔ hHelm

/-- **The Helmholtz condition of the Euler operator, from the closed returns.** On every plane of
configurations where the pulled-back response satisfies the hypotheses of
`helmholtz_from_reciprocity`, the Gateaux derivatives agree. -/
theorem helmholtz_of_planes (𝓔 : (E → F) → (E → F) → ℝ)
    (hplane : ∀ G h k : E → F, Continuous (planeResponse 𝓔 G h k) ∧
      (∀ a b c : ℝ × ℝ, triCirc (planeResponse 𝓔 G h k) (a, b, c) = 0) ∧
      ∃ e' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (planeResponse 𝓔 G h k) e' 0)
    (hgat : ∀ G h k : E → F, ∃ d, HasDerivAt (fun t : ℝ => 𝓔 (G + t • h) k) d 0) :
    ∀ G h k : E → F, ∃ d₁ d₂ : ℝ, HasDerivAt (fun t : ℝ => 𝓔 (G + t • h) k) d₁ 0 ∧
      HasDerivAt (fun t : ℝ => 𝓔 (G + t • k) h) d₂ 0 ∧ d₁ = d₂ := by
  intro G h k
  obtain ⟨hc, hcirc, e', hd⟩ := hplane G h k
  obtain ⟨d₁, h₁⟩ := hgat G h k
  obtain ⟨d₂, h₂⟩ := hgat G k h
  obtain ⟨m1, m2⟩ := planeResponse_mixed 𝓔 G h k hd h₁ h₂
  refine ⟨d₁, d₂, h₁, h₂, ?_⟩
  rw [← m1, ← m2]
  exact helmholtz_from_reciprocity 𝓔 G h k hc hcirc hd

/-- The Helmholtz condition delivered by the closed returns restricts to every chart. -/
theorem helmholtz_on_chart (Ω : Set E) (𝓔 : (E → F) → (E → F) → ℝ)
    (h : ∀ G h k : E → F, ∃ d₁ d₂ : ℝ, HasDerivAt (fun t : ℝ => 𝓔 (G + t • h) k) d₁ 0 ∧
      HasDerivAt (fun t : ℝ => 𝓔 (G + t • k) h) d₂ 0 ∧ d₁ = d₂) : Helmholtz Ω 𝓔 :=
  fun G h' k _ _ _ _ _ _ _ => h G h' k

/-- **Proposition «Finite-jet action representative», composed with the closed returns.** The
Helmholtz condition is not assumed: on every plane of configurations the closed returns make the
circulations of the response vanish, and `helmholtz_of_planes` gives the Helmholtz condition, which
the local inverse problem turns into a local action of finite order. -/
theorem finite_jet_representative_of_returns [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [BorelSpace E] [μ.IsAddHaarMeasure] (hLIP : Cited.LocalInverseProblem (E := E) (F := F) μ)
    (r : ℕ) (Ω : Set E) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (𝓔 : (E → F) → (E → F) → ℝ)
    (Δ : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → F →L[ℝ] ℝ)
    (hΔ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Δ)) (h𝓔 : 𝓔 = eulerOf μ r Ω Δ)
    (hplane : ∀ G h k : E → F, Continuous (planeResponse 𝓔 G h k) ∧
      (∀ a b c : ℝ × ℝ, triCirc (planeResponse 𝓔 G h k) (a, b, c) = 0) ∧
      ∃ e' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (planeResponse 𝓔 G h k) e' 0)
    (hgat : ∀ G h k : E → F, ∃ d, HasDerivAt (fun t : ℝ => 𝓔 (G + t • h) k) d 0) :
    ∃ L : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry L) ∧
      ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
        HasCompactSupport h → tsupport h ⊆ Ω →
        HasDerivAt (fun t : ℝ => ∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0 :=
  finite_jet_representative (μ := μ) hLIP r Ω hΩ hb 𝓔 Δ hΔ h𝓔
    (helmholtz_on_chart Ω 𝓔 (helmholtz_of_planes 𝓔 hplane hgat))

end Jets

end QEG.PaperI

namespace QEG.PaperI

/-- **Prop. «Formal content of the reflexive clause», static clause, from bareness.** The complete
carrier data of a state `x` of the bearer are a set `dat x` of recorded distinctions. The bare
preparation `Φ v` of a datum `v` carries the data before it (`R`) together with the prepared datum
`ρ v` alone (`hprep`). The port is bare in the same sense: reading records the datum and adds no
mark of its own, so the datum read on a state is already a datum of that state (`hread`). The
recorded data before the preparation do not contain a reading on the port (`hfresh`), and
recorded readings are faithful (`hρ`: two readings that are the same recorded datum are equal in
`L`). Then the composite generates no datum beyond the prepared one, and `DΦ = I_L`: a nonzero
`δ(v) = DΦ v − v` would either be a datum newly generated by two bare operations or the same
recorded datum as `v`. -/
theorem static_return_from_bareness {Dst L 𝓗 : Type*} (R : Set Dst) (ρ : L → Dst)
    (hρ : Function.Injective ρ) (hfresh : ∀ w, ρ w ∉ R) (dat : 𝓗 → Set Dst)
    (Φ : L → 𝓗) (D : 𝓗 → L) (hprep : ∀ v, dat (Φ v) = insert (ρ v) R)
    (hread : ∀ x, ρ (D x) ∈ dat x) : D ∘ Φ = id := by
  funext v
  have hmem : ρ (D (Φ v)) ∈ insert (ρ v) R := by
    rw [← hprep v]; exact hread _
  rcases hmem with h | h
  · exact hρ h
  · exact absurd h (hfresh _)

/-- **A bare source/determination port of the carrier** (Proposition «Formal content of the
reflexive clause», static return, read once). The states `𝓗` of the bearer carry complete data,
sets of recorded distinctions of the carrier; a datum `v ∈ L` is recorded as the distinction `ρ v`
(faithfully), the data recorded before the preparation contain no reading on the port; the bare
preparation `Φ v` adds the prepared datum alone; the bare reading `D` adds no mark of its own, so
what it reads is a datum of the state read. -/
structure BarePort (C : Carrier) (L 𝓗 : Type*) where
  dat : 𝓗 → Set C.Dist
  before : Set C.Dist
  ρ : L → C.Dist
  ρ_inj : Function.Injective ρ
  fresh : ∀ w, ρ w ∉ before
  Φ : L → 𝓗
  D : 𝓗 → L
  prep : ∀ v, dat (Φ v) = insert (ρ v) before
  read : ∀ x, ρ (D x) ∈ dat x

/-- **Static reflexive identity of a bare port**: `D Φ = I_L`. -/
theorem BarePort.static_return {C : Carrier} {L 𝓗 : Type*} (P : BarePort C L 𝓗) :
    P.D ∘ P.Φ = id :=
  static_return_from_bareness P.before P.ρ P.ρ_inj P.fresh P.dat P.Φ P.D P.prep P.read

end QEG.PaperI
