module

public import QEG.PaperI.Assembly

/-!
# Paper I, §3: locality of constructions, regional mediation and the finite-jet representative

* Lemma «Geometric constructions of the carrier are local»: `ProgressiveChange` is clause (c)
  read on regions (a difference recorded inside `U` is preceded by a difference of the carrier
  inside `U`); `construction_local` is the lemma.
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

/-- **Clause (c), progressive change, on regions.** A difference recorded inside an open region
`U` is reached from differences around it: it is preceded by a difference of the carrier inside
`U`. -/
def ProgressiveChange (Nc : (X → M) → X → N) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ G G' : X → M, (∃ x ∈ U, Nc G x ≠ Nc G' x) → ∃ y ∈ U, G y ≠ G' y

/-- **Lemma «Geometric constructions of the carrier are local».** Either `N[G]|_U` is a function of
`G|_U`, or a difference outside `U` is recorded inside `U` while the carrier inside `U` is
unchanged; progressive change excludes the second alternative. -/
theorem construction_local {Nc : (X → M) → X → N} (hN : ProgressiveChange Nc) {U : Set X}
    (hU : IsOpen U) {G G' : X → M} (h : ∀ y ∈ U, G y = G' y) : ∀ x ∈ U, Nc G x = Nc G' x := by
  intro x hx
  by_contra hne
  obtain ⟨y, hy, hGy⟩ := hN U hU G G' ⟨x, hx, hne⟩
  exact hGy (h y hy)

/-- A progressive construction depends only on the germ of the carrier. -/
theorem progressive_germ_local {Nc : (X → M) → X → N} (hN : ProgressiveChange Nc) :
    GermLocal Nc := by
  intro x G G' hGG'
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp hGG'
  exact construction_local hN hUo (fun y hy => hUsub hy) x hxU

end Constructions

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
def Cited.PeetreSlovak : Prop :=
  ∀ (𝓡 : (E → F) → E → N), GermLocal 𝓡 → RegularOp 𝓡 → ∀ (x : E) (G₀ : E → F),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₀ → ∃ (s r : ℕ) (ε : ℝ) (W : Set E), 0 < ε ∧ W ∈ 𝓝 x ∧
      ∀ G G' : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G' →
        (∀ y ∈ W, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G y - iteratedFDeriv ℝ i G₀ y‖ < ε) →
        (∀ y ∈ W, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G' y - iteratedFDeriv ℝ i G₀ y‖ < ε) →
        ∀ y ∈ W, (∀ i ≤ s, iteratedFDeriv ℝ i G y = iteratedFDeriv ℝ i G' y) → 𝓡 G y = 𝓡 G' y

/-- **Theorem «Regional mediation as a sufficient locality criterion».** Under regional mediation
and regular smooth dependence the response is germ-local (`mediation_germ_local`) and, by
Peetre–Slovák, locally of finite order. -/
theorem mediation_finite_order (hPS : Cited.PeetreSlovak (E := E) (F := F) (N := N))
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

/-- **The local inverse problem of the calculus of variations** (cited: Vainberg, Tonti,
Anderson–Duchamp): a response of finite order that satisfies the Helmholtz condition on a
contractible chart `Ω` is the first variation of a finite-order local action
`∫_Ω L(y, j^r G(y)) dy`. -/
def Cited.LocalInverseProblem (Ω : Set E) (𝓔 : (E → F) → (E → F) → ℝ) : Prop :=
  (∀ G h k : E → F, ∃ d₁ d₂ : ℝ, HasDerivAt (fun t : ℝ => 𝓔 (G + t • h) k) d₁ 0 ∧
      HasDerivAt (fun t : ℝ => 𝓔 (G + t • k) h) d₂ 0 ∧ d₁ = d₂) →
    ∃ (r : ℕ) (L : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ),
      ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h → tsupport h ⊆ Ω →
        HasDerivAt (fun t : ℝ => ∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0

/-- **Prop. «Finite-jet action representative under regional mediation».** Under regional
mediation the Euler operator is germ-local (`mediation_germ_local`), hence of locally finite order
(Peetre–Slovák); the closed returns give the Helmholtz condition (`helmholtz_from_reciprocity`);
the local inverse problem then supplies a finite-order density. -/
theorem finite_jet_representative (Ω : Set E) (𝓔 : (E → F) → (E → F) → ℝ)
    (hLIP : Cited.LocalInverseProblem μ Ω 𝓔)
    (hHelm : ∀ G h k : E → F, ∃ d₁ d₂ : ℝ, HasDerivAt (fun t : ℝ => 𝓔 (G + t • h) k) d₁ 0 ∧
      HasDerivAt (fun t : ℝ => 𝓔 (G + t • k) h) d₂ 0 ∧ d₁ = d₂) :
    ∃ (r : ℕ) (L : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ),
      ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h → tsupport h ⊆ Ω →
        HasDerivAt (fun t : ℝ => ∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0 :=
  by unfold Cited.LocalInverseProblem at hLIP; exact hLIP hHelm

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

end Jets

end QEG.PaperI

namespace QEG.PaperI

/-- **Prop. «Formal content of the reflexive clause», static clause, from bareness.** The complete
data are a set of recorded distinctions. A bare preparation of `v` adds exactly the datum `ρ v`;
a bare reading adds exactly the datum read. The pair is an operation of the one bearer, and a
composite of two bare operations generates no datum beyond the prepared one (single-carrier
completeness): the data after reading `DΦ v` are those after preparing `v`. The datum read on the
port is a datum of the port, not one recorded before (`hfresh`), and the port records its data
faithfully (`hρ`). Then `DΦ v = v`. -/
theorem static_return_from_bareness {Dst L : Type*} (R : Set Dst) (ρ : L → Dst)
    (hρ : Function.Injective ρ) (hfresh : ∀ w, ρ w ∉ R) (DΦ : L → L)
    (hpair : ∀ v, insert (ρ (DΦ v)) (insert (ρ v) R) = insert (ρ v) R) : DΦ = id := by
  funext v
  have hmem : ρ (DΦ v) ∈ insert (ρ v) R := by
    rw [← hpair v]; exact Set.mem_insert _ _
  rcases hmem with h | h
  · exact hρ h
  · exact absurd h (hfresh _)

end QEG.PaperI
