module

public import QEG.ExternalForce
public import QEG.PaperII.TubeMoments
public import QEG.PaperI.FreeFallLocal

@[expose] public section

/-!
# Paper II, Corollary 6.14 (ii): the conservation law of the world tube, derived

The proof of the text: relabelling invariance of the populated action (Paper I, Corollary 5.23;
`hinv_of_relabelling`) gives the conservation of the total Hilbert source, and the part carried
by a world tube disjoint from the rest of the support is conserved by itself.

* `christoffel_form`: pointwise algebra. If `∂_μ(J^{μν} g_{νλ}) − ½ J^{μν} ∂_λ g_{μν} = 0`
  (the output of `covariant_conservation`), `J` and `g` are symmetric and `g` is invertible, then
  `∂_μ J^{μρ} = −Γ^ρ_{αβ} J^{αβ}` with the Christoffel symbols of `g`.
* `tube_conservation`: for a source `J = stSource ρ P S` (the factor `√−G` included) in a `C¹`
  metric `g` of `ℝ × ℝ³`, relabelling invariance of its coupling gives the conservation law
  `∂_t J^{0ν} + ∂_j J^{jν} = −Γ^ν_{αβ} J^{αβ}` at every point.
* `TubeSource.of_relabelling`: the world-tube source of `TubeMoments`, with its conservation
  law derived; the connection enters at its value at the centre, which is the leading order in
  the ratio of the tube size to the scale of `G` (the supposition of the statement).
* `geodesic_free_fall_derived`: Corollary 6.14 (ii).
-/

namespace QEG.PaperII.TubeConservation

open MeasureTheory QEG.Moments QEG.Conservation QEG.PaperI QEG.PaperII Function

/-! ### The Christoffel form of the conservation law -/

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the Christoffel symbols `Γ^ρ_{αβ} = ½ g^{ρλ}(∂_α g_{λβ} + ∂_β g_{λα} − ∂_λ g_{αβ})`, with
`dg l a b = ∂_l g_{ab}` -/
noncomputable def christoffel (gi : ι → ι → ℝ) (dg : ι → ι → ι → ℝ) (ρ α β : ι) : ℝ :=
  (1 / 2) * ∑ l, gi ρ l * (dg α l β + dg β l α - dg l α β)

theorem christoffel_form (J g gi : ι → ι → ℝ) (dJ dg : ι → ι → ι → ℝ)
    (hJs : ∀ a b, J a b = J b a) (hgs : ∀ a b, g a b = g b a)
    (hdgs : ∀ l a b, dg l a b = dg l b a)
    (hinv : ∀ ρ ν, ∑ l, gi ρ l * g l ν = if ρ = ν then 1 else 0)
    (hcons : ∀ l, ∑ μ, ∑ ν, (dJ μ μ ν * g ν l + J μ ν * dg μ ν l) -
      (1 / 2) * ∑ μ, ∑ ν, J μ ν * dg l μ ν = 0) (ρ : ι) :
    ∑ μ, dJ μ μ ρ = -∑ α, ∑ β, christoffel gi dg ρ α β * J α β := by
  -- the lowered form: `X_l = ∑_ν (∂_μ J^{μν}) g_{νl} = −Γ_{lαβ} J^{αβ}`
  have hswap : ∀ l, ∑ α, ∑ β, J α β * dg β l α = ∑ α, ∑ β, J α β * dg α l β := by
    intro l
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hJs]
  have hlow : ∀ l, ∑ ν, (∑ μ, dJ μ μ ν) * g ν l =
      -∑ α, ∑ β, J α β * ((1 / 2) * (dg α l β + dg β l α - dg l α β)) := by
    intro l
    have h := hcons l
    have e1 : ∑ μ, ∑ ν, (dJ μ μ ν * g ν l + J μ ν * dg μ ν l) =
        ∑ ν, (∑ μ, dJ μ μ ν) * g ν l + ∑ α, ∑ β, J α β * dg α l β := by
      simp only [Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hdgs]
    have e2 : ∑ α, ∑ β, J α β * ((1 / 2) * (dg α l β + dg β l α - dg l α β)) =
        (1 / 2) * (∑ α, ∑ β, J α β * dg α l β + ∑ α, ∑ β, J α β * dg β l α) -
          (1 / 2) * ∑ α, ∑ β, J α β * dg l α β := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e1] at h
    rw [e2, hswap l]
    linarith
  -- raise with `g^{ρl}`
  have hraise : ∑ l, gi ρ l * ∑ ν, (∑ μ, dJ μ μ ν) * g ν l = ∑ μ, dJ μ μ ρ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ ν, ∑ l, gi ρ l * ((∑ μ, dJ μ μ ν) * g ν l) =
        (∑ μ, dJ μ μ ν) * (if ρ = ν then 1 else 0) := by
      intro ν
      rw [← hinv ρ ν, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hgs ν l]; ring
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← hraise]
  simp only [hlow, christoffel, Finset.mul_sum, Finset.sum_neg_distrib, mul_neg, neg_inj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end Algebra

/-! ### The conservation law of the source in a metric of `ℝ × ℝ³` -/

/-- the derivative `∂_l g_{ab}` of a metric of `ℝ × ℝ³` at `p` -/
noncomputable def dmetric (g : STField 3) (p : ℝ × (Fin 3 → ℝ)) (l a b : Option (Fin 3)) : ℝ :=
  fderiv ℝ (fun q => g q a b) p (stDir l)

/-- **Conservation of the source from relabelling invariance**, in the Christoffel form:
`∂_μ J^{μν} = −Γ^ν_{αβ} J^{αβ}` at every point, for `J = stSource ρ P S` (density, `√−G`
included) and a `C¹` symmetric invertible metric `g` with inverse `gi`. -/
theorem tube_conservation (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (P : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (S : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j)
    (g gi : STField 3) (hg : ∀ μ ν, ContDiff ℝ 1 (fun p => g p μ ν))
    (hgs : ∀ p μ ν, g p μ ν = g p ν μ)
    (hgi : ∀ p a b, ∑ l, gi p a l * g p l b = if a = b then 1 else 0)
    (hinv : ∀ ξ : ℝ × (Fin 3 → ℝ) → Option (Fin 3) → ℝ,
      (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l)) →
      (∀ l, HasCompactSupport (fun p => ξ p l)) →
      ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * lieMetric stDir g ξ p μ ν = 0)
    (p : ℝ × (Fin 3 → ℝ)) (ν : Option (Fin 3)) :
    ∑ μ, fderiv ℝ (fun q => stSource ρ P S q μ ν) p (stDir μ) =
      -∑ α, ∑ β, christoffel (gi p) (dmetric g p) ν α β * stSource ρ P S p α β := by
  have hJ : ∀ μ ν, ContDiff ℝ 1 (fun p => stSource ρ P S p μ ν) := by
    intro μ ν
    rcases μ with _ | j <;> rcases ν with _ | i
    · exact hρ
    · exact hP i
    · exact hP j
    · exact hS j i
  have hJs : ∀ p μ ν, stSource ρ P S p μ ν = stSource ρ P S p ν μ := by
    intro p μ ν
    rcases μ with _ | j <;> rcases ν with _ | i <;> simp [stSource, hSsym]
  have hcov := covariant_conservation stDir (stSource ρ P S) g hJ hg hJs hgs hinv p
  have hdJ : ∀ μ ν, Differentiable ℝ (fun p => stSource ρ P S p μ ν) :=
    fun μ ν => (hJ μ ν).differentiable one_ne_zero
  have hdg : ∀ μ ν, Differentiable ℝ (fun p => g p μ ν) :=
    fun μ ν => (hg μ ν).differentiable one_ne_zero
  have hd : ∀ μ l, fderiv ℝ (fun y => ∑ ν, stSource ρ P S y μ ν * g y ν l) p (stDir μ) =
      ∑ ν, (fderiv ℝ (fun q => stSource ρ P S q μ ν) p (stDir μ) * g p ν l +
        stSource ρ P S p μ ν * dmetric g p μ ν l) := by
    intro μ l
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun ν y => stSource ρ P S y μ ν * g y ν l)
      fun ν _ => ((hdJ μ ν p).mul (hdg ν l p))]
    simp only [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [fderiv_fun_mul (hdJ μ ν p) (hdg ν l p)]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, dmetric]
    ring
  refine christoffel_form (stSource ρ P S p) (g p) (gi p)
    (fun μ a b => fderiv ℝ (fun q => stSource ρ P S q a b) p (stDir μ)) (dmetric g p)
    (hJs p) (hgs p) (fun l a b => ?_) (hgi p) (fun l => ?_) ν
  · simp only [dmetric]
    rw [show (fun q => g q a b) = (fun q => g q b a) from funext fun q => hgs q a b]
  · have h := hcov l
    simp only [hd] at h
    simpa [dmetric] using h

/-! ### The part carried by a world tube -/

/-- the index of `ℝ × ℝ³` as `Fin 4`: `0` is the history direction -/
def toOpt : Fin 4 → Option (Fin 3) := Fin.cases none some

theorem sum_toOpt (f : Option (Fin 3) → ℝ) : ∑ o, f o = ∑ α : Fin 4, f (toOpt α) := by
  rw [Fintype.sum_option, Fin.sum_univ_succ]; rfl

/-- the components `T^{αβ}(t, x)` of a source of `ℝ × ℝ³` -/
def tubeT (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (P : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (S : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) (α β : Fin 4) : ℝ :=
  stSource ρ P S (t, x) (toOpt α) (toOpt β)

/-- **The part carried by a world tube is conserved by itself.** If the total source `J` is
conserved pointwise and the tube part `Jt` agrees with it on an open set `O` containing the tube
`ℝ × K` and vanishes off the tube (the tube is disjoint from the rest of the support), then `Jt`
obeys the same law at every point. -/
theorem part_conservation {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (J Jt : ℝ × (Fin 3 → ℝ) → Option (Fin 3) → Option (Fin 3) → ℝ)
    (Γ : ℝ × (Fin 3 → ℝ) → Option (Fin 3) → Option (Fin 3) → Option (Fin 3) → ℝ)
    (hcons : ∀ p ν, ∑ μ, fderiv ℝ (fun q => J q μ ν) p (stDir μ) =
      -∑ α, ∑ β, Γ p ν α β * J p α β)
    {O : Set (ℝ × (Fin 3 → ℝ))} (hO : IsOpen O) (hKO : ∀ t x, x ∈ K → (t, x) ∈ O)
    (hagree : ∀ p ∈ O, ∀ μ ν, J p μ ν = Jt p μ ν)
    (hoff : ∀ t x μ ν, x ∉ K → Jt (t, x) μ ν = 0) (p : ℝ × (Fin 3 → ℝ)) (ν : Option (Fin 3)) :
    ∑ μ, fderiv ℝ (fun q => Jt q μ ν) p (stDir μ) = -∑ α, ∑ β, Γ p ν α β * Jt p α β := by
  by_cases hp : p ∈ O
  · have he : ∀ μ, (fun q => J q μ ν) =ᶠ[nhds p] (fun q => Jt q μ ν) := fun μ =>
      Filter.eventually_of_mem (hO.mem_nhds hp) fun q hq => hagree q hq μ ν
    have h := hcons p ν
    rw [Finset.sum_congr rfl fun μ _ => by rw [(he μ).fderiv_eq]] at h
    simpa only [hagree p hp] using h
  · obtain ⟨t, x⟩ := p
    have hx : x ∉ K := fun hx => hp (hKO t x hx)
    have hcl : IsOpen {q : ℝ × (Fin 3 → ℝ) | q.2 ∉ K} :=
      hK.isClosed.isOpen_compl.preimage continuous_snd
    have hz : ∀ μ, (fun q => Jt q μ ν) =ᶠ[nhds (t, x)] (fun _ => 0) := fun μ =>
      Filter.eventually_of_mem (hcl.mem_nhds hx) fun q hq => by
        obtain ⟨s, y⟩ := q; exact hoff s y μ ν hq
    rw [Finset.sum_congr rfl fun μ _ => by rw [(hz μ).fderiv_eq]]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, Finset.sum_const_zero,
      hoff t x _ _ hx, mul_zero, neg_zero]

/-- **The world-tube source of `TubeMoments`, with its conservation law derived.** The total
Hilbert source `J = stSource ρ P S` of a configuration in a `C¹` symmetric invertible metric `g`
is conserved by relabelling invariance of the populated action (Paper I, `hinv_of_relabelling`,
Corollary 5.23); the tube part `stSource ρt Pt St` agrees with it near the tube and vanishes off
it. At leading order in the ratio of the tube size to the scale of `G` the connection on the
tube is its value `γ(t)` at the centre (`hlead`, the supposition of Corollary 6.14); the terms of
higher order in the tube size are the moments of the source and lie outside the statement, as in
the text. -/
theorem TubeSource.of_relabelling {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (emb : STField 3 →ₗ[ℝ] C) (Sact : C → ℝ) (DS : C →L[ℝ] ℝ) (g gi : STField 3)
    (hS : HasFDerivAt Sact DS (emb g)) (pair : C → ℝ) (dens : STField 3 → ℝ × (Fin 3 → ℝ) → ℝ)
    (hloc : ∀ h (K : Set (ℝ × (Fin 3 → ℝ))), IsCompact K → IntegrableOn (dens h) K)
    (hSrel : ∀ (K : Set (ℝ × (Fin 3 → ℝ))) h, IsCompact K → (∀ x, x ∉ K → h x = g x) →
      Sact (emb h) - Sact (emb g) = ∫ x in K, (dens h x - dens g x))
    (hnat : ∀ (φ ψ : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ)) (h : STField 3), Differentiable ℝ φ →
      (∀ y, φ (ψ y) = y) → (∀ x, ψ (φ x) = x) → ∀ x,
        dens (pullST φ h) x = |(fderiv ℝ φ x).det| * dens h (φ x))
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (P : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (S : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hpair : ∀ h, pair (emb h) = ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * h p μ ν)
    (hEL : ∀ c, DS c + pair c = 0) (hflow : Cited.RelabellingFlow emb g)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => P p.1 p.2 i))
    (hS' : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j)
    (hg : ∀ μ ν, ContDiff ℝ 1 (fun p => g p μ ν)) (hgs : ∀ p μ ν, g p μ ν = g p ν μ)
    (hgi : ∀ p a b, ∑ l, gi p a l * g p l b = if a = b then 1 else 0)
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (ρt : ℝ → (Fin 3 → ℝ) → ℝ) (Pt : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (St : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hρt : ContDiff ℝ 1 (uncurry ρt))
    (hPt : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => Pt p.1 p.2 i))
    (hSt : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => St p.1 p.2 j i))
    {O : Set (ℝ × (Fin 3 → ℝ))} (hO : IsOpen O) (hKO : ∀ t x, x ∈ K → (t, x) ∈ O)
    (hagree : ∀ p ∈ O, ∀ μ ν, stSource ρ P S p μ ν = stSource ρt Pt St p μ ν)
    (hoff : ∀ t x μ ν, x ∉ K → stSource ρt Pt St (t, x) μ ν = 0)
    (γ : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hlead : ∀ t x ν, ∑ α, ∑ β, christoffel (gi (t, x)) (dmetric g (t, x)) (toOpt ν) α β *
        stSource ρt Pt St (t, x) α β = ∑ α, ∑ β, γ t ν α β * tubeT ρt Pt St t x α β) :
    TubeSource K (tubeT ρt Pt St) γ := by
  have hinv := hinv_of_relabelling emb Sact DS g hS pair dens hloc hSrel hnat ρ P S hpair hEL hflow
  have htot := tube_conservation ρ P S hρ hP hS' hSsym g gi hg hgs hgi hinv
  have hpart := part_conservation hK (stSource ρ P S) (stSource ρt Pt St)
    (fun p => christoffel (gi p) (dmetric g p)) htot hO hKO hagree hoff
  have hJt : ∀ μ ν, ContDiff ℝ 1 (fun p => stSource ρt Pt St p μ ν) := by
    intro μ ν
    rcases μ with _ | j <;> rcases ν with _ | i
    · exact hρt
    · exact hPt i
    · exact hPt j
    · exact hSt j i
  refine ⟨hK, fun α β => hJt (toOpt α) (toOpt β), fun t x α β hx => hoff t x _ _ hx, ?_⟩
  intro t x ν
  have h := hpart (t, x) (toOpt ν)
  rw [Fintype.sum_option] at h
  have hd : Differentiable ℝ (fun q => stSource ρt Pt St q none (toOpt ν)) :=
    (hJt _ _).differentiable one_ne_zero
  have hds : ∀ j : Fin 3, Differentiable ℝ (fun q => stSource ρt Pt St q (some j) (toOpt ν)) :=
    fun j => (hJt _ _).differentiable one_ne_zero
  rw [show stDir (none : Option (Fin 3)) = ((1 : ℝ), (0 : Fin 3 → ℝ)) from rfl, pd_time hd] at h
  simp only [show ∀ j : Fin 3, stDir (some j) = ((0 : ℝ), e j) from fun j => rfl,
    fun j => pd_space (hds j) t x (e j)] at h
  rw [hlead] at h
  exact h

/-- **Corollary 6.14 (ii): geodesic free fall of a small source.** The world-tube source whose
conservation law is derived in `TubeSource.of_relabelling`, centred at `z` with vanishing dipole
moments and nonzero monopole, falls along a geodesic of the connection at its centre,
independently of `M⁰⁰`. -/
theorem geodesic_free_fall_derived {K : Set (Fin 3 → ℝ)} {T : ℝ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {γ : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ} (src : TubeSource K T γ)
    (hT : ∀ s x a b, T s x a b = T s x b a) {z : ℝ → Fin 3 → ℝ} (hz : Centred T z)
    (v acc : ℝ → Fin 4 → ℝ) (hzv : ∀ s ν, HasDerivAt (fun r => centre4 z r ν) (v s ν) s)
    (hva : ∀ s ν, HasDerivAt (fun r => v r ν) (acc s ν) s) (t : ℝ) (hM0 : ∫ x, T t x 0 0 ≠ 0)
    (ν : Fin 4) :
    acc t ν + ∑ α, ∑ β, γ t ν α β * v t α * v t β
      - v t ν * ∑ α, ∑ β, γ t 0 α β * v t α * v t β = 0 :=
  geodesic_free_fall src hT hz v acc hzv hva t hM0 ν

theorem tubeT_symm (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (P : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (S : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (hSsym : ∀ t x j i, S t x j i = S t x i j)
    (s : ℝ) (x : Fin 3 → ℝ) (a b : Fin 4) : tubeT ρ P S s x a b = tubeT ρ P S s x b a := by
  unfold tubeT
  rcases (toOpt a) with _ | j <;> rcases (toOpt b) with _ | i <;> simp [stSource, hSsym]

/-- **Nonvacuity**: a static bump of nonzero monopole, with no current and no stress, in the flat
connection `γ = 0`, is a world-tube source; it is symmetric and has nonzero monopole. -/
theorem tubeSource_nonvacuous :
    ∃ (K : Set (Fin 3 → ℝ)) (T : ℝ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℝ),
      TubeSource K T (fun _ _ _ _ => 0) ∧ (∀ s x a b, T s x a b = T s x b a) ∧ ∫ x, T 0 x 0 0 ≠ 0 := by
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨tsupport b, fun _ x α β => if α = 0 ∧ β = 0 then b x else 0, ⟨b.hasCompactSupport.isCompact,
    fun α β => ?_, fun t x α β hx => ?_, fun t x ν => ?_⟩, fun s x a b' => ?_, ?_⟩
  · by_cases h : α = 0 ∧ β = 0
    · simp only [h, and_self, if_true]; exact (b.contDiff (n := 1)).comp contDiff_snd
    · simp only [h, if_false]; exact contDiff_const
  · split_ifs
    · exact image_eq_zero_of_notMem_tsupport hx
    · rfl
  · simp [Fin.succ_ne_zero]
  · by_cases h1 : a = 0 <;> by_cases h2 : b' = 0 <;> simp [h1, h2]
  · simpa using (b.integral_pos (μ := volume)).ne'

end QEG.PaperII.TubeConservation
