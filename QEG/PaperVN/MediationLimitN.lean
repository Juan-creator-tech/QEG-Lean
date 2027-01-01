module

public import Mathlib
public import QEG.PaperI.Locality
public import QEG.PaperVN.MediationN

/-!
# Paper V, Corollary 14.12: the continuum limit of the resolved response

At resolution `ℓ` the infinitesimal response of the fixed-connectivity Hamiltonian at a point is
a fixed smooth (polynomial) function `Φ` of the local data of the terms meeting it: the carrier
value, the edge strains (first differences along the edge vectors `u k`) and the plaquette
holonomies (the alternate sums around the plaquettes spanned by `ℓv i`, `ℓw i`). On a regular
chart:

* `resp_collar`: the resolved response depends only on the carrier in the ball of radius `Rℓ`
  (the scale conversion of the collar);
* `resp_limit`: for every `C²` configuration the resolved response converges as `ℓ → 0⁺` to the
  continuum response `Φ(G, DG·u, D²G(v, w))` (derived, not assumed);
* `cont_mediation`, `cont_regular`: the continuum response is regionally mediated and depends
  smoothly on smooth families (`RegularOp`);
* `regional_mediation_cont`: hence germ locality and, with the cited Peetre–Slovák theorem, the
  locally finite-order representative of Paper I Thm 4.12.
-/

@[expose] public section
namespace QEG.PaperVN.MediationLimit
open Filter Topology Asymptotics

variable {E F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup N] [NormedSpace ℝ N] {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Edge strain at resolution `ℓ`. -/
noncomputable def D1 (ℓ : ℝ) (G : E → F) (x u : E) : F := ℓ⁻¹ • (G (x + ℓ • u) - G x)

/-- Plaquette holonomy (alternate sum around the plaquette spanned by `ℓv`, `ℓw`). -/
noncomputable def D2 (ℓ : ℝ) (G : E → F) (x v w : E) : F :=
  (ℓ ^ 2)⁻¹ • (G (x + ℓ • (2 • v + 2 • w)) + G (x + ℓ • (v + w))
    - G (x + ℓ • (2 • v + w)) - G (x + ℓ • (v + 2 • w)))

/-- The resolved response. -/
noncomputable def Resp (Φ : F × (κ → F) × (ι → F) → N) (u : κ → E) (v w : ι → E)
    (ℓ : ℝ) (G : E → F) (x : E) : N :=
  Φ (G x, fun k => D1 ℓ G x (u k), fun i => D2 ℓ G x (v i) (w i))

/-- The continuum response. -/
noncomputable def Cont (Φ : F × (κ → F) × (ι → F) → N) (u : κ → E) (v w : ι → E)
    (G : E → F) (x : E) : N :=
  Φ (G x, fun k => fderiv ℝ G x (u k), fun i => fderiv ℝ (fderiv ℝ G) x (v i) (w i))

lemma stencil_mem {R ℓ : ℝ} (hℓ : 0 < ℓ) {x a : E} (ha : ‖a‖ < R) :
    x + ℓ • a ∈ Metric.ball x (R * ℓ) := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hℓ.le]
  nlinarith [norm_nonneg a]

lemma nsmul2_norm (v : E) : ‖(2 : ℕ) • v‖ ≤ 2 * ‖v‖ := by
  simpa using norm_nsmul_le (n := 2) (a := v)

/-- **Collar at resolution `ℓ`** (scale conversion): if every edge vector has norm `< R` and every
plaquette has `2‖v‖ + 2‖w‖ < R`, the resolved response at `x` depends only on the carrier in the
ball of radius `Rℓ`. -/
theorem resp_collar (Φ : F × (κ → F) × (ι → F) → N) (u : κ → E) (v w : ι → E) {R : ℝ}
    (hR : 0 < R) (hu : ∀ k, ‖u k‖ < R) (hvw : ∀ i, 2 * ‖v i‖ + 2 * ‖w i‖ < R) :
    ∀ ℓ > 0, ∀ x (G G' : E → F), (∀ y ∈ Metric.ball x (R * ℓ), G y = G' y) →
      Resp Φ u v w ℓ G x = Resp Φ u v w ℓ G' x := by
  intro ℓ hℓ x G G' h
  have h0 : G x = G' x := h x (Metric.mem_ball_self (mul_pos hR hℓ))
  have hp : ∀ a : E, ‖a‖ < R → G (x + ℓ • a) = G' (x + ℓ • a) := fun a ha => h _ (stencil_mem hℓ ha)
  have n1 := fun i => nsmul2_norm (v i)
  have n2 := fun i => nsmul2_norm (w i)
  unfold Resp D1 D2
  congr 1
  refine Prod.ext h0 (Prod.ext ?_ ?_)
  · funext k; simp only; rw [hp _ (hu k), h0]
  · funext i; simp only
    have a1 : ‖2 • v i + 2 • w i‖ < R :=
      lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (n1 i) (n2 i))) (hvw i)
    have a2 : ‖v i + w i‖ < R := by
      have := norm_add_le (v i) (w i); nlinarith [hvw i, norm_nonneg (v i), norm_nonneg (w i)]
    have a3 : ‖2 • v i + w i‖ < R := by
      have := norm_add_le (2 • v i) (w i); nlinarith [hvw i, n1 i, norm_nonneg (w i)]
    have a4 : ‖v i + 2 • w i‖ < R := by
      have := norm_add_le (v i) (2 • w i); nlinarith [hvw i, n2 i, norm_nonneg (v i)]
    rw [hp _ a1, hp _ a2, hp _ a3, hp _ a4]

/-- First differences of a differentiable configuration converge to the derivative. -/
theorem D1_limit {G : E → F} {x : E} (hG : DifferentiableAt ℝ G x) (u : E) :
    Tendsto (fun ℓ => D1 ℓ G x u) (𝓝[>] 0) (𝓝 (fderiv ℝ G x u)) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hg : HasDerivAt (fun t : ℝ => G (x + t • u)) (fderiv ℝ G x u) 0 := by
    have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • u) := by simpa using hG.hasFDerivAt
    exact hG0.comp_hasDerivAt (0 : ℝ) hline
  have := hg.tendsto_slope_zero_right
  simpa [D1, zero_add, zero_smul, add_zero] using this

/-- Plaquette alternate sums of a `C²` configuration converge to the second derivative. -/
theorem D2_limit {G : E → F} (hG : ContDiff ℝ 2 G) (x v w : E) :
    Tendsto (fun ℓ => D2 ℓ G x v w) (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ G) x v w)) := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hd' : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have ho := Convex.isLittleO_alternate_sum_square (s := Set.univ) (f := G)
    (f' := fderiv ℝ G) (f'' := fderiv ℝ (fderiv ℝ G) x) convex_univ
    (fun y _ => (hd y).hasFDerivAt) (Set.mem_univ x)
    (by rw [interior_univ]; exact (hd' x).hasFDerivAt.hasFDerivWithinAt) (v := v) (w := w)
    (by simp) (by simp)
  have ht := ho.tendsto_inv_smul_nhds_zero
  have hev : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), D2 ℓ G x v w - fderiv ℝ (fderiv ℝ G) x v w =
      (ℓ ^ 2)⁻¹ • (G (x + ℓ • (2 • v + 2 • w)) + G (x + ℓ • (v + w))
        - G (x + ℓ • (2 • v + w)) - G (x + ℓ • (v + 2 • w))
        - ℓ ^ 2 • fderiv ℝ (fderiv ℝ G) x v w) := by
    filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
    have h2 : ℓ ^ 2 ≠ 0 := by positivity
    rw [smul_sub, smul_smul, inv_mul_cancel₀ h2, one_smul]; rfl
  have := (ht.congr' (hev.mono fun _ h => h.symm))
  simpa using this.add_const (fderiv ℝ (fderiv ℝ G) x v w)

/-- **The continuum limit exists** (derived): for every `C²` configuration the resolved response
converges to the continuum response as `ℓ → 0⁺`. -/
theorem resp_limit (Φ : F × (κ → F) × (ι → F) → N) (hΦ : Continuous Φ) (u : κ → E)
    (v w : ι → E) {G : E → F} (hG : ContDiff ℝ 2 G) (x : E) :
    Tendsto (fun ℓ => Resp Φ u v w ℓ G x) (𝓝[>] 0) (𝓝 (Cont Φ u v w G x)) := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  refine (hΦ.tendsto _).comp ?_
  refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_pi_nhds.2 fun k => D1_limit (hd x) (u k)
  · exact tendsto_pi_nhds.2 fun i => D2_limit hG x (v i) (w i)

/-- **Regional mediation of the continuum response** (Paper I Def 4.11): it depends on the carrier
only through its germ at the point. -/
theorem cont_mediation (Φ : F × (κ → F) × (ι → F) → N) (u : κ → E) (v w : ι → E) :
    QEG.PaperI.RegionalMediation (Cont Φ u v w) := by
  intro U hU x hx G G' hGG'
  have hev : G =ᶠ[𝓝 x] G' := Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => hGG' y hy
  have h1 : fderiv ℝ G x = fderiv ℝ G' x := hev.fderiv_eq
  have hev2 : fderiv ℝ G =ᶠ[𝓝 x] fderiv ℝ G' := hev.eventuallyEq_nhds.mono fun _ hy => hy.fderiv_eq
  have h2 : fderiv ℝ (fderiv ℝ G) x = fderiv ℝ (fderiv ℝ G') x := hev2.fderiv_eq
  unfold Cont; rw [hev.eq_of_nhds, h1, h2]

lemma top_succ : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact le_of_eq (by norm_cast)

/-- **Regular smooth dependence** (Slovák): a smooth family of configurations gives a smooth family
of continuum responses, when `Φ` is smooth (the terms are polynomial in the local data). -/
theorem cont_regular (Φ : F × (κ → F) × (ι → F) → N) (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (u : κ → E) (v w : ι → E) : QEG.PaperI.RegularOp (Cont Φ u v w) := by
  intro Gt hGt
  have hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × E => Gt p.1 p.2) := hGt
  have hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × E => fderiv ℝ (Gt p.1) p.2) :=
    ContDiff.fderiv (f := fun (p : ℝ × E) (y : E) => Gt p.1 y) (g := Prod.snd)
      (hGt.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd top_succ
  have hB2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : ℝ × E) (y : E) => fderiv ℝ (Gt p.1) y) :=
    ContDiff.fderiv (f := fun (q : (ℝ × E) × E) (y : E) => Gt q.1.1 y) (g := Prod.snd)
      (hGt.comp (contDiff_fst.fst.fst.prodMk contDiff_snd)) contDiff_snd top_succ
  have hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (Gt p.1)) p.2) :=
    ContDiff.fderiv (f := fun (p : ℝ × E) (y : E) => fderiv ℝ (Gt p.1) y) (g := Prod.snd)
      hB2 contDiff_snd top_succ
  refine hΦ.comp (hA.prodMk (ContDiff.prodMk ?_ ?_))
  · exact contDiff_pi.2 fun k => hB.clm_apply contDiff_const
  · exact contDiff_pi.2 fun i => (hC.clm_apply contDiff_const).clm_apply contDiff_const

/-- **Corollary 14.12, assembled**: at resolution `ℓ` the response is local on the ball of radius
`Rℓ`; on every `C²` configuration it converges to the continuum response; the continuum response is
regionally mediated, germ local, regular, and (Paper I Thm 4.12 with the cited Peetre–Slovák
theorem) locally of finite order. -/
theorem regional_mediation_cont [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hPS : QEG.PaperI.Cited.PeetreSlovak (E := E) (F := F) (N := N))
    (Φ : F × (κ → F) × (ι → F) → N) (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (u : κ → E) (v w : ι → E) {R : ℝ} (hR : 0 < R) (hu : ∀ k, ‖u k‖ < R)
    (hvw : ∀ i, 2 * ‖v i‖ + 2 * ‖w i‖ < R) :
    (∀ ℓ > 0, ∀ x (G G' : E → F), (∀ y ∈ Metric.ball x (R * ℓ), G y = G' y) →
      Resp Φ u v w ℓ G x = Resp Φ u v w ℓ G' x) ∧
    (∀ G : E → F, ContDiff ℝ 2 G → ∀ x,
      Tendsto (fun ℓ => Resp Φ u v w ℓ G x) (𝓝[>] 0) (𝓝 (Cont Φ u v w G x))) ∧
    QEG.PaperI.RegionalMediation (Cont Φ u v w) ∧ QEG.PaperI.GermLocal (Cont Φ u v w) ∧
    QEG.PaperI.RegularOp (Cont Φ u v w) ∧
    ∀ (x : E) (G₀ : E → F), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₀ →
      ∃ (s r : ℕ) (ε : ℝ) (W : Set E), 0 < ε ∧ W ∈ 𝓝 x ∧
      ∀ G G' : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G' →
        (∀ y ∈ W, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G y - iteratedFDeriv ℝ i G₀ y‖ < ε) →
        (∀ y ∈ W, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G' y - iteratedFDeriv ℝ i G₀ y‖ < ε) →
        ∀ y ∈ W, (∀ i ≤ s, iteratedFDeriv ℝ i G y = iteratedFDeriv ℝ i G' y) →
          Cont Φ u v w G y = Cont Φ u v w G' y :=
  ⟨resp_collar Φ u v w hR hu hvw, fun _ hG x => resp_limit Φ hΦ.continuous u v w hG x,
    cont_mediation Φ u v w, QEG.PaperI.mediation_germ_local (cont_mediation Φ u v w),
    cont_regular Φ hΦ u v w,
    fun x G₀ hG₀ => QEG.PaperI.mediation_finite_order hPS (cont_mediation Φ u v w)
      (cont_regular Φ hΦ u v w) x G₀ hG₀⟩

end QEG.PaperVN.MediationLimit
