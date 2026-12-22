module

public import QEG.PaperI.Model
public import QEG.PaperI.FreeFall

/-!
# Paper I, Corollary «Inertia and free fall»: the source annihilates the relabellings, on the model

Proof of the corollary, first step, on the model of the principle: by relabelling invariance of the
carrier action (master theorem 3, `relabelling_naturality_model`) and the sourced law
`D𝒮_G(h) + ⟨J, h⟩ = 0`, the source annihilates the first-order action of every family of
automorphisms through `G`: `⟨J, v⟩ = 0` (`coupling_annihilates_relabellings`), i.e.
`∇_μ J^{μν} = 0` for the full carrier configuration `G`.
-/

@[expose] public section

namespace QEG.PaperI

namespace CarrierModel

variable (M : CarrierModel)

/-- **The source is conserved with respect to the full carrier configuration.** On an open
star-shaped region `s` of regular configurations, let `𝒮` be the history action (`D𝒮 = 𝓔`,
normalized so that the automorphisms used preserve it at the reference state). If `G ∈ s` satisfies
the sourced law `𝓔_G(h) + ⟨J, h⟩ = 0` and `g_t` is a family of automorphisms of the stage
preserving `s`, with `g_0 = 1` and first-order action `v` at `G`, then `⟨J, v⟩ = 0`. -/
theorem source_annihilates_relabellings (s : Set M.Cfg) (hs : IsOpen s) (G₀ : M.Cfg)
    (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s) (S : M.Cfg → ℝ)
    (hS : ∀ G ∈ s, HasFDerivAt S (M.resp G) G) (g : ℝ → M.G) (hg : ∀ t, g t ∈ M.Aut M.n)
    (hgs : ∀ t, ∀ G ∈ s, M.relab (g t) G ∈ s) (hnorm : ∀ t, S (M.relab (g t) G₀) = S G₀)
    {G : M.Cfg} (hG : G ∈ s) (hg0 : M.relab (g 0) G = G) {v : M.Cfg}
    (hv : HasDerivAt (fun t => M.relab (g t) G) v 0) (pair : M.Cfg → ℝ)
    (hlaw : ∀ h, M.resp G h + pair h = 0) : pair v = 0 :=
  coupling_annihilates_relabellings S (M.resp G) G (hS G hG) pair hlaw
    (fun t => M.relab (g t) G) v hg0 hv
    (fun t => M.relabelling_naturality_model s hs G₀ hstar hG₀ S hS (g t) (hg t) (hgs t)
      (hnorm t) hG)

/-- **Naturality of the history action up to a constant**: for an automorphism preserving the open
star-shaped region `s`, `𝒮(gG) − 𝒮(G)` is constant on `s` (its differential vanishes by the
naturality of the response). -/
theorem action_natural_const (s : Set M.Cfg) (hs : IsOpen s) (G₀ : M.Cfg)
    (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s) (S : M.Cfg → ℝ)
    (hS : ∀ G ∈ s, HasFDerivAt S (M.resp G) G) (g : M.G) (hg : g ∈ M.Aut M.n)
    (hgs : ∀ G ∈ s, M.relab g G ∈ s) {G : M.Cfg} (hG : G ∈ s) :
    S (M.relab g G) - S G = S (M.relab g G₀) - S G₀ := by
  have hd : ∀ x ∈ s, HasFDerivAt (fun G => S (M.relab g G) - S G) (0 : M.Cfg →L[ℝ] ℝ) x := by
    intro x hx
    have h1 := (hS _ (hgs x hx)).comp x (M.relab g).hasFDerivAt
    have h2 := h1.sub (hS x hx)
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, M.resp_natural g hg, sub_self]
  exact hs.is_const_of_fderiv_eq_zero (hstar.isPathConnected hG₀).isConnected.isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).fderiv) hG hG₀

/-- **The source annihilates the relabellings, with the stationary carrier as reference** (no
normalization needed): if the reference state `Ḡ ∈ s` is stationary, `𝓔_Ḡ = 0`, and the family `g_t`
has a first-order action at `Ḡ` as well, then `⟨J, v⟩ = 0` at every sourced `G ∈ s`. -/
theorem source_annihilates_stationary (s : Set M.Cfg) (hs : IsOpen s) (Gb : M.Cfg)
    (hstar : StarConvex ℝ Gb s) (hGb : Gb ∈ s) (hstat : M.resp Gb = 0) (S : M.Cfg → ℝ)
    (hS : ∀ G ∈ s, HasFDerivAt S (M.resp G) G) (g : ℝ → M.G) (hg : ∀ t, g t ∈ M.Aut M.n)
    (hgs : ∀ t, ∀ G ∈ s, M.relab (g t) G ∈ s) (hg0 : M.relab (g 0) = ContinuousLinearMap.id ℝ M.Cfg)
    {vb : M.Cfg} (hvb : HasDerivAt (fun t => M.relab (g t) Gb) vb 0)
    {G : M.Cfg} (hG : G ∈ s) {v : M.Cfg} (hv : HasDerivAt (fun t => M.relab (g t) G) v 0)
    (pair : M.Cfg → ℝ) (hlaw : ∀ h, M.resp G h + pair h = 0) : pair v = 0 := by
  -- `t ↦ 𝒮(g_t G) = 𝒮(G) + (𝒮(g_t Ḡ) − 𝒮(Ḡ))`
  have hfun : (fun t => S (M.relab (g t) G)) = fun t => S G + (S (M.relab (g t) Gb) - S Gb) := by
    funext t
    have := M.action_natural_const s hs Gb hstar hGb S hS (g t) (hg t) (hgs t) hG
    linarith
  have hb : HasDerivAt (fun t => S (M.relab (g t) Gb)) (M.resp Gb vb) 0 := by
    exact (hS Gb hGb).comp_hasDerivAt_of_eq (0 : ℝ) hvb (by rw [hg0]; rfl)
  rw [hstat, ContinuousLinearMap.zero_apply] at hb
  have h1 : HasDerivAt (fun t => S (M.relab (g t) G)) 0 0 := by
    rw [hfun]; simpa using (hb.sub_const (S Gb)).const_add (S G)
  have h2 : HasDerivAt (fun t => S (M.relab (g t) G)) (M.resp G v) 0 := by
    exact (hS G hG).comp_hasDerivAt_of_eq (0 : ℝ) hv (by rw [hg0]; rfl)
  have := h2.unique h1
  have := hlaw v
  linarith

end CarrierModel

end QEG.PaperI
