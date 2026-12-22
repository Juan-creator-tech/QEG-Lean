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

end CarrierModel

end QEG.PaperI
