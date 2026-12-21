module

public import QEG.PaperI.Model

/-!
# Paper I: the Hessian of the action is natural under the relabellings that fix the state

By clause (a) the response pairing is a recorded scalar, so `resp (g·G) (g·h) = resp G h` for every
automorphism `g` of the stage (`CarrierModel.resp_natural`). Differentiating this identity at a
state `Ḡ` fixed by `g` gives the naturality of the Hessian, `D²S_Ḡ(g·h, g·k) = D²S_Ḡ(h, k)`. For
the flat carrier and a linear isometry `B` of its metric this is the invariance of the Hessian form
under the tensor pullback consumed by `O_natural_from_invariance`.
-/

@[expose] public section

namespace QEG.PaperI

/-- **Naturality of a second derivative under a linear symmetry fixing the base point.** If the
first derivative is natural, `DS (T x) ∘ T = DS x`, and `T x̄ = x̄`, then the second derivative at
`x̄` is invariant: `D²S (T h) (T k) = D²S h k`. -/
theorem hessian_natural_of_resp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (DS : E → E →L[ℝ] ℝ) (D2S : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) {xbar : E}
    (hnat : ∀ x h, DS (T x) (T h) = DS x h) (hfix : T xbar = xbar) (hD2 : HasFDerivAt DS D2S xbar)
    (h k : E) : D2S (T h) (T k) = D2S h k := by
  have heq : (fun x => (DS (T x)).comp T) = DS := by
    funext x; ext v; exact hnat x v
  have hD2' : HasFDerivAt DS D2S (T xbar) := by rw [hfix]; exact hD2
  have h1 : HasFDerivAt (fun x => (DS (T x)).comp T) ((ContinuousLinearMap.compL ℝ E E ℝ).flip T
      |>.comp (D2S.comp T)) xbar := by
    have hc : HasFDerivAt (fun x => DS (T x)) (D2S.comp T) xbar := hD2'.comp xbar T.hasFDerivAt
    exact (((ContinuousLinearMap.compL ℝ E E ℝ).flip T).hasFDerivAt).comp xbar hc
  rw [heq] at h1
  have := congrArg (fun L => L h k) (h1.unique hD2)
  simpa using this

namespace CarrierModel

variable (M : CarrierModel)

/-- **The Hessian of the history action is natural under the automorphisms fixing the state.**
For an automorphism `g` of the stage fixing `Ḡ` (for the flat carrier: a linear isometry of its
metric), `D²S_Ḡ(g·h, g·k) = D²S_Ḡ(h, k)`. -/
theorem hessian_natural (g : M.G) (hg : g ∈ M.Aut M.n) {Gbar : M.Cfg} (hfix : M.relab g Gbar = Gbar)
    (E' : M.Cfg →L[ℝ] M.Cfg →L[ℝ] ℝ) (hd : HasFDerivAt M.resp E' Gbar) (h k : M.Cfg) :
    E' (M.relab g h) (M.relab g k) = E' h k :=
  hessian_natural_of_resp M.resp E' (M.relab g) (fun x v => M.resp_natural g hg x v) hfix hd h k

end CarrierModel

end QEG.PaperI
