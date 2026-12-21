module

public import Mathlib

/-!
# Paper I, Proposition «Static Green response», stability of the tail under dressing

For an analytic dressing the restricted static symbol on `(τ, φ)` is `z|k|²(B + E(k))` with `B`
invertible (`det B = −¼`) and `E(k) = O(|k|²)`; its inverse is `(z|k|²)⁻¹(B⁻¹ + O(|k|²))`
(`dressed_inverse`), so the remainder has no infrared pole and the leading `1/r` tail is the
undressed one. The inverse Fourier transform of `|k|⁻²` and the shorter range of the remainder are
standard Fourier analysis (Hörmander).
-/

@[expose] public section

namespace QEG.PaperI.Tail

open Asymptotics Filter Topology

/-- **The dressed inverse differs from `B⁻¹` by `O(|k|²)`.** -/
theorem dressed_inverse {R : Type*} [NormedRing R] [CompleteSpace R] [HasSummableGeomSeries R]
    {X : Type*} [NormedAddCommGroup X] (B : Rˣ) (E : X → R)
    (hE : E =O[𝓝 0] fun k => ‖k‖ ^ 2) (hE0 : Tendsto E (𝓝 0) (𝓝 0)) :
    (fun k => Ring.inverse ((B : R) + E k) - ↑B⁻¹) =O[𝓝 0] fun k => ‖k‖ ^ 2 := by
  have h1 := (NormedRing.inverse_add_norm_diff_first_order B).comp_tendsto hE0
  have h2 : (fun k => ‖E k‖) =O[𝓝 0] fun k => ‖k‖ ^ 2 := hE.norm_left
  exact h1.trans h2

end QEG.PaperI.Tail
