module

public import QEG.Principle.UnificationChains
public import QEG.Unification.LorentzQuadratic

/-!
# Bridge: the neutral Lorentz condition is the invariance under the stage automorphisms

For `n ≥ 1`, invariance under the proper orthochronous Lorentz automorphisms of the frame stage
(`Principle.LorentzStageInv2`) is the neutral `Unification.LorentzInv2`: every proper orthochronous
Lorentz matrix is an automorphism of the stage (`mem_frame_stage`, Paper I Cor. 5.14, row 2734).
-/

@[expose] public section

namespace QEG.Unification

open Matrix QEG.PaperII QEG.Principle

theorem lorentzInv2_iff {n : ℕ} (hn : 1 ≤ n) (F : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    LorentzStageInv2 n (fun t : Tensor2 => F t.A) ↔ LorentzInv2 F := by
  constructor
  · intro h L hL hd h0 A hA
    have := h (lorentzUnit L hL) (mem_frame_stage hn L hL) (by rw [lorentzUnit_val]; exact hL)
      (by rw [lorentzUnit_val]; exact hd) (by rw [lorentzUnit_val]; exact h0) ⟨A⟩ hA
    simpa [tensor_smul_A, lorentzUnit_val] using this
  · intro h g _ hg hd h0 t ht
    show F ((g : Matrix (Fin 4) (Fin 4) ℝ) * t.A * (g : Matrix (Fin 4) (Fin 4) ℝ)ᵀ) = F t.A
    exact h _ hg hd h0 t.A ht

end QEG.Unification
