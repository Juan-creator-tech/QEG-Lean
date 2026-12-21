module

public import QEG.PaperI.TensorPole
public import QEG.PaperI.Symbol

/-!
# Paper I, Theorem «Carrier-determined primitive tensor pole»: the gauge identity from the Hessian

`hessian_annihilates_relabellings` gives `D²S(h, ℒ_ζ Ḡ) = 0`; on the flat carrier the relabelling
generator has symbol `i (k ⊙ ζ)`, so `symbol_annihilation` gives `𝕂(k) (k ⊙ ζ) = 0`, and
`gauge_of_symbol` turns this into the gauge identity consumed by `tensor_pole`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.FPGeneral QEG.TT

variable {n : ℕ}

/-- The symbol of the relabelling generator `ζ ↦ ℒ_ζ Ḡ` on the flat carrier: `k ⊙ ζ`, as a matrix
from covector components to symmetric-tensor components. -/
def gaugeSym (k : Idx n → ℝ) : Matrix (Idx n × Idx n) (Idx n) ℝ :=
  fun i a => (if a = i.2 then k i.1 else 0) + (if a = i.1 then k i.2 else 0)

theorem gaugeSym_mulVec (k ζ : Idx n → ℝ) :
    gaugeSym k *ᵥ ζ = fun i => gaugeM k ζ i.1 i.2 := by
  funext i
  simp only [gaugeSym, mulVec, dotProduct, gaugeM, Matrix.add_apply, vecMulVec_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  ring

/-- **The gauge identity of the tensor pole, from the symbol.** If the Hessian symbol `𝕂(k)`
(real, symmetric on symmetric-tensor components) represents the quadratic symbol `symbolQ c` and
annihilates the relabelling symbol `ℓ(k) = i (k ⊙ ·)` (`symbol_annihilation`), then the symbol
satisfies the gauge identity `hgauge` of `tensor_pole`. -/
theorem gauge_of_symbol (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (hKs : ∀ k, (K k)ᵀ = K k)
    (hann : ∀ k, (K k).map (fun x : ℝ => (x : ℂ)) * (Complex.I • (gaugeSym k).map (fun x : ℝ => (x : ℂ)))
      = 0) :
    ∀ (k ξ : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k (H + gaugeM k ξ) - symbolQ c k H - symbolQ c k (gaugeM k ξ) = 0 := by
  intro k ξ H _
  -- the real annihilation `𝕂(k) (k ⊙ ξ) = 0`
  have hreal : K k * gaugeSym k = 0 := by
    have h := hann k
    rw [Matrix.mul_smul] at h
    have h' : (K k).map (fun x : ℝ => (x : ℂ)) * (gaugeSym k).map (fun x : ℝ => (x : ℂ)) = 0 := by
      have := (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero; exact this
    have h'' : (K k * gaugeSym k).map Complex.ofRealHom = 0 := by
      rw [Matrix.map_mul]; exact h'
    ext i j
    have := congrFun (congrFun h'' i) j
    simpa using this
  have hv : ∀ i, (∑ j, K k i j * gaugeM k ξ j.1 j.2) = 0 := by
    intro i
    have := congrFun (congrArg (fun A => A *ᵥ ξ) hreal) i
    simp only [← Matrix.mulVec_mulVec, gaugeSym_mulVec, Matrix.zero_mulVec, Pi.zero_apply] at this
    simpa [mulVec, dotProduct] using this
  rw [hQ, hQ, hQ]
  -- `Q(H+X) − Q(H) − Q(X) = Σ H K X + Σ X K H = 2 Σ H (K X)`
  have hsym : ∀ i j, K k i j = K k j i := fun i j => by
    have := congrFun (congrFun (hKs k) j) i; simpa [transpose_apply] using this
  have e1 : (∑ i, ∑ j, gaugeM k ξ i.1 i.2 * K k i j * H j.1 j.2) =
      ∑ j, H j.1 j.2 * ∑ i, K k j i * gaugeM k ξ i.1 i.2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym]; ring
  have e2 : (∑ i, ∑ j, H i.1 i.2 * K k i j * gaugeM k ξ j.1 j.2) =
      ∑ i, H i.1 i.2 * ∑ j, K k i j * gaugeM k ξ j.1 j.2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp only [Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [e1, e2]
  simp only [hv, mul_zero, Finset.sum_const_zero]
  ring

/-- **Theorem «Carrier-determined primitive tensor pole and linear seed», composed.** The degree-two
Hessian symbol, invariant under the isometries of the flat carrier (naturality) and annihilating the
relabelling symbol (`symbol_annihilation` on `hessian_annihilates_relabellings`), is a multiple of
the Fierz–Pauli symbol. -/
theorem tensor_pole_from_hessian (hFFT : Cited.FFTOrthogonalSymbols) (hdet : (Gm n).det ≠ 0)
    (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (hO : ∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * Gm n * B = Gm n → ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      Hᵀ = H → symbolQ c (B *ᵥ k) (B * H * Bᵀ) = symbolQ c k H)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (hKs : ∀ k, (K k)ᵀ = K k)
    (hann : ∀ k, (K k).map (fun x : ℝ => (x : ℂ)) *
      (Complex.I • (gaugeSym k).map (fun x : ℝ => (x : ℂ))) = 0) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k H = u * Lgen (M := Gm n) ![-1, 2, -2, 1] k H :=
  tensor_pole hFFT hdet c hO (gauge_of_symbol c K hQ hKs hann)

end QEG.PaperI
