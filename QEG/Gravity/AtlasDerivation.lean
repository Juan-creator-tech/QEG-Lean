module

public import QEG.Generation
public import QEG.Gravity.AlphaStructure

/-!
# Quantum gravity, tanda 31: the tensor-product atlas of the primitive incidences (Paper III)

`AlphaStructure` uses the atlas `{0,1}³` with its Walsh characters and the generator
`Σᵢ P_{-,i}`. This file derives that atlas from the endpoint data of the three spatial incidences
(the endpoint-algebra exhaustion, the Dirichlet-to-Neumann form of one endpoint pair and the
primitive additivity of Paper III) and from the principle of generation.

* `endpoint_form`: a quadratic form on one endpoint pair that is invariant under the exchange of the
  endpoints and vanishes on the constant vector is `a (f(x) - f(x̄))`, a multiple of the odd
  projector;
* `flips_reach`, `closed_flips_univ`: the three endpoint exchanges reach every cell of `{0,1}³` from
  any cell, so a nonempty block closed under them is the whole cube;
* `walsh_factor`, `walsh_orthogonal`: the Walsh characters are products of one-direction
  characters, and they are orthogonal with norm `8`, so they are a basis of the functions on the
  cube: these are the tensor product of the functions on the three endpoint pairs;
* `atlas_generator`: with incidence coefficients physical before the directions are distinguished
  (`physical_initial_const`), the compressed generator `Σᵢ κᵢ(I - Tᵢ)` acts on `w_σ` as
  `2κ|σ|`.
-/

@[expose] public section

namespace QEG.Gravity.Atlas

open Finset QEG.Gravity.Alpha

/-- **Endpoint form.** On one endpoint pair, a quadratic form invariant under the endpoint
exchange that vanishes on the constant vector is `(K f)(x) = a (f x - f x̄)`, `a = K₁₁`. -/
theorem endpoint_form (K : Matrix Bool Bool ℝ) (hex : ∀ x y, K (!x) (!y) = K x y)
    (hconst : ∀ x, K x true + K x false = 0) (f : Bool → ℝ) (x : Bool) :
    K.mulVec f x = K true true * (f x - f (!x)) := by
  have hff : K false false = K true true := by simpa using hex true true
  have htf : K true false = -K true true := by linarith [hconst true]
  have hft : K false true = -K true true := by linarith [hconst false, hff]
  cases x <;> simp [Matrix.mulVec, dotProduct, hff, htf, hft] <;> ring

/-- Apply the exchange of the `i`-th endpoints when `b` is true. -/
def flipIf (b : Bool) (i : Fin 3) (c : Fin 3 → Bool) : Fin 3 → Bool := if b then flipAt c i else c

/-- **The three exchanges reach every cell.** -/
theorem flips_reach (c d : Fin 3 → Bool) :
    ∃ a b e : Bool, flipIf a 2 (flipIf b 1 (flipIf e 0 c)) = d := by
  revert c d; decide

/-- **A nonempty block closed under the exchanges is the whole cube.** -/
theorem closed_flips_univ (S : Set (Fin 3 → Bool)) (hS : ∀ c ∈ S, ∀ i, flipAt c i ∈ S)
    {c : Fin 3 → Bool} (hc : c ∈ S) (d : Fin 3 → Bool) : d ∈ S := by
  have hstep : ∀ (b : Bool) (i : Fin 3) (x : Fin 3 → Bool), x ∈ S → flipIf b i x ∈ S := by
    intro b i x hx; cases b
    · simpa [flipIf] using hx
    · simpa [flipIf] using hS x hx i
  obtain ⟨a, b, e, h⟩ := flips_reach c d
  rw [← h]
  exact hstep _ _ _ (hstep _ _ _ (hstep _ _ _ hc))

/-- One-direction character `(-1)^{s b}`. -/
def chi (s b : Bool) : ℝ := if s && b then -1 else 1

/-- **Tensor factorization.** The Walsh character is the product of the one-direction
characters. -/
theorem walsh_factor (σ c : Fin 3 → Bool) : walsh σ c = ∏ i, chi (σ i) (c i) := rfl

theorem chi_sum (s t : Bool) : ∑ b, chi s b * chi t b = if s = t then 2 else 0 := by
  cases s <;> cases t <;> simp [chi] <;> norm_num

/-- **Orthogonality of the Walsh characters.** `Σ_c w_σ(c) w_τ(c) = 8 δ_{στ}`: the eight
characters are an orthogonal basis of the functions on the cube, which are the tensor product of
the functions on the three endpoint pairs. -/
theorem walsh_orthogonal (σ τ : Fin 3 → Bool) :
    ∑ c, walsh σ c * walsh τ c = if σ = τ then 8 else 0 := by
  have h1 : ∀ c : Fin 3 → Bool, walsh σ c * walsh τ c = ∏ i, (chi (σ i) (c i) * chi (τ i) (c i)) := by
    intro c; rw [walsh_factor, walsh_factor, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.piFinset_univ]
  have hps := Finset.prod_univ_sum (fun _ : Fin 3 => (univ : Finset Bool))
    (fun i b => chi (σ i) b * chi (τ i) b)
  rw [← hps]
  simp only [chi_sum, Fin.prod_univ_three]
  have hiff : σ = τ ↔ (σ 0 = τ 0 ∧ σ 1 = τ 1 ∧ σ 2 = τ 2) := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
  rw [if_congr hiff rfl rfl]
  by_cases h0 : σ 0 = τ 0 <;> by_cases h1 : σ 1 = τ 1 <;> by_cases h2 : σ 2 = τ 2 <;>
    simp [h0, h1, h2] <;> norm_num

/-- **Primitive generator on the atlas.** With incidence coefficients `κᵢ` physical before the
directions are distinguished, `Σᵢ κᵢ (w_σ(c) - w_σ(cⁱ)) = 2κ|σ| w_σ(c)`. -/
theorem atlas_generator (κ : Fin 3 → ℝ) (hphys : QEG.Physical (QEG.initialStage (Fin 3)) κ)
    (σ c : Fin 3 → Bool) :
    ∑ i, κ i * (walsh σ c - walsh σ (flipAt c i)) = 2 * κ 0 * (wt σ : ℝ) * walsh σ c := by
  have hk : ∀ i, κ i = κ 0 := fun i => QEG.physical_initial_const κ hphys i 0
  have he := walsh_eigen σ c
  calc ∑ i, κ i * (walsh σ c - walsh σ (flipAt c i))
      = 2 * κ 0 * ∑ i, (walsh σ c - walsh σ (flipAt c i)) / 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hk i]; ring
    _ = 2 * κ 0 * (wt σ : ℝ) * walsh σ c := by rw [he]; ring

end QEG.Gravity.Atlas
