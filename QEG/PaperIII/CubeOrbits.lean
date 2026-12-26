module

public import Mathlib

/-!
# Paper III, Lemma 7.15: classification of the cubic incidence operators

On `ℓ²(ℤ₂³)`, with `T_u` the translation by `u` and `A_r = Σ_{|u| = r} (I − T_u)` the orbit
Laplacians, every translation-invariant operator invariant under the permutations of the three
axes that annihilates the mean is `a₁A₁ + a₂A₂ + a₃A₃` (`cubic_classification`). Translation
invariance makes it a convolution `M x y = m(x + y)`; the axis permutations act transitively on
each Hamming weight (`perm_orbit`), so `m` depends on the weight only; the mean condition fixes the
diagonal, `m₀ = −(3m₁ + 3m₂ + m₃)`, and `a_r = −m_r`. Axis reversals act trivially on the
translations of `ℤ₂³` (they conjugate `T_u` to itself), so only the permutations enter. The
eigenvalues on the Walsh characters are `orbit_eigenvalues` (`PaperIII/TraceShear`).
-/

@[expose] public section

open Matrix Finset

namespace QEG.PaperIII.Cube

/-- the cube `ℤ₂³` -/
abbrev V := Fin 3 → ZMod 2

/-- Hamming weight -/
def wt (u : V) : ℕ := (univ.filter fun i => u i ≠ 0).card

/-- translation, `(T u f)(x) = f(x + u)` -/
def T (u : V) : Matrix V V ℝ := fun x y => if y = x + u then 1 else 0

/-- orbit Laplacian of weight `r` -/
noncomputable def A (r : ℕ) : Matrix V V ℝ := ∑ u ∈ univ.filter (fun u => wt u = r), (1 - T u)

theorem add_self' : ∀ x : V, x + x = 0 := by decide

theorem perm_orbit : ∀ u v : V, wt u = wt v → ∃ σ : Equiv.Perm (Fin 3), v = u ∘ σ := by decide

theorem wt_eq_zero : ∀ w : V, wt w = 0 ↔ w = 0 := by decide

theorem wt_le : ∀ w : V, wt w ≤ 3 := by decide

theorem A_apply (r : ℕ) (x y : V) :
    A r x y = (if x = y then ((univ.filter fun u : V => wt u = r).card : ℝ) else 0) -
      if wt (x + y) = r then 1 else 0 := by
  have hc : ∀ u : V, (y = x + u) ↔ (u = x + y) := fun u => by
    constructor
    · rintro rfl; rw [← add_assoc, add_self', zero_add]
    · rintro rfl; rw [← add_assoc, add_self', zero_add]
  simp only [A, Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply, T, sum_sub_distrib, hc]
  rw [sum_ite_eq']
  by_cases h : x = y <;> simp [h, mem_filter]

/-- representatives of the weights -/
def rep (r : ℕ) : V := fun i => if (i : ℕ) < r then 1 else 0

theorem wt_rep1 : wt (rep 1) = 1 := by decide
theorem wt_rep2 : wt (rep 2) = 2 := by decide
theorem wt_rep3 : wt (rep 3) = 3 := by decide

theorem card1 : ((univ.filter fun u : V => wt u = 1).card) = 3 := by decide
theorem card2 : ((univ.filter fun u : V => wt u = 2).card) = 3 := by decide
theorem card3 : ((univ.filter fun u : V => wt u = 3).card) = 1 := by decide

/-- a sum over the cube of a function of the weight -/
theorem sum_weight (g : ℕ → ℝ) : ∑ w : V, g (wt w) = g 0 + 3 * g 1 + 3 * g 2 + g 3 := by
  have fib : ∀ k, ∑ w ∈ univ.filter (fun w : V => wt w = k), g (wt w) =
      ((univ.filter fun w : V => wt w = k).card : ℝ) * g k := fun k => by
    rw [Finset.sum_congr rfl (fun w hw => by rw [(mem_filter.1 hw).2]), sum_const, nsmul_eq_mul]
  have c0 : (univ.filter fun u : V => wt u = 0).card = 1 := by decide
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range 4) (g := wt)
    (fun w _ => mem_range.2 (Nat.lt_succ_of_le (wt_le w)))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, fib, c0, card1, card2, card3]
  push_cast; ring

/-- **Lemma 7.15**: a translation-invariant, axis-symmetric operator on `ℓ²(ℤ₂³)` that annihilates
the mean is `a₁A₁ + a₂A₂ + a₃A₃`. -/
theorem cubic_classification (M : Matrix V V ℝ) (htr : ∀ x y u : V, M (x + u) (y + u) = M x y)
    (hperm : ∀ (σ : Equiv.Perm (Fin 3)) (x y : V), M (x ∘ σ) (y ∘ σ) = M x y)
    (hmean : M *ᵥ (fun _ => 1) = 0) :
    ∃ a : Fin 3 → ℝ, M = ∑ r : Fin 3, a r • A ((r : ℕ) + 1) := by
  set m : V → ℝ := fun w => M 0 w with hmdef
  have hM : ∀ x y, M x y = m (x + y) := fun x y => by
    rw [hmdef]; dsimp only
    rw [← htr x y x, add_self', add_comm]
  have hw : ∀ w w', wt w = wt w' → m w = m w' := fun w w' h => by
    obtain ⟨σ, rfl⟩ := perm_orbit w w' h
    rw [hmdef]; dsimp only
    have := hperm σ 0 w
    rw [show (0 : V) ∘ σ = 0 from rfl] at this
    exact this.symm
  have hrep : ∀ w, m w = m (rep (wt w)) := fun w => hw _ _ (by
    rcases Nat.lt_or_ge (wt w) 4 with h | h
    · interval_cases hk : wt w <;> decide
    · exact absurd (wt_le w) (by omega))
  have h0 : m 0 = -(3 * m (rep 1) + 3 * m (rep 2) + m (rep 3)) := by
    have := congrFun hmean 0
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at this
    have e : ∑ w : V, M 0 w = m (rep 0) + 3 * m (rep 1) + 3 * m (rep 2) + m (rep 3) :=
      (Finset.sum_congr rfl fun w _ => hrep w).trans (sum_weight (fun k => m (rep k)))
    rw [e] at this
    have hr0 : m (rep 0) = m 0 := rfl
    rw [hr0] at this
    linarith
  refine ⟨fun r => -m (rep ((r : ℕ) + 1)), ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A_apply, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, card1, card2, card3]
  rw [hM]
  by_cases hxy : x = y
  · subst hxy
    rw [add_self', h0]
    have hw0 : wt (0 : V) = 0 := by decide
    simp [hw0]
    ring
  · have hne : x + y ≠ 0 := fun h => hxy (by
      have := congrArg (· + y) h; simpa [add_assoc, add_self'] using this)
    have hk0 : wt (x + y) ≠ 0 := fun h => hne ((wt_eq_zero _).1 h)
    have hk3 := wt_le (x + y)
    have hk1 : 1 ≤ wt (x + y) := Nat.pos_of_ne_zero hk0
    rw [hrep (x + y)]
    simp only [hxy, ite_false]
    interval_cases hk : wt (x + y) <;> simp

/-- **Lemma 7.15, primitive locality**: if `a₁A₁ + a₂A₂ + a₃A₃` has the eigenvalue `2κk` on every Walsh
character of weight `k = 1, 2, 3` (`atlas_spectrum`, Theorem 7.13), with the orbit eigenvalues
`λ_k = 2a₁k + 2a₂k(3 − k) + a₃(1 − (−1)^k)` (`orbit_eigenvalues`), then `a₁ = κ`, `a₂ = a₃ = 0`. -/
theorem primitive_locality (a : Fin 3 → ℝ) (κ : ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → 2 * a 0 * k + 2 * a 1 * k * (3 - k) + a 2 * (1 - (-1) ^ k) = 2 * κ * k) :
    a 0 = κ ∧ a 1 = 0 ∧ a 2 = 0 := by
  have e1 := h 1 le_rfl (by norm_num)
  have e2 := h 2 (by norm_num) (by norm_num)
  have e3 := h 3 (by norm_num) le_rfl
  norm_num at e1 e2 e3
  refine ⟨by linarith, by linarith, by linarith⟩

end QEG.PaperIII.Cube
