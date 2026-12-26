module

public import QEG.Gravity.AlphaStructure

@[expose] public section

/-!
# Paper III, Prop. 8.18: the Walsh characters on the cube (split from `CubeCochain`, which carries no
dependency on `QEG.Gravity`)
-/

namespace QEG.PaperIII

open Finset

open QEG.Gravity.Alpha in
/-- The vertex Laplacian of the cube, `(d₀*d₀ f)(c) = Σᵢ (f(c) - f(cⁱ))`, acts by `2|σ|`. -/
theorem cube_vertex_spectrum (σ c : Fin 3 → Bool) :
    ∑ i, (walsh σ c - walsh σ (flipAt c i)) = 2 * (wt σ : ℝ) * walsh σ c := by
  have := walsh_eigen σ c
  rw [← Finset.sum_div] at this
  linarith

open QEG.Gravity.Alpha in
theorem walsh_orthogonal (σ τ : Fin 3 → Bool) :
    ∑ c, walsh σ c * walsh τ c = if σ = τ then 8 else 0 := by
  have hfac : ∀ c, walsh σ c * walsh τ c =
      ∏ i, ((if σ i && c i then (-1 : ℝ) else 1) * (if τ i && c i then -1 else 1)) := by
    intro c; simp only [walsh, Finset.prod_mul_distrib]
  simp only [hfac]
  rw [← Fintype.prod_sum (fun i b => (if σ i && b then (-1 : ℝ) else 1) *
    (if τ i && b then -1 else 1))]
  have hterm : ∀ i, ∑ b : Bool, (if σ i && b then (-1 : ℝ) else 1) *
      (if τ i && b then -1 else 1) = if σ i = τ i then 2 else 0 := by
    intro i
    cases σ i <;> cases τ i <;> norm_num
  simp only [hterm]
  split_ifs with h
  · subst h; norm_num
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hc; exact h (funext fun i => not_not.mp (not_exists.mp hc i))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])


end QEG.PaperIII
