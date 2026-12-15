module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 6: geodesic free fall of a small source

On a world tube the conserved source gives, for its moments `M^{αβ}(t)` (symmetric), its
centre `z(t)` (with `z⁰ = t`) and the connection `Γ` at the centre, the two balance laws

* `d M^{0ν}/dt = -Γ^ν_{αβ} M^{αβ}`,
* `d (z^λ M^{0ν})/dt = M^{λν} - z^λ Γ^ν_{αβ} M^{αβ}`

(to leading order in the size of the tube). `geodesic_of_moments` derives from them
`M^{λν} = ż^λ ż^ν M^{00}` and, when the monopole `M^{00}` is nonzero, the geodesic equation
`z̈^ν + Γ^ν_{αβ} ż^α ż^β - ż^ν Γ^0_{αβ} ż^α ż^β = 0`, in which the monopole has cancelled:
the passive response does not depend on the inertia.
-/

namespace QEG.PaperII

/-- **Geodesic free fall of a small source.** -/
theorem geodesic_of_moments
    (z v acc : ℝ → Fin 4 → ℝ) (M : ℝ → Fin 4 → Fin 4 → ℝ) (Mdot : ℝ → Fin 4 → ℝ)
    (Γ : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hz0 : ∀ s, z s 0 = s)
    (hz : ∀ s ν, HasDerivAt (fun r => z r ν) (v s ν) s)
    (hv : ∀ s ν, HasDerivAt (fun r => v r ν) (acc s ν) s)
    (hMs : ∀ s a b, M s a b = M s b a)
    (hM : ∀ s ν, HasDerivAt (fun r => M r 0 ν) (Mdot s ν) s)
    (h1 : ∀ s ν, Mdot s ν = -∑ α, ∑ β, Γ s ν α β * M s α β)
    (h2 : ∀ s l ν, HasDerivAt (fun r => z r l * M r 0 ν)
      (M s l ν - z s l * ∑ α, ∑ β, Γ s ν α β * M s α β) s)
    (t : ℝ) (hM0 : M t 0 0 ≠ 0) (ν : Fin 4) :
    acc t ν + ∑ α, ∑ β, Γ t ν α β * v t α * v t β
      - v t ν * ∑ α, ∑ β, Γ t 0 α β * v t α * v t β = 0 := by
  -- the time component of the velocity is one
  have hv0 : ∀ s, v s 0 = 1 := by
    intro s
    have h := hz s 0
    simp only [hz0] at h
    exact h.unique (hasDerivAt_id s)
  -- the dipole law: `M^{λν} = ż^λ M^{0ν}`
  have key : ∀ s l n, M s l n = v s l * M s 0 n := by
    intro s l n
    have hp := (hz s l).mul (hM s n)
    have := hp.unique (h2 s l n)
    rw [h1 s n] at this
    linarith
  have hM0n : ∀ s n, M s 0 n = v s n * M s 0 0 := by
    intro s n; rw [hMs s 0 n, key s n 0]
  have hMvv : ∀ s a b, M s a b = v s a * v s b * M s 0 0 := by
    intro s a b; rw [key s a b, hM0n s b]; ring
  -- differentiate `M^{0ν} = ż^ν M^{00}`
  have hfun : (fun r => M r 0 ν) = fun r => v r ν * M r 0 0 := by
    funext r; exact hM0n r ν
  have hd : HasDerivAt (fun r => v r ν * M r 0 0) (acc t ν * M t 0 0 + v t ν * Mdot t 0) t :=
    (hv t ν).mul (hM t 0)
  rw [← hfun] at hd
  have hdν := (hM t ν).unique hd
  rw [h1 t ν, h1 t 0] at hdν
  have e1 : ∑ α, ∑ β, Γ t ν α β * M t α β =
      M t 0 0 * ∑ α, ∑ β, Γ t ν α β * v t α * v t β := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; rw [hMvv t a b]; ring
  have e0 : ∑ α, ∑ β, Γ t 0 α β * M t α β =
      M t 0 0 * ∑ α, ∑ β, Γ t 0 α β * v t α * v t β := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; rw [hMvv t a b]; ring
  rw [e1, e0] at hdν
  have : M t 0 0 * (acc t ν + ∑ α, ∑ β, Γ t ν α β * v t α * v t β
      - v t ν * ∑ α, ∑ β, Γ t 0 α β * v t α * v t β) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hM0
  · exact h

end QEG.PaperII
