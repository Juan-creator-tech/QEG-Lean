module

public import Mathlib

@[expose] public section

/-!
# Quantum gravity, tanda 4: causal locality of the finite-resolution dynamics

The observables of a finite-resolution carrier are graded by their support: `L S` is the
space of observables supported in the set `S` of cells. Observables with disjoint supports
commute, and the local Hamiltonian `H` enlarges a support by at most one step of
the adjacency (`ad_H (L S) ⊆ L (N S)`). The Heisenberg evolution is
`τ_t(x) = ∑ (it)ⁿ/n! ad_Hⁿ(x)`.

* `ad_iter_mem`: `ad_Hⁿ` maps `L S` into `L (Nⁿ S)`.
* `ad_iter_comm`: if `Nⁿ S` is disjoint from `S'`, `ad_Hⁿ x` commutes with every `y ∈ L S'`.
* `norm_ad_iter_le`: `‖ad_Hⁿ x‖ ≤ (2‖H‖)ⁿ ‖x‖`.
* `tail_le`: `∑_{d ≤ n < N} Xⁿ/n! ≤ (X^d/d!) e^X` for `X ≥ 0`.
* `causal_locality`: if the supports stay disjoint for fewer than `d` steps, then for every
  truncation order `N`,
  `‖[τ_t^{(N)}(x), y]‖ ≤ 2 ‖x‖ ‖y‖ (2|t|‖H‖)^d / d! · e^{2|t|‖H‖}`;
  `causal_locality_limit`: the same bound for the full evolution `τ_t(x)`.
  The commutator vanishes to order `t^{d-1}` and stays small until `2|t|‖H‖` is of the order
  of the graph distance `d`: on each finite complex, signals between regions at distance `d`
  appear only at order `t^d`. The bound involves the norm of the whole Hamiltonian; the
  bound uniform in the size of the complex, with the local norm of the cell terms in place
  of `‖H‖`, is the classical Lieb–Robinson theorem (Lieb–Robinson 1972, Nachtergaele–Sims
  2006), which is cited and not formalized.
-/

namespace QEG.N.Gravity

open Finset

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable {V : Type*}

/-- The commutator with the Hamiltonian. -/
def adH (H x : A) : A := H * x - x * H

omit [NormedAlgebra ℂ A] in
theorem norm_adH_le (H x : A) : ‖adH H x‖ ≤ 2 * ‖H‖ * ‖x‖ := by
  unfold adH
  calc ‖H * x - x * H‖ ≤ ‖H * x‖ + ‖x * H‖ := norm_sub_le _ _
    _ ≤ ‖H‖ * ‖x‖ + ‖x‖ * ‖H‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖H‖ * ‖x‖ := by ring

omit [NormedAlgebra ℂ A] in
theorem norm_ad_iter_le (H x : A) (n : ℕ) : ‖(adH H)^[n] x‖ ≤ (2 * ‖H‖) ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ‖adH H ((adH H)^[n] x)‖ ≤ 2 * ‖H‖ * ‖(adH H)^[n] x‖ := norm_adH_le _ _
      _ ≤ 2 * ‖H‖ * ((2 * ‖H‖) ^ n * ‖x‖) := by gcongr
      _ = (2 * ‖H‖) ^ (n + 1) * ‖x‖ := by ring

/-- The support structure of a local finite-resolution carrier. -/
structure LocalStructure (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] (V : Type*) where
  L : Set V → Submodule ℂ A
  N : Set V → Set V
  comm : ∀ S S' x y, Disjoint S S' → x ∈ L S → y ∈ L S' → x * y = y * x

variable (ls : LocalStructure A V) (H : A)

theorem ad_iter_mem (hloc : ∀ S x, x ∈ ls.L S → adH H x ∈ ls.L (ls.N S))
    (S : Set V) (x : A) (hx : x ∈ ls.L S) (n : ℕ) : (adH H)^[n] x ∈ ls.L (ls.N^[n] S) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hloc _ _ ih

theorem ad_iter_comm (hloc : ∀ S x, x ∈ ls.L S → adH H x ∈ ls.L (ls.N S))
    (S S' : Set V) (x y : A) (hx : x ∈ ls.L S) (hy : y ∈ ls.L S') (n : ℕ)
    (hdis : Disjoint (ls.N^[n] S) S') :
    (adH H)^[n] x * y = y * (adH H)^[n] x :=
  ls.comm _ _ _ _ hdis (ad_iter_mem ls H hloc S x hx n) hy

/-- The truncated Heisenberg evolution. -/
noncomputable def evolN (t : ℝ) (Nn : ℕ) (x : A) : A :=
  ∑ n ∈ range Nn, ((Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)) • (adH H)^[n] x

/-- Tail of the exponential series. -/
theorem tail_le (X : ℝ) (hX : 0 ≤ X) (d Nn : ℕ) :
    ∑ n ∈ (range Nn).filter (fun n => d ≤ n), X ^ n / n.factorial ≤
      X ^ d / d.factorial * Real.exp X := by
  have step : ∀ n ∈ (range Nn).filter (fun n => d ≤ n),
      X ^ n / n.factorial ≤ X ^ d / d.factorial * (X ^ (n - d) / (n - d).factorial) := by
    intro n hn
    have hdn : d ≤ n := (mem_filter.1 hn).2
    have hdiv : (d.factorial * (n - d).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) (Nat.factorial_mul_factorial_dvd_factorial hdn)
    have hpow : X ^ n = X ^ d * X ^ (n - d) := by rw [← pow_add, Nat.add_sub_cancel' hdn]
    rw [hpow, div_mul_div_comm]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) hdiv
  calc ∑ n ∈ (range Nn).filter (fun n => d ≤ n), X ^ n / n.factorial
      ≤ ∑ n ∈ (range Nn).filter (fun n => d ≤ n),
          X ^ d / d.factorial * (X ^ (n - d) / (n - d).factorial) := sum_le_sum step
    _ = X ^ d / d.factorial * ∑ n ∈ (range Nn).filter (fun n => d ≤ n),
          X ^ (n - d) / (n - d).factorial := by rw [mul_sum]
    _ ≤ X ^ d / d.factorial * ∑ k ∈ range Nn, X ^ k / k.factorial := by
        gcongr
        rw [← sum_image (g := fun n => n - d) (f := fun k => X ^ k / k.factorial)]
        · apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            obtain ⟨n, hn, rfl⟩ := mem_image.1 hk
            have := mem_range.1 (mem_filter.1 hn).1
            exact mem_range.2 (by omega)
          · intros; positivity
        · intro a ha b hb hab
          have ha' := (mem_filter.1 ha).2
          have hb' := (mem_filter.1 hb).2
          simp only at hab
          omega
    _ ≤ X ^ d / d.factorial * Real.exp X := by
        gcongr
        exact Real.sum_le_exp_of_nonneg hX Nn

/-- **Causal locality on a finite complex.** -/
theorem causal_locality (hloc : ∀ S x, x ∈ ls.L S → adH H x ∈ ls.L (ls.N S))
    (S S' : Set V) (x y : A) (hx : x ∈ ls.L S) (hy : y ∈ ls.L S') (d : ℕ)
    (hdis : ∀ n < d, Disjoint (ls.N^[n] S) S') (t : ℝ) (Nn : ℕ) :
    ‖evolN H t Nn x * y - y * evolN H t Nn x‖ ≤
      2 * ‖x‖ * ‖y‖ * ((2 * |t| * ‖H‖) ^ d / d.factorial * Real.exp (2 * |t| * ‖H‖)) := by
  set X := 2 * |t| * ‖H‖ with hXdef
  have hX : 0 ≤ X := by positivity
  set c : ℕ → ℂ := fun n => (Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ) with hc
  have hcn : ∀ n, ‖c n‖ = |t| ^ n / n.factorial := by
    intro n
    simp [hc, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  -- the commutator is the sum of the commutators
  have hsum : evolN H t Nn x * y - y * evolN H t Nn x =
      ∑ n ∈ range Nn, c n • ((adH H)^[n] x * y - y * (adH H)^[n] x) := by
    unfold evolN
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  -- the terms with n < d vanish
  have hsplit : ∑ n ∈ range Nn, c n • ((adH H)^[n] x * y - y * (adH H)^[n] x) =
      ∑ n ∈ (range Nn).filter (fun n => d ≤ n),
        c n • ((adH H)^[n] x * y - y * (adH H)^[n] x) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · rw [ad_iter_comm ls H hloc S S' x y hx hy n (hdis n (by omega)), sub_self, smul_zero]
  rw [hsum, hsplit]
  calc ‖∑ n ∈ (range Nn).filter (fun n => d ≤ n), c n • ((adH H)^[n] x * y - y * (adH H)^[n] x)‖
      ≤ ∑ n ∈ (range Nn).filter (fun n => d ≤ n),
          ‖c n • ((adH H)^[n] x * y - y * (adH H)^[n] x)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (range Nn).filter (fun n => d ≤ n), 2 * ‖x‖ * ‖y‖ * (X ^ n / n.factorial) := by
        refine sum_le_sum fun n _ => ?_
        rw [norm_smul, hcn]
        have h1 : ‖(adH H)^[n] x * y - y * (adH H)^[n] x‖ ≤ 2 * ‖(adH H)^[n] x‖ * ‖y‖ := by
          calc _ ≤ ‖(adH H)^[n] x * y‖ + ‖y * (adH H)^[n] x‖ := norm_sub_le _ _
            _ ≤ ‖(adH H)^[n] x‖ * ‖y‖ + ‖y‖ * ‖(adH H)^[n] x‖ :=
                add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ = 2 * ‖(adH H)^[n] x‖ * ‖y‖ := by ring
        have h2 := norm_ad_iter_le H x n
        calc |t| ^ n / n.factorial * ‖(adH H)^[n] x * y - y * (adH H)^[n] x‖
            ≤ |t| ^ n / n.factorial * (2 * ((2 * ‖H‖) ^ n * ‖x‖) * ‖y‖) := by
              gcongr
              calc _ ≤ 2 * ‖(adH H)^[n] x‖ * ‖y‖ := h1
                _ ≤ _ := by gcongr
          _ = 2 * ‖x‖ * ‖y‖ * (X ^ n / n.factorial) := by
              rw [hXdef, mul_pow, mul_pow]; ring
    _ = 2 * ‖x‖ * ‖y‖ * ∑ n ∈ (range Nn).filter (fun n => d ≤ n), X ^ n / n.factorial := by
        rw [mul_sum]
    _ ≤ 2 * ‖x‖ * ‖y‖ * (X ^ d / d.factorial * Real.exp X) := by
        gcongr
        exact tail_le X hX d Nn

/-- **The bound passes to the full evolution**: it holds for any limit of the truncations. -/
theorem causal_locality_limit (hloc : ∀ S x, x ∈ ls.L S → adH H x ∈ ls.L (ls.N S))
    (S S' : Set V) (x y : A) (hx : x ∈ ls.L S) (hy : y ∈ ls.L S') (d : ℕ)
    (hdis : ∀ n < d, Disjoint (ls.N^[n] S) S') (t : ℝ) (τ : A)
    (hτ : Filter.Tendsto (fun Nn => evolN H t Nn x) Filter.atTop (nhds τ)) :
    ‖τ * y - y * τ‖ ≤
      2 * ‖x‖ * ‖y‖ * ((2 * |t| * ‖H‖) ^ d / d.factorial * Real.exp (2 * |t| * ‖H‖)) := by
  have hcont : Continuous fun z : A => ‖z * y - y * z‖ := by fun_prop
  exact le_of_tendsto ((hcont.tendsto τ).comp hτ)
    (Filter.Eventually.of_forall fun Nn => causal_locality ls H hloc S S' x y hx hy d hdis t Nn)

end QEG.N.Gravity
