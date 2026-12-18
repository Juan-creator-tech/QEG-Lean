module

public import Mathlib
public import QEG.Cited.SelfAdjoint

/-!
# Paper V: self-adjoint fixed-connectivity dynamics, Lorentzian evolution, resolvent series

* `fixed_connectivity_selfadjoint` (Supp. Thm. `qeguvselfadjoint` (i)–(ii)): the kinetic form is
  nonnegative and symmetric and the potential is bounded below, so the cited Friedrichs theorem
  gives a canonical self-adjoint realization bounded below;
* `lorentzian_evolution` (Supp. Thm. `qeguvlorentzianevolution` (i)–(iii)): `H_UV = H₀ + J` with
  `J = Σ J_m`, `J_{m⁻¹} = J_m†`, is self-adjoint (bounded Kato–Rellich) and generates a unique
  strongly continuous unitary group (Stone) with `U(-T) = U(T)†`;
* `resolvent_series`, `animal_weighted_summable` (Prop. `qeguvgeneratedbound`): the Neumann series
  of the eliminated block, its norm bounds, and the convergence of the animal-weighted series.
-/

@[expose] public section

open scoped InnerProductSpace
open QEG.Cited

namespace QEG.PaperV

section Dynamics
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Self-adjoint fixed-connectivity QEG dynamics** (Supp. Thm. `qeguvselfadjoint` (i)–(ii)):
`H_min = K + U` on a dense core, with `K` symmetric and nonnegative and `U` symmetric and bounded
below by `-c`, has a self-adjoint extension bounded below by `-c` (cited Friedrichs). -/
theorem fixed_connectivity_selfadjoint (hF : Friedrichs) (T : H →ₗ.[ℂ] H)
    (hd : Dense (T.domain : Set H)) (K U : T.domain →ₗ[ℂ] H) (hT : ∀ x, T x = K x + U x)
    (hKs : ∀ x y : T.domain, ⟪K x, (y : H)⟫_ℂ = ⟪(x : H), K y⟫_ℂ)
    (hK0 : ∀ x : T.domain, 0 ≤ (⟪K x, (x : H)⟫_ℂ).re)
    (hUs : ∀ x y : T.domain, ⟪U x, (y : H)⟫_ℂ = ⟪(x : H), U y⟫_ℂ) {c : ℝ}
    (hU : ∀ x : T.domain, -c * ‖(x : H)‖ ^ 2 ≤ (⟪U x, (x : H)⟫_ℂ).re) :
    ∃ S : H →ₗ.[ℂ] H, IsSelfAdjoint S ∧ T ≤ S ∧ SemiboundedBelow S c := by
  obtain ⟨hs, hb⟩ := symmetric_semibounded_of_kinetic T hd K U hT hKs hK0 hUs hU
  exact hF H T c hs hb

/-- **Exact Lorentzian finite-resolution QEG evolution** (Supp. Thm. `qeguvlorentzianevolution`
(i)–(iii)): with `H₀` self-adjoint and `J = Σ_m J_m`, `J_{m⁻¹} = J_m†`, the Hamiltonian
`H_UV = H₀ + J` is self-adjoint on `D(H₀)` (cited bounded Kato–Rellich) and generates a unique
strongly continuous unitary group (cited Stone) obeying the group law and `U(-T) = U(T)†`. -/
theorem lorentzian_evolution (hBP : BoundedPerturbation) (hSt : Stone) (H₀ : H →ₗ.[ℂ] H)
    (h₀ : IsSelfAdjoint H₀) {ι : Type*} [Fintype ι] (inv : ι → ι)
    (hinv : Function.Involutive inv) (J : ι → (H →L[ℂ] H))
    (hJ : ∀ m, J (inv m) = ContinuousLinearMap.adjoint (J m)) :
    let HUV := H₀ + ((∑ m, J m : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤
    IsSelfAdjoint HUV ∧ HUV.domain = H₀.domain ∧
      ∃ U : ℝ → (H →L[ℂ] H), UnitaryGroupOf HUV U ∧ (∀ U', UnitaryGroupOf HUV U' → U' = U) ∧
        ∀ T, U (-T) = star (U T) := by
  intro HUV
  have hsa : IsSelfAdjoint HUV := hBP H H₀ _ h₀ (moves_selfAdjoint inv hinv J hJ)
  obtain ⟨U, hU, huniq⟩ := hSt H HUV hsa
  refine ⟨hsa, ?_, U, hU, huniq, fun T => orientation_reversal hU T⟩
  show H₀.domain ⊓ ⊤ = H₀.domain
  exact inf_top_eq _

end Dynamics

section Resolvent


variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormOneClass R]

/-- **Resolvent series of the eliminated block** (Paper V, Prop. `qeguvgeneratedbound`): if `a`
is invertible with inverse `r₀` and `‖v r₀‖ ≤ η < 1`, then `a + v` is invertible with inverse
`r₀ Σₙ (-v r₀)ⁿ`, the series converges in norm, `‖(a + v)⁻¹‖ ≤ ‖r₀‖/(1 - η)`, and the term with
`n` insertions is bounded by `‖r₀‖ ηⁿ`. -/
theorem resolvent_series {a v r₀ : R} {η : ℝ} (ha : a * r₀ = 1) (ha' : r₀ * a = 1)
    (hη : ‖v * r₀‖ ≤ η) (hη1 : η < 1) :
    Summable (fun n : ℕ => (-(v * r₀)) ^ n) ∧
    (a + v) * (r₀ * ∑' n : ℕ, (-(v * r₀)) ^ n) = 1 ∧
    (r₀ * ∑' n : ℕ, (-(v * r₀)) ^ n) * (a + v) = 1 ∧
    ‖r₀ * ∑' n : ℕ, (-(v * r₀)) ^ n‖ ≤ ‖r₀‖ / (1 - η) ∧
    ∀ n : ℕ, ‖r₀ * (-(v * r₀)) ^ n‖ ≤ ‖r₀‖ * η ^ n := by
  set t := -(v * r₀) with ht
  have htn : ‖t‖ ≤ η := by rw [ht, norm_neg]; exact hη
  have ht1 : ‖t‖ < 1 := lt_of_le_of_lt htn hη1
  have hη0 : 0 ≤ η := le_trans (norm_nonneg _) htn
  have hs : Summable (fun n : ℕ => t ^ n) := summable_geometric_of_norm_lt_one ht1
  -- `Σ tⁿ` inverts `1 - t = 1 + v r₀`
  have hgeo1 : (1 - t) * ∑' n : ℕ, t ^ n = 1 := mul_neg_geom_series t ht1
  have hgeo2 : (∑' n : ℕ, t ^ n) * (1 - t) = 1 := geom_series_mul_neg t ht1
  have hfac : a + v = (1 - t) * a := by
    rw [ht, sub_neg_eq_add, add_mul, one_mul, mul_assoc, ha', mul_one]
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [hfac, mul_assoc, ← mul_assoc a, ha, one_mul, hgeo1]
  · -- r₀ S (1 - t) a = r₀ a = 1
    rw [hfac, ← mul_assoc, mul_assoc r₀, hgeo2, mul_one, ha']
  · have hS : ‖∑' n : ℕ, t ^ n‖ ≤ 1 / (1 - η) := by
      have h1 := tsum_geometric_le_of_norm_lt_one t ht1
      have h2 : ‖(1 : R)‖ - 1 + (1 - ‖t‖)⁻¹ ≤ 1 / (1 - η) := by
        rw [norm_one, sub_self, zero_add, one_div]
        exact inv_anti₀ (by linarith) (by linarith)
      exact h1.trans h2
    calc ‖r₀ * ∑' n : ℕ, t ^ n‖ ≤ ‖r₀‖ * ‖∑' n : ℕ, t ^ n‖ := norm_mul_le _ _
      _ ≤ ‖r₀‖ * (1 / (1 - η)) := mul_le_mul_of_nonneg_left hS (norm_nonneg _)
      _ = ‖r₀‖ / (1 - η) := by ring
  · intro n
    calc ‖r₀ * t ^ n‖ ≤ ‖r₀‖ * ‖t ^ n‖ := norm_mul_le _ _
      _ ≤ ‖r₀‖ * ‖t‖ ^ n := mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _)
      _ ≤ ‖r₀‖ * η ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htn n) (norm_nonneg _)

/-- **Generated-operator bound** (Paper V, Prop. `qeguvgeneratedbound`): with `‖r₀‖ ≤ Δ⁻¹` the
fast-sector contribution with `r` transitions summed over its fast–fast insertions is at most
`Δ⁻¹(η/(1-η))^r`-type geometric, and the animal-weighted series `Σ K^r e^{μr} (η/(1-η))^r`
converges as soon as `K e^μ η/(1-η) < 1`. -/
theorem animal_weighted_summable {K μ η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hη1 : η < 1)
    (h : K * Real.exp μ * (η / (1 - η)) < 1) :
    Summable (fun r : ℕ => K ^ r * Real.exp (μ * r) * (η / (1 - η)) ^ r) := by
  have e : (fun r : ℕ => K ^ r * Real.exp (μ * r) * (η / (1 - η)) ^ r) =
      fun r : ℕ => (K * Real.exp μ * (η / (1 - η))) ^ r := by
    funext r
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, mul_comm (r : ℝ) μ]
  rw [e]
  have h0 : 0 ≤ η / (1 - η) := div_nonneg hη (by linarith)
  exact summable_geometric_of_lt_one (by have := Real.exp_pos μ; positivity) h


end Resolvent

end QEG.PaperV
