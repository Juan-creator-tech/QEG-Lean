module

public import QEG.PaperIII.MetricContact

/-!
# Paper III, Lemmas 10.19 and 10.36: the second-order expansion of the return clock

For a null datum along the unit direction `n̂` with covector `κn̂`, in the static chart
`γ = I + 2tS`, the return-clock rate is `ω(t) = cκ √g(t)`, `g(t) = n̂ᵀ(I + 2tS)⁻¹n̂`.

* `inverse_neumann`: `(I + 2tS)⁻¹ = I - 2tS + 4t²S² - 8t³S³(I + 2tS)⁻¹` wherever `I + 2tS` is
  invertible, which holds near `t = 0`.
* `clock_square_expansion`: `g(t) = 1 - 2σt + 4|Sn̂|²t² - 8t³ρ(t)` near `0`, with `ρ` continuous
  at `0`.
* `clock_expansion`: `√g(t) = 1 - σt + ½(4|r|² + 3σ²)t² + t³ρ̃(t)` near `0`, with `ρ̃`
  continuous at `0`. Hence `D²H[S,S]/u = 4|r|² + 3σ²` (Lemma 10.19(ii)) and the first-order
  rate is `1 - σ`, the linearization used in the mixed vertex (Lemma 10.36).
-/

@[expose] public section

open Matrix Filter Topology

namespace QEG.PaperIII

theorem inverse_neumann (S : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (h : IsUnit (1 + (2 * t) • S).det) :
    (1 + (2 * t) • S)⁻¹ =
      1 - (2 * t) • S + (4 * t ^ 2) • (S * S) -
        (8 * t ^ 3) • (S * S * S * (1 + (2 * t) • S)⁻¹) := by
  set M := 1 + (2 * t) • S
  have hMinv : M * M⁻¹ = 1 := mul_nonsing_inv M h
  have hkey : (1 - (2 * t) • S + (4 * t ^ 2) • (S * S)) * M = 1 + (8 * t ^ 3) • (S * S * S) := by
    simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
    module
  have : 1 - (2 * t) • S + (4 * t ^ 2) • (S * S) = (1 + (8 * t ^ 3) • (S * S * S)) * M⁻¹ := by
    rw [← hkey, Matrix.mul_assoc, hMinv, Matrix.mul_one]
  rw [Matrix.add_mul, Matrix.one_mul, smul_mul_assoc] at this
  rw [this]; abel

/-- The metric family `t ↦ I + 2tS`. -/
def metricPath (S : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 + (2 * t) • S

theorem metricPath_continuous (S : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (metricPath S) := by
  unfold metricPath; fun_prop

theorem metricPath_unit (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ᶠ t in 𝓝 0, IsUnit (metricPath S t).det := by
  have hc : ContinuousAt (fun t => (metricPath S t).det) 0 :=
    ((metricPath_continuous S).matrix_det).continuousAt
  have h0 : (metricPath S 0).det = 1 := by simp [metricPath]
  have h1 : (fun t => (metricPath S t).det) 0 ≠ 0 := by simp only [h0]; norm_num
  have := hc.eventually_ne h1
  filter_upwards [this] with t ht using isUnit_iff_ne_zero.mpr ht

theorem metricPath_inv_continuousAt (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ContinuousAt (fun t => (metricPath S t)⁻¹) 0 := by
  have h0 : metricPath S 0 = 1 := by simp [metricPath]
  have hinv : ContinuousAt Inv.inv (metricPath S 0) := by
    rw [h0]
    apply continuousAt_matrix_inv
    rw [det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  exact hinv.comp (metricPath_continuous S).continuousAt

/-- The squared clock rate, `g(t) = n̂ᵀ(I + 2tS)⁻¹n̂ = 1 - 2σt + 4|Sn̂|²t² - 8t³ρ(t)`. -/
theorem clock_square_expansion (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Sᵀ = S) :
    let σ := n ⬝ᵥ (S *ᵥ n)
    let a := (S *ᵥ n) ⬝ᵥ (S *ᵥ n)
    let ρ := fun t => n ⬝ᵥ ((S * S * S * (metricPath S t)⁻¹) *ᵥ n)
    ContinuousAt ρ 0 ∧ ∀ᶠ t in 𝓝 0,
      n ⬝ᵥ ((metricPath S t)⁻¹ *ᵥ n) = 1 - 2 * σ * t + 4 * a * t ^ 2 - 8 * t ^ 3 * ρ t := by
  intro σ a ρ
  refine ⟨?_, ?_⟩
  · have hout : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => n ⬝ᵥ ((S * S * S * A) *ᵥ n) := by
      fun_prop
    exact hout.continuousAt.comp (metricPath_inv_continuousAt S)
  · filter_upwards [metricPath_unit S] with t ht
    rw [show metricPath S t = 1 + (2 * t) • S from rfl] at ht ⊢
    rw [inverse_neumann S t ht]
    have hSS : n ⬝ᵥ ((S * S) *ᵥ n) = a := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS]
    simp only [sub_mulVec, add_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, hn, hSS, smul_eq_mul, ρ, metricPath]
    ring

/-- The return-clock rate to second order: `√g(t) = 1 - σt + ½(4|r|² + 3σ²)t² + O(t³)`. -/
theorem clock_expansion (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Sᵀ = S) :
    let σ := n ⬝ᵥ (S *ᵥ n)
    let r := S *ᵥ n - σ • n
    ∃ ρ' : ℝ → ℝ, ContinuousAt ρ' 0 ∧ ∀ᶠ t in 𝓝 0,
      Real.sqrt (n ⬝ᵥ ((metricPath S t)⁻¹ *ᵥ n)) =
        1 - σ * t + (1 / 2) * (4 * (r ⬝ᵥ r) + 3 * σ ^ 2) * t ^ 2 + t ^ 3 * ρ' t := by
  intro σ r
  obtain ⟨hρ, hev⟩ := clock_square_expansion n hn S hS
  set a := (S *ᵥ n) ⬝ᵥ (S *ᵥ n)
  set ρ := fun t => n ⬝ᵥ ((S * S * S * (metricPath S t)⁻¹) *ᵥ n)
  have hblocks := (stationary_blocks n hn S).2.1
  set c := (1 / 2) * (4 * (r ⬝ᵥ r) + 3 * σ ^ 2)
  have hc : c = 2 * a - σ ^ 2 / 2 := by simp only [c, a, hblocks]; ring
  set G := fun t => 1 - 2 * σ * t + 4 * a * t ^ 2 - 8 * t ^ 3 * ρ t
  set P := fun t : ℝ => 1 - σ * t + c * t ^ 2
  set D := fun t => Real.sqrt (G t) + P t
  have hG : ContinuousAt G 0 := by
    have : ContinuousAt (fun t : ℝ => 8 * t ^ 3) 0 := by fun_prop
    exact (by fun_prop : ContinuousAt (fun t : ℝ => 1 - 2 * σ * t + 4 * a * t ^ 2) 0).sub
      (this.mul hρ)
  have hG0 : G 0 = 1 := by simp [G]
  have hD : ContinuousAt D 0 :=
    (Real.continuous_sqrt.continuousAt.comp hG).add (by fun_prop : ContinuousAt P 0)
  have hD0 : D 0 = 2 := by simp [D, hG0, P]; norm_num
  refine ⟨fun t => (2 * σ * c - c ^ 2 * t - 8 * ρ t) / D t, ?_, ?_⟩
  · exact ((by fun_prop : ContinuousAt (fun t : ℝ => 2 * σ * c - c ^ 2 * t) 0).sub
      (continuousAt_const.mul hρ)).div hD (by rw [hD0]; norm_num)
  · have hGpos : ∀ᶠ t in 𝓝 0, 0 < G t := hG.eventually (lt_mem_nhds (by rw [hG0]; norm_num))
    have hDpos : ∀ᶠ t in 𝓝 0, 0 < D t := hD.eventually (lt_mem_nhds (by rw [hD0]; norm_num))
    filter_upwards [hev, hGpos, hDpos] with t ht hGt hDt
    rw [ht]
    change Real.sqrt (G t) = P t + t ^ 3 * ((2 * σ * c - c ^ 2 * t - 8 * ρ t) / D t)
    have hsq : Real.sqrt (G t) ^ 2 = G t := Real.sq_sqrt hGt.le
    have hdiff : G t - P t ^ 2 = t ^ 3 * (2 * σ * c - c ^ 2 * t - 8 * ρ t) := by
      simp only [G, P]; rw [hc]; ring
    have hDne : D t ≠ 0 := hDt.ne'
    have hDdef : D t = Real.sqrt (G t) + P t := rfl
    field_simp
    rw [hDdef]
    nlinarith [hsq, hdiff]

end QEG.PaperIII
