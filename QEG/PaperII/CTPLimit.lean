module

public import Mathlib

@[expose] public section

/-!
# Paper II, Supplement: Proposition S5.3 (closed-time-path coherent limit)

The in-in variational principle (Schwinger; Calzetta–Hu) and the loop expansion as an expansion
in the action element are cited (`CITED.md`). The QEG-specific steps of the proof are proved here:

* `ctp_stationary`: for `Γ(g₊, g₋) = S(g₊) − S(g₋) + ΔΓ(g₊, g₋)`, the variation in `g₊` at
  `g₊ = g₋ = g` is `DS(g) + ∂₊ΔΓ(g, g)`: the tree term is the matched carrier action (its metric
  variation is the Einstein operator with the single Hilbert source, rows 1455, 1622) and the loop
  functional adds `∂₊ΔΓ`.
* `loop_factor`: with `ℓ_QG² = ħ/(16πζ)` and `χ_QG = ℓ_QG² k²` (Eq. «quantumgravityparameters»),
  one factor `ħ/ζ` times `k²` is `16π χ_QG`.
* `loop_bound`: if the `L`-loop contribution to the metric variation is bounded by
  `C (16πχ)^L ζ k²` (each loop adds one factor `ħk²/ζ`, `loop_factor`) and `16πχ ≤ 1/2`, then the
  whole loop functional is bounded by `32π C χ ζ k²`: the displayed bound `C' χ_QG ζ k²`.
* `coherent_cumulant`: in a coherent state (`a` acts by `α`) the connected second cumulant of
  `q = a + a†` is `1` while `⟨q⟩ = 2 Re α`; for occupation `N = |α|²` the relative fluctuation is
  `O(N^{-1/2})`, which is the size of `Δ^fluc`.
-/

namespace QEG.PaperII.CTPLimit

open Filter Topology

/-- **Tree and loop terms of the stationary equation.** -/
theorem ctp_stationary {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (S : C → ℝ)
    (ΔΓ : C × C → ℝ) (g : C) (DS : C →L[ℝ] ℝ) (L : C × C →L[ℝ] ℝ) (hS : HasFDerivAt S DS g)
    (hΔ : HasFDerivAt ΔΓ L (g, g)) :
    HasFDerivAt (fun x => S x - S g + ΔΓ (x, g))
      (DS + L.comp (ContinuousLinearMap.inl ℝ C C)) g := by
  have h1 : HasFDerivAt (fun x : C => (x, g)) (ContinuousLinearMap.inl ℝ C C) g :=
    (hasFDerivAt_id g).prodMk (hasFDerivAt_const g g)
  have h2 := hΔ.comp (f := fun x => (x, g)) g h1
  exact (hS.sub_const (S g)).add h2

/-- **The loop factor** `ħ k²/ζ = 16π χ_QG`. -/
theorem loop_factor (ħ ζ k : ℝ) (hζ : ζ ≠ 0) :
    ħ * k ^ 2 / ζ = 16 * Real.pi * ((ħ / (16 * Real.pi * ζ)) * k ^ 2) := by
  have := Real.pi_pos
  field_simp

/-- **The loop bound.** -/
theorem loop_bound (J : ℕ → ℝ) (C ε A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hJ : ∀ L, 1 ≤ L → |J L| ≤ C * ε ^ L * A) (hJ0 : J 0 = 0) :
    Summable J ∧ |∑' L, J L| ≤ 2 * C * ε * A := by
  have hε1 : ε < 1 := by linarith
  set B : ℕ → ℝ := fun L => (C * ε * A) * ε ^ L with hB
  have hBs : Summable B := (summable_geometric_of_lt_one hε0 hε1).mul_left _
  have hJs : ∀ L, |J (L + 1)| ≤ B L := by
    intro L
    have := hJ (L + 1) (by omega)
    calc |J (L + 1)| ≤ C * ε ^ (L + 1) * A := this
      _ = B L := by simp only [hB]; ring
  have hs1 : Summable fun L => J (L + 1) :=
    Summable.of_norm_bounded hBs (fun L => by simpa [Real.norm_eq_abs] using hJs L)
  have hsJ : Summable J := (summable_nat_add_iff 1).mp hs1
  refine ⟨hsJ, ?_⟩
  have hshift : ∑' L, J L = ∑' L, J (L + 1) := by
    rw [hsJ.tsum_eq_zero_add, hJ0, zero_add]
  have hBsum : ∑' L, B L = C * ε * A * (1 - ε)⁻¹ := by
    simp only [hB]; rw [tsum_mul_left, tsum_geometric_of_lt_one hε0 hε1]
  have habs : |∑' L, J (L + 1)| ≤ ∑' L, B L := by
    calc |∑' L, J (L + 1)| ≤ ∑' L, |J (L + 1)| := by
          have := norm_tsum_le_tsum_norm hs1.norm
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∑' L, B L := hs1.abs.tsum_le_tsum hJs hBs
  have h1 : (1 - ε)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 ≤ C * ε * A := by positivity
  rw [hshift]
  calc |∑' L, J (L + 1)| ≤ C * ε * A * (1 - ε)⁻¹ := hBsum ▸ habs
    _ ≤ C * ε * A * 2 := mul_le_mul_of_nonneg_left h1 h2
    _ = 2 * C * ε * A := by ring

/-- **Coherent states: the connected second cumulant of `q = a + a†` is `1`.** -/
theorem coherent_cumulant {R : Type*} [Ring R] [Algebra ℂ R] (a ad : R) (hcomm : a * ad - ad * a = 1)
    (φ : R →ₗ[ℂ] ℂ) (α : ℂ) (h1 : φ 1 = 1) (hr : ∀ X, φ (X * a) = α * φ X)
    (hl : ∀ X, φ (ad * X) = (starRingEnd ℂ) α * φ X) :
    φ (a + ad) = α + (starRingEnd ℂ) α ∧
      φ ((a + ad) * (a + ad)) - φ (a + ad) ^ 2 = 1 := by
  have ha : φ a = α := by simpa [h1] using hr 1
  have had : φ ad = (starRingEnd ℂ) α := by simpa [h1] using hl 1
  have haa : φ (a * a) = α * α := by rw [hr, ha]
  have hda : φ (ad * a) = α * (starRingEnd ℂ) α := by rw [hr, had]
  have hdd : φ (ad * ad) = (starRingEnd ℂ) α * (starRingEnd ℂ) α := by rw [hl, had]
  have had' : a * ad = ad * a + 1 := by rw [← hcomm]; abel
  have hadd : φ (a * ad) = α * (starRingEnd ℂ) α + 1 := by rw [had', map_add, hda, h1]
  refine ⟨by rw [map_add, ha, had], ?_⟩
  simp only [add_mul, mul_add, map_add, haa, hda, hdd, hadd, ha, had]
  ring

/-- **Relative fluctuation `O(N^{-1/2})`**: for a coherent amplitude `α = √N` the fluctuation of
`q = a + a†` stays `1` while its mean is `2√N`, so (variance)/(mean)² = `1/(4N)`. -/
theorem coherent_relative {R : Type*} [Ring R] [Algebra ℂ R] (a ad : R) (hcomm : a * ad - ad * a = 1)
    (φ : R →ₗ[ℂ] ℂ) (N : ℝ) (hN : 0 < N) (h1 : φ 1 = 1)
    (hr : ∀ X, φ (X * a) = (Real.sqrt N : ℂ) * φ X)
    (hl : ∀ X, φ (ad * X) = (starRingEnd ℂ) (Real.sqrt N : ℂ) * φ X) :
    (φ ((a + ad) * (a + ad)) - φ (a + ad) ^ 2) / φ (a + ad) ^ 2 = 1 / (4 * N) := by
  obtain ⟨hm, hv⟩ := coherent_cumulant a ad hcomm φ _ h1 hr hl
  rw [hv, hm, Complex.conj_ofReal]
  have hs : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hN.le]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show ((Real.sqrt N : ℂ) + (Real.sqrt N : ℂ)) ^ 2 = 4 * (Real.sqrt N : ℂ) ^ 2 by ring, hs]

end QEG.PaperII.CTPLimit
