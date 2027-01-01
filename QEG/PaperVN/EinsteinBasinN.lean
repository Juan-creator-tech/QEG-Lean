module

public import Mathlib
public import QEG.PaperVN.UniformAttractionN
public import QEG.PaperVN.RelativeForm
public import QEG.PaperVN.WindowDigitsN

/-!
# Paper V, Supp. Cor. S2.8: the open fixed-connectivity Einstein basin

The coefficient vector is `λ = (γ₄, ν, g²)`: the quartic cell weight, the cell ratio and the kinetic
coupling. The contraction parameter of the uniform iteration (Def. S1.42) is
`ε(λ) = max{5B_{0,0}, 𝔎_N·9·U₀𝔍₁/27, 4𝔎_NB_{0,0}²/((1 − B_{0,0})μ_{τ,0})}` with `B_{0,0} = BNcar K γ₄ 0`,
`U₀ = 9γ₄`, `𝔍₁ = 7/64`; with the trace pole `μ_{τ,0} ≥ 3ν/8` (carrier weight `a₀ > 1/8`) it is bounded by
`epsBound`.

* `basin`: an explicit open set `U` of coefficient vectors, `5.227·10⁻⁹⁶ < γ₄ < 5.228·10⁻⁹⁶`,
  `2.16·10⁻⁵² < ν < 1`, `g² > 0`, contains the printed point, and on it the kinetic floor
  `min{1, g²}` is positive, the fast gap `√(1 + νmin{0, b})` is positive for `|b| ≤ 1/4`, and
  `epsBound < 1` for every mixing constant `K ≤ 9.0001` and every `𝔎_N ≤ 4·10³⁷`.
* `basin_flow`: at every coefficient vector of `U` the trace pole obeys `μ_{τ,0} ≥ 3ν/8` (so `ε ≤ epsBound < 1`), and it flows under the uniform iteration to the same Einstein
  infrared form: the conclusions of `uniform_attraction_gen` (trace and shear orbit bounds, the quartic
  window, monotone quartic coefficients, running window margin `2B_N < 1/2`) hold at that vector.
-/

@[expose] public section

open QEG.PaperVN.WindowMargin

namespace QEG.PaperVN.EinsteinBasin

/-- The bound on the contraction parameter at `(γ₄, ν)` with mixing constant `K` and `𝔎_N`, using
`μ_{τ,0} ≥ 3ν/8`. -/
noncomputable def epsBound (K KN γ ν : ℝ) : ℝ :=
  max (5 * BNcar K γ 0) (max (KN * 9 * (9 * γ) * (7 / 64) / 27)
    (4 * KN * BNcar K γ 0 ^ 2 / ((1 - BNcar K γ 0) * (3 * ν / 8))))

/-- The explicit open basin. -/
def U : Set (ℝ × ℝ × ℝ) :=
  {p | 5.227e-96 < p.1 ∧ p.1 < 5.228e-96 ∧ 2.16e-52 < p.2.1 ∧ p.2.1 < 1 ∧ 0 < p.2.2}

theorem U_open : IsOpen U := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | 5.227e-96 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ × ℝ | p.1 < 5.228e-96} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {p : ℝ × ℝ × ℝ | 2.16e-52 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h5 : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < 1} :=
    isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have h4 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have := (((h1.inter h2).inter h3).inter h5).inter h4
  simpa [U, Set.setOf_and, Set.inter_assoc] using this

/-- **Cor. S2.8, the basin**: `U` is open, contains the printed point `(γ₄, ν, 4πα)`, and on it the kinetic
floor and the fast gap are positive and `ε < 1`. -/
theorem basin :
    IsOpen U ∧
      (QEG.N.Principle.gammaQEG, QEG.N.Principle.nuQEG, 4 * Real.pi * QEG.N.Principle.alphaQEG) ∈ U ∧
      ∀ p ∈ U, 0 < min 1 p.2.2 ∧
        (∀ b : ℝ, |b| ≤ 1 / 4 → 0 < Real.sqrt (1 + p.2.1 * min 0 b)) ∧
        ∀ K KN : ℝ, 0 ≤ K → K ≤ 9.0001 → 0 ≤ KN → KN ≤ 4e37 → epsBound K KN p.1 p.2.1 < 1 := by
  refine ⟨U_open, ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := QEG.PaperVN.WindowDigits.gamma_fine
    obtain ⟨ν1, ν2⟩ : 2.1922e-52 ≤ QEG.N.Principle.nuQEG ∧ QEG.N.Principle.nuQEG ≤ 2.1923e-52 :=
      QEG.N.Gravity.CarrierInputs.nu_range
    obtain ⟨-, -, a1, -⟩ := QEG.N.Principle.ainvN_window
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> first | linarith | positivity
  · rintro ⟨γ, ν, g⟩ ⟨hg1, hg2, hν, hν1, hgpos⟩
    simp only at hg1 hg2 hν hν1 hgpos ⊢
    refine ⟨lt_min one_pos hgpos, fun b hb => ?_, fun K KN hK0 hK hKN0 hKN => ?_⟩
    · apply Real.sqrt_pos.2
      have h1 : -(1 / 4) ≤ min 0 b := le_min (by norm_num) (by linarith [neg_abs_le b])
      have h2 : min 0 b ≤ 0 := min_le_left _ _
      have hν0 : 0 ≤ ν := by linarith
      nlinarith
    · have hB := (window_margin γ K hg1.le hg2.le hK0 hK).1
      have hB0 : 0 ≤ BNcar K γ 0 := by
        unfold BNcar QEG.N.Gravity.Mixing.BN QEG.N.Gravity.Mixing.U2; positivity
      unfold epsBound
      have e1 : 5 * BNcar K γ 0 < 1 := by linarith
      have e2 : KN * 9 * (9 * γ) * (7 / 64) / 27 < 1 := by nlinarith
      have e3 : 4 * KN * BNcar K γ 0 ^ 2 / ((1 - BNcar K γ 0) * (3 * ν / 8)) < 1 := by
        have hden : 0 < (1 - BNcar K γ 0) * (3 * ν / 8) := mul_pos (by linarith) (by linarith)
        rw [div_lt_iff₀ hden]
        have hB2 : BNcar K γ 0 ^ 2 ≤ 6.64e-46 ^ 2 := pow_le_pow_left₀ hB0 hB 2
        have hd : (1 - 6.64e-46) * (3 * 2.16e-52 / 8) ≤ (1 - BNcar K γ 0) * (3 * ν / 8) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hB2 hKN0]
      exact max_lt e1 (max_lt e2 e3)

open QEG.PaperVN.CoupledOrbit QEG.PaperVN.CoupledClosed QEG.PaperVN.PoleRunning QEG.PaperVN.UniformAttraction in
/-- **Cor. S2.8, the flow**: at every coefficient vector of `U` (with the trace pole at `3ν/4` and the flow data of
`pole_coupled` at that vector) the uniform iteration converges to the same Einstein infrared form: the
conclusions of Thm S1.43 hold. -/
theorem basin_flow {p : ℝ × ℝ × ℝ} (hp : p ∈ U) {N : ℕ} (hN : N = QEG.PaperVN.QuarticWindow.nstar p.1)
    {fa fb fc : ℕ → ℝ} (FW : FactorWin fa fb fc) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlowR p.1 N fa fb fc μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * (p.2.1 / 4))) (hSN : μS N = 0)
    (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ)
    (hBlk : ∀ n, ∀ v a b, StepDom p.1 v a b →
      QEG.PaperVN.EtaRemainder.StepRealization p.1 v (Blk n v a b) a b)
    {x : Fac N} (hx : x ∈ Sset N) (hQ : Qm p.1 N Blk (μτ, μS) = x) :
    let u := fun (i : Fin 3) (n : ℕ) => uflow p.1 Blk (μτ, μS) n i
    3 * p.2.1 / 8 ≤ μτ 0 ∧ (∀ n ≤ N, 3 ^ n * μτ 0 ≤ μτ n ∧ -(5 * p.1) < μS n ∧ μS n ≤ 0) ∧
      (∀ n < N, ∀ i, u i (n + 1) ≤ u i n) := by
  intro u
  obtain ⟨hg1, hg2, hν, -, -⟩ := hp
  have A := uniform_attraction_gen (ν := p.2.1) hg1.le hg2.le (by linarith) hN FW F hτN hSN Blk hBlk hx hQ
  have B := QEG.PaperVN.PoleRunning.finite_boundsR_lo FW (ν := p.2.1 / 4) (by linarith) (by linarith) hg2.le F
    hτN hSN 0 (Nat.zero_le _)
  rw [pow_zero, one_mul] at B
  refine ⟨by linarith [B.1], fun n hn => ⟨(A.1 n hn).1, (A.1 n hn).2.1, (A.1 n hn).2.2.1⟩, A.2.2.1⟩

end QEG.PaperVN.EinsteinBasin
