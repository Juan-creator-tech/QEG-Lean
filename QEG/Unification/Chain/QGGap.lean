module

public import QEG.Unification.Chain.QGPoleExist
public import QEG.Gravity.FastGapBL

/-!
# The fast gap along the flow (CJP Eq. `gap`, Supplement Lemma S-dressed (b); Paper V, fast frequencies)

**Starting points**: the fast block of the cell (`QGFastBlock`: squared frequencies `|σ| + m` on the 42 spatial
nonzero-character coordinates, `m` the trace mass on the trace component and the shear mass on the five shear
components); the pole orbit (`QGPoleOrbit`, `QGPoleExist`: `μ_{τ,n} ≥ 0`, `−5γ₄ < μ_{S,n} < 0`); the Poincaré inequality
from Brascamp–Lieb (`Gravity.FastGapBL.fast_gap`, with the log-concavity of the dressed vacuum and the Brascamp–Lieb
inequality cited, `CITED.md`).

* `fastM`: the masses of the 42 fast coordinates at a step; `fastE_eq` relates them to the cell masses of step `0`.
* `freq_floor`: with `m_τ ≥ 0` and `m_S ≥ −5γ₄`, every fast frequency is at least `1 − 10⁻²⁰`.
* `step_floor`: along the pole orbit every fast frequency of every step is at least `1 − 10⁻²⁰`.
* `step_gap`: the dressed fast operator of every step has gap at least `1 − 10⁻²⁰` on the complement of its ground
  state.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix MeasureTheory

/-- the masses of the 42 fast coordinates: the trace mass on the trace component, the shear mass on the others -/
noncomputable def fastM (mτ mS : ℝ) (j : Fin 42) : ℝ := if (fastIndex j).2 = 0 then mτ else mS

theorem fastE_eq (ν a b : ℝ) : fastE ν a b = fastM (3 * ν * a) (ν * b) := by
  funext j; unfold fastE fastM; rfl

/-- the fast frequencies of a step -/
noncomputable def fastFreq (mτ mS : ℝ) (j : Fin 42) : ℝ := Real.sqrt (fastS j + fastM mτ mS j)

/-- **The frequency floor**: with `m_τ ≥ 0` and `m_S ≥ −5γ₄`, `γ₄ ≤ 5.228·10⁻⁹⁶`, every fast frequency is at least
`√(1 − 5γ₄) ≥ 1 − 10⁻²⁰`. -/
theorem freq_floor {γ mτ mS : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) (hτ : 0 ≤ mτ) (hS : -(5 * γ) ≤ mS)
    (j : Fin 42) : 1 - 1 / 10 ^ 20 ≤ fastFreq mτ mS j := by
  have hs := (fast_char_range (fastIndex j).1.succ (Fin.succ_ne_zero _)).1
  have hm : -(5 * γ) ≤ fastM mτ mS j := by
    unfold fastM; split_ifs
    · linarith
    · exact hS
  unfold fastFreq
  refine sqrt_lower (by norm_num) ?_
  have : (1 - 1 / 10 ^ 20 : ℝ) ^ 2 ≤ 1 - 5 * 5.228e-96 := by norm_num
  unfold fastS
  nlinarith

/-- **Along the pole orbit** every fast frequency of every step is at least `1 − 10⁻²⁰`. -/
theorem step_floor {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlow γ μτ μS rτ rS) (hS0 : μS 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS rS k)
    (hτ0 : μτ 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS rτ k) (n : ℕ) (j : Fin 42) :
    1 - 1 / 10 ^ 20 ≤ fastFreq (μτ n) (μS n) j := by
  have hτ := trace_nonneg_of_pole hν hγ0 hγ F hτ0 n
  have hS := (shear_window_of_pole hγ0 hγ F (trace_nonneg_of_pole hν hγ0 hγ F hτ0) hS0 n).1.1
  exact freq_floor hγ0 hγ hτ hS.le j

/-- **The gap of the dressed fast operator at every step** (CJP Eq. `gap`, Supplement Lemma S-dressed (b)): in the
ground-state representation of the dressed fast Hamiltonian `H_f'` of step `n`, `ψ₀ = e^{-φ}` with
`φ = ½ yᵀWy + v`, `W` the diagonal of the fast frequencies of that step and `v` convex (log-concavity of `ψ₀/Ω_f`:
Feynman–Kac and Prékopa, cited); the Brascamp–Lieb inequality (cited) and the frequency floor along the pole orbit
give `⟨y, H_f' y⟩ − E₀|y|² ≥ (1 − 10⁻²⁰)|y|²` on the complement of `ψ₀`. -/
theorem step_gap {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlow γ μτ μS rτ rS) (hS0 : μS 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS rS k)
    (hτ0 : μτ 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS rτ k) (n : ℕ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (Hp Nf : LinearMap.BilinForm ℝ E) (R : Set E) (E₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : E → Ω → Fin 42 → ℝ)
    (Hv : Ω → Matrix (Fin 42) (Fin 42) ℝ) (hHv : ∀ ω v, 0 ≤ v ⬝ᵥ (Hv ω *ᵥ v))
    (hdir : ∀ y ∈ R, Hp y y - E₀ * Nf y y = 1 / 2 * ∫ ω, g y ω ⬝ᵥ g y ω ∂μ)
    (hBL : ∀ y ∈ R, Nf y y ≤ ∫ ω, g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq (μτ n) (μS n)) + Hv ω))⁻¹ *ᵥ g y ω) ∂μ)
    (hi1 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq (μτ n) (μS n)) + Hv ω))⁻¹ *ᵥ g y ω)) μ)
    (hi2 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ g y ω) μ) :
    ∀ y ∈ R, (1 - 1 / 10 ^ 20) * Nf y y ≤ Hp y y - E₀ * Nf y y :=
  Gravity.FastGapBL.fast_gap Hp Nf R E₀ (by norm_num) μ g (Matrix.diagonal (fastFreq (μτ n) (μS n)))
    (Gravity.FastGapBL.diag_lower _ (step_floor hν hγ0 hγ F hS0 hτ0 n)) Hv hHv hdir hBL hi1 hi2

end QEG.Unification.Chain
