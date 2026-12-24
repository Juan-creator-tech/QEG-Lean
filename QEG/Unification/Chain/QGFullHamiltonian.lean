module

public import QEG.Unification.Chain.QGPort

/-!
# The quartic storage of the complete Hamiltonian (CJP Eq. `Hfull`: `H = H₂ + H₄`, `H₄ = c₄𝒬² ≥ 0`, `c₄ > 0`)

**Starting points**: the scalar port of the carrier (`QGPort.ScalarPort`: readout `c₁∫u`, storage `½c₂∫u²` on the
depth interval of Haar length `S`), its least storage (`port_storage`, Paper II Thm. 13.3 / Paper V, Supplement
Prop. «Scalar port») and its compliance `DD* = S_ret²` (`port_DDstar`, from the postulate); the returned invariant
(`PhaseCarrier.return_window`).

The quartic storage of the carrier is the least storage of the recorded quadratic comparison `𝒬`: a configuration `X`
records the datum `𝒬 X` through the port, and the least storage of a datum `a` is `c₄a²`, `c₄ = 1/(2DD*)`. So
`H₄ = c₄𝒬²`, with `c₄ = 1/(2S_ret²) > 0`, nonnegative and of degree four when `𝒬` is quadratic. The common dense core
(finite Hermite combinations) and the self-adjointness of `H = H₂ + H₄` by the representation theorem of closed
positive forms (Kato, VI.2.6) are cited (`CITED.md`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Real QEG.PaperI

variable {𝒲 : World} {A : PhaseCarrier 𝒲}

/-- **The quartic storage of the carrier** (CJP Eq. `Hfull`). With `c₄ = 1/(2DD*)` the storage coefficient of the
scalar port: `c₄ = 1/(2S_ret²) > 0`; for every configuration `X` the least storage of the recorded datum `𝒬 X` is
`c₄(𝒬X)²` (no preparation stores less, the homogeneous one attains it); `H₄ = c₄𝒬² ≥ 0`, and `H₄(tX) = t⁴H₄(X)` when
`𝒬` is quadratic. -/
theorem full_storage (h𝒲 : 𝒲.SingleSubstrate) (P : ScalarPort 𝒲 A) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : V → ℝ) :
    1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) = 1 / (2 * P.Sret ^ 2) ∧
    0 < 1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) ∧
    (∀ X, (∀ u : ℝ → ℝ, Continuous u → P.c₁ * ∫ x in (0 : ℝ)..P.S, u x = Q X →
        1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) * Q X ^ 2 ≤ 1 / 2 * (P.c₂ * ∫ x in (0 : ℝ)..P.S, u x ^ 2)) ∧
      ∃ u : ℝ → ℝ, Continuous u ∧ P.c₁ * ∫ x in (0 : ℝ)..P.S, u x = Q X ∧
        1 / 2 * (P.c₂ * ∫ x in (0 : ℝ)..P.S, u x ^ 2) = 1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) * Q X ^ 2) ∧
    (∀ X, 0 ≤ 1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) * Q X ^ 2) ∧
    ((∀ (t : ℝ) X, Q (t • X) = t ^ 2 * Q X) → ∀ (t : ℝ) X,
      1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) * Q (t • X) ^ 2 = t ^ 4 * (1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) * Q X ^ 2)) := by
  have hS : 0 < P.S := by
    rw [P.S_eq]
    have : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
    exact Real.log_pos (by linarith)
  have hpos : 0 < 1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) := by
    have := P.h₁; have := P.h₂; positivity
  have hc : 1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) * 1 = 1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) := mul_one _
  refine ⟨by rw [P.port_DDstar h𝒲], hpos, fun X => ?_, fun X => by positivity, fun hQ t X => by rw [hQ]; ring⟩
  obtain ⟨hmin, hread, hst⟩ := port_storage (a := Q X) P.h₁ P.h₂ hS
  have e : ∀ a : ℝ, a ^ 2 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) = 1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂)) * a ^ 2 :=
    fun a => by ring
  refine ⟨fun u hu hr => by rw [← e]; exact hmin u hu hr, fun _ => Q X / (P.c₁ * P.S), continuous_const, hread, ?_⟩
  rw [hst, e]

end QEG.Unification.Chain
