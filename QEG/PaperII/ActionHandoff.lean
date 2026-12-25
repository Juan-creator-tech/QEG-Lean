module

public import QEG.PaperII.ActionLine
public import QEG.PaperII.AdmissibleRegular
public import QEG.PaperII.ScalingGluing
public import QEG.PaperI.ModalDegrees
public import QEG.PaperI.Gluing
public import QEG.PaperI.OscillatorSpectrum

@[expose] public section

/-!
# Paper II, Section 4, assembled on Paper I

* `admissible_generators_iff`: Proposition 4.4, both directions: the preservation conditions of
  Definition 4.3 hold exactly when the remaining quantities transform by the listed laws.
* `action_line_handoff`: Theorem 4.5. The central element is common to the connected regions
  (Paper I, `Gluing.chain_glue`), the fundamental orbit has action `ħ` (Paper I, `least_eigenvalue`, and
  the faithful descent `faithful_iff`), and action has degree `D − 2 = 2` at `D = 4` (Paper I,
  `modal_degree_table`, realized by `modal_action_dilation`), so a passive change `L' = λ L` of the
  reference coordinate multiplies `ħ`, `J_γ` and `𝒮` by `λ²` and leaves `J_γ/ħ`, `𝒮/ħ` invariant.
-/

namespace QEG.PaperII

open Complex Real

/-- **Uniform admissible rescalings** (Proposition 4.4): the preservation conditions hold exactly when
the remaining quantities transform by Equations (oneformreparam)–(actionreparam). -/
theorem admissible_generators_iff {a f ℓ m σ τ : ℝ} (ha : 0 < a) (hf : 0 < f) (hl : 0 < ℓ)
    (hm : 0 < m) (hσ : 0 < σ) (hτ : 0 < τ)
    {A J J' cA cA' Φ q q' κ κ' qA qA' e M M' ω ω' t S S' ħ ħ' : ℝ}
    (hA : A ≠ 0) (hΦ : Φ ≠ 0) (hq : qA ≠ 0) (he : e ≠ 0) (ht : t ≠ 0) (hħ : ħ ≠ 0) (hS0 : S ≠ 0)
    (hS : S' = σ * S) :
    (J' * (a * A) = σ * (J * A) ∧ cA' * (a * A) ^ 2 = σ * (cA * A ^ 2) ∧ q' * (f * Φ) = σ * (q * Φ) ∧
      κ' * (f / ℓ) ^ 2 * ℓ ^ 3 = σ * κ ∧ qA' * (m * e) = qA * e ∧
      M' * (qA' / τ) ^ 2 * τ = σ * (M * qA ^ 2) ∧ ω' * (τ * t) = ω * t ∧ S' / ħ' = S / ħ) ↔
    (J' = σ * a⁻¹ * J ∧ cA' = σ * a⁻¹ ^ 2 * cA ∧ q' = σ * f⁻¹ * q ∧
      κ' = σ * f⁻¹ ^ 2 * ℓ⁻¹ * κ ∧ qA' = m⁻¹ * qA ∧ M' = σ * m ^ 2 * τ * M ∧
      ω' = τ⁻¹ * ω ∧ ħ' = σ * ħ) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact admissible_generators ha hf hl hm hσ hτ hA hΦ hq he ht hħ h1 h2 h3 h4 h5 h6 h7 hS h8 hS0
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [hS]) <;> field_simp

/-- **Exact action-line handoff and covariance** (Theorem 4.5), assembled on Paper I. (i) Regions
whose phases agree near zero have one central element and one orientation (`chain_glue`). (ii) The
least action of the frequency spectrum is `ħ`, the fundamental orbit (`least_eigenvalue`), and
the central character is faithful on its action circle exactly for `J_γ = ħ` (`faithful_iff`).
(iii) The modal action of degree `D − 2` has `D − 2 = 2` at `D = 4` (`modal_degree_table`), so under
`L' = λ L` the central element, the orbit action and the history action are multiplied by
`λ^(D−2) = λ²` and their ratios to `ħ` are unchanged. -/
theorem action_line_handoff {n : ℕ} (ε ħ : Fin (n + 1) → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hħ : ∀ i, 0 < ħ i)
    (hglue : ∀ i : Fin n, ∀ᶠ s in nhds (0 : ℝ),
      exp (I * ((ε i.castSucc / ħ i.castSucc * s : ℝ) : ℂ)) = exp (I * ((ε i.succ / ħ i.succ * s : ℝ) : ℂ)))
    (m K J₀ : ℝ) (hm : m ≠ 0) (hK : K ≠ 0) (hJ : J₀ ≠ 0) (D pm pK pJ : ℤ)
    (hhom : ∀ q : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∀ lam : ℝ, 0 < lam →
        PaperI.modalAction (lam ^ pm * m) (lam ^ pK * K) (lam ^ pJ * J₀) (PaperI.dil lam q) =
          lam ^ (D - 2) * PaperI.modalAction m K J₀ q)
    (hD : D = 4) (lam Jγ S : ℝ) (hl : lam ≠ 0) :
    (∀ i, ε i = ε 0 ∧ ħ i = ħ 0) ∧
    (∀ k l : ℕ, ħ 0 ≤ ħ 0 * ((k + l : ℕ) + 1 : ℝ)) ∧
    ((∀ A : ℝ, Complex.exp (I * ((A / ħ 0 : ℝ) : ℂ)) = 1 → ∃ m : ℤ, A = m * (2 * π * (1 * ħ 0)))) ∧
    D - 2 = 2 ∧
    (lam ^ (D - 2) * Jγ) / (lam ^ (D - 2) * ħ 0) = Jγ / ħ 0 ∧
    (lam ^ (D - 2) * S) / (lam ^ (D - 2) * ħ 0) = S / ħ 0 := by
  have hdeg := (PaperI.modal_degree_table m K J₀ hm hK hJ D pm pK pJ hhom).2.2.2 hD
  have h0 := hħ 0
  have hlp : lam ^ (D - 2) ≠ 0 := zpow_ne_zero _ hl
  refine ⟨PaperI.Gluing.chain_glue ε ħ hε hħ hglue, fun k l => (QEG.Fock.least_eigenvalue (ħ 0) h0 k l).1,
    ?_, hdeg.2.2.2.1, by field_simp, by field_simp⟩
  have := (faithful_iff (ħ 0) h0 1 le_rfl).2 rfl
  simpa using this

/-- **The degree-two action is realized** (Paper I, `modal_action_dilation`): with the degree table
`p_m = 1`, `p_K = −1`, `p_J = 0`, the hypothesis of `action_line_handoff` holds at `D = 4`. -/
theorem action_line_handoff_nonvacuous (m K J₀ : ℝ) :
    ∀ q : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∀ lam : ℝ, 0 < lam →
        PaperI.modalAction (lam ^ (1 : ℤ) * m) (lam ^ (-1 : ℤ) * K) (lam ^ (0 : ℤ) * J₀) (PaperI.dil lam q) =
          lam ^ ((4 : ℤ) - 2) * PaperI.modalAction m K J₀ q :=
  fun q hq _ lam hl => PaperI.modal_action_dilation m K J₀ (hq.differentiable (by simp)) hl

end QEG.PaperII
