module

public import Mathlib

@[expose] public section

/-!
# Advertised statements, second set: the quantum-gravity paper (v2.03.0)

1. `alpha_carrier`, `eta_carrier`: the form bound `α_n ≤ 5.4·10⁻⁴⁸` and the relative form bound
   `η_b < 10⁻¹⁹` of the vertex at the carrier point (Lemma S-dressed, Section S2.3);
2. `chain_bound`, `generated_coeff_bound`: products of chains and the coefficient bound
   `C_g = 385` of the generated operator (Lemma S-coeff);
3. `determination`, `determination_sup`, `canonical_trajectory`: Theorems *Determination* and
   *Canonical trajectory*;
4. `linear_locality`: locality of the linear dynamics (Eq. `lrfinite`);
5. `storage_perm_invariant`, `feshbach_commute`, `odd_coefficient_zero`, `parity_chain`: parity of
   the block map (Section S2.2);
6. `heis_linear`: the Heisenberg derivative acts on the labels of the linear observables as the
   classical generator (Theorem *Quantum evolution*);
7. `sector_hbar_eq`: a sector whose action character agrees with that of the carrier has the
   carrier's action element (Proposition *One action element*).

Each statement is proved in `SolutionGravity2.lean` from the full development, with no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace QEG.Gravity.CoeffLemma

open Real

theorem alpha_carrier (γ κp κm : ℝ) (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96)
    (_hκp0 : 0 ≤ κp) (hκp : κp ≤ 11 / 10 * γ) (hκm : γ / 2 ≤ κm) :
    3 * κp / (2 * Real.sqrt κm * 1) ≤ 5.4e-48 ∧ 3 * κp / (2 * Real.sqrt κm * 1) < 1 / 10 ^ 47 := by
  sorry

theorem eta_carrier (α U κp G : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 5.4e-48) (hU0 : 0 ≤ U) (hU : U < 5e48)
    (hκp0 : 0 ≤ κp) (hκp : κp ≤ 11 / 10 * 5.228e-96) (_hG0 : 0 ≤ G) (hG : G < 38) :
    6 * 3 * Real.sqrt U * α < 1 / 10 ^ 21 ∧
      21 * 12 * U * (3 / 8 * 3 ^ 2 * κp) < 3e-44 ∧
      G * (6 * 3 * Real.sqrt U * α + 21 * 12 * U * (3 / 8 * 3 ^ 2 * κp)) < 1 / 10 ^ 19 := by
  sorry

theorem chain_bound (β ε : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (c k : ℕ) (hc : 1 ≤ c) (hk : 3 ≤ k) (h2c : 2 * c ≤ k) :
    β ^ (2 * c) * ε ^ (k - 2 * c) ≤ ε * β ^ 2 + β ^ 4 := by
  sorry

theorem generated_coeff_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : E →L[ℝ] E) {Δ β ε : ℝ} (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ)
    (hgap : ∀ x, Δ * ‖x‖ ^ 2 ≤ inner ℝ (L x) x) (hLR : ∀ y, L (R y) = y)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93) (hε0 : 0 ≤ ε) (hε : ε < 1 / 10 ^ 45)
    (j : ℕ) (hj : j ≤ 3) {m : ℕ} (w : Fin m → ℝ) (u v : Fin m → E)
    (hw : ∑ i, |w i| ≤ 6 * 4 ^ j) (hu : ∀ i, ‖u i‖ ≤ β) (hv : ∀ i, ‖v i‖ ≤ β)
    {ι : Type*} (T : Finset ι) (hT : (T.card : ℝ) ≤ 2 * 10 ^ 18) (h : ι → ℝ)
    (hh : ∀ t ∈ T, |h t| ≤ ε * β ^ 2 + β ^ 4) :
    |∑ i, w i * inner ℝ (u i) ((R ^ (2 * j + 1)) (v i)) + ∑ t ∈ T, h t| ≤ 385 * β ^ 2 := by
  sorry

end QEG.Gravity.CoeffLemma

namespace QEG.Gravity.IterationPaper



theorem determination {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V)
    (hJ : ‖J‖ ≤ 1 / 4) (r r' g g' : ℕ → V) (γ γ' : ℕ → ℝ) (hr : ∀ n, r (n + 1) = J (r n) + g n)
    (hr' : ∀ n, r' (n + 1) = J (r' n) + g' n) (hg : ∀ n, ‖g n‖ ≤ γ n) (hg' : ∀ n, ‖g' n‖ ≤ γ' n)
    (n : ℕ) :
    ‖r n - r' n‖ ≤ ‖r 0 - r' 0‖ / 4 ^ n +
      ∑ j ∈ Finset.range n, (γ j + γ' j) / 4 ^ (n - 1 - j) := by
  sorry

theorem determination_sup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V)
    (hJ : ‖J‖ ≤ 1 / 4) (r r' g g' : ℕ → V) (γ γ' : ℕ → ℝ) (hr : ∀ n, r (n + 1) = J (r n) + g n)
    (hr' : ∀ n, r' (n + 1) = J (r' n) + g' n) (hg : ∀ n, ‖g n‖ ≤ γ n) (hg' : ∀ n, ‖g' n‖ ≤ γ' n)
    (M : ℝ) (hM : ∀ j, γ j + γ' j ≤ M) (n : ℕ) :
    ‖r n - r' n‖ ≤ ‖r 0 - r' 0‖ / 4 ^ n + 4 / 3 * M := by
  sorry

theorem canonical_trajectory {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] V) (hJ : ‖J‖ ≤ 1 / 4) (r rs g gs : ℕ → V) (γ γs : ℕ → ℝ)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (hrs : ∀ n, rs (n + 1) = J (rs n) + gs n)
    (hrs0 : rs 0 = 0) (hg : ∀ n, ‖g n‖ ≤ γ n) (hgs : ∀ n, ‖gs n‖ ≤ γs n) (Ms M : ℝ)
    (hMs : ∀ j, γs j ≤ Ms) (hM : ∀ j, γ j + γs j ≤ M) (n : ℕ) :
    ‖rs n‖ ≤ 4 / 3 * Ms ∧ ‖r n - rs n‖ ≤ ‖r 0‖ / 4 ^ n + 4 / 3 * M := by
  sorry

end QEG.Gravity.IterationPaper

namespace QEG.Gravity.LinearLocality

open Finset

theorem linear_locality {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (M : V →L[ℝ] V) (σ : V →L[ℝ] V →L[ℝ] ℝ) (hσ : ‖σ‖ ≤ 1) (f g : V) (d : ℕ)
    (hloc : ∀ n < d, σ ((M ^ n) f) g = 0) (t : ℝ) :
    |σ (NormedSpace.exp (t • M) f) g| ≤
      ‖f‖ * ‖g‖ * ((|t| * ‖M‖) ^ d / d.factorial * Real.exp (|t| * ‖M‖)) := by
  sorry

end QEG.Gravity.LinearLocality

namespace QEG.Gravity.ParityChain

open Matrix

theorem storage_perm_invariant {cells ι : Type*} [Fintype cells] [Fintype ι] (κ : ℝ)
    (C : Matrix ι ι ℝ) (ξ : cells → ι → ℝ) (π : Equiv.Perm cells) :
    κ / 4 * ∑ c, (ξ (π c) ⬝ᵥ (C *ᵥ ξ (π c))) ^ 2 = κ / 4 * ∑ c, (ξ c ⬝ᵥ (C *ᵥ ξ c)) ^ 2 := by
  sorry

end QEG.Gravity.ParityChain

namespace QEG.Gravity.ParityChain

variable {𝓡 : Type*} [Ring 𝓡]

theorem feshbach_commute (u H P G : 𝓡) (hPP : P * P = P) (hH : u * H = H * u)
    (hP : u * P = P * u) (h1 : G * ((1 - P) * H * (1 - P)) = 1 - P)
    (h2 : ((1 - P) * H * (1 - P)) * G = 1 - P) (hGQ : G = (1 - P) * G * (1 - P)) :
    u * (P * H * P - P * H * (1 - P) * G * ((1 - P) * H * P)) =
      (P * H * P - P * H * (1 - P) * G * ((1 - P) * H * P)) * u := by
  sorry

theorem odd_coefficient_zero [Algebra ℝ 𝓡] (u : 𝓡ˣ) (X : 𝓡) (hX : (u : 𝓡) * X = X * u)
    (ℓ : 𝓡 →ₗ[ℝ] ℝ) (hodd : ∀ Y, ℓ ((u : 𝓡) * Y * ↑u⁻¹) = -ℓ Y) : ℓ X = 0 := by
  sorry

theorem parity_chain [Algebra ℝ 𝓡] (u : 𝓡ˣ) (H P G : 𝓡) (hPP : P * P = P)
    (hH : (u : 𝓡) * H = H * u) (hP : (u : 𝓡) * P = P * u)
    (h1 : G * ((1 - P) * H * (1 - P)) = 1 - P) (h2 : ((1 - P) * H * (1 - P)) * G = 1 - P)
    (hGQ : G = (1 - P) * G * (1 - P)) (ℓ : 𝓡 →ₗ[ℝ] ℝ)
    (hodd : ∀ Y, ℓ ((u : 𝓡) * Y * ↑u⁻¹) = -ℓ Y) :
    ℓ (P * H * P - P * H * (1 - P) * G * ((1 - P) * H * P)) = 0 := by
  sorry

end QEG.Gravity.ParityChain

namespace QEG.Gravity

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The Hamiltonian of one mode. -/
noncomputable def modeH (ω : ℝ) (q p : R) : R :=
  (1 / 2 : ℂ) • (p * p + ((ω ^ 2 : ℝ) : ℂ) • (q * q))

/-- The Heisenberg derivative. -/
noncomputable def heisD (ħ ω : ℝ) (q p X : R) : R :=
  (Complex.I / (ħ : ℂ)) • (modeH ω q p * X - X * modeH ω q p)

theorem heis_linear (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) (a b : ℂ) :
    heisD ħ ω q p (a • q + b • p) = (-(((ω ^ 2 : ℝ) : ℂ)) * b) • q + a • p := by
  sorry

theorem sector_hbar_eq (ħ ħ' : ℝ) (hħ : 0 < ħ) (hħ' : 0 < ħ')
    (h : ∀ A : ℝ, Complex.exp (Complex.I * ((A / ħ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((A / ħ' : ℝ) : ℂ))) : ħ' = ħ := by
  sorry

end QEG.Gravity
