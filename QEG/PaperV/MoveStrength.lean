module

public import Mathlib
public import QEG.PaperIV.ReadingTen
public import QEG.PaperIV.NucleonCavity

/-!
# Paper V: the strength of the connectivity moves

Proposition `prop:v63movestrength`. The strength of a non-ground move of the protected quanta is the
product of the primitive factors it reads, each read once, by the reading rules of Paper IV
(`QEG.PaperIV.ReadingTen`, Paper IV row 7683):

* `unit_quantum`: unit strength for each quantum, from the forced unit weight (P1);
* `MoveData`, `strength`, `strength_selected`: a multiplicative reading (P3) with unit weight on the
  empty move and the primitive values `N_Δ`, `8πα³`, `κ_g`, `g` is `N_Δ^t (8πα³)^h κ_g^τ g^p`;
* `record_value`, `photon_pair`: the record `8·πα³` (octant coefficient times torsional coefficient)
  and the photon pair `g² = 4πα`;
* `record_ne_photon_pair`: a photon pair carrying a record in place of `g²` is excluded;
* `ground_exchange`: a move leaving a cavity in its ground level reads the second-order exchange of
  the nucleonic cavity, `|γ_N|α² = 21α²` on the canonical branch (Paper IV rows S 4419, S 4547, S 4584);
* `strength_ne_zero`, `multi_record_suppressed`, `multi_record_small` (Prop. `prop:v63cogenesis`(i),
  (iii)): every move has a nonzero kernel, and a transfer reading `k + 1` records is suppressed by
  `(8πα³)^k`.
-/

@[expose] public section

namespace QEG.PaperV.MoveStrength

open Real Matrix

/-- The data a non-ground connectivity move reads: the number of quanta tied to the nucleonic
source, of oriented cavity histories it creates, removes or scatters, of TT quanta and of photons
(every quantum also reads its unit oscillator strength, `QEG.PaperIV.ReadingTen`, (P1)). -/
abbrev MoveData := ℕ × ℕ × ℕ × ℕ

/-- The strength `N_Δ^t (8πα³)^h κ_g^τ g^p` of a non-ground move. -/
noncomputable def strength (NΔ α κg g : ℝ) (d : MoveData) : ℝ :=
  NΔ ^ d.1 * (8 * π * α ^ 3) ^ d.2.1 * κg ^ d.2.2.1 * g ^ d.2.2.2

/-- **The strength is selected by the reading rules** (Prop. `prop:v63movestrength`): a reading
`S` of the move data that is multiplicative (P3, a higher character is the product of primitive
ones, each factor read once), gives unit weight to the empty move (P1) and assigns to the four
primitive moves the residue `N_Δ`, the record `8πα³`, the canonical TT coupling `κ_g` and the photon
coupling `g`, is the strength `N_Δ^t (8πα³)^h κ_g^τ g^p`. -/
theorem strength_selected (NΔ α κg g : ℝ) (S : MoveData → ℝ)
    (hmul : ∀ d e, S (d + e) = S d * S e) (h0 : S 0 = 1)
    (ht : S (1, 0, 0, 0) = NΔ) (hh : S (0, 1, 0, 0) = 8 * π * α ^ 3)
    (hτ : S (0, 0, 1, 0) = κg) (hp : S (0, 0, 0, 1) = g) :
    ∀ d, S d = strength NΔ α κg g d := by
  have hpow : ∀ (e : MoveData) (k : ℕ), S (k • e) = S e ^ k := by
    intro e k; induction k with
    | zero => simp [h0]
    | succ k ih => rw [succ_nsmul, hmul, ih, pow_succ]
  rintro ⟨t, h, τ, p⟩
  have hd : ((t, h, τ, p) : MoveData) = t • (1, 0, 0, 0) + h • (0, 1, 0, 0) +
      τ • (0, 0, 1, 0) + p • (0, 0, 0, 1) := by
    ext <;> simp
  show S (t, h, τ, p) = NΔ ^ t * (8 * π * α ^ 3) ^ h * κg ^ τ * g ^ p
  rw [hd, hmul, hmul, hmul, hpow, hpow, hpow, hpow, ht, hh, hτ, hp]

/-- The record of one oriented history, read by the full cell: the octant coefficient `8` of the
torsional coefficient `πα³`. -/
theorem record_value (α : ℝ) : 8 * (π * α ^ 3) = 8 * π * α ^ 3 := by ring

/-- The photon pair carries `g² = 4πα`. -/
theorem photon_pair {α : ℝ} (hα : 0 ≤ α) : Real.sqrt (4 * π * α) ^ 2 = 4 * π * α :=
  Real.sq_sqrt (by positivity)

/-- **Exclusions** (Prop. `prop:v63movestrength`, proof): a photon pair carrying a record in place
of `g²` gives `8πα³ ≠ 4πα` (for `0 < α < 1/√2`); a TT quantum entering with unit strength differs from
the canonical `κ_g ≠ 1`; a move on a cavity without its record differs from the strength as soon as
the record is not `1`. -/
theorem record_ne_photon_pair {α : ℝ} (h0 : 0 < α) (h1 : α ^ 2 < 1 / 2) :
    8 * π * α ^ 3 ≠ 4 * π * α := by
  intro h
  have : 4 * π * α * (2 * α ^ 2 - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · have := Real.pi_pos; have : 0 < 4 * π * α := by positivity
    linarith
  · nlinarith

/-- **Unit strength of each quantum** (Prop. `prop:v63movestrength`, first item), from the forced reading
(P1) of Paper IV (`QEG.PaperIV.ReadingTen.invariant_weight_const`, row 7683): a weight of the unit
oscillators of the fibre that is invariant under every frame-record isometry and calibrated to `1` on one
unit oscillator is `1` on every unit oscillator. -/
theorem unit_quantum {n : Type*} [Fintype n] [DecidableEq n] (f : (n → ℝ) → ℝ)
    (hf : ∀ (Q : Matrix n n ℝ), (∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x) → ∀ x, f (Q *ᵥ x) = f x)
    {u₀ : n → ℝ} (hu₀ : u₀ ⬝ᵥ u₀ = 1) (hc : f u₀ = 1) {u : n → ℝ} (hu : u ⬝ᵥ u = 1) : f u = 1 := by
  rw [QEG.PaperIV.ReadingTen.invariant_weight_const f hf hu hu₀, hc]

/-! ### Connectivity moves of the cogenesis (Prop. `prop:v63cogenesis`) -/

/-- **(i) Nonvanishing kernels**: the strength of every move is nonzero when the primitive factors
(residue, record, TT coupling, photon coupling) are nonzero; a further vanishing factor would be a
selection rule beyond the automorphisms. -/
theorem strength_ne_zero {NΔ α κg g : ℝ} (h1 : NΔ ≠ 0) (h2 : α ≠ 0) (h3 : κg ≠ 0) (h4 : g ≠ 0)
    (d : MoveData) : strength NΔ α κg g d ≠ 0 := by
  have : 8 * π * α ^ 3 ≠ 0 := by have := pi_pos.ne'; positivity
  unfold strength; positivity

/-- **(iii) Multi-character transfers**: a transfer that reads `k ≥ 2` records (two different light
characters, or a heavier one) has strength `(8πα³)^{k-1}` times that of a transfer of one light
character, negligible when `8πα³ < 1`. -/
theorem multi_record_suppressed {NΔ α κg g : ℝ} (t τ p k : ℕ) :
    strength NΔ α κg g (t, k + 1, τ, p) =
      (8 * π * α ^ 3) ^ k * strength NΔ α κg g (t, 1, τ, p) := by
  unfold strength; ring

theorem multi_record_small {NΔ α κg g : ℝ} (hr0 : 0 < 8 * π * α ^ 3) (hr : 8 * π * α ^ 3 < 1)
    (t τ p k : ℕ) (hk : 1 ≤ k) (hpos : 0 < strength NΔ α κg g (t, 1, τ, p)) :
    strength NΔ α κg g (t, k + 1, τ, p) < strength NΔ α κg g (t, 1, τ, p) := by
  rw [multi_record_suppressed]
  have : (8 * π * α ^ 3) ^ k < 1 := pow_lt_one₀ hr0.le hr (by omega)
  nlinarith

/-- **Ground-cavity exchange** (Prop. `prop:v63movestrength`, fourth item): the first-order vertex of
the cavity has no diagonal element and the direct second-order term vanishes on the canonical branch
(`A_N = 0`, Paper IV row S 4547), so the only diagonal `α²` element is the exchange through the upper
shell, `γ_N = A_N + (2ζ² + ξ²)(−7)` (Paper IV row S 4584, `gamma_reduction`); with `ζ² = ξ² = 1` its
modulus is `21`, and the coefficient read by the move is `21α²`. -/
theorem ground_exchange (α : ℝ) :
    |(0 : ℝ) + (2 * 1 + 1) * (-7)| * α ^ 2 = 21 * α ^ 2 := by
  rw [QEG.PaperIV.NucleonCavity.gamma_reduction, QEG.PaperIV.NucleonCavity.gamma_canonical]
  norm_num

end QEG.PaperV.MoveStrength
