module

public import QEG.PaperI.FockDerived
public import QEG.PaperI.Matching

/-!
# Paper I, Corollary «Exact orbit–character matching»: the spectrum is derived

The matching corollary uses the spectrum `ħ(n₁ + n₂ + 1)` of the frequency action of the
two-helicity block. Here it is derived, not assumed:

* `comm_pow`, `lower_vac`, `number_eigen`, `fock_ne`: from `[a, a†] = 1` and `aΩ = 0` alone, the
  vectors `a†ᵏΩ` are eigenvectors of `a†a` with eigenvalue `k`, and they are nonzero.
* `two_mode_eigen`: the same for two commuting modes, eigenvalue `k + l` of `N₁ + N₂`.
* `gQ`, `gP`, `g_ccr`, `gQ_comm`, `gP_comm`: the Schrödinger realization of the two TT modes on
  `p(x) e^{−c|x|²}` (`Q_r = x_r`, `P_r = −iħ(∂_r − 2c x_r)`) satisfies the canonical commutation
  relations; the Gaussian `Ω = 1` is annihilated by both lowering operators.
* `frequency_action_spectrum`: with `ladder_hamiltonian`, `(H₀ + H₁) v = ħω(k + l + 1) v` on the
  nonzero Fock vectors.
* `full_turn_on_spectrum`, `least_eigenvalue`: the full turn is the identity on every derived
  eigenvector, and the least eigenvalue of the frequency action is `ħ` (the `J` of `faithful_iff`).
-/

@[expose] public section

open MvPolynomial


namespace QEG.Fock

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem comm_pow (a b : Module.End ℂ M) (h : a * b - b * a = 1) (k : ℕ) :
    a * b ^ (k + 1) = b ^ (k + 1) * a + ((k + 1 : ℕ) : ℂ) • b ^ k := by
  induction k with
  | zero => simp; rw [← sub_eq_iff_eq_add']; exact h
  | succ k ih =>
    have hab : a * b = b * a + 1 := by rw [← sub_eq_iff_eq_add']; exact h
    calc a * b ^ (k + 1 + 1) = (a * b ^ (k + 1)) * b := by rw [pow_succ b (k + 1), mul_assoc]
      _ = b ^ (k + 1) * (a * b) + ((k + 1 : ℕ) : ℂ) • (b ^ k * b) := by
          rw [ih, add_mul, mul_assoc, smul_mul_assoc]
      _ = b ^ (k + 1 + 1) * a + ((k + 1 + 1 : ℕ) : ℂ) • b ^ (k + 1) := by
          rw [hab, mul_add, mul_one, ← mul_assoc, ← pow_succ, ← pow_succ]
          push_cast
          module

theorem lower_vac (a b : Module.End ℂ M) (h : a * b - b * a = 1) (Ω : M) (hΩ : a Ω = 0) (k : ℕ) :
    a ((b ^ (k + 1)) Ω) = ((k + 1 : ℕ) : ℂ) • (b ^ k) Ω := by
  have := congrArg (fun T : Module.End ℂ M => T Ω) (comm_pow a b h k)
  simpa [Module.End.mul_apply, hΩ] using this

theorem number_eigen (a b : Module.End ℂ M) (h : a * b - b * a = 1) (Ω : M) (hΩ : a Ω = 0) (k : ℕ) :
    (b * a) ((b ^ k) Ω) = (k : ℂ) • (b ^ k) Ω := by
  cases k with
  | zero => simp [Module.End.mul_apply, hΩ]
  | succ k =>
    rw [Module.End.mul_apply, lower_vac a b h Ω hΩ k, map_smul, ← Module.End.mul_apply, ← pow_succ']

theorem fock_ne (a b : Module.End ℂ M) (h : a * b - b * a = 1) (Ω : M) (hΩ : a Ω = 0)
    (hΩ0 : Ω ≠ 0) (k : ℕ) : (a ^ k) ((b ^ k) Ω) = (k.factorial : ℂ) • Ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, lower_vac a b h Ω hΩ k, map_smul, ih, smul_smul]
    push_cast [Nat.factorial_succ]; ring_nf

end QEG.Fock

namespace QEG.Fock

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **Two modes**: the Fock vectors `b₀ᵏ b₁ˡ Ω` are eigenvectors of `N₀ + N₁` with eigenvalue
`k + l`, and they are nonzero. -/
theorem two_mode_eigen (a₀ b₀ a₁ b₁ : Module.End ℂ M) (h₀ : a₀ * b₀ - b₀ * a₀ = 1)
    (h₁ : a₁ * b₁ - b₁ * a₁ = 1) (c₁ : a₀ * b₁ = b₁ * a₀) (c₂ : b₀ * a₁ = a₁ * b₀)
    (c₃ : b₀ * b₁ = b₁ * b₀) (c₄ : a₀ * a₁ = a₁ * a₀) (Ω : M) (hΩ₀ : a₀ Ω = 0) (hΩ₁ : a₁ Ω = 0)
    (hΩ : Ω ≠ 0) (k l : ℕ) :
    (b₀ * a₀ + b₁ * a₁) ((b₀ ^ k) ((b₁ ^ l) Ω)) = ((k + l : ℕ) : ℂ) • (b₀ ^ k) ((b₁ ^ l) Ω) ∧
      (b₀ ^ k) ((b₁ ^ l) Ω) ≠ 0 := by
  -- `b₁ˡ Ω` is killed by `a₀`
  have hΨ : a₀ ((b₁ ^ l) Ω) = 0 := by
    have : a₀ * b₁ ^ l = b₁ ^ l * a₀ := (Commute.pow_right c₁ l)
    have := congrArg (fun T : Module.End ℂ M => T Ω) this
    simpa [Module.End.mul_apply, hΩ₀] using this
  have e0 := number_eigen a₀ b₀ h₀ ((b₁ ^ l) Ω) hΨ k
  have hc : (b₁ * a₁) * b₀ ^ k = b₀ ^ k * (b₁ * a₁) := by
    have h1 : Commute b₁ b₀ := c₃.symm
    have h2 : Commute a₁ b₀ := c₂.symm
    exact ((h1.mul_left h2).pow_right k)
  have e1 : (b₁ * a₁) ((b₀ ^ k) ((b₁ ^ l) Ω)) = (l : ℂ) • (b₀ ^ k) ((b₁ ^ l) Ω) := by
    rw [← Module.End.mul_apply, hc, Module.End.mul_apply, number_eigen a₁ b₁ h₁ Ω hΩ₁ l, map_smul]
  refine ⟨?_, ?_⟩
  · rw [LinearMap.add_apply, e0, e1, ← add_smul]; push_cast; ring_nf
  · intro h0
    -- apply `a₀ᵏ a₁ˡ`: the result is `k! l! Ω ≠ 0`
    have hca : a₀ ^ k * b₁ ^ l = b₁ ^ l * a₀ ^ k := (Commute.pow_pow c₁ k l)
    have e := fock_ne a₀ b₀ h₀ ((b₁ ^ l) Ω) hΨ (by
      intro hz
      have := fock_ne a₁ b₁ h₁ Ω hΩ₁ hΩ l
      rw [hz, map_zero] at this
      exact hΩ (by
        have hf : ((l.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
        exact (smul_eq_zero.mp this.symm).resolve_left hf)) k
    rw [h0, map_zero] at e
    have := fock_ne a₁ b₁ h₁ Ω hΩ₁ hΩ l
    have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hz := (smul_eq_zero.mp e.symm).resolve_left hf
    rw [hz, map_zero] at this
    have hf' : ((l.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
    exact hΩ ((smul_eq_zero.mp this.symm).resolve_left hf')

end QEG.Fock

namespace QEG.Fock

open MvPolynomial

/-- The Schrödinger realization on `p(x) e^{−c|x|²}`, written on the polynomial factor `p`:
`Q_r = x_r`, `P_r = −iħ (∂_r − 2c x_r)`. -/
noncomputable def gQ (r : Fin 2) : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  LinearMap.mulLeft ℂ (X r)

noncomputable def gP (ħ c : ℂ) (r : Fin 2) : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (-(Complex.I * ħ)) • ((pderiv r).toLinearMap - (2 * c) • LinearMap.mulLeft ℂ (X r))

theorem g_ccr (ħ c : ℂ) (r s : Fin 2) :
    gQ r * gP ħ c s - gP ħ c s * gQ r =
      (if r = s then Complex.I * ħ else 0) • (1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := by
  refine LinearMap.ext fun p => ?_
  have e : (pderiv s) (X r * p) = (if r = s then 1 else 0) * p + X r * (pderiv s) p := by
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
    by_cases h : r = s
    · subst h; simp; ring
    · simp [h]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, gQ, gP, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, Module.End.one_apply]
  change X r * ((-(Complex.I * ħ)) • ((pderiv s) p - (2 * c) • (X s * p))) -
    (-(Complex.I * ħ)) • ((pderiv s) (X r * p) - (2 * c) • (X s * (X r * p))) = _
  rw [e]
  by_cases h : r = s
  · simp [h, smul_eq_C_mul]; ring
  · simp [h, smul_eq_C_mul]; ring

theorem gQ_comm (r s : Fin 2) : gQ r * gQ s = gQ s * gQ r := by
  refine LinearMap.ext fun p => ?_; simp [gQ]; ring

theorem gP_comm (ħ c : ℂ) (r s : Fin 2) : gP ħ c r * gP ħ c s = gP ħ c s * gP ħ c r := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, gP, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply]
  change (-(Complex.I * ħ)) • ((pderiv r) ((-(Complex.I * ħ)) • ((pderiv s) p - (2 * c) • (X s * p))) -
      (2 * c) • (X r * ((-(Complex.I * ħ)) • ((pderiv s) p - (2 * c) • (X s * p))))) =
    (-(Complex.I * ħ)) • ((pderiv s) ((-(Complex.I * ħ)) • ((pderiv r) p - (2 * c) • (X r * p))) -
      (2 * c) • (X s * ((-(Complex.I * ħ)) • ((pderiv r) p - (2 * c) • (X r * p)))))
  simp only [map_smul, map_sub, Derivation.leibniz, pderiv_X, smul_eq_C_mul]
  rw [pderiv_comm r s]
  by_cases h : r = s
  · subst h; ring
  · simp [Pi.single_apply, h, Ne.symm h]; left; ring

end QEG.Fock

namespace QEG.Fock

open MvPolynomial

/-- **Corollary «Exact orbit–character matching»: the spectrum of the frequency action.** In the
Schrödinger realization of the two TT modes (`Q_r = x_r`, `P_r = −iħ(∂_r − 2c x_r)` on
`p(x) e^{−c|x|²}`, `2cβħ = α`), the oscillator Hamiltonians `H_r = P_r²/2m + mω²Q_r²/2` satisfy, on
the Fock vectors `a₀†ᵏ a₁†ˡ Ω` (`Ω = 1`, the Gaussian),
`(H₀ + H₁) v = ħω (k + l + 1) v`, `v ≠ 0`: the frequency action `(H₀ + H₁)/ω` has the eigenvalues
`ħ(n₁ + n₂ + 1)`, the least one `ħ`. -/
theorem frequency_action_spectrum (m ω ħ α β c : ℂ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hω : ω ≠ 0)
    (hα : α ^ 2 = m * ω / (2 * ħ)) (hβ : β ^ 2 = 1 / (2 * m * ω * ħ))
    (hαβ : α * β = 1 / (2 * ħ)) (hc : 2 * c * β * ħ = α) (k l : ℕ) :
    let a := fun r : Fin 2 => α • gQ r + (Complex.I * β) • gP ħ c r
    let b := fun r : Fin 2 => α • gQ r - (Complex.I * β) • gP ħ c r
    let H := fun r : Fin 2 => (1 / (2 * m)) • (gP ħ c r * gP ħ c r) +
      (m * ω ^ 2 / 2) • (gQ r * gQ r)
    let v := (b 0 ^ k) ((b 1 ^ l) (1 : MvPolynomial (Fin 2) ℂ))
    (H 0 + H 1) v = (ħ * ω * ((k + l : ℕ) + 1 : ℂ)) • v ∧ v ≠ 0 := by
  intro a b H v
  have d : ∀ r : Fin 2, gQ r * gP ħ c r - gP ħ c r * gQ r =
      (Complex.I * ħ) • (1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := by
    intro r; rw [g_ccr, if_pos rfl]
  have off : ∀ r s : Fin 2, r ≠ s → gQ r * gP ħ c s = gP ħ c s * gQ r := by
    intro r s h
    have := g_ccr ħ c r s
    rw [if_neg h, zero_smul] at this
    exact sub_eq_zero.mp this
  obtain ⟨e00, e11, e01, e10, eaa⟩ := ladder_ccr ħ α β hαβ hħ (gQ 0) (gQ 1) (gP ħ c 0) (gP ħ c 1)
    (d 0) (d 1) (off 0 1 (by decide)) (off 1 0 (by decide)) (gQ_comm 0 1) (gP_comm ħ c 0 1)
  have ebb : b 0 * b 1 = b 1 * b 0 := by
    simp only [b, sub_mul, mul_sub, smul_mul_smul_comm]
    rw [gQ_comm 0 1, off 0 1 (by decide), ← off 1 0 (by decide), gP_comm ħ c 0 1]
    module
  -- the vacuum
  have hvac : ∀ r, a r 1 = 0 := by
    intro r
    simp only [a, LinearMap.add_apply, LinearMap.smul_apply, gQ, gP, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, mul_one]
    change α • X r + (Complex.I * β) • ((-(Complex.I * ħ)) • ((pderiv r) 1 - (2 * c) • X r)) = 0
    rw [(pderiv r).map_one_eq_zero]
    simp only [zero_sub, smul_neg, smul_smul, smul_eq_C_mul]
    rw [← sub_eq_add_neg, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← sub_mul, ← C_sub]
    rw [show α - Complex.I * β * -(Complex.I * ħ) * (2 * c) = α - 2 * c * β * ħ * (-(Complex.I ^ 2)) by ring,
      Complex.I_sq, hc]
    simp
  have h1 : (1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := one_ne_zero
  obtain ⟨heig, hne⟩ := two_mode_eigen (a 0) (b 0) (a 1) (b 1) e00 e11
    (sub_eq_zero.mp e01) (sub_eq_zero.mp e10).symm ebb (sub_eq_zero.mp eaa) 1 (hvac 0) (hvac 1) h1 k l
  refine ⟨?_, hne⟩
  have hH : ∀ r : Fin 2, H r = (ħ * ω) • (b r * a r + (1 / 2 : ℂ) • 1) := fun r =>
    ladder_hamiltonian m ω ħ α β hm hħ hω hα hβ hαβ (gQ r) (gP ħ c r) (d r)
  rw [LinearMap.add_apply, hH 0, hH 1, ← LinearMap.add_apply, ← smul_add]
  rw [show b 0 * a 0 + (1 / 2 : ℂ) • 1 + (b 1 * a 1 + (1 / 2 : ℂ) • 1) =
    (b 0 * a 0 + b 1 * a 1) + (1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) by module]
  rw [LinearMap.smul_apply, LinearMap.add_apply, heig, Module.End.one_apply]
  change (ħ * ω) • (((k + l : ℕ) : ℂ) • v + v) = (ħ * ω * ((k + l : ℕ) + 1 : ℂ)) • v
  module

end QEG.Fock

namespace QEG.Fock

open MvPolynomial Complex Real

/-- **One helicity plane**: on a single mode, `H v = ħω(k + ½) v` for `v = a†ᵏΩ ≠ 0`, so the full
turn is `−1` there (`Matching.full_turn_one_mode`). -/
theorem one_mode_spectrum (m ω ħ α β c : ℂ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hω : ω ≠ 0)
    (hα : α ^ 2 = m * ω / (2 * ħ)) (hβ : β ^ 2 = 1 / (2 * m * ω * ħ))
    (hαβ : α * β = 1 / (2 * ħ)) (hc : 2 * c * β * ħ = α) (r : Fin 2) (k : ℕ) :
    let a := α • gQ r + (Complex.I * β) • gP ħ c r
    let b := α • gQ r - (Complex.I * β) • gP ħ c r
    let H := (1 / (2 * m)) • (gP ħ c r * gP ħ c r) + (m * ω ^ 2 / 2) • (gQ r * gQ r)
    let v := (b ^ k) (1 : MvPolynomial (Fin 2) ℂ)
    H v = (ħ * ω * ((k : ℂ) + 1 / 2)) • v ∧ v ≠ 0 := by
  intro a b H v
  have d : gQ r * gP ħ c r - gP ħ c r * gQ r =
      (Complex.I * ħ) • (1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := by
    rw [g_ccr, if_pos rfl]
  have hab : a * b - b * a = 1 := by
    simp only [a, b, sub_mul, mul_sub, add_mul, mul_add, smul_mul_smul_comm]
    have : gP ħ c r * gQ r = gQ r * gP ħ c r - (Complex.I * ħ) • 1 := by rw [← d]; abel
    rw [this]
    calc _ = (2 * (α * β) * ħ * (-(Complex.I ^ 2))) •
          (1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := by module
      _ = 1 := by rw [hαβ, Complex.I_sq]; field_simp; simp
  have hvac : a 1 = 0 := by
    simp only [a, LinearMap.add_apply, LinearMap.smul_apply, gQ, gP, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, mul_one]
    change α • X r + (Complex.I * β) • ((-(Complex.I * ħ)) • ((pderiv r) 1 - (2 * c) • X r)) = 0
    rw [(pderiv r).map_one_eq_zero]
    simp only [zero_sub, smul_neg, smul_smul, smul_eq_C_mul]
    rw [← sub_eq_add_neg, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← sub_mul, ← C_sub]
    rw [show α - Complex.I * β * -(Complex.I * ħ) * (2 * c) = α - 2 * c * β * ħ * (-(Complex.I ^ 2)) by ring,
      Complex.I_sq, hc]
    simp
  have hH : H = (ħ * ω) • (b * a + (1 / 2 : ℂ) • 1) :=
    ladder_hamiltonian m ω ħ α β hm hħ hω hα hβ hαβ (gQ r) (gP ħ c r) d
  refine ⟨?_, ?_⟩
  · rw [hH, LinearMap.smul_apply, LinearMap.add_apply, number_eigen a b hab 1 hvac k,
      LinearMap.smul_apply, Module.End.one_apply]
    change (ħ * ω) • ((k : ℂ) • v + (1 / 2 : ℂ) • v) = _
    module
  · intro h0
    have := fock_ne a b hab 1 hvac one_ne_zero k
    change (a ^ k) v = _ at this
    rw [h0, map_zero] at this
    have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    exact one_ne_zero ((smul_eq_zero.mp this.symm).resolve_left hf)

/-- The full turn `exp(−2πi E/(ħω))` is the identity on each derived eigenvalue
`E = ħω(k + l + 1)` of `H₀ + H₁` (`frequency_action_spectrum`, `Matching.full_turn_two_modes`). -/
theorem full_turn_on_spectrum (ħ ω : ℂ) (hħ : ħ ≠ 0) (hω : ω ≠ 0) (k l : ℕ) :
    Complex.exp (-(2 * π * I) * ((ħ * ω * ((k + l : ℕ) + 1 : ℂ)) / (ħ * ω))) = 1 := by
  rw [show (ħ * ω * ((k + l : ℕ) + 1 : ℂ)) / (ħ * ω) = ((k + l + 1 : ℕ) : ℂ) by
    field_simp; push_cast; ring]
  exact QEG.PaperI.Matching.full_turn_two_modes k l

/-- The least eigenvalue of the frequency action `(H₀ + H₁)/ω` on the derived Fock vectors is
`ħ`, attained at `k = l = 0`: every eigenvalue `ħ(k + l + 1)` has real part `≥ ħ` for `ħ > 0`. -/
theorem least_eigenvalue (ħ : ℝ) (hħ : 0 < ħ) (k l : ℕ) :
    ħ ≤ ħ * ((k + l : ℕ) + 1 : ℝ) ∧ ħ * (((0 + 0 : ℕ) : ℝ) + 1) = ħ := by
  refine ⟨?_, by simp⟩
  have : (1 : ℝ) ≤ ((k + l : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg (k + l) : (0:ℝ) ≤ _)]
  nlinarith

end QEG.Fock
