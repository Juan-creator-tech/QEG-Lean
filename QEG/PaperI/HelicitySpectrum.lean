module

public import QEG.PaperI.OscillatorSpectrum

/-!
# Paper I, Corollary «Exact orbit–character matching»: the helicity spectrum

The helicity action `ℓ̂ = Q₁P₂ − Q₂P₁` (here `Q₀P₁ − Q₁P₀`) is the moment map of the polarization
return. From the canonical commutation relations alone, `[ℓ̂, Q₀ ± iQ₁] = ±ħ(Q₀ ± iQ₁)` and likewise
for `P`; the circular creation operators `B± = b₀ ± i b₁` raise helicity by `±ħ`, the circular
annihilators `A± = (a₀ ∓ i a₁)/2` satisfy `[A±, B±] = 1`, and the Gaussian vacuum has helicity `0`.
Hence on the Fock vectors `B₊ᵏ B₋ˡ Ω ≠ 0`, `ℓ̂ = ħ(k − l)`: the spectrum lies in `ħℤ`, and the full
turn `exp(2πi ℓ̂/ħ)` is the identity on it.
-/

@[expose] public section

namespace QEG.Fock

open MvPolynomial

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The helicity commutators.** -/
theorem helicity_comm (ħ : ℂ) (Q0 Q1 P0 P1 : R)
    (h00 : Q0 * P0 - P0 * Q0 = (Complex.I * ħ) • (1 : R))
    (h11 : Q1 * P1 - P1 * Q1 = (Complex.I * ħ) • (1 : R))
    (h01 : Q0 * P1 = P1 * Q0) (h10 : Q1 * P0 = P0 * Q1) (hQ : Q0 * Q1 = Q1 * Q0)
    (hP : P0 * P1 = P1 * P0) :
    let ℓ := Q0 * P1 - Q1 * P0
    ℓ * Q0 - Q0 * ℓ = (Complex.I * ħ) • Q1 ∧ ℓ * Q1 - Q1 * ℓ = -((Complex.I * ħ) • Q0) ∧
      ℓ * P0 - P0 * ℓ = (Complex.I * ħ) • P1 ∧ ℓ * P1 - P1 * ℓ = -((Complex.I * ħ) • P0) := by
  intro ℓ
  have e0 : P0 * Q0 = Q0 * P0 - (Complex.I * ħ) • (1 : R) := by rw [← h00]; abel
  have e1 : P1 * Q1 = Q1 * P1 - (Complex.I * ħ) • (1 : R) := by rw [← h11]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ℓ * Q0 - Q0 * ℓ
        = Q0 * (P1 * Q0) - Q1 * (P0 * Q0) - Q0 * Q0 * P1 + (Q0 * Q1) * P0 := by
          simp only [ℓ]; noncomm_ring
      _ = (Complex.I * ħ) • Q1 := by
          rw [← h01, e0, hQ, mul_sub, mul_smul_comm, mul_one]; noncomm_ring
  · calc ℓ * Q1 - Q1 * ℓ
        = Q0 * (P1 * Q1) - Q1 * (P0 * Q1) - (Q1 * Q0) * P1 + Q1 * Q1 * P0 := by
          simp only [ℓ]; noncomm_ring
      _ = -((Complex.I * ħ) • Q0) := by
          rw [← h10, e1, ← hQ, mul_sub, mul_smul_comm, mul_one]; noncomm_ring
  · calc ℓ * P0 - P0 * ℓ
        = Q0 * (P1 * P0) - Q1 * P0 * P0 - (P0 * Q0) * P1 + (P0 * Q1) * P0 := by
          simp only [ℓ]; noncomm_ring
      _ = (Complex.I * ħ) • P1 := by
          rw [← hP, e0, ← h10, sub_mul, smul_mul_assoc, one_mul]; noncomm_ring
  · calc ℓ * P1 - P1 * ℓ
        = Q0 * P1 * P1 - Q1 * (P0 * P1) - (P1 * Q0) * P1 + (P1 * Q1) * P0 := by
          simp only [ℓ]; noncomm_ring
      _ = -((Complex.I * ħ) • P0) := by
          rw [hP, ← h01, e1, sub_mul, smul_mul_assoc, one_mul]; noncomm_ring

/-- An operator raising the eigenvalue of `L` by `c` raises it `k` times. -/
theorem raise_pow {M : Type*} [AddCommGroup M] [Module ℂ M] (L B : Module.End ℂ M) (c lam : ℂ)
    (hLB : L * B - B * L = c • B) (v : M) (hv : L v = lam • v) (k : ℕ) :
    L ((B ^ k) v) = (lam + k * c) • (B ^ k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    have hLB' : L * B = B * L + c • B := by rw [← hLB]; abel
    rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply L B, hLB', LinearMap.add_apply,
      Module.End.mul_apply, ih, LinearMap.smul_apply, map_smul, ← add_smul]
    push_cast; ring_nf

/-- **Corollary «Exact orbit–character matching»: the helicity spectrum.** In the Schrödinger
realization of the two TT modes, the circular Fock vectors `B₊ᵏ B₋ˡ Ω` are nonzero and are
eigenvectors of `ℓ̂ = Q₀P₁ − Q₁P₀` with eigenvalue `ħ(k − l) ∈ ħℤ`. -/
theorem helicity_spectrum (ħ α β c : ℂ) (hħ : ħ ≠ 0) (hαβ : α * β = 1 / (2 * ħ))
    (hc : 2 * c * β * ħ = α) (k l : ℕ) :
    let b := fun r : Fin 2 => α • gQ r - (Complex.I * β) • gP ħ c r
    let Bp := b 0 + Complex.I • b 1
    let Bm := b 0 - Complex.I • b 1
    let ℓ := gQ 0 * gP ħ c 1 - gQ 1 * gP ħ c 0
    let v := (Bp ^ k) ((Bm ^ l) (1 : MvPolynomial (Fin 2) ℂ))
    ℓ v = (ħ * ((k : ℂ) - l)) • v ∧ v ≠ 0 := by
  intro b Bp Bm ℓ v
  have d : ∀ r : Fin 2, gQ r * gP ħ c r - gP ħ c r * gQ r =
      (Complex.I * ħ) • (1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := by
    intro r; rw [g_ccr, if_pos rfl]
  have off : ∀ r s : Fin 2, r ≠ s → gQ r * gP ħ c s = gP ħ c s * gQ r := by
    intro r s h
    have := g_ccr ħ c r s
    rw [if_neg h, zero_smul] at this
    exact sub_eq_zero.mp this
  obtain ⟨cQ0, cQ1, cP0, cP1⟩ := helicity_comm ħ (gQ 0) (gQ 1) (gP ħ c 0) (gP ħ c 1) (d 0) (d 1)
    (off 0 1 (by decide)) (off 1 0 (by decide)) (gQ_comm 0 1) (gP_comm ħ c 0 1)
  -- helicity raising
  have hb0 : ℓ * b 0 - b 0 * ℓ = (Complex.I * ħ) • b 1 := by
    have h : ℓ * b 0 - b 0 * ℓ = α • (ℓ * gQ 0 - gQ 0 * ℓ) -
        (Complex.I * β) • (ℓ * gP ħ c 0 - gP ħ c 0 * ℓ) := by
      simp only [b, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [h]; simp only [ℓ]; rw [cQ0, cP0]; simp only [b]; module
  have hb1 : ℓ * b 1 - b 1 * ℓ = -((Complex.I * ħ) • b 0) := by
    have h : ℓ * b 1 - b 1 * ℓ = α • (ℓ * gQ 1 - gQ 1 * ℓ) -
        (Complex.I * β) • (ℓ * gP ħ c 1 - gP ħ c 1 * ℓ) := by
      simp only [b, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [h]; simp only [ℓ]; rw [cQ1, cP1]; simp only [b]; module
  have hp : ℓ * Bp - Bp * ℓ = ħ • Bp := by
    have : ℓ * Bp - Bp * ℓ = (ℓ * b 0 - b 0 * ℓ) + Complex.I • (ℓ * b 1 - b 1 * ℓ) := by
      simp only [Bp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [this, hb0, hb1]; simp only [Bp, smul_neg, smul_smul]
    rw [show Complex.I * (Complex.I * ħ) = -ħ by rw [← mul_assoc, Complex.I_mul_I]; ring]
    module
  have hm : ℓ * Bm - Bm * ℓ = (-ħ) • Bm := by
    have : ℓ * Bm - Bm * ℓ = (ℓ * b 0 - b 0 * ℓ) - Complex.I • (ℓ * b 1 - b 1 * ℓ) := by
      simp only [Bm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [this, hb0, hb1]; simp only [Bm, smul_neg, smul_smul]
    rw [show Complex.I * (Complex.I * ħ) = -ħ by rw [← mul_assoc, Complex.I_mul_I]; ring]
    module
  -- the vacuum has helicity zero
  have hvac : ℓ (1 : MvPolynomial (Fin 2) ℂ) = 0 := by
    simp only [ℓ, LinearMap.sub_apply, Module.End.mul_apply, gQ, gP, LinearMap.smul_apply,
      LinearMap.mulLeft_apply]
    change X 0 * ((-(Complex.I * ħ)) • ((pderiv 1) 1 - (2 * c) • (X 1 * 1))) -
      X 1 * ((-(Complex.I * ħ)) • ((pderiv 0) 1 - (2 * c) • (X 0 * 1))) = 0
    rw [(pderiv 1).map_one_eq_zero, (pderiv 0).map_one_eq_zero]
    simp only [smul_eq_C_mul, mul_one]; ring
  have e1 := raise_pow ℓ Bm (-ħ) 0 hm 1 (by rw [hvac, zero_smul]) l
  have e2 := raise_pow ℓ Bp ħ (0 + l * -ħ) hp _ e1 k
  refine ⟨by rw [e2]; congr 1; ring, ?_⟩
  -- nonzero: the circular modes satisfy the canonical relations
  obtain ⟨e00, e11, e01, e10, eaa⟩ := ladder_ccr ħ α β hαβ hħ (gQ 0) (gQ 1) (gP ħ c 0) (gP ħ c 1)
    (d 0) (d 1) (off 0 1 (by decide)) (off 1 0 (by decide)) (gQ_comm 0 1) (gP_comm ħ c 0 1)
  set a := fun r : Fin 2 => α • gQ r + (Complex.I * β) • gP ħ c r
  have ebb : b 0 * b 1 = b 1 * b 0 := by
    simp only [b, sub_mul, mul_sub, smul_mul_smul_comm]
    rw [gQ_comm 0 1, off 0 1 (by decide), ← off 1 0 (by decide), gP_comm ħ c 0 1]
    module
  have hva : ∀ r, a r 1 = 0 := by
    intro r
    simp only [a, LinearMap.add_apply, LinearMap.smul_apply, gQ, gP, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, mul_one]
    change α • X r + (Complex.I * β) • ((-(Complex.I * ħ)) • ((pderiv r) 1 - (2 * c) • X r)) = 0
    rw [(pderiv r).map_one_eq_zero]
    simp only [zero_sub, smul_neg, smul_smul, smul_eq_C_mul]
    rw [← sub_eq_add_neg, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← sub_mul, ← C_sub]
    rw [show α - Complex.I * β * -(Complex.I * ħ) * (2 * c) =
      α - 2 * c * β * ħ * (-(Complex.I ^ 2)) by ring, Complex.I_sq, hc]
    simp
  set Ap := (1 / 2 : ℂ) • (a 0 - Complex.I • a 1)
  set Am := (1 / 2 : ℂ) • (a 0 + Complex.I • a 1)
  have hAB : ∀ (x y : Module.End ℂ (MvPolynomial (Fin 2) ℂ)), x * y - y * x = x * y - y * x := fun _ _ => rfl
  have e01' : a 0 * b 1 = b 1 * a 0 := sub_eq_zero.mp e01
  have e10' : a 1 * b 0 = b 0 * a 1 := sub_eq_zero.mp e10
  have eaa' : a 0 * a 1 = a 1 * a 0 := sub_eq_zero.mp eaa
  have hpp : Ap * Bp - Bp * Ap = 1 := by
    simp only [Ap, Bp, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add]
    have := e00; have := e11
    rw [e01', ← e10']
    calc _ = (1 / 2 : ℂ) • ((a 0 * b 0 - b 0 * a 0) + (a 1 * b 1 - b 1 * a 1)) := by
            match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
      _ = 1 := by rw [e00, e11]; module
  have hmm : Am * Bm - Bm * Am = 1 := by
    simp only [Am, Bm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add]
    rw [e01', ← e10']
    calc _ = (1 / 2 : ℂ) • ((a 0 * b 0 - b 0 * a 0) + (a 1 * b 1 - b 1 * a 1)) := by
            match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
      _ = 1 := by rw [e00, e11]; module
  have hpm : Ap * Bm = Bm * Ap := by
    rw [← sub_eq_zero]
    simp only [Ap, Bm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add]
    rw [e01', ← e10']
    calc _ = (1 / 2 : ℂ) • ((a 0 * b 0 - b 0 * a 0) - (a 1 * b 1 - b 1 * a 1)) := by
            match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
      _ = 0 := by rw [e00, e11]; module
  have hmp : Bp * Am = Am * Bp := by
    rw [← sub_eq_zero]
    simp only [Am, Bp, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add]
    rw [e01', ← e10']
    calc _ = (1 / 2 : ℂ) • ((a 1 * b 1 - b 1 * a 1) - (a 0 * b 0 - b 0 * a 0)) := by
            match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
      _ = 0 := by rw [e00, e11]; module
  have hBB : Bp * Bm = Bm * Bp := by
    simp only [Bp, Bm, mul_sub, add_mul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, ebb]
    module
  have hAA : Ap * Am = Am * Ap := by
    simp only [Ap, Am, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, eaa']
    module
  have hAp1 : Ap 1 = 0 := by simp [Ap, hva 0, hva 1]
  have hAm1 : Am 1 = 0 := by simp [Am, hva 0, hva 1]
  exact (two_mode_eigen Ap Bp Am Bm hpp hmm hpm hmp hBB hAA 1 hAp1 hAm1 one_ne_zero k l).2

/-- The full turn `exp(2πi ℓ̂/ħ)` is the identity on each helicity eigenvalue `ħ(k − l)`. -/
theorem helicity_full_turn (ħ : ℂ) (hħ : ħ ≠ 0) (k l : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((ħ * ((k : ℂ) - l)) / ħ)) = 1 := by
  rw [show (ħ * ((k : ℂ) - l)) / ħ = (((k : ℤ) - l : ℤ) : ℂ) by field_simp; push_cast; ring]
  rw [Complex.exp_eq_one_iff]
  exact ⟨(k : ℤ) - l, by ring⟩

end QEG.Fock
