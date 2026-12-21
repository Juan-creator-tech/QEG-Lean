module

public import QEG.Fock

/-!
# Paper I, Theorem «Full TT Fock representation and helicity completeness»: the canonical relations
of the ladder operators, derived

From the canonical commutators of Theorem «Carrier Heisenberg extension» (ii),
`[Q_r, P_s] = iħ δ_rs`, `[Q_r, Q_s] = 0 = [P_r, P_s]`, the ladder operators
`a_r = α Q_r + iβ P_r`, `a_r† = α Q_r − iβ P_r` with `αβ = 1/(2ħ)` satisfy
`[a_r, a_s†] = δ_rs`, `[a_r, a_s] = 0` (`ladder_ccr`); the helicity combinations then obey the
canonical relations and `N₊ + N₋ = N₁ + N₂` (`tt_fock_relations`, consuming
`QEG.Fock.circular_ccr` and `circular_number`), and `Ĥ = ħω(N₁ + N₂ + 1)`
(`QEG.Fock.ladder_hamiltonian`).
-/

@[expose] public section

namespace QEG.Fock

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The canonical relations of the ladder operators**, from those of `Q, P`. -/
theorem ladder_ccr (ħ α β : ℂ) (hαβ : α * β = 1 / (2 * ħ)) (hħ : ħ ≠ 0) (Q₁ Q₂ P₁ P₂ : R)
    (h11 : Q₁ * P₁ - P₁ * Q₁ = (Complex.I * ħ) • (1 : R))
    (h22 : Q₂ * P₂ - P₂ * Q₂ = (Complex.I * ħ) • (1 : R))
    (h12 : Q₁ * P₂ = P₂ * Q₁) (h21 : Q₂ * P₁ = P₁ * Q₂) (hQ : Q₁ * Q₂ = Q₂ * Q₁)
    (hP : P₁ * P₂ = P₂ * P₁) :
    let a := fun (Q P : R) => α • Q + (Complex.I * β) • P
    let b := fun (Q P : R) => α • Q - (Complex.I * β) • P
    a Q₁ P₁ * b Q₁ P₁ - b Q₁ P₁ * a Q₁ P₁ = 1 ∧
    a Q₂ P₂ * b Q₂ P₂ - b Q₂ P₂ * a Q₂ P₂ = 1 ∧
    a Q₁ P₁ * b Q₂ P₂ - b Q₂ P₂ * a Q₁ P₁ = 0 ∧
    a Q₂ P₂ * b Q₁ P₁ - b Q₁ P₁ * a Q₂ P₂ = 0 ∧
    a Q₁ P₁ * a Q₂ P₂ - a Q₂ P₂ * a Q₁ P₁ = 0 := by
  intro a b
  -- `[αQ + iβP, αQ − iβP] = −2iαβ [Q, P]`
  have hself : ∀ Q P : R, Q * P - P * Q = (Complex.I * ħ) • (1 : R) →
      a Q P * b Q P - b Q P * a Q P = 1 := by
    intro Q P hQP
    have e : a Q P * b Q P - b Q P * a Q P = (-(2 * Complex.I * (α * β))) • (Q * P - P * Q) := by
      simp only [a, b, add_mul, mul_sub, sub_mul, mul_add, smul_mul_smul_comm, smul_sub]
      module
    rw [e, hQP, smul_smul, hαβ]
    have : -(2 * Complex.I * (1 / (2 * ħ))) * (Complex.I * ħ) = 1 := by
      field_simp
      rw [Complex.I_sq]; ring
    rw [this, one_smul]
  refine ⟨hself Q₁ P₁ h11, hself Q₂ P₂ h22, ?_, ?_, ?_⟩
  · simp only [a, b, add_mul, mul_sub, sub_mul, mul_add, smul_mul_smul_comm, smul_sub]
    rw [hQ, h12, ← h21, hP]
    module
  · simp only [a, b, add_mul, mul_sub, sub_mul, mul_add, smul_mul_smul_comm, smul_sub]
    rw [← hQ, h21, ← h12, ← hP]
    module
  · simp only [a, add_mul, mul_add, smul_mul_smul_comm]
    rw [hQ, h12, ← h21, hP]
    module

/-- **The helicity quanta obey the canonical relations, and `N₊ + N₋ = N₁ + N₂`**, composed from the
canonical commutators of `Q, P` (`ladder_ccr`) and the circular combinations. -/
theorem tt_fock_relations (ħ α β c : ℂ) (hαβ : α * β = 1 / (2 * ħ)) (hħ : ħ ≠ 0)
    (hc : c ^ 2 = 1 / 2) (Q₁ Q₂ P₁ P₂ : R)
    (h11 : Q₁ * P₁ - P₁ * Q₁ = (Complex.I * ħ) • (1 : R))
    (h22 : Q₂ * P₂ - P₂ * Q₂ = (Complex.I * ħ) • (1 : R))
    (h12 : Q₁ * P₂ = P₂ * Q₁) (h21 : Q₂ * P₁ = P₁ * Q₂) (hQ : Q₁ * Q₂ = Q₂ * Q₁)
    (hP : P₁ * P₂ = P₂ * P₁) :
    let a₁ := α • Q₁ + (Complex.I * β) • P₁
    let a₂ := α • Q₂ + (Complex.I * β) • P₂
    let b₁ := α • Q₁ - (Complex.I * β) • P₁
    let b₂ := α • Q₂ - (Complex.I * β) • P₂
    (circ c (-1) a₁ a₂ * circ c 1 b₁ b₂ - circ c 1 b₁ b₂ * circ c (-1) a₁ a₂ = 1 ∧
      circ c 1 a₁ a₂ * circ c (-1) b₁ b₂ - circ c (-1) b₁ b₂ * circ c 1 a₁ a₂ = 1 ∧
      circ c (-1) a₁ a₂ * circ c (-1) b₁ b₂ - circ c (-1) b₁ b₂ * circ c (-1) a₁ a₂ = 0) ∧
    circ c 1 b₁ b₂ * circ c (-1) a₁ a₂ + circ c (-1) b₁ b₂ * circ c 1 a₁ a₂ = b₁ * a₁ + b₂ * a₂ := by
  intro a₁ a₂ b₁ b₂
  obtain ⟨e11, e22, e12, e21, -⟩ := ladder_ccr ħ α β hαβ hħ Q₁ Q₂ P₁ P₂ h11 h22 h12 h21 hQ hP
  exact ⟨circular_ccr c hc a₁ a₂ b₁ b₂ e11 e22 e12 e21, circular_number c hc a₁ a₂ b₁ b₂⟩

end QEG.Fock
