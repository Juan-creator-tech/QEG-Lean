module

public import QEG.Fock

@[expose] public section

/-!
# QEG, Paper I, Section 8.3: the represented state is the vacuum

One mode, with `k = mω`. In the matrices below `J = mω J_freq` (same commutant as
`J_freq`), `K = K_pol`, `L = mω (-J_freq K_pol)` (so `L² = k²` and `Γ± = {L x = ±k x}`),
and `G = mω · g_K` with `g_K(x, y) = Ω(x, J_freq y)` the positive form of Eq. (8.2).

* `invariant_form`: an operator that commutes with the flow (`J`) and with the
  polarization return (`K`) and is symmetric for `g_K` is `T = α + β L`; it acts on
  each helicity plane by a scalar.
* `occupation_on_helicity`: such an occupation operator `N` acts on `Γ±` by the
  occupation numbers `n± = N₃₃ ± N₃₀/k`.
* `vacuum_unique`: an invariant quasi-free covariance `T = I + 2N` that records no
  occupation (`n₊ = n₋ = 0`) has `N = 0`: it is the vacuum. Any other covariance
  records an occupation number, a datum that no part of the stage supplies.
-/

namespace QEG.Vacuum

open Matrix

noncomputable def Jm (k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0,0,1,0; 0,0,0,1; -k^2,0,0,0; 0,-k^2,0,0]
def Km : Matrix (Fin 4) (Fin 4) ℝ := !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0]
noncomputable def Lm (k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0,0,0,1; 0,0,-1,0; 0,-k^2,0,0; k^2,0,0,0]
noncomputable def Gm (k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![k^2,0,0,0; 0,k^2,0,0; 0,0,1,0; 0,0,0,1]
theorem invariant_form (k : ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) (h1 : T * Jm k = Jm k * T)
  (h2 : T * Km = Km * T) (h3 : (Gm k * T)ᵀ = Gm k * T) :
  k ^ 2 • T = (k ^ 2 * T 3 3) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + T 3 0 • Lm k := by
  have e1 := fun i j => congrFun (congrFun h1 i) j
  have e2 := fun i j => congrFun (congrFun h2 i) j
  have e3 := fun i j => congrFun (congrFun h3 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Jm, Km, Gm, Matrix.transpose_apply] at e1 e2 e3
  have e1_00 := e1 0 0
  have e1_01 := e1 0 1
  have e1_02 := e1 0 2
  have e1_03 := e1 0 3
  have e1_10 := e1 1 0
  have e1_11 := e1 1 1
  have e1_12 := e1 1 2
  have e1_13 := e1 1 3
  have e1_20 := e1 2 0
  have e1_21 := e1 2 1
  have e1_22 := e1 2 2
  have e1_23 := e1 2 3
  have e1_30 := e1 3 0
  have e1_31 := e1 3 1
  have e1_32 := e1 3 2
  have e1_33 := e1 3 3
  have e2_00 := e2 0 0
  have e2_01 := e2 0 1
  have e2_02 := e2 0 2
  have e2_03 := e2 0 3
  have e2_10 := e2 1 0
  have e2_11 := e2 1 1
  have e2_12 := e2 1 2
  have e2_13 := e2 1 3
  have e2_20 := e2 2 0
  have e2_21 := e2 2 1
  have e2_22 := e2 2 2
  have e2_23 := e2 2 3
  have e2_30 := e2 3 0
  have e2_31 := e2 3 1
  have e2_32 := e2 3 2
  have e2_33 := e2 3 3
  have e3_00 := e3 0 0
  have e3_01 := e3 0 1
  have e3_02 := e3 0 2
  have e3_03 := e3 0 3
  have e3_10 := e3 1 0
  have e3_11 := e3 1 1
  have e3_12 := e3 1 2
  have e3_13 := e3 1 3
  have e3_20 := e3 2 0
  have e3_21 := e3 2 1
  have e3_22 := e3 2 2
  have e3_23 := e3 2 3
  have e3_30 := e3 3 0
  have e3_31 := e3 3 1
  have e3_32 := e3 3 2
  have e3_33 := e3 3 3
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const] at e1_00 e1_01 e1_02 e1_03 e1_10 e1_11 e1_12 e1_13 e1_20 e1_21 e1_22 e1_23 e1_30 e1_31 e1_32 e1_33 e2_00 e2_01 e2_02 e2_03 e2_10 e2_11 e2_12 e2_13 e2_20 e2_21 e2_22 e2_23 e2_30 e2_31 e2_32 e2_33 e3_00 e3_01 e3_02 e3_03 e3_10 e3_11 e3_12 e3_13 e3_20 e3_21 e3_22 e3_23 e3_30 e3_31 e3_32 e3_33
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Lm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -mul_eq_zero]
  · linear_combination (k^2) * e1_13 + (-k^2) * e2_01
  · linear_combination (k^2/2) * e2_00 + (-1/2) * e3_01
  · linear_combination (-1/2) * e1_00 + (-1/2) * e3_02
  · linear_combination (-1) * e1_01 + (-1) * e2_20
  · linear_combination (k^2/2) * e2_00 + (1/2) * e3_01
  · linear_combination (1) * e1_31
  · linear_combination (-1) * e1_10
  · linear_combination (1/2) * e1_00 + (-1) * e1_11 + (-1) * e2_21 + (-1/2) * e3_02
  · linear_combination (-k^2/2) * e1_00 + (k^2/2) * e3_02
  · linear_combination (k^2) * e2_20
  · linear_combination (-k^2) * e1_02 + (k^2) * e1_13 + (-k^2) * e2_01
  · linear_combination (-k^2) * e1_03 + (k^2/2) * e2_00 + (-1/2) * e3_01
  · ring
  · linear_combination (-k^2/2) * e1_00 + (k^2) * e2_21 + (k^2/2) * e3_02
  · linear_combination (-k^2) * e1_12 + (k^2/2) * e2_00 + (1/2) * e3_01

/-- The occupation numbers of an invariant occupation operator on the two helicity
planes. -/
noncomputable def occ (k : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : ℝ := N 3 3 + s * (N 3 0 / k)

/-- **An invariant occupation operator acts on `Γ±` by `n±`.** -/
theorem occupation_on_helicity (k : ℝ) (hk : k ≠ 0) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (h1 : N * Jm k = Jm k * N) (h2 : N * Km = Km * N) (h3 : (Gm k * N)ᵀ = Gm k * N)
    (s : ℝ) (x : Fin 4 → ℝ) (hx : Lm k *ᵥ x = (s * k) • x) :
    N *ᵥ x = occ k N s • x := by
  have hf := invariant_form k N h1 h2 h3
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have : k ^ 2 • (N *ᵥ x) = k ^ 2 • (occ k N s • x) := by
    rw [← Matrix.smul_mulVec, hf, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hx, smul_smul, smul_smul, ← add_smul]
    congr 1
    unfold occ
    field_simp
    try ring
  exact smul_right_injective _ hk2 this

/-- **The represented state is the vacuum.** An invariant covariance `T = I + 2N`
whose occupation numbers on both helicity planes vanish has `N = 0`, i.e. `T = I`. -/
theorem vacuum_unique (k : ℝ) (hk : k ≠ 0) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (h1 : N * Jm k = Jm k * N) (h2 : N * Km = Km * N) (h3 : (Gm k * N)ᵀ = Gm k * N)
    (hp : occ k N 1 = 0) (hm : occ k N (-1) = 0) :
    N = 0 ∧ (1 : Matrix (Fin 4) (Fin 4) ℝ) + (2 : ℝ) • N = 1 := by
  have hf := invariant_form k N h1 h2 h3
  unfold occ at hp hm
  have h33 : N 3 3 = 0 := by linarith
  have h30 : N 3 0 / k = 0 := by linarith
  have h30' : N 3 0 = 0 := by
    rcases div_eq_zero_iff.mp h30 with h | h
    · exact h
    · exact absurd h hk
  rw [h33, h30', mul_zero, zero_smul, zero_smul, add_zero] at hf
  have hN : N = 0 := by
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
    exact (smul_eq_zero.mp hf).resolve_left hk2
  exact ⟨hN, by rw [hN, smul_zero, add_zero]⟩

/-- The vacuum covariance is invariant: `N = 0` commutes with the flow and the
return and records no occupation. -/
theorem vacuum_invariant (k : ℝ) :
    (0 : Matrix (Fin 4) (Fin 4) ℝ) * Jm k = Jm k * 0 ∧ (0 : Matrix (Fin 4) (Fin 4) ℝ) * Km = Km * 0 ∧
    occ k 0 1 = 0 ∧ occ k 0 (-1) = 0 := by
  simp [occ]

/-- The matrices are those of Section 8.1: `J = mω J_freq` and `K = K_pol`. -/
theorem matrices_match (m ω : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) (x : Fin 4 → ℝ) :
    Jm (m * ω) *ᵥ x = (m * ω) • QEG.Helicity.Jf m ω x ∧ Km *ᵥ x = QEG.Helicity.Kp x := by
  constructor
  · funext i; fin_cases i <;>
      simp [Jm, QEG.Helicity.Jf, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> field_simp <;> ring
  · funext i; fin_cases i <;> simp [Km, QEG.Helicity.Kp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end QEG.Vacuum
