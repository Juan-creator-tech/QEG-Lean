module

public import Mathlib
public import QEG.StandardResults

/-!
# Paper V, Theorem 12.20: geometric partition of the conserved charge

* `partition_ratio` (i): with `(Q, L) = K(μ_Q, μ_L)` and the anomalous equilibrium `μ_Q + μ_L = 0`,
  `−L/Q = (K_LL − K_QL)/(K_QQ − K_QL)`;
* `frame_shear_scalar`, `frame_weights` (ii): the orientation average of the six rank-one
  incidences commutes with the rotations, so it acts by one scalar `b` on the shear module
  (`QEG.Std.commutant_sym_traceless`, Schur) and by `a` on the trace line; with
  `⟨b_Θ, P_a⟩ = 1/√3` and `‖P_a‖ = 1`, `a = 6·(1/3) = 2` and `a + 5b = 6`, so `b = 4/5`;
* `response_ratio`, `partition_value` (iii): `K = κ diag(5, 2) + τ·𝟙𝟙ᵀ` gives `x = 2/5` for every
  `κ ≠ 0` and `τ`, and `L/(B + q) = −2/5` with `Q = B + q`.
-/

@[expose] public section

namespace QEG.PaperVN.Partition

open Matrix

theorem partition_ratio (KQQ KQL KLL μQ μL : ℝ) (hsum : μQ + μL = 0)
    (hQ0 : (KQQ - KQL) * μQ ≠ 0) :
    let Q := KQQ * μQ + KQL * μL
    let L := KQL * μQ + KLL * μL
    (-L) / Q = (KLL - KQL) / (KQQ - KQL) := by
  intro Q L
  have hL : μL = -μQ := by linarith [hsum]
  have hμQ : μQ ≠ 0 := right_ne_zero_of_mul hQ0
  have hK : KQQ - KQL ≠ 0 := left_ne_zero_of_mul hQ0
  simp only [Q, L, hL]
  rw [div_eq_div_iff (by
      have : KQQ * μQ + KQL * -μQ = (KQQ - KQL) * μQ := by ring
      rw [this]; exact hQ0) hK]
  ring

theorem frame_shear_scalar
    (T : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (hpres : ∀ h : Matrix (Fin 3) (Fin 3) ℝ, hᵀ = h → h.trace = 0 →
      (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ h : Matrix (Fin 3) (Fin 3) ℝ, hᵀ = h → h.trace = 0 →
        T (R * h * Rᵀ) = R * T h * Rᵀ) :
    ∃ b : ℝ, ∀ h : Matrix (Fin 3) (Fin 3) ℝ, hᵀ = h → h.trace = 0 → T h = b • h :=
  QEG.Std.commutant_sym_traceless 3 le_rfl T hpres hcomm

/-- The weights of the frame: `a = Σ_a ⟨b_Θ, P_a⟩² = 6·(1/3)` and `a + 5b = Σ_a ‖P_a‖² = 6`. -/
theorem frame_weights (a b : ℝ) (ha : a = 6 * (1 / Real.sqrt 3) ^ 2) (htr : a + 5 * b = 6 * 1 ^ 2) :
    a = 2 ∧ b = 4 / 5 := by
  have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [this] at ha
  constructor <;> [linarith; linarith]

theorem response_ratio (κ τ : ℝ) (hκ : κ ≠ 0) :
    let KQQ := 5 * κ + τ
    let KQL := τ
    let KLL := 2 * κ + τ
    (KLL - KQL) / (KQQ - KQL) = 2 / 5 := by
  intro KQQ KQL KLL
  simp only [KQQ, KQL, KLL]
  field_simp
  ring

/-- **The partition** `L/(B + q) = −2/5` in the anomalous equilibrium, for every `κ ≠ 0`, `τ`. -/
theorem partition_value (κ τ μ : ℝ) (hκ : κ ≠ 0) (hμ : μ ≠ 0) :
    let Q := (5 * κ + τ) * μ + τ * (-μ)
    let L := τ * μ + (2 * κ + τ) * (-μ)
    L / Q = -(2 / 5) := by
  intro Q L
  simp only [Q, L]
  field_simp
  ring

end QEG.PaperVN.Partition
