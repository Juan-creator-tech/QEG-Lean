module

public import QEG.PaperI.Degrees
public import QEG.Fock

/-!
# Paper I, §6: the reparametrization-invariant action metric

Lemma «Reparametrization-invariant action metric».

* `reparam_lagrangian`: under `t' = λt` invariance of the mode action sends `M ↦ λM`,
  `K ↦ K/λ`; `action_metric_invariant`: `√(MK)` is chart independent;
* `turning_point_action`: at a turning point `J = H/ω = ½ √(MK) g₀(q,q)`, whose Hessian is
  `g_J = √(MK) g₀`; the canonical circulation of a closed orbit is `H/ω` (`QEG.Fock.orbit_action`);
* `unit_rate_chart`: the chart `t' = λt` gives the return `exp(s ω I₊)` unit rate exactly for
  `λ = ω`; two modes differ by `ω_{A'}/ω_A`;
* `carrier_time_stiffness`: with unit temporal coefficient the stiffness is `c²|p|²`.
-/

@[expose] public section

namespace QEG.PaperI

/-- **Reparametrization of the mode Lagrangian.** With `dq/dt = λ dq/dt'` and `dt = dt'/λ`,
`(½ M (λv')² − ½ K x²)/λ = ½ (λM) v'² − ½ (K/λ) x²`. -/
theorem reparam_lagrangian (M K lam v' x : ℝ) (hlam : lam ≠ 0) :
    ((1 / 2) * M * (lam * v') ^ 2 - (1 / 2) * K * x ^ 2) / lam =
      (1 / 2) * (lam * M) * v' ^ 2 - (1 / 2) * (K / lam) * x ^ 2 := by
  field_simp

/-- **The action metric is chart independent**: `(λM)(K/λ) = MK`. -/
theorem action_metric_invariant (M K lam : ℝ) (hlam : 0 < lam) :
    Real.sqrt ((lam * M) * (K / lam)) = Real.sqrt (M * K) := by
  congr 1; field_simp

/-- **The action at a turning point.** With `K = M ω²`, `ω > 0`, `M > 0`:
`H/ω = (½ K g)/ω = ½ √(MK) g`. -/
theorem turning_point_action (M ω g : ℝ) (hM : 0 < M) (hω : 0 < ω) :
    ((1 / 2) * (M * ω ^ 2) * g) / ω = (1 / 2) * Real.sqrt (M * (M * ω ^ 2)) * g := by
  have : Real.sqrt (M * (M * ω ^ 2)) = M * ω := by
    rw [show M * (M * ω ^ 2) = (M * ω) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [this]; field_simp

/-- The canonical circulation of the closed orbit is `H/ω` (Paper I, Fock). -/
theorem orbit_circulation (m ω : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) (x : QEG.Helicity.Z) :
    QEG.Fock.orbitAction m ω x = QEG.Helicity.H m ω x / ω :=
  QEG.Fock.orbit_action m ω hm hω x

/-- **The unit-rate carrier time.** The chart `t' = λt` sends the rate `ω` of the return to
`ω/λ`; the return has unit rate exactly for `λ = ω`, and two retained modes give charts that
differ by the constant `ω_{A'}/ω_A`. -/
theorem unit_rate_chart (ω lam : ℝ) (hω : 0 < ω) (hlam : 0 < lam) :
    (ω / lam = 1 ↔ lam = ω) ∧ ∀ ω' : ℝ, ω' / ω * ω = ω' := by
  refine ⟨⟨fun h => by field_simp at h; linarith, fun h => by rw [h, div_self hω.ne']⟩,
    fun ω' => by field_simp⟩

/-- **Stiffness in carrier time.** With unit temporal coefficient `M = 1`, `K = M ω²` and the
carrier cone `ω = c|p|`, the stiffness is `c²|p|²`. -/
theorem carrier_time_stiffness (c p : ℝ) : (1 : ℝ) * (c * p) ^ 2 = c ^ 2 * p ^ 2 := by ring

open Matrix in
/-- **The action metric `g_J = √(MK) g₀`.** It is unchanged by every positive reparametrization of
the history chart (`M ↦ λM`, `K ↦ K/λ`), and in the unit-rate chart `λ = ω` (with `K = Mω²`,
`M > 0`, `ω > 0`) the reparametrized coefficients both equal `√(MK) = Mω`, so the mode Lagrangian
reads `½ g_J(q̇, q̇) − ½ g_J(q, q)`. -/
theorem jacobi_metric {ι : Type*} [Fintype ι] (g₀ : Matrix ι ι ℝ) (M ω : ℝ) (hM : 0 < M)
    (hω : 0 < ω) :
    (∀ lam : ℝ, 0 < lam →
      Real.sqrt ((lam * M) * ((M * ω ^ 2) / lam)) • g₀ = Real.sqrt (M * (M * ω ^ 2)) • g₀) ∧
    ω * M = Real.sqrt (M * (M * ω ^ 2)) ∧ (M * ω ^ 2) / ω = Real.sqrt (M * (M * ω ^ 2)) ∧
    ∀ v q : ι → ℝ, ((1 / 2) * M * ω ^ 2 * (v ⬝ᵥ (g₀ *ᵥ v)) - (1 / 2) * (M * ω ^ 2) * (q ⬝ᵥ (g₀ *ᵥ q))) / ω =
      (1 / 2) * (v ⬝ᵥ ((Real.sqrt (M * (M * ω ^ 2)) • g₀) *ᵥ v)) -
        (1 / 2) * (q ⬝ᵥ ((Real.sqrt (M * (M * ω ^ 2)) • g₀) *ᵥ q)) := by
  have hs : Real.sqrt (M * (M * ω ^ 2)) = M * ω := by
    rw [show M * (M * ω ^ 2) = (M * ω) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨fun lam hlam => by rw [action_metric_invariant M _ lam hlam], by rw [hs]; ring,
    by rw [hs]; field_simp, fun v q => ?_⟩
  rw [hs, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  field_simp

end QEG.PaperI
