module

public import QEG.PaperIII.ActionResponse

@[expose] public section

/-!
# Paper III, §4: the torsional Riesz map is a positive scalar (Proposition 4.6) and the primitive
source is unique (Lemma 4.7)

* `torsional_riesz_scalar`: on the oriented return plane (orthonormal frame, quarter turn
  `J = !![0,-1;1,0]`), the static source/determination response `K` is symmetric (it is the Riesz map
  of the symmetric carrier pairing, definition), invariant under the return quarter turn
  (stage-wise naturality, Paper I rows 950 and 1392: the quarter turn of the return is an
  automorphism of the stage and the response is natural under it) and positive (positive transverse
  Hessian, Paper I row 1943). Then `K = κ_tor • 1` with `κ_tor > 0`.
* `torsional_mode_independent`: the coefficient is the same on every mode, the Lorentz group acting
  transitively on the modes and the coefficient being natural (`const_of_transitive`).
* `primitive_source_unique`: an `SO(2)`-equivariant degree-zero cotangent field on the frame circle
  is `α · radial + β · angular`; unit norm and unit winding force `β = 1`, `α = 0`.
-/

namespace QEG.PaperIII

open Matrix Real

/-- the quarter turn of the oriented return plane in an orthonormal frame -/
def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem quarterTurn_orth : quarterTurnᵀ * quarterTurn = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The torsional Riesz map is a positive scalar** (Proposition 4.6). -/
theorem torsional_riesz_scalar (K : Matrix (Fin 2) (Fin 2) ℝ) (hsym : Kᵀ = K)
    (hrot : quarterTurnᵀ * K * quarterTurn = K) (hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (K *ᵥ v)) :
    ∃ κ : ℝ, 0 < κ ∧ K = κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hc : K * quarterTurn = quarterTurn * K := by
    calc K * quarterTurn = (quarterTurn * quarterTurnᵀ) * (K * quarterTurn) := by
          have : quarterTurn * quarterTurnᵀ = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]
          rw [this, Matrix.one_mul]
      _ = quarterTurn * (quarterTurnᵀ * K * quarterTurn) := by simp only [Matrix.mul_assoc]
      _ = quarterTurn * K := by rw [hrot]
  obtain ⟨c, hcK⟩ := symmetric_commutant_scalar K hc hsym
  refine ⟨c, ?_, hcK⟩
  have := hpos ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [hcK] at this
  simpa [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.one_apply] using this

/-- **Mode independence** (Proposition 4.6). -/
theorem torsional_mode_independent {G X : Type*} [Group G] [MulAction G X] (κ : X → ℝ)
    (hnat : ∀ (g : G) x, κ (g • x) = κ x) (htr : ∀ x y : X, ∃ g : G, g • x = y) (x y : X) :
    κ x = κ y :=
  const_of_transitive κ hnat htr x y

/-- **Uniqueness of the primitive integral-character source** (Lemma 4.7). -/
theorem primitive_source_unique (α β : ℝ) (hnorm : α ^ 2 + β ^ 2 = 1)
    (hwind : ∫ θ in (0 : ℝ)..(2 * π), (α * (cos θ * (-sin θ) + sin θ * cos θ) +
      β * ((-sin θ) * (-sin θ) + cos θ * cos θ)) = 2 * π) : β = 1 ∧ α = 0 := by
  have hβ := circulation_fixes_source α β hwind
  refine ⟨hβ, ?_⟩
  rw [hβ] at hnorm
  nlinarith [sq_nonneg α]

theorem torsional_nonvacuous :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ, Kᵀ = K ∧ quarterTurnᵀ * K * quarterTurn = K ∧
      ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (K *ᵥ v) := by
  refine ⟨1, by simp, by rw [Matrix.mul_one]; exact quarterTurn_orth, fun v hv => ?_⟩
  simp only [Matrix.one_mulVec]
  have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push_neg at h; exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])
  simp [dotProduct, Fin.sum_univ_two]
  rcases this with h | h
  · have := pow_pos (sq_pos_of_ne_zero h) 1; nlinarith [sq_nonneg (v 1), sq_pos_of_ne_zero h]
  · nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero h]

end QEG.PaperIII
