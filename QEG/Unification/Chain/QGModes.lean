module

public import QEG.Unification.Chain.QGGap
public import QEG.Gravity.GaussianBlocking
public import QEG.Gravity.ParityDerived

/-!
# No additional propagating modes below the gap (CJP, Section «Consequences», «No additional propagating modes»)

The retained propagator is `PK(z)⁻¹P = S(z)⁻¹`; its poles are the zeros of the Schur complement, and the gap of the
fast block keeps the eliminated modes away from the light pole.

**Starting points**: the frequency floor `Δ_f = 1` of the fast block (`freq_floor`, from the postulate through
`carrier_gap`), and Gaussian blocking (`QEG.Gravity.blocking_pole_iff`).

* `shift_unit`: a block whose quadratic form is bounded below by `Δ` stays invertible after a shift `s < Δ`.
* `fast_block_floor`: the fast block `diag(ω_j²)` is bounded below by `1`.
* `poles_below_gap`: below the gap (`z² < 1`) the full operator is singular exactly when the blocked operator is: every
  pole below the gap is a zero of the Schur complement, i.e. a pole of the retained block, and no eliminated mode
  contributes one.
* `ward_step`: a Feshbach step preserves every symmetry of the carrier and fast Hamiltonians.
* `only_scalar_channel`: a stress proportional to the metric is fed by the scalar channel alone.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **A floored block stays invertible below its floor.** -/
theorem shift_unit (D : Matrix n n ℝ) {Δ s : ℝ} (hD : ∀ v, Δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (D *ᵥ v)) (hs : s < Δ) :
    IsUnit (D - s • (1 : Matrix n n ℝ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hD' : D *ᵥ v = s • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hker; exact hker
  have hpos : 0 < v ⬝ᵥ v := by
    unfold dotProduct
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  have := hD v
  rw [hD', dotProduct_smul, smul_eq_mul] at this
  nlinarith

/-- **The fast block is floored by `1`**: `Σ ω_j² v_j² ≥ Σ v_j²`, from `freq_floor`. -/
theorem fast_block_floor {mτ mS : ℝ} (hτ : 0 ≤ mτ) (hS : 0 ≤ mS) (v : Fin 42 → ℝ) :
    1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (diagonal (fun j => fastFreq mτ mS j ^ 2) *ᵥ v) := by
  rw [one_mul]
  unfold dotProduct
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mulVec_diagonal]
  have h1 := freq_floor hτ hS j
  have : 1 ≤ fastFreq mτ mS j ^ 2 := by nlinarith
  nlinarith [mul_self_nonneg (v j)]

/-- **No pole of an eliminated mode below the gap**: for frequencies `z² < 1` the full operator
`K − z²` (retained block `A`, couplings `B`, `C`, fast block `diag(ω_j²)`) is singular exactly when its Schur
complement is (`blocking_pole_iff` with the invertibility of the shifted fast block). The fast block is written in
the Walsh basis of the cube, where it is diagonal (`cubeL_walsh`), so its diagonal form is no assumption on `B`, `C`. -/
theorem poles_below_gap {mτ mS : ℝ} (hτ : 0 ≤ mτ) (hS : 0 ≤ mS) (A : Matrix m m ℝ) (B : Matrix m (Fin 42) ℝ)
    (C : Matrix (Fin 42) m ℝ) {z : ℝ} (hz : z ^ 2 < 1) :
    (fromBlocks (A - z ^ 2 • (1 : Matrix m m ℝ)) B C
        (diagonal (fun j => fastFreq mτ mS j ^ 2) - z ^ 2 • (1 : Matrix (Fin 42) (Fin 42) ℝ))).det = 0 ↔
      (QEG.Gravity.blocked (A - z ^ 2 • (1 : Matrix m m ℝ)) B C
        (diagonal (fun j => fastFreq mτ mS j ^ 2) - z ^ 2 • (1 : Matrix (Fin 42) (Fin 42) ℝ))).det = 0 :=
  QEG.Gravity.blocking_pole_iff _ _ _ _ (shift_unit _ (fast_block_floor hτ hS) hz)

/-- **Only the scalar channel feeds the cosmological term** (CJP, «The cosmological term as a vacuum channel»): if the
total stress, split into its scalar part `T_s` and channels `T_0` that are traceless against the metric, is
proportional to the metric, `T_s + T_0 = λ g`, the coefficient is the scalar part alone, `λ = tr(g⁻¹T_s)/4`; no
traceless channel contributes. -/
theorem only_scalar_channel (g Ts T0 : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det) {lam : ℝ}
    (h0 : (g⁻¹ * T0).trace = 0) (h : Ts + T0 = lam • g) : lam = (g⁻¹ * Ts).trace / 4 := by
  have hgg : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg
  have : (g⁻¹ * (Ts + T0)).trace = 4 * lam := by
    rw [h, Matrix.mul_smul, hgg, Matrix.trace_smul, Matrix.trace_one]; simp; ring
  rw [Matrix.mul_add, Matrix.trace_add, h0, add_zero] at this
  linarith

/-- **Every Feshbach step preserves the Ward identities** (CJP, «Uniform iteration»: the gauge and diffeomorphism Ward
identities and the spatial inversion). The slow projector is the spectral projector of the fast Hamiltonian `A` at
its ground energy (Section «Blocking the fast modes»); every symmetry `u` of the carrier Hamiltonian `H` and of `A`
commutes with it (`spectral_projector_commute`), hence with the Feshbach–Schur operator (`feshbach_commute`). -/
theorem ward_step {M : Type*} [AddCommGroup M] [Module ℝ M] (H A P G : Module.End ℝ M) (E₀ : ℝ)
    (hPP : P * P = P) (hrange : LinearMap.range P = LinearMap.ker (A - E₀ • 1))
    (hker : LinearMap.ker P = LinearMap.range (A - E₀ • 1))
    (h1 : G * ((1 - P) * H * (1 - P)) = 1 - P) (h2 : ((1 - P) * H * (1 - P)) * G = 1 - P)
    (hGQ : G = (1 - P) * G * (1 - P)) {ι : Type*} (u : ι → Module.End ℝ M)
    (hH : ∀ i, u i * H = H * u i) (hA : ∀ i, u i * A = A * u i) (i : ι) :
    u i * (P * H * P - P * H * (1 - P) * G * ((1 - P) * H * P)) =
      (P * H * P - P * H * (1 - P) * G * ((1 - P) * H * P)) * u i :=
  QEG.Gravity.ParityChain.feshbach_commute (u i) H P G hPP (hH i)
    (QEG.Gravity.ParityDerived.spectral_projector_commute A P (u i) E₀ hPP hrange hker (hA i)) h1 h2 hGQ

end QEG.Unification.Chain
