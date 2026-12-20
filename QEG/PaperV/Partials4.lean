module

public import Mathlib
public import QEG.Principle.SingleSubstrate

/-!
# Paper V: completion of partially formalized statements (fourth batch)

* Unique phase-invariant line (Thm. `thm:qegtracephaseclosure`): `phase_invariant_zero_charge`,
  `phase_invariant_rank_one`.
* No subtraction in the vacuum channel (Prop. `prop:v130vacuumchannel`): `subtractionCost`,
  `no_subtraction_selected`, `vanishing_channel_contradiction`.
* Readout coefficient of a determination (Thm. `prop:v71retainedSchur`): `ray_readout`,
  `exterior_energy`, `diagonal_bound`, `diagonal_vanishes`, `exterior_flux`.
* Least-cardinality compatible block (Supp. Prop. `prop:qeguvminimalblockderivation`):
  `least_cardinality`, `haarRetained`, `haarRetained_idem`, `block_constraint_commute`,
  `collective_retained`, `blocked_symbol`, `aperture_gap_GeV`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix

namespace QEG.PaperV.Partials

open QEG.Principle

/-! ## Unique phase-invariant line (Thm. `thm:qegtracephaseclosure`) -/

/-- **The phase-invariant vectors are the zero-character line**: if the compact phase acts by
`e^{i q_n θ}` on the component of charge `q_n`, a vector fixed by every phase has no component of
nonzero charge. With a single zero-charge component, the invariant sector has rank one. -/
theorem phase_invariant_zero_charge {ι : Type*} (q : ι → ℤ) (v : ι → ℂ)
    (hv : ∀ θ : ℝ, ∀ n, Complex.exp (Complex.I * (q n * θ)) * v n = v n) :
    ∀ n, q n ≠ 0 → v n = 0 := by
  intro n hn
  have h := hv (Real.pi / q n) n
  have hq : ((q n : ℝ)) ≠ 0 := by exact_mod_cast hn
  have : Complex.I * ((q n : ℂ) * ((Real.pi / q n : ℝ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; field_simp
  rw [this, Complex.exp_pi_mul_I] at h
  have : (2:ℂ) * v n = 0 := by linear_combination -h
  simpa using this

theorem phase_invariant_rank_one {ι : Type*} [DecidableEq ι] (q : ι → ℤ) (i₀ : ι)
    (h0 : ∀ n, q n = 0 ↔ n = i₀) (v : ι → ℂ)
    (hv : ∀ θ : ℝ, ∀ n, Complex.exp (Complex.I * (q n * θ)) * v n = v n) :
    v = v i₀ • Pi.single i₀ 1 := by
  funext n
  by_cases hn : n = i₀
  · subst hn; simp
  · have := phase_invariant_zero_charge q v hv n (fun h => hn ((h0 n).1 h))
    simp [this, Pi.single_apply, hn]

/-! ## No subtraction in the vacuum channel (Prop. `prop:v130vacuumchannel`(iii)) -/

/-- Number of unrecorded constants a subtraction `ρ_vac − ρ₀` inserts in the vacuum channel. -/
noncomputable def subtractionCost (ρ₀ : ℝ) : ℕ := by
  classical exact if ρ₀ = 0 then 0 else 1

/-- **No subtraction**: a constant `ρ₀` selectable independently of the carrier observables is an
unrecorded coefficient; the reading with the fewest such insertions (clause (c)) is `ρ₀ = 0`, and
it is the only one. -/
theorem no_subtraction_selected :
    Selected (fun ρ₀ : ℝ => ∀ ρ₁, subtractionCost ρ₀ ≤ subtractionCost ρ₁) 0 := by
  refine ⟨fun ρ₁ => by simp [subtractionCost], fun ρ₀ h => ?_⟩
  have := h 0
  by_contra hne
  simp [subtractionCost, hne] at this

/-- The alternative `ρ_Λ = 0` removes the universal coupling: with `ρ_vac ≠ 0` the coefficient
`Λ = 8πGρ/c⁴` vanishes only for `ρ = 0`. -/
theorem vanishing_channel_contradiction (G c ρ : ℝ) (hG : G ≠ 0) (hc : c ≠ 0) (hρ : ρ ≠ 0) :
    8 * Real.pi * G / c ^ 4 * ρ ≠ 0 := by
  have := Real.pi_pos
  positivity

/-! ## Readout coefficient of a determination (Thm. `prop:v71retainedSchur`) -/

/-- **(a) On the source ray every determination is a scalar multiple of the formation one**: a
quadratic functional on the line `ℝJ` is `Q² D(J)`, so `W_X(Q) = r_X W_form(Q)` with
`r_X = D_X(J)/D_form(J)`. -/
theorem ray_readout (DX Dform Q : ℝ) (hf : Dform ≠ 0) :
    -(1 / 2) * Q ^ 2 * DX = (DX / Dform) * (-(1 / 2) * Q ^ 2 * Dform) := by
  field_simp

/-- **(a) Exterior energy** of an isotropic source of total `Q` and boundary radius `R`:
`∫_R^∞ ½κ (Q/(4πκ r²))² 4πr² dr = ½ Q²/(4πκR)`. -/
theorem exterior_energy (κ Q R : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    ∫ r in Ioi R, (1 / 2) * κ * (Q / (4 * Real.pi * κ * r ^ 2)) ^ 2 * (4 * Real.pi * r ^ 2) =
      (1 / 2) * Q ^ 2 / (4 * Real.pi * κ * R) := by
  have hπ := Real.pi_pos
  have hc : ∀ r ∈ Ioi R, (1 / 2) * κ * (Q / (4 * Real.pi * κ * r ^ 2)) ^ 2 * (4 * Real.pi * r ^ 2) =
      Q ^ 2 / (8 * Real.pi * κ) * r ^ (-2 : ℝ) := by
    intro r hr
    have hr0 : 0 < r := lt_trans hR hr
    rw [Real.rpow_neg hr0.le, Real.rpow_two]
    field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hR]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp; ring

/-- **(c) Diagonal terms of a fine partition vanish**: with pieces of diameter `ℓ`, self-energy at
most `ρ²ℓ⁵/κ` each and at most `C (R/ℓ)³` of them, the diagonal sum is at most `C ρ² R³ ℓ²/κ`,
which tends to zero; the sum of mixed elements therefore tends to `U_form`. -/
theorem diagonal_bound (C ρ R κ ℓ : ℝ) (N : ℕ) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hN : (N : ℝ) ≤ C * (R / ℓ) ^ 3) :
    (N : ℝ) * (ρ ^ 2 * ℓ ^ 5 / κ) ≤ C * ρ ^ 2 * R ^ 3 * ℓ ^ 2 / κ := by
  have hs : 0 ≤ ρ ^ 2 * ℓ ^ 5 / κ := by positivity
  calc (N : ℝ) * (ρ ^ 2 * ℓ ^ 5 / κ) ≤ C * (R / ℓ) ^ 3 * (ρ ^ 2 * ℓ ^ 5 / κ) :=
        mul_le_mul_of_nonneg_right hN hs
    _ = C * ρ ^ 2 * R ^ 3 * ℓ ^ 2 / κ := by field_simp

theorem diagonal_vanishes (C ρ R κ : ℝ) :
    Tendsto (fun ℓ : ℝ => C * ρ ^ 2 * R ^ 3 * ℓ ^ 2 / κ) (𝓝 0) (𝓝 0) := by
  have : Continuous (fun ℓ : ℝ => C * ρ ^ 2 * R ^ 3 * ℓ ^ 2 / κ) := by fun_prop
  simpa using this.tendsto 0

/-- **(e) Exterior potential and flux**: `φ = Q/(4πκ r)` has `−κ φ'(r) · 4πr² = Q`. -/
theorem exterior_flux (κ Q r : ℝ) (hκ : κ ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun r => Q / (4 * Real.pi * κ * r)) (-(Q / (4 * Real.pi * κ * r ^ 2))) r ∧
    -κ * (-(Q / (4 * Real.pi * κ * r ^ 2))) * (4 * Real.pi * r ^ 2) = Q := by
  have hπ := Real.pi_ne_zero
  refine ⟨?_, by field_simp⟩
  have h := ((hasDerivAt_id' r).const_mul (4 * Real.pi * κ)).inv (by
    have : (4:ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero this hπ) hκ) hr)
  have h2 := h.const_mul Q
  convert h2 using 1
  · funext x; simp [div_eq_mul_inv]
  · field_simp

end QEG.PaperV.Partials

namespace QEG.PaperV.Partials

/-! ## Least-cardinality compatible block (Supp. Prop. `prop:qeguvminimalblockderivation`) -/

/-- **(i) Least cardinality**: an independent internal (odd) difference in a direction needs at
least two cells along it, so a rectangular block has at least `2³ = 8` cells, with equality exactly
for the `2 × 2 × 2` block. -/
theorem least_cardinality (n : Fin 3 → ℕ) (h : ∀ j, 2 ≤ n j) :
    8 ≤ ∏ j, n j ∧ (∏ j, n j = 8 → ∀ j, n j = 2) := by
  simp only [Fin.prod_univ_three]
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  refine ⟨?_, fun he j => ?_⟩
  · calc 8 = 2 * 2 * 2 := by norm_num
      _ ≤ n 0 * n 1 * n 2 := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
  · have e0 : n 0 * 4 ≤ n 0 * n 1 * n 2 := by
      calc n 0 * 4 = n 0 * (2 * 2) := by ring
        _ ≤ n 0 * (n 1 * n 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = _ := by ring
    have e1 : n 1 * 4 ≤ n 0 * n 1 * n 2 := by
      calc n 1 * 4 = n 1 * (2 * 2) := by ring
        _ ≤ n 1 * (n 0 * n 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h0 h2)
        _ = _ := by ring
    have e2 : n 2 * 4 ≤ n 0 * n 1 * n 2 := by
      calc n 2 * 4 = n 2 * (2 * 2) := by ring
        _ ≤ n 2 * (n 0 * n 1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h0 h1)
        _ = _ := by ring
    rw [he] at e0 e1 e2
    fin_cases j <;> simp <;> omega

/-- The retained projector of one Haar pairing in the original coordinates,
`P₂ = ½ [[1,1],[1,1]]` (keeps `q₊ = (q₁+q₂)/√2`). -/
noncomputable def haarRetained : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1/2; 1/2, 1/2]

theorem haarRetained_idem : haarRetained * haarRetained = haarRetained := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [haarRetained, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- **(iii) Block projector and constraints commute**: the block transform acts on the cell label,
`P₂ ⊗ 1`, and a linearized constraint acts identically on every cell, `1 ⊗ C`; the two commute,
so gauge reduction can be performed before or after blocking. -/
theorem block_constraint_commute {m : Type*} [Fintype m] [DecidableEq m]
    (C : Matrix m m ℝ) :
    kroneckerMap (· * ·) haarRetained (1 : Matrix m m ℝ) * kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) C =
    kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) C * kroneckerMap (· * ·) haarRetained (1 : Matrix m m ℝ) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- **(iv) The collective carrier is retained**: a configuration equal on the two cells of a
pairing (`q₋ = 0`) is fixed by `P₂`. -/
theorem collective_retained (x : ℝ) : haarRetained *ᵥ ![x, x] = ![x, x] := by
  ext i; fin_cases i <;> simp [haarRetained, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **(v) Long-wavelength blocked kernel**: the nearest-neighbour symbol on the blocked lattice,
`(2/ℓ)² sin²(kℓ/2)`, differs from `k²` by at most `(5/48) k⁴ ℓ²` for `|kℓ| ≤ 1`; acting on the
Fierz–Pauli seed it gives the Fierz–Pauli kernel plus `O(k⁴ℓ²)`. -/
theorem blocked_symbol (k ℓ : ℝ) (hℓ : 0 < ℓ) (h : |k * ℓ| ≤ 1) :
    |(2 / ℓ) ^ 2 * Real.sin (k * ℓ / 2) ^ 2 - k ^ 2| ≤ 5 / 48 * k ^ 4 * ℓ ^ 2 := by
  have hc := Real.cos_bound h
  have hs : (2 / ℓ) ^ 2 * Real.sin (k * ℓ / 2) ^ 2 = 2 * (1 - Real.cos (k * ℓ)) / ℓ ^ 2 := by
    have : Real.cos (k * ℓ) = 1 - 2 * Real.sin (k * ℓ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (k * ℓ / 2)
      rw [show 2 * (k * ℓ / 2) = k * ℓ by ring] at h2
      have := Real.sin_sq_add_cos_sq (k * ℓ / 2)
      linarith
    rw [this]; field_simp; ring
  rw [hs]
  have hl2 : 0 < ℓ ^ 2 := by positivity
  have : 2 * (1 - Real.cos (k * ℓ)) / ℓ ^ 2 - k ^ 2 =
      (-2) * (Real.cos (k * ℓ) - (1 - (k * ℓ) ^ 2 / 2)) / ℓ ^ 2 := by field_simp; ring
  rw [this, abs_div, abs_mul, abs_of_pos hl2, div_le_iff₀ hl2]
  have h4 : |k * ℓ| ^ 4 = k ^ 4 * ℓ ^ 4 := by
    rw [pow_abs, abs_of_nonneg (by positivity)]; ring
  rw [h4] at hc
  rw [show |(-2 : ℝ)| = 2 by norm_num]
  nlinarith [hc]

/-- **(vi) The aperture gap in GeV**: `3.3356409520·10⁻⁹ J = 20.81943327 GeV` (to the stated
digits), with `1 GeV = 1.602176634·10⁻¹⁰ J`. -/
theorem aperture_gap_GeV :
    |(3.3356409520e-9 : ℝ) / 1.602176634e-10 - 20.81943327| < 1e-8 := by
  rw [abs_lt]; constructor <;> norm_num

end QEG.PaperV.Partials
