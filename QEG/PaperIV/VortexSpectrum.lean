module

public import Mathlib

/-!
# Paper IV, Theorem 4.26: profile equations, factorization and intertwining

* `ansatz_plus`, `profile_iff`: in the ansatz `Φ = fe^{inθ}`, `a' = nβ dθ`, `D'₊Φ = e^{I(n+1)θ}(f' − nf(1−β)/r)`
  and the Bogomolny equations are the profile equations;
* `second_variation_square`: the second variation of a square vanishing at the point is the square
  of the linearization;
* `factor_nonneg`, `intertwine`, `intertwine_back`: `H⁺ = D*D ≥ 0`, and `D`, `ω⁻²D*` are inverse
  maps between the `ω²`-eigenspaces of `H⁺` and `H⁻ = DD*`;
* `mean_below` (Thm 4.32): strict pointwise deficit gives a strict mean deficit;
* `vacuum_symbol`: the vacuum symbol `|k|² + 1` takes exactly the values `[1, ∞)`.
-/

@[expose] public section

namespace QEG.PaperIV.VortexSpectrum

open Filter Topology Complex

/-- **Bogomolny operator in the ansatz** (Thm 4.26(i)). -/
theorem ansatz_plus (f f' β r θ : ℝ) (n : ℤ) (hr : r ≠ 0) :
    exp (I * θ) * ((f' : ℂ) * exp (I * (n * θ)) + (I / r) * (I * (n * f * (1 - β)) * exp (I * (n * θ))))
      = exp (I * ((n + 1) * θ)) * ((f' - n * f * (1 - β) / r : ℝ) : ℂ) := by
  have e : exp (I * ((n + 1) * θ)) = exp (I * θ) * exp (I * (n * θ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]; push_cast
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp
  ring_nf; rw [I_sq]; ring

theorem profile_iff (f f' β β' r : ℝ) (n : ℤ) (hn : n ≠ 0) (hr : r ≠ 0) :
    (f' - n * f * (1 - β) / r = 0 ∧ n * β' / r = 1 / 2 * (1 - f ^ 2)) ↔
      (f' = n * f * (1 - β) / r ∧ β' = r / (2 * n) * (1 - f ^ 2)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨by linarith, ?_⟩; field_simp at h2 ⊢; linarith
  · rintro ⟨h1, h2⟩; refine ⟨by linarith, ?_⟩; rw [h2]; field_simp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem factor_nonneg (D : E →ₗ[ℝ] F) (Ds : F →ₗ[ℝ] E)
    (hadj : ∀ u f, inner ℝ (D u) f = inner ℝ u (Ds f)) (u : E) :
    inner ℝ u (Ds (D u)) = ‖D u‖ ^ 2 := by
  rw [← hadj, real_inner_self_eq_norm_sq]

theorem intertwine (D : E →ₗ[ℝ] F) (Ds : F →ₗ[ℝ] E)
    (hadj : ∀ u f, inner ℝ (D u) f = inner ℝ u (Ds f)) {ω : ℝ} (hω : 0 < ω) {u : E}
    (hu : u ≠ 0) (h : Ds (D u) = ω ^ 2 • u) :
    D u ≠ 0 ∧ D (Ds (D u)) = ω ^ 2 • D u ∧ (ω ^ 2)⁻¹ • Ds (D u) = u := by
  refine ⟨?_, by rw [h, map_smul], by rw [h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]⟩
  intro h0
  have := factor_nonneg D Ds hadj u
  rw [h, h0, norm_zero, inner_smul_right, real_inner_self_eq_norm_sq] at this
  have : ‖u‖ = 0 := by
    have hw : ω ^ 2 ≠ 0 := by positivity
    have : ‖u‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp (show ω ^ 2 * ‖u‖ ^ 2 = 0 by simpa using this) with h | h
      · exact absurd h hw
      · exact h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact hu (norm_eq_zero.mp this)

theorem intertwine_back (D : E →ₗ[ℝ] F) (Ds : F →ₗ[ℝ] E) {ω : ℝ} (hω : 0 < ω) {g : F}
    (h : D (Ds g) = ω ^ 2 • g) :
    Ds (D (Ds g)) = ω ^ 2 • Ds g ∧ D ((ω ^ 2)⁻¹ • Ds g) = g := by
  refine ⟨by rw [h, map_smul], ?_⟩
  rw [map_smul, h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem second_variation_square {γ : ℝ → E} {w : E} (h0 : γ 0 = 0) (hd : HasDerivAt γ w 0) :
    Tendsto (fun t => ‖γ t‖ ^ 2 / t ^ 2) (𝓝[≠] 0) (𝓝 (‖w‖ ^ 2)) := by
  have hs := hd.tendsto_slope_zero
  have : Tendsto (fun t : ℝ => ‖t⁻¹ • (γ (0 + t) - γ 0)‖ ^ 2) (𝓝[≠] 0) (𝓝 (‖w‖ ^ 2)) :=
    ((continuous_norm.tendsto w).comp hs).pow 2
  refine this.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  simp only [h0, sub_zero, zero_add, norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
  field_simp

/-- The vacuum Hessian at `λ_AH = 1` has symbol `|k|² + 1` in both channels (unit masses); its values
are exactly `[1, ∞)`. -/
theorem vacuum_symbol (s : ℝ) : (∃ k : ℝ, k ^ 2 + 1 = s) ↔ 1 ≤ s := by
  constructor
  · rintro ⟨k, rfl⟩; nlinarith [sq_nonneg k]
  · intro h; exact ⟨Real.sqrt (s - 1), by rw [Real.sq_sqrt (by linarith)]; ring⟩

open MeasureTheory in
/-- **Mean norm below the prescribed value** (Thm 4.32): a strict pointwise bound gives a strict bound
of the integral over a region of positive finite measure. -/
theorem mean_below {α : Type*} [MeasurableSpace α] (μ : Measure α) {Ω : Set α} {q : α → ℝ} {v2 : ℝ}
    (hlt : ∀ x, q x < v2) (hq : IntegrableOn q Ω μ) (hfin : μ Ω ≠ ⊤) (hpos : 0 < μ Ω) :
    ∫ x in Ω, q x ∂μ < v2 * (μ Ω).toReal := by
  have hc : IntegrableOn (fun _ => v2) Ω μ := integrableOn_const hfin
  have h : 0 < ∫ x in Ω, (v2 - q x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (sub_pos.2 (hlt x)).le) (hc.sub hq)]
    have : Function.support (fun x => v2 - q x) = Set.univ := by
      ext x; simp [sub_eq_zero, (hlt x).ne']
    rw [this, Measure.restrict_apply_univ]; exact hpos
  rw [integral_sub hc hq, setIntegral_const, smul_eq_mul] at h
  rw [Measure.real] at h
  linarith

end QEG.PaperIV.VortexSpectrum
