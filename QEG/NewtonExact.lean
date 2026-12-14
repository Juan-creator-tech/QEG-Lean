module

public import QEG.Moments
public import QEG.ExternalForce

@[expose] public section

/-!
# QEG, Paper I, Corollaries 7.5–7.6: the term dropped at leading order, bounded

In the static Newtonian field the history component of covariant conservation is
exactly `(φ - 1)(∂_t ρ + ∂_j P^j) + P^j ∂_j φ = 0` (`newtonian_force`). So mass is not
conserved exactly: `∂_t ρ + ∂_j P^j = σ` with `σ = P^j ∂_j φ / (1 - φ)`. This file keeps
`σ` and bounds it:

* `mass_source`: the exact form of `σ`.
* `mass_law`: `d/dt ∫ ρ = ∫ σ`.
* `first_moment_law`: `d/dt ∫ x^i ρ = ∫ P^i + ∫ x^i σ`.
* `source_bound`: `|σ| ≤ G/(1 - Φ) Σ_j |P^j|` where `|φ| ≤ Φ < 1`, `|∂_j φ| ≤ G`.
* `mass_rate_bound`, `first_moment_correction_bound`: the corrections to the free laws
  are at most `G/(1 - Φ) ∫ Σ|P^j|` and `R G/(1 - Φ) ∫ Σ|P^j|` (source in the ball of
  radius `R`): the product of the field gradient and the momentum, second order in
  field and velocity. With `σ = 0` the laws are those of `Moments`.
-/

namespace QEG.Moments

open MeasureTheory Function

variable {D : ℕ}

/-- **The exact mass source.** -/
theorem mass_source (φx : ℝ) (hφ : φx ≠ 1) (rate flux flux' : ℝ)
    (h : (φx - 1) * (rate + flux) + flux' = 0) :
    rate + flux = flux' / (1 - φx) := by
  have h1 : (1 : ℝ) - φx ≠ 0 := sub_ne_zero.mpr (Ne.symm hφ)
  field_simp
  linarith

section Laws

variable {K : Set (Fin D → ℝ)} {ρ : ℝ → (Fin D → ℝ) → ℝ} {P : ℝ → (Fin D → ℝ) → Fin D → ℝ}
  {σ : ℝ → (Fin D → ℝ) → ℝ}

theorem integrable_compact {h : (Fin D → ℝ) → ℝ} (hK : IsCompact K) (hc : Continuous h)
    (hs : ∀ x, x ∉ K → h x = 0) : Integrable h :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hs)

/-- **Mass law with source** `d/dt ∫ ρ = ∫ σ`. -/
theorem mass_law (hK : IsCompact K) (hρ : ContDiff ℝ 1 (uncurry ρ))
    (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hρs : ∀ t x, x ∉ K → ρ t x = 0) (hPs : ∀ t x i, x ∉ K → P t x i = 0)
    (hσc : ∀ t, Continuous (σ t)) (hσs : ∀ t x, x ∉ K → σ t x = 0)
    (hcons : ∀ t x, deriv (fun s => ρ s x) t + ∑ j, fderiv ℝ (fun y => P t y j) x (e j) = σ t x)
    (t : ℝ) : HasDerivAt (fun s => ∫ x, ρ s x) (∫ x, σ t x) t := by
  have h := hasDerivAt_integral hK hρ hρs t
  have hd : ∀ x, deriv (fun s => ρ s x) t =
      σ t x - ∑ j, fderiv ℝ (fun y => P t y j) x (e j) := by
    intro x; linarith [hcons t x]
  simp only [hd] at h
  have hint : ∀ j ∈ Finset.univ, Integrable fun x => fderiv ℝ (fun y => P t y j) x (e j) := by
    intro j _
    exact ((slice_smooth (hP j) t).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((HasCompactSupport.intro hK (fun x hx => hPs t x j hx)).fderiv_apply (𝕜 := ℝ) (e j))
  rw [integral_sub (integrable_compact hK (hσc t) (hσs t)) (integrable_finsetSum _ hint),
    integral_finsetSum _ hint] at h
  have hz : ∀ j ∈ Finset.univ, ∫ x, fderiv ℝ (fun y => P t y j) x (e j) = 0 := by
    intro j _
    exact integral_fderiv_eq_zero (slice_smooth (hP j) t)
      (HasCompactSupport.intro hK (fun x hx => hPs t x j hx)) (e j)
  rwa [Finset.sum_eq_zero hz, sub_zero] at h

/-- **First moment law with source** `d/dt ∫ x^i ρ = ∫ P^i + ∫ x^i σ`. -/
theorem first_moment_law (hK : IsCompact K) (hρ : ContDiff ℝ 1 (uncurry ρ))
    (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hρs : ∀ t x, x ∉ K → ρ t x = 0) (hPs : ∀ t x i, x ∉ K → P t x i = 0)
    (hσc : ∀ t, Continuous (σ t)) (hσs : ∀ t x, x ∉ K → σ t x = 0)
    (hcons : ∀ t x, deriv (fun s => ρ s x) t + ∑ j, fderiv ℝ (fun y => P t y j) x (e j) = σ t x)
    (i : Fin D) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, x i * ρ s x) ((∫ x, P t x i) + ∫ x, x i * σ t x) t := by
  have hsm : ContDiff ℝ 1 (uncurry fun s (x : (Fin D → ℝ)) => x i * ρ s x) := by
    have : (uncurry fun s (x : (Fin D → ℝ)) => x i * ρ s x) =
        fun p : ℝ × (Fin D → ℝ) => p.2 i * uncurry ρ p := rfl
    rw [this]
    fun_prop
  have h := hasDerivAt_integral hK hsm (fun s x hx => by simp [hρs s x hx]) t
  have hd : ∀ x : (Fin D → ℝ), deriv (fun s => x i * ρ s x) t =
      x i * σ t x - ∑ j, x i * fderiv ℝ (fun y => P t y j) x (e j) := by
    intro x
    have hdiff : DifferentiableAt ℝ (fun s => ρ s x) t := by
      have := (hρ.differentiable one_ne_zero).comp (differentiable_id.prodMk
        (differentiable_const x))
      exact this t
    rw [deriv_const_mul _ hdiff, ← Finset.mul_sum, ← mul_sub]
    congr 1
    linarith [hcons t x]
  simp only [hd] at h
  have hint : ∀ j ∈ Finset.univ,
      Integrable fun x : (Fin D → ℝ) => x i * fderiv ℝ (fun y => P t y j) x (e j) := by
    intro j _
    have hc := HasCompactSupport.intro hK (fun x hx => hPs t x j hx)
    exact ((continuous_apply i).mul ((slice_smooth (hP j) t).continuous_fderiv one_ne_zero
      |>.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) (e j)).mul_left
  have hxσ : Integrable fun x : (Fin D → ℝ) => x i * σ t x :=
    integrable_compact hK ((continuous_apply i).mul (hσc t)) (fun x hx => by simp [hσs t x hx])
  rw [integral_sub hxσ (integrable_finsetSum _ hint), integral_finsetSum _ hint] at h
  have hj : ∀ j ∈ Finset.univ, ∫ x, x i * fderiv ℝ (fun y => P t y j) x (e j) =
      - (e j i) * ∫ x, P t x j := by
    intro j _
    exact integral_coord_mul_fderiv (slice_smooth (hP j) t)
      (HasCompactSupport.intro hK (fun x hx => hPs t x j hx)) i j
  rw [Finset.sum_congr rfl hj] at h
  have hsum : ∑ j, - (e j i) * ∫ x, P t x j = - ∫ x, P t x i := by
    simp only [neg_mul, Finset.sum_neg_distrib, e, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [hsum] at h
  convert h using 1
  ring

end Laws

/-! ## The bound -/

/-- **The source is the product of the field gradient and the momentum.** -/
theorem source_bound {Φ G φx : ℝ} (hΦ : Φ < 1) (hφx : |φx| ≤ Φ) (P dφ : Fin D → ℝ)
    (hG : ∀ j, |dφ j| ≤ G) :
    |(∑ j, P j * dφ j) / (1 - φx)| ≤ G / (1 - Φ) * ∑ j, |P j| := by
  have h1 : 0 < 1 - Φ := by linarith
  have h2 : 1 - Φ ≤ 1 - φx := by linarith [le_abs_self φx]
  have h3 : 0 < 1 - φx := lt_of_lt_of_le h1 h2
  have hX : |∑ j, P j * dφ j| ≤ G * ∑ j, |P j| := by
    calc |∑ j, P j * dφ j| ≤ ∑ j, |P j * dφ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |P j| * |dφ j| := by simp [abs_mul]
      _ ≤ ∑ j, |P j| * G :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hG j) (abs_nonneg _)
      _ = G * ∑ j, |P j| := by rw [← Finset.sum_mul, mul_comm]
  rw [abs_div, abs_of_pos h3]
  calc |∑ j, P j * dφ j| / (1 - φx) ≤ |∑ j, P j * dφ j| / (1 - Φ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) h1 h2
    _ ≤ G * (∑ j, |P j|) / (1 - Φ) := div_le_div_of_nonneg_right hX h1.le
    _ = G / (1 - Φ) * ∑ j, |P j| := by ring

/-- The mass source of the Newtonian field. -/
noncomputable def newtonSource (φ : (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ)
    (t : ℝ) (x : Fin D → ℝ) : ℝ :=
  (∑ j, P t x j * fderiv ℝ φ x (e j)) / (1 - φ x)

/-- **The history component is the mass law with source.** From
`(φ - 1)(∂_t ρ + ∂_j P^j) + P^j ∂_j φ = 0` (`newtonian_force`) and `φ ≠ 1`. -/
theorem newtonian_mass_identity (ρ : ℝ → (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ)
    (φ : (Fin D → ℝ) → ℝ) (hφ1 : ∀ x, φ x ≠ 1)
    (htime : ∀ t x, (φ x - 1) * (deriv (fun s => ρ s x) t +
      ∑ j, fderiv ℝ (fun y => P t y j) x (e j)) + ∑ j, P t x j * fderiv ℝ φ x (e j) = 0)
    (t : ℝ) (x : Fin D → ℝ) :
    deriv (fun s => ρ s x) t + ∑ j, fderiv ℝ (fun y => P t y j) x (e j) = newtonSource φ P t x :=
  mass_source (φ x) (hφ1 x) _ _ _ (htime t x)

/-- **The mass changes at most by the field gradient times the momentum.** -/
theorem mass_rate_bound {K : Set (Fin D → ℝ)} (hK : IsCompact K)
    {P : ℝ → (Fin D → ℝ) → Fin D → ℝ}
    (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hPs : ∀ t x i, x ∉ K → P t x i = 0) (φ : (Fin D → ℝ) → ℝ) {Φ G : ℝ} (hΦ : Φ < 1)
    (hφ : ∀ x, |φ x| ≤ Φ) (hG : ∀ x j, |fderiv ℝ φ x (e j)| ≤ G) (t : ℝ) :
    |∫ x, newtonSource φ P t x| ≤ G / (1 - Φ) * ∫ x, ∑ j, |P t x j| := by
  have hint : Integrable fun x => ∑ j, |P t x j| := by
    apply integrable_compact hK
    · exact continuous_finsetSum _ fun j _ => ((slice_smooth (hP j) t).continuous).abs
    · intro x hx; simp [hPs t x _ hx]
  rw [← integral_const_mul]
  have hpt : ∀ x, ‖newtonSource φ P t x‖ ≤ G / (1 - Φ) * ∑ j, |P t x j| := fun x => by
    rw [Real.norm_eq_abs]
    exact source_bound hΦ (hφ x) (P t x) (fun j => fderiv ℝ φ x (e j)) (fun j => hG x j)
  have := norm_integral_le_of_norm_le (hint.const_mul (G / (1 - Φ)))
    (Filter.Eventually.of_forall hpt)
  simpa [Real.norm_eq_abs] using this

/-- **The first moment departs from `∫ P^i` at most by `R` times the same product.** -/
theorem first_moment_correction_bound {K : Set (Fin D → ℝ)} (hK : IsCompact K) {R : ℝ}
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R) {P : ℝ → (Fin D → ℝ) → Fin D → ℝ}
    (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hPs : ∀ t x i, x ∉ K → P t x i = 0) (φ : (Fin D → ℝ) → ℝ) {Φ G : ℝ} (hΦ : Φ < 1)
    (hφ : ∀ x, |φ x| ≤ Φ) (hG : ∀ x j, |fderiv ℝ φ x (e j)| ≤ G)
    (i : Fin D) (t : ℝ) :
    |∫ x, x i * newtonSource φ P t x| ≤ R * (G / (1 - Φ)) * ∫ x, ∑ j, |P t x j| := by
  have hint : Integrable fun x => ∑ j, |P t x j| := by
    apply integrable_compact hK
    · exact continuous_finsetSum _ fun j _ => ((slice_smooth (hP j) t).continuous).abs
    · intro x hx; simp [hPs t x _ hx]
  have h1 : 0 < 1 - Φ := by linarith
  have hpt : ∀ x, ‖x i * newtonSource φ P t x‖ ≤ R * (G / (1 - Φ)) * ∑ j, |P t x j| := by
    intro x
    by_cases hx : x ∈ K
    · have hb := source_bound hΦ (hφ x) (P t x) (fun j => fderiv ℝ φ x (e j)) (fun j => hG x j)
      have hxi : |x i| ≤ R := le_trans (norm_le_pi_norm x i) (hKR x hx)
      rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul hxi hb (abs_nonneg _) (le_trans (abs_nonneg _) hxi)
    · simp [newtonSource, hPs t x _ hx]
  rw [← integral_const_mul]
  simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le (hint.const_mul (R * (G / (1 - Φ))))
      (Filter.Eventually.of_forall hpt)

end QEG.Moments
