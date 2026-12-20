module

public import Mathlib
public import QEG.PaperV.SupplementII
public import QEG.PaperV.Admissibility
public import QEG.PaperV.DarkSector

/-!
# Paper V: completion of partially formalized statements (second batch)

* Exact local Hessian in the six-dimensional space (Supp. Prop. `prop:qeguvlocaladmissibility`):
  `tangential_eigenvalue`, `radial_block`, `radial_line`.
* Uniform retained–fast Hessian bound (Supp. Prop. `prop:qeguvmixingmap`): `eta_hess_bound`.
* Uniqueness of the shear-dominated core profile (Supp. Thm. `thm:qeguvshearprofile`):
  `source_law_injective`, `profileField`, `profile_first_order`, `first_integral_zero`,
  `profileField_lipschitz`, `profile_unique`.
* Spectral weight of the carrier Green function (Supp. Lemma `lem:qeguvspectralgreen`):
  `green_im_limit`, `back_to_back`.
* Primitive Green readout of the light characters (Prop. `prop:v63darkcharge`): `chWt`,
  `light_basis_unique`, `character_relations`, `primitive_readout`.
-/

@[expose] public section

open Filter Topology Set

namespace QEG.PaperV.Partials

/-! ## Exact local Hessian in the six-dimensional space (Supp. Prop. `prop:qeguvlocaladmissibility`) -/

/-- **Tangential shear eigenvalue**: along a shear direction `T ⟂ S`,
`V(x, S + tT) = V(x, S) + t² λ_⊥‖T‖²/2 + t⁴ ρλκ²‖T‖⁴/4` with
`λ_⊥ = ρ[b + λκ(x² + κ‖S‖²)]`. -/
theorem tangential_eigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ a b lam κ x : ℝ) (S T : E) (hST : inner ℝ S T = 0) (t : ℝ) :
    fullV ρ a b lam κ (x, S + t • T) = fullV ρ a b lam κ (x, S) +
      t ^ 2 / 2 * (ρ * (b + lam * κ * (x ^ 2 + κ * ‖S‖ ^ 2))) * ‖T‖ ^ 2 +
      t ^ 4 * (ρ * lam * κ ^ 2 / 4) * ‖T‖ ^ 4 := by
  have hn : ‖S + t • T‖ ^ 2 = ‖S‖ ^ 2 + t ^ 2 * ‖T‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, hST, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [fullV, srcQ, hn]
  ring

/-- **Trace–radial-shear block**: along `(x + tu, (r + tw)Ŝ)`, the potential is
`g(x + tu, r + tw)` with `g(x, r) = ρ[a x²/2 + b r²/2 + λ(x² + κr²)²/4]`, whose `t²` coefficient is
`½(u, w) H_∥ (u, w)ᵀ` with `H_∥ = ρ[[a + λ(3x² + κr²), 2λκxr], [2λκxr, b + λκ(x² + 3κr²)]]`. -/
theorem radial_block (ρ a b lam κ x r u w t : ℝ) :
    let g := fun X R : ℝ => ρ * (a / 2 * X ^ 2 + b / 2 * R ^ 2 + lam / 4 * (X ^ 2 + κ * R ^ 2) ^ 2)
    g (x + t * u) (r + t * w) = g x r +
      t * (ρ * (a * u * x + b * r * w + κ ^ 2 * lam * r ^ 3 * w + κ * lam * r ^ 2 * u * x +
        κ * lam * r * w * x ^ 2 + lam * u * x ^ 3)) +
      t ^ 2 / 2 * (u ^ 2 * (ρ * (a + lam * (3 * x ^ 2 + κ * r ^ 2))) +
        2 * u * w * (ρ * (2 * lam * κ * x * r)) +
        w ^ 2 * (ρ * (b + lam * κ * (x ^ 2 + 3 * κ * r ^ 2)))) +
      t ^ 3 * (lam * ρ * (κ * w ^ 2 + u ^ 2) * (κ * r * w + u * x)) +
      t ^ 4 * (lam * ρ * (κ * w ^ 2 + u ^ 2) ^ 2 / 4) := by
  intro g; simp only [g]; ring

/-- The radial line of the six-dimensional potential is `g`: `V(x, cS) = g(x, c‖S‖)`. -/
theorem radial_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ a b lam κ x c : ℝ) (S : E) :
    fullV ρ a b lam κ (x, c • S) =
      ρ * (a / 2 * x ^ 2 + b / 2 * (c * ‖S‖) ^ 2 + lam / 4 * (x ^ 2 + κ * (c * ‖S‖) ^ 2) ^ 2) := by
  simp only [fullV, srcQ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-! ## Uniform retained–fast Hessian bound (Supp. Prop. `prop:qeguvmixingmap`) -/

/-- **Division by the fast floor**: a fast–fast shift of norm at most `(ν λ/2)·3C²R²` (the
quadratic part `ac + 2b²` of the two-cell quartic, `quadratic_part_bound`) over a fast floor at
least `1 − νb₋ > 0` gives `η ≤ 3νλC²R²/(2(1 − νb₋))`. -/
theorem eta_hess_bound {N floor ν lam C R bm : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ ν * lam / 2 * (3 * (C ^ 2 * R ^ 2))) (hfl : 1 - ν * bm ≤ floor)
    (hpos : 0 < 1 - ν * bm) :
    N / floor ≤ 3 * ν * lam * C ^ 2 * R ^ 2 / (2 * (1 - ν * bm)) := by
  have hf : 0 < floor := lt_of_lt_of_le hpos hfl
  calc N / floor ≤ N / (1 - ν * bm) := div_le_div_of_nonneg_left hN0 hpos hfl
    _ ≤ ν * lam / 2 * (3 * (C ^ 2 * R ^ 2)) / (1 - ν * bm) := by gcongr
    _ = 3 * ν * lam * C ^ 2 * R ^ 2 / (2 * (1 - ν * bm)) := by field_simp

/-! ## Exact shear-dominated core profile: uniqueness (Supp. Thm. `thm:qeguvshearprofile`) -/

/-- **The source–core law is strictly increasing**, so `q > 0` fixes the core amplitude `s₀`. -/
theorem source_law_injective {Z K Λ : ℝ} (hZ : 0 < Z) (hK : 0 < K) (hΛ : 0 ≤ Λ) :
    StrictMonoOn (fun s : ℝ => 2 * Real.sqrt (Z * K) * s * Real.sqrt (1 + Λ / (2 * K) * s ^ 2))
      (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : 0 < s := hs
  have hc : 0 < 2 * Real.sqrt (Z * K) := by positivity
  have h1 : Real.sqrt (1 + Λ / (2 * K) * s ^ 2) ≤ Real.sqrt (1 + Λ / (2 * K) * t ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : s ^ 2 ≤ t ^ 2 := by nlinarith
    have : 0 ≤ Λ / (2 * K) := by positivity
    nlinarith
  have h2 : 0 < Real.sqrt (1 + Λ / (2 * K) * s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  calc 2 * Real.sqrt (Z * K) * s * Real.sqrt (1 + Λ / (2 * K) * s ^ 2)
      < 2 * Real.sqrt (Z * K) * t * Real.sqrt (1 + Λ / (2 * K) * s ^ 2) := by
        apply mul_lt_mul_of_pos_right _ h2; exact mul_lt_mul_of_pos_left hst hc
    _ ≤ 2 * Real.sqrt (Z * K) * t * Real.sqrt (1 + Λ / (2 * K) * t ^ 2) := by
        apply mul_le_mul_of_nonneg_left h1; have : 0 < t := lt_trans hs0 hst; positivity

/-- The vector field of the first-order profile equation, `s' = −s√(α + βs²)`. -/
noncomputable def profileField (α β : ℝ) (s : ℝ) : ℝ := -(s * Real.sqrt (α + β * s ^ 2))

/-- **First integral and sign fix the profile equation**: if `s'² = s²(α + βs²)` and `s' ≤ 0` with
`s ≥ 0`, then `s' = −s√(α + βs²)`. -/
theorem profile_first_order {α β s s' : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (h : s' ^ 2 = s ^ 2 * (α + β * s ^ 2)) (hneg : s' ≤ 0) : s' = profileField α β s := by
  have hr : 0 ≤ α + β * s ^ 2 := by positivity
  have : (-s') ^ 2 = (s * Real.sqrt (α + β * s ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hr, neg_sq, h]
  have h2 := (sq_eq_sq₀ (by linarith) (by positivity)).mp this
  simp only [profileField]; linarith

/-- **The first integral vanishes for a decaying profile**: a constant that tends to `0` is `0`. -/
theorem first_integral_zero {Fi : ℝ → ℝ} (hc : ∀ x y, Fi x = Fi y)
    (hlim : Tendsto Fi atTop (𝓝 0)) (x : ℝ) : Fi x = 0 := by
  have : Tendsto Fi atTop (𝓝 (Fi x)) := by
    have : Fi = fun _ => Fi x := funext fun y => hc y x
    rw [this]; exact tendsto_const_nhds
  exact tendsto_nhds_unique this hlim

/-- `profileField` is Lipschitz on `[−M, M]`. -/
theorem profileField_lipschitz {α β M : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hM : 0 ≤ M) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt (α + β * M ^ 2) + β * M ^ 2 / Real.sqrt α))
      (profileField α β) (Icc (-M) M) := by
  have hd : ∀ s, HasDerivAt (profileField α β)
      (-(Real.sqrt (α + β * s ^ 2) + s * (β * (2 * s)) / (2 * Real.sqrt (α + β * s ^ 2)))) s := by
    intro s
    have hpos : 0 < α + β * s ^ 2 := by positivity
    have h1 : HasDerivAt (fun s => α + β * s ^ 2) (β * (2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul β).const_add α
    have h2 := h1.sqrt hpos.ne'
    have h3 := ((hasDerivAt_id s).mul h2).neg
    convert h3 using 1
    · funext y; simp [profileField]
    · simp; ring
  apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc _ _)
    (fun s _ => (hd s).hasDerivWithinAt)
  intro s hs
  have hs2 : s ^ 2 ≤ M ^ 2 := by
    have := abs_le.mpr ⟨hs.1, hs.2⟩
    nlinarith [sq_abs s, abs_nonneg s]
  have hsa : Real.sqrt α ≤ Real.sqrt (α + β * s ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
  have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsM : Real.sqrt (α + β * s ^ 2) ≤ Real.sqrt (α + β * M ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
  have hden : 0 < Real.sqrt (α + β * s ^ 2) := lt_of_lt_of_le hsq hsa
  have e : -(Real.sqrt (α + β * s ^ 2) + s * (β * (2 * s)) / (2 * Real.sqrt (α + β * s ^ 2))) =
      -(Real.sqrt (α + β * s ^ 2) + β * s ^ 2 / Real.sqrt (α + β * s ^ 2)) := by
    field_simp; try ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  have : β * s ^ 2 / Real.sqrt (α + β * s ^ 2) ≤ β * M ^ 2 / Real.sqrt α := by
    apply div_le_div₀ (by positivity) (by nlinarith) hsq hsa
  linarith

/-- **Uniqueness of the decaying profile** (Supp. Thm. `thm:qeguvshearprofile`): two solutions of
`s' = −s√(α + βs²)` on `[0, T]` with values in `[−M, M]` and the same core amplitude coincide. -/
theorem profile_unique {α β M T : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hM : 0 ≤ M) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hf' : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (profileField α β (f t)) (Ici t) t)
    (hg' : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (profileField α β (g t)) (Ici t) t)
    (hfs : ∀ t ∈ Ico 0 T, f t ∈ Icc (-M) M) (hgs : ∀ t ∈ Ico 0 T, g t ∈ Icc (-M) M)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 T) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ => profileField α β) (s := fun _ => Icc (-M) M)
    (fun _ _ => profileField_lipschitz hα hβ hM) hf hf' hfs hg hg' hgs h0

end QEG.PaperV.Partials

namespace QEG.PaperV.Partials

/-! ## Spectral weight of the carrier Green function (Supp. Lemma `lem:qeguvspectralgreen`(ii)) -/

/-- **Back-to-back form factors**: for the autocorrelation `φ = f * f` of a real symmetric vertex
profile (`φ̂ = f̂²`, `f̂(−k) = conj f̂(k)`), `|φ̂(k n)|² = |f̂(k n)|²|f̂(−k n)|²`. -/
theorem back_to_back (fk fmk φk : ℂ) (hφ : φk = fk * fk) (hsym : fmk = (starRingEnd ℂ) fk) :
    Complex.normSq φk = Complex.normSq fk * Complex.normSq fmk := by
  rw [hφ, hsym, Complex.normSq_mul, Complex.normSq_conj]

/-- **Static limit of the imaginary part**: `Im G_k^+(r) = sin(kr)/(4πr) → k/(4π) = k N_Δ` as `r → 0`. -/
theorem green_im_limit (k : ℝ) :
    Tendsto (fun r : ℝ => Real.sin (k * r) / (4 * Real.pi * r)) (𝓝[≠] 0)
      (𝓝 (k * (1 / (4 * Real.pi)))) := by
  have h := ((hasDerivAt_id (0:ℝ)).const_mul k).sin
  have hs := h.tendsto_slope_zero
  simp only [id, mul_zero, Real.cos_zero, one_mul, mul_one, Real.sin_zero, sub_zero, zero_add] at hs
  have : Tendsto (fun r : ℝ => (Real.sin (k * r) / r) * (1 / (4 * Real.pi))) (𝓝[≠] 0)
      (𝓝 (k * (1 / (4 * Real.pi)))) := by
    refine Tendsto.mul_const _ ?_
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [Function.comp, div_eq_inv_mul, smul_eq_mul]
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hπ := Real.pi_pos
  field_simp

end QEG.PaperV.Partials

namespace QEG.PaperV.Partials

/-! ## Primitive Green readout: exclusion of the other readings (Prop. `prop:v63darkcharge`) -/

/-- Weight of a cube character `σ ∈ 𝔽₂³`. -/
def chWt (v : Fin 3 → ZMod 2) : ℕ := (Finset.univ.filter fun i => v i = 1).card

/-- **The light characters are the unique basis of least energy**: every basis of `𝔽₂³` (nonzero
determinant) has total weight at least `3`, and weight exactly `3` only for the three light
characters `100, 010, 001`. -/
theorem light_basis_unique :
    ∀ v₁ v₂ v₃ : Fin 3 → ZMod 2, Matrix.det (Matrix.of ![v₁, v₂, v₃]) ≠ 0 →
      3 ≤ chWt v₁ + chWt v₂ + chWt v₃ ∧
      (chWt v₁ + chWt v₂ + chWt v₃ = 3 → chWt v₁ = 1 ∧ chWt v₂ = 1 ∧ chWt v₃ = 1) := by
  decide

/-- **Heavier characters are sums of light ones**: `110 = 100 + 010`, `111 = 100 + 010 + 001`, and
the three weight-two characters sum to zero, so the six active characters are dependent and a
reading of one residue per active character counts dependent directions. -/
theorem character_relations :
    (![1, 1, 0] : Fin 3 → ZMod 2) = ![1, 0, 0] + ![0, 1, 0] ∧
    (![1, 1, 1] : Fin 3 → ZMod 2) = ![1, 0, 0] + ![0, 1, 0] + ![0, 0, 1] ∧
    (![1, 1, 0] : Fin 3 → ZMod 2) + ![1, 0, 1] + ![0, 1, 1] = 0 := by
  first
  | exact QEG.PaperV.character_sums
  | apply QEG.PaperV.character_sums <;> assumption

/-- **The primitive readout**: one whole Green residue `N_Δ = 1/(4π)` per light character gives
`3N_Δ = 3/(4π)`; the alternatives (all of `N_Δ` in one character, `N_Δ/3` per character, one residue
per each of the six active characters) give different values. -/
theorem primitive_readout :
    3 * (1 / (4 * Real.pi)) = 3 / (4 * Real.pi) ∧
    1 / (4 * Real.pi) ≠ 3 / (4 * Real.pi) ∧
    3 * (1 / (4 * Real.pi) / 3) ≠ 3 / (4 * Real.pi) ∧
    6 * (1 / (4 * Real.pi)) ≠ 3 / (4 * Real.pi) := by
  have hπ := Real.pi_pos
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> intro h <;> field_simp at h <;> linarith

end QEG.PaperV.Partials
