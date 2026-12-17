module

public import QEG.PaperIII.SphereMoments

/-!
# Paper III, §10: longitudinal compliance, the isotropic exchange and the shape moment `3/5`

All averages are over an isotropic direction measure (`IsotropicDirections`).

* `longitudinal_average`, `longitudinal_compliance` (Thm. 10.14): `⟨n̂ ⊗ n̂⟩ = I/3`, so the
  homogeneous kernel `I + α⟨P_L⟩` has compliance `(1 + α/3)⁻¹ = 1 - α/3 + α²/9 + O(α³)`
  (exact remainder `-(α/3)³/(1 + α/3)`).
* `isotropic_exchange` (Lemma 10.18): `⟨n̂ n̂ ⟨n̂n̂, S⟩⟩ = (tr(S) I + 2S)/15` for symmetric `S`;
  hence `λ₁ = 1/3` on `I` and `λ₅ = 2/15` on traceless `S`.
* `exchange_quadratic_form`, `shape_moment` (Lemma 10.20): `⟨S, 𝒜S⟩ = 2μ_𝒜 |S^TF|² + K_𝒜 (tr S)²`
  with `μ_𝒜 = 1/15`, `K_𝒜 = 1/9` and `μ_𝒜/K_𝒜 = 3/5`.
* `unit_shear`, `unit_volume`, `modal_reciprocity` (Lemmas 10.23, 10.25, Thm. 10.29): the unit
  shear `½(e₁e₂ᵀ + e₂e₁ᵀ)` reads `1/15`, the unit volume change `I/3` reads `1/9`, and
  `𝒢⋆K_e = 3/5`.
* `stationary_hessian_invariant` (Lemma 10.33): the Schur exchange `K_Gq K_qq⁻¹ K_qG` is
  invariant under linear changes of coordinate on the eliminated block.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QEG.PaperIII

variable {μ : Measure (Fin 3 → ℝ)}

/-- The averaged longitudinal projector, `⟨n̂ ⊗ n̂⟩ = I/3`. -/
theorem longitudinal_average (hμ : IsotropicDirections μ) (a b : Fin 3) :
    ∫ n, vecMulVec n n a b ∂μ = if a = b then 1 / 3 else 0 := by
  simp only [vecMulVec_apply]
  exact second_moment_tensor hμ a b

theorem longitudinal_compliance (α : ℝ) (hα : 0 ≤ α) :
    (1 + α / 3)⁻¹ = 1 - α / 3 + α ^ 2 / 9 - (α / 3) ^ 3 / (1 + α / 3) := by
  have h : (1 + α / 3) ≠ 0 := by positivity
  field_simp
  ring

/-- The isotropic exchange of a symmetric source, `(tr(S) I + 2S)/15`. -/
theorem isotropic_exchange (hμ : IsotropicDirections μ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Sᵀ = S) (a b : Fin 3) :
    ∫ n, n a * n b * (∑ c, ∑ d, S c d * (n c * n d)) ∂μ =
      (S.trace * (if a = b then 1 else 0) + 2 * S a b) / 15 := by
  have hint : ∀ c d, Integrable (fun n : Fin 3 → ℝ => n a * n b * n c * n d) μ := by
    intro c d
    have := mono_integrable hμ (ind a + ind b + ind c + ind d)
    convert this using 1
    funext n; simp only [mono_add, mono_ind]
  have hexp : (fun n : Fin 3 → ℝ => n a * n b * (∑ c, ∑ d, S c d * (n c * n d))) =
      fun n => ∑ c, ∑ d, S c d * (n a * n b * n c * n d) := by
    funext n; simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _; ring
  have hinner : ∀ c, ∫ n, ∑ d, S c d * (n a * n b * n c * n d) ∂μ =
      ∑ d, S c d * (((if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 15) := by
    intro c
    rw [integral_finsetSum _ (fun d _ => (hint c d).const_mul (S c d))]
    apply Finset.sum_congr rfl; intro d _
    rw [integral_const_mul, fourth_moment_tensor hμ]
  rw [hexp, integral_finsetSum _ (fun c _ => integrable_finsetSum _
    (fun d _ => (hint c d).const_mul (S c d)))]
  rw [Finset.sum_congr rfl (fun c _ => hinner c)]
  have h10 : S 1 0 = S 0 1 := by rw [← transpose_apply S 0 1, hS]
  have h20 : S 2 0 = S 0 2 := by rw [← transpose_apply S 0 2, hS]
  have h21 : S 2 1 = S 1 2 := by rw [← transpose_apply S 1 2, hS]
  rw [trace_fin_three]
  simp only [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> norm_num <;> (try rw [h10]) <;> (try rw [h20]) <;>
    (try rw [h21]) <;> ring

/-- The directional record comparison `C(S) = ∫ ⟨n, Sn⟩² dΩ/4π = ⟨S, 𝒜S⟩` (Lemma 10.22). -/
theorem directional_comparison (hμ : IsotropicDirections μ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Sᵀ = S) :
    ∫ n, (∑ c, ∑ d, S c d * (n c * n d)) ^ 2 ∂μ =
      ∑ a, ∑ b, S a b * ((S.trace * (if a = b then 1 else 0) + 2 * S a b) / 15) := by
  have hint : ∀ a b, Integrable
      (fun n : Fin 3 → ℝ => n a * n b * (∑ c, ∑ d, S c d * (n c * n d))) μ := by
    intro a b
    have hexp : (fun n : Fin 3 → ℝ => n a * n b * (∑ c, ∑ d, S c d * (n c * n d))) =
        fun n => ∑ c, ∑ d, S c d * mono (ind a + ind b + ind c + ind d) n := by
      funext n; simp only [mono_add, mono_ind, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring
    rw [hexp]
    exact integrable_finsetSum _ (fun c _ => integrable_finsetSum _
      (fun d _ => (mono_integrable hμ _).const_mul _))
  have hsq : (fun n : Fin 3 → ℝ => (∑ c, ∑ d, S c d * (n c * n d)) ^ 2) =
      fun n => ∑ a, ∑ b, S a b * (n a * n b * (∑ c, ∑ d, S c d * (n c * n d))) := by
    funext n
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; ring
  rw [hsq, integral_finsetSum _ (fun a _ => integrable_finsetSum _
    (fun b _ => (hint a b).const_mul (S a b)))]
  apply Finset.sum_congr rfl; intro a _
  rw [integral_finsetSum _ (fun b _ => (hint a b).const_mul (S a b))]
  apply Finset.sum_congr rfl; intro b _
  rw [integral_const_mul, isotropic_exchange hμ S hS]

/-- The exchange quadratic form `⟨S, 𝒜S⟩ = ((tr S)² + 2|S|²)/15`, split into shape and volume. -/
theorem exchange_quadratic_form (S : Matrix (Fin 3) (Fin 3) ℝ) :
    let Q := ∑ a, ∑ b, S a b * ((S.trace * (if a = b then 1 else 0) + 2 * S a b) / 15)
    let STF := fun a b => S a b - S.trace / 3 * (if a = b then 1 else 0)
    Q = (S.trace ^ 2 + 2 * ∑ a, ∑ b, S a b ^ 2) / 15 ∧
    Q = 2 * (1 / 15) * (∑ a, ∑ b, STF a b ^ 2) + (1 / 9) * S.trace ^ 2 := by
  intro Q STF
  simp only [Q, STF, trace_fin_three, Fin.sum_univ_three]
  constructor <;> norm_num <;> ring

theorem shape_moment : ((1 : ℝ) / 15) / (1 / 9) = 3 / 5 := by norm_num

/-- The unit phase is the unit shear `½(e₁e₂ᵀ + e₂e₁ᵀ)`, read at `μ_𝒜 = 1/15`. -/
theorem unit_shear :
    let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0]
    S.trace = 0 ∧ (S.trace ^ 2 + 2 * ∑ a, ∑ b, S a b ^ 2) / 15 = 1 / 15 := by
  intro S
  simp only [S, trace_fin_three, Fin.sum_univ_three]
  constructor <;> norm_num

/-- The unit energy is the unit relative volume change `I/3`, read at `K_𝒜 = 1/9`. -/
theorem unit_volume :
    let S : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 3, 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3]
    S.trace = 1 ∧ (S.trace ^ 2 + 2 * ∑ a, ∑ b, S a b ^ 2) / 15 = 1 / 9 := by
  intro S
  simp only [S, trace_fin_three, Fin.sum_univ_three]
  constructor <;> norm_num

/-- `K_e = κ C(S_ph)` and `𝒢⋆ = (κ C(S_E))⁻¹` give `𝒢⋆ K_e = 3/5`. -/
theorem modal_reciprocity (κ : ℝ) (hκ : κ ≠ 0) :
    (κ * (1 / 9))⁻¹ * (κ * (1 / 15)) = 3 / 5 := by
  field_simp; norm_num

/-- The Schur exchange is invariant under linear changes of coordinate on the eliminated block. -/
theorem stationary_hessian_invariant {m n : Type*} [Fintype n] [DecidableEq n]
    (Kgq : Matrix m n ℝ) (Kqq : Matrix n n ℝ) (Kqg : Matrix n m ℝ) (T : Matrix n n ℝ)
    (hT : IsUnit T.det) :
    (Kgq * T) * (Tᵀ * Kqq * T)⁻¹ * (Tᵀ * Kqg) = Kgq * Kqq⁻¹ * Kqg := by
  have hTt : IsUnit Tᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have h1 : T * T⁻¹ = 1 := mul_nonsing_inv T hT
  have h2 : Tᵀ⁻¹ * Tᵀ = 1 := nonsing_inv_mul Tᵀ hTt
  calc Kgq * T * (T⁻¹ * (Kqq⁻¹ * Tᵀ⁻¹)) * (Tᵀ * Kqg)
      = Kgq * (T * T⁻¹) * Kqq⁻¹ * (Tᵀ⁻¹ * Tᵀ) * Kqg := by simp only [Matrix.mul_assoc]
    _ = Kgq * Kqq⁻¹ * Kqg := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]

/-- Three typed readings of the storage coordinate coincide (Thm. 10.15): with
`μ = K_μ α³ F̂_μ`, `Z = K_Z α⁻¹ F̂_Z`, `ε = μ/Z²`, `K_e = Z²/(4πμ)` and `K_Z² = N_C = 12π/5`,
`N_C ε = (3/5) K_e⁻¹ = μ α² F̂_Z⁻²`, which equals `π α⁵` at primitive order. -/
theorem storage_readings (α Fμ FZ : ℝ) (hα : 0 < α) (hFμ : 0 < Fμ) (hFZ : 0 < FZ) :
    let NC := 12 * Real.pi / 5
    let μ := Real.pi * α ^ 3 * Fμ
    let Z := Real.sqrt NC * α⁻¹ * FZ
    let ε := μ / Z ^ 2
    let Ke := Z ^ 2 / (4 * Real.pi * μ)
    NC * ε = 3 / 5 * Ke⁻¹ ∧ 3 / 5 * Ke⁻¹ = μ * α ^ 2 * FZ⁻¹ ^ 2 ∧
      (Fμ = 1 → FZ = 1 → μ * α ^ 2 * FZ⁻¹ ^ 2 = Real.pi * α ^ 5) := by
  intro NC μ Z ε Ke
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNC : 0 < NC := by positivity
  have hsq : Real.sqrt NC ^ 2 = NC := Real.sq_sqrt hNC.le
  have hZ2 : Z ^ 2 = NC * α⁻¹ ^ 2 * FZ ^ 2 := by simp only [Z]; rw [mul_pow, mul_pow, hsq]
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · simp only [ε, Ke, μ, NC] at *; rw [hZ2]; field_simp; ring
  · simp only [Ke, μ]; rw [hZ2]; simp only [NC]; field_simp; ring
  · simp only [μ]; rw [h1, h2]; ring

end QEG.PaperIII
