module

public import Mathlib

@[expose] public section

/-!
# Paper I, Corollary 5.14 and Proposition 6.2

* `spatial_metric_pos` (Cor. 5.14): for the carrier metric `G = diag(1,-1,-1,-1)` and any unit
  timelike direction `u` (`G(u,u) = 1`), the spatial metric `γ = u⊗u - G` annihilates `u`
  and is positive on every nonzero `v` with `G(u,v) = 0`.
* `stabilizer_preserves_spatial` (Cor. 5.14): a linear map that preserves `G` and fixes `u`
  preserves `u^⊥` and `γ`: the stabilizer of `u` acts orthogonally on the slices.
* `symplectic_current_conserved` (Prop. 6.2, mode form): for the quadratic action
  `½ q̇ᵀMq̇ - ½ qᵀKq` with `M`, `K` symmetric, the symplectic current
  `ω(q₁,q₂) = q₁ᵀM q̇₂ - q₂ᵀM q̇₁` is conserved on solutions of `M q̈ + K q = 0`.
-/

namespace QEG.Frames

open Matrix

/-- The carrier pairing `G(a,b) = a₀b₀ - a₁b₁ - a₂b₂ - a₃b₃`. -/
def gpair (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3

/-- The spatial metric `γ(v,w) = G(u,v) G(u,w) - G(v,w)`. -/
def gamma (u v w : Fin 4 → ℝ) : ℝ := gpair u v * gpair u w - gpair v w

theorem gamma_u (u w : Fin 4 → ℝ) (hu : gpair u u = 1) : gamma u u w = 0 := by
  simp only [gamma, hu, one_mul]
  unfold gpair; ring

/-- **The slices orthogonal to a unit timelike direction carry a positive metric.** -/
theorem spatial_metric_pos (u v : Fin 4 → ℝ) (hu : gpair u u = 1) (hv : gpair u v = 0)
    (hv0 : v ≠ 0) : 0 < gamma u v v := by
  simp only [gamma, hv, zero_mul, zero_sub]
  unfold gpair at hu hv ⊢
  have hs : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≠ 0 := by
    intro h0
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hu0 : u 0 ≠ 0 := by
      intro h; rw [h] at hu; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    have h0' : v 0 = 0 := by
      rw [h1, h2, h3] at hv
      have : u 0 * v 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hu0
    apply hv0; funext i; fin_cases i <;> simp [h0', h1, h2, h3]
  have hpos : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    rcases (lt_or_eq_of_le (by positivity : (0:ℝ) ≤ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)) with h | h
    · exact h
    · exact absurd h.symm hs
  -- reverse Cauchy–Schwarz: (u₀v₀)² = (u⃗·v⃗)² ≤ |u⃗|²|v⃗|² = (u₀² - 1)|v⃗|²
  have hcs : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hdot : u 0 * v 0 = u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by linarith
  have hu2 : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 - 1 := by linarith
  rw [← hdot, hu2] at hcs
  nlinarith [sq_nonneg (u 0), sq_nonneg (v 0)]

/-- **The stabilizer of `u` acts orthogonally on the slices.** -/
theorem stabilizer_preserves_spatial (Λ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (u : Fin 4 → ℝ)
    (hG : ∀ a b, gpair (Λ a) (Λ b) = gpair a b) (hu : Λ u = u) (v w : Fin 4 → ℝ) :
    (gpair u v = 0 → gpair u (Λ v) = 0) ∧ gamma u (Λ v) (Λ w) = gamma u v w := by
  have e1 := hG u v
  have e2 := hG u w
  rw [hu] at e1 e2
  refine ⟨fun h => by rw [e1]; exact h, ?_⟩
  simp only [gamma]
  rw [e1, e2, hG]

/-- **Conserved symplectic current of the quadratic mode action.** -/
theorem symplectic_current_conserved {n : Type*} [Fintype n] (M K : Matrix n n ℝ)
    (hM : Mᵀ = M) (hK : Kᵀ = K) (q₁ q₂ v₁ v₂ a₁ a₂ : ℝ → n → ℝ)
    (hq₁ : ∀ t, HasDerivAt q₁ (v₁ t) t) (hq₂ : ∀ t, HasDerivAt q₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (he₁ : ∀ t, M *ᵥ a₁ t + K *ᵥ q₁ t = 0) (he₂ : ∀ t, M *ᵥ a₂ t + K *ᵥ q₂ t = 0) (t : ℝ) :
    HasDerivAt (fun s => q₁ s ⬝ᵥ (M *ᵥ v₂ s) - q₂ s ⬝ᵥ (M *ᵥ v₁ s)) 0 t := by
  have hMv : ∀ {f : ℝ → n → ℝ} {df : n → ℝ} {s : ℝ}, HasDerivAt f df s →
      HasDerivAt (fun r => M *ᵥ f r) (M *ᵥ df) s := by
    intro f df s hf
    exact (Matrix.mulVecLin M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf
  have hdot : ∀ {f g : ℝ → n → ℝ} {df dg : n → ℝ} {s : ℝ}, HasDerivAt f df s →
      HasDerivAt g dg s →
      HasDerivAt (fun r => f r ⬝ᵥ g r) (df ⬝ᵥ g s + f s ⬝ᵥ dg) s := by
    intro f g df dg s hf hg
    have hfi : ∀ i, HasDerivAt (fun r => f r i) (df i) s := fun i => hasDerivAt_pi.mp hf i
    have hgi : ∀ i, HasDerivAt (fun r => g r i) (dg i) s := fun i => hasDerivAt_pi.mp hg i
    have hsum : HasDerivAt (fun r => ∑ i, f r i * g r i)
        (∑ i, (df i * g s i + f s i * dg i)) s :=
      HasDerivAt.fun_sum (fun i _ => (hfi i).mul (hgi i))
    convert hsum using 1
    · rfl
    · simp only [dotProduct, Finset.sum_add_distrib]
  have h1 := hdot (hq₁ t) (hMv (hv₂ t))
  have h2 := hdot (hq₂ t) (hMv (hv₁ t))
  convert h1.sub h2 using 1
  have hsym : ∀ x y : n → ℝ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro x y; rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have hsymK : ∀ x y : n → ℝ, x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := by
    intro x y; rw [dotProduct_mulVec, ← mulVec_transpose, hK, dotProduct_comm]
  have e1 : M *ᵥ a₂ t = -(K *ᵥ q₂ t) := eq_neg_of_add_eq_zero_left (he₂ t)
  have e2 : M *ᵥ a₁ t = -(K *ᵥ q₁ t) := eq_neg_of_add_eq_zero_left (he₁ t)
  rw [e1, e2, dotProduct_neg, dotProduct_neg, hsym (v₁ t) (v₂ t), hsymK (q₁ t) (q₂ t)]
  ring

end QEG.Frames

namespace QEG.Foundations

/-- The time index of the carrier coordinates. -/
def t0 : Fin 4 := ⟨0, by decide⟩

@[simp] theorem t0_eq : t0 = 0 := rfl

end QEG.Foundations
