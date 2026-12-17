module

public import QEG.Frames

/-!
# Boost–rotation decomposition of an orthochronous Lorentz transformation

For the carrier pairing `G = diag(1,-1,-1,-1)` and a unit future direction `u`
(`G(u,u) = 1`, `u₀ > 0`), the pure boost
`B_u x = x - G(u+e₀, x)/(1+u₀) (u+e₀) + 2x₀ u`
preserves `G` and sends `e₀` to `u`. Every linear map `Λ` that preserves `G` with `Λe₀`
future directed is `B_{Λe₀} ∘ M`, where `M` preserves `G`, fixes `e₀`, keeps the spatial
hyperplane and is an isometry of it: a boost followed by a spatial rotation or reflection.
-/

@[expose] public section

namespace QEG.Foundations

open QEG.Frames

/-- The unit time direction. -/
def e0 : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0

theorem gpair_add_left (a b c : Fin 4 → ℝ) : gpair (a + b) c = gpair a c + gpair b c := by
  simp only [gpair, Pi.add_apply]; ring

theorem gpair_add_right (a b c : Fin 4 → ℝ) : gpair a (b + c) = gpair a b + gpair a c := by
  simp only [gpair, Pi.add_apply]; ring

theorem gpair_sub_left (a b c : Fin 4 → ℝ) : gpair (a - b) c = gpair a c - gpair b c := by
  simp only [gpair, Pi.sub_apply]; ring

theorem gpair_sub_right (a b c : Fin 4 → ℝ) : gpair a (b - c) = gpair a b - gpair a c := by
  simp only [gpair, Pi.sub_apply]; ring

theorem gpair_smul_left (r : ℝ) (a b : Fin 4 → ℝ) : gpair (r • a) b = r * gpair a b := by
  simp only [gpair, Pi.smul_apply, smul_eq_mul]; ring

theorem gpair_smul_right (r : ℝ) (a b : Fin 4 → ℝ) : gpair a (r • b) = r * gpair a b := by
  simp only [gpair, Pi.smul_apply, smul_eq_mul]; ring

theorem gpair_comm (a b : Fin 4 → ℝ) : gpair a b = gpair b a := by
  simp only [gpair]; ring

theorem gpair_e0_left (a : Fin 4 → ℝ) : gpair e0 a = a 0 := by
  simp [gpair, e0]

theorem gpair_e0_right (a : Fin 4 → ℝ) : gpair a e0 = a 0 := by
  simp [gpair, e0]

/-- The pure boost taking `e₀` to `u`. -/
noncomputable def boost (u x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  x - (gpair (u + e0) x / (1 + u 0)) • (u + e0) + (2 * x 0) • u

theorem boost_e0 (u : Fin 4 → ℝ) (h0 : 0 < u 0) : boost u e0 = u := by
  have hs : (1 + u 0) ≠ 0 := by linarith
  have hg : gpair (u + e0) e0 = 1 + u 0 := by
    rw [gpair_add_left, gpair_e0_right, gpair_e0_right]; simp [e0]; ring
  unfold boost
  rw [hg, div_self hs, one_smul]
  ext i; simp [e0]; ring

/-- The pure boost preserves the carrier pairing. -/
theorem boost_preserves (u : Fin 4 → ℝ) (hu : gpair u u = 1) (h0 : 0 < u 0)
    (x y : Fin 4 → ℝ) : gpair (boost u x) (boost u y) = gpair x y := by
  have hs : (1 + u 0) ≠ 0 := by linarith
  have e00 : e0 0 = 1 := by simp [e0]
  unfold boost
  simp only [gpair_add_left, gpair_add_right, gpair_sub_left, gpair_sub_right,
    gpair_smul_left, gpair_smul_right, gpair_e0_left, gpair_e0_right, hu, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e00]
  field_simp
  rw [gpair_comm x u]
  ring

theorem boost_add (u x y : Fin 4 → ℝ) : boost u (x + y) = boost u x + boost u y := by
  unfold boost
  rw [gpair_add_right, add_div, add_smul]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem boost_smul (u : Fin 4 → ℝ) (r : ℝ) (x : Fin 4 → ℝ) :
    boost u (r • x) = r • boost u x := by
  unfold boost
  rw [gpair_smul_right]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The pure boost as a linear map. -/
noncomputable def boostL (u : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := boost u
  map_add' := boost_add u
  map_smul' := boost_smul u


/-- Columns of the rank-two part of the boost: `u + e₀` and `u`. -/
noncomputable def boostU (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then u i + e0 i else u i

/-- Rows of the rank-two part of the boost: `-G(u+e₀, ·)/(1+u₀)` and `2 e₀^♭`. -/
noncomputable def boostV (u : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i k =>
    if i = 0 then -(((if k = 0 then (1 : ℝ) else -1) * (u k + e0 k)) / (1 + u 0))
    else 2 * e0 k

theorem boost_matrix (u : Fin 4 → ℝ) :
    LinearMap.toMatrix' (boostL u) = 1 + boostU u * boostV u := by
  ext i k
  simp only [LinearMap.toMatrix'_apply, boostL, LinearMap.coe_mk, AddHom.coe_mk, boost,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, boostU, boostV, Matrix.of_apply,
    Matrix.one_apply, gpair, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  fin_cases i <;> fin_cases k <;> simp [e0] <;> ring

/-- The pure boost has determinant one. -/
theorem boost_det (u : Fin 4 → ℝ) (hu : gpair u u = 1) (h0 : 0 < u 0) :
    LinearMap.det (boostL u) = 1 := by
  have hs : (1 + u 0) ≠ 0 := by linarith
  rw [← LinearMap.det_toMatrix', boost_matrix, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, boostU, boostV,
    Matrix.of_apply, Matrix.one_apply]
  simp [e0]
  simp only [gpair] at hu
  field_simp
  linear_combination hu

/-- The carrier pairing is nondegenerate. -/
theorem gpair_nondegenerate (x : Fin 4 → ℝ) (h : ∀ y, gpair x y = 0) : x = 0 := by
  have h0 := h (fun i => if i = 0 then 1 else 0)
  have h1 := h (fun i => if i = 1 then 1 else 0)
  have h2 := h (fun i => if i = 2 then 1 else 0)
  have h3 := h (fun i => if i = 3 then 1 else 0)
  simp [gpair] at h0 h1 h2 h3
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-- A map preserving the pairing is injective. -/
theorem injective_of_preserves (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hL : ∀ x y, gpair (L x) (L y) = gpair x y) : Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply gpair_nondegenerate
  intro y
  rw [← hL, hx]; simp [gpair]

/-- Boost–rotation decomposition: an orthochronous Lorentz map is a pure boost after a map
that fixes `e₀`, keeps the spatial hyperplane and preserves its metric. -/
theorem lorentz_decomposition (Λ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hΛ : ∀ x y, gpair (Λ x) (Λ y) = gpair x y) (h0 : 0 < Λ e0 0) :
    ∃ M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ),
      Λ = boostL (Λ e0) ∘ₗ M ∧ M e0 = e0 ∧ (∀ x y, gpair (M x) (M y) = gpair x y) ∧
      ∀ x, x 0 = 0 → (M x) 0 = 0 ∧ gpair (M x) (M x) = gpair x x := by
  set u := Λ e0 with hudef
  have hu : gpair u u = 1 := by rw [hudef, hΛ]; simp [gpair, e0]
  have hB : ∀ x y, gpair (boostL u x) (boostL u y) = gpair x y :=
    boost_preserves u hu h0
  let E := LinearEquiv.ofInjectiveEndo (boostL u) (injective_of_preserves _ hB)
  have hE : ∀ a b, gpair (E.symm a) (E.symm b) = gpair a b := by
    intro a b
    have h := hB (E.symm a) (E.symm b)
    rw [show boostL u (E.symm a) = a from E.apply_symm_apply a,
      show boostL u (E.symm b) = b from E.apply_symm_apply b] at h
    exact h.symm
  have hMe : E.symm (Λ e0) = e0 := by
    rw [LinearEquiv.symm_apply_eq]
    exact (boost_e0 u h0).symm
  have hM : ∀ x y, gpair (E.symm (Λ x)) (E.symm (Λ y)) = gpair x y := by
    intro x y; rw [hE, hΛ]
  refine ⟨E.symm.toLinearMap ∘ₗ Λ, ?_, hMe, hM, ?_⟩
  · refine LinearMap.ext fun x => ?_
    exact (E.apply_symm_apply (Λ x)).symm
  · intro x hx
    refine ⟨?_, hM x x⟩
    change (E.symm (Λ x)) 0 = 0
    rw [← gpair_e0_left (E.symm (Λ x)), ← hMe, hM, gpair_e0_left, hx]

/-- Proper case: if `det Λ = 1`, the spatial factor `M` has determinant one, so the
decomposition is a pure boost after a spatial rotation. -/
theorem lorentz_decomposition_proper (Λ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hΛ : ∀ x y, gpair (Λ x) (Λ y) = gpair x y) (h0 : 0 < Λ e0 0)
    (hdet : LinearMap.det Λ = 1) :
    ∃ M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ),
      Λ = boostL (Λ e0) ∘ₗ M ∧ M e0 = e0 ∧ LinearMap.det M = 1 ∧
      (∀ x y, gpair (M x) (M y) = gpair x y) ∧
      ∀ x, x 0 = 0 → (M x) 0 = 0 ∧ gpair (M x) (M x) = gpair x x := by
  obtain ⟨M, hΛM, hMe, hM, hsp⟩ := lorentz_decomposition Λ hΛ h0
  have hu : gpair (Λ e0) (Λ e0) = 1 := by rw [hΛ]; simp [gpair, e0]
  refine ⟨M, hΛM, hMe, ?_, hM, hsp⟩
  have h := congrArg LinearMap.det hΛM
  rw [LinearMap.det_comp, boost_det _ hu h0, one_mul, hdet] at h
  exact h.symm

end QEG.Foundations
