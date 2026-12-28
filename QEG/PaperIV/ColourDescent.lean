module

public import Mathlib

/-!
# Paper IV, Theorem 11.5: surjectivity of the compact return and cotangent descent

* `sym_unitary_parts`: a symmetric unitary `W = A + iB` has real symmetric commuting parts `A`, `B`.
* `half_phase_inverse`: if `W = O diag(e^{iθ}) Oᵀ` with `O` orthogonal, then
  `E = O diag(e^{−iθ/2}) Oᵀ` satisfies `E W E = 1`.
* `real_of_orthogonal_unitary`: `RᵀR = 1` and `R†R = 1` force `R` real.
* `horizontal_eq_range`, `dual_injective`: for a surjective linear map `L`, the covectors
  annihilating `ker L` are exactly the image of `L*`, and `L*` is injective (cotangent descent,
  Supplemental Prop S7.4).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.ColourDescent

/-- A symmetric unitary matrix has commuting real symmetric parts. -/
theorem sym_unitary_parts (W : Matrix (Fin 3) (Fin 3) ℂ) (hs : Wᵀ = W) (hu : W * star W = 1) :
    (W.map Complex.re)ᵀ = W.map Complex.re ∧ (W.map Complex.im)ᵀ = W.map Complex.im ∧
      W.map Complex.re * W.map Complex.im = W.map Complex.im * W.map Complex.re := by
  have hsym : ∀ i j, W i j = W j i := fun i j => by
    have := congrFun₂ hs j i; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · ext i j; simp [hsym i j]
  · ext i j; simp [hsym i j]
  · -- imaginary part of `W W* = 1` gives `BA − AB = 0`
    ext i j
    have h := congrFun₂ hu i j
    have hi := congrArg Complex.im h
    simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_im, Matrix.one_apply] at hi
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply]
    rw [hsym j 0, hsym j 1, hsym j 2] at hi
    split_ifs at hi <;> simp at hi <;> linarith

/-- The half-phase inverse: `E W E = 1` for `W = O D Oᵀ`, `E = O D' Oᵀ`, `D'² D = 1` diagonally. -/
theorem half_phase_inverse (O : Matrix (Fin 3) (Fin 3) ℂ) (hO : Oᵀ * O = 1) (d e : Fin 3 → ℂ)
    (hde : ∀ j, e j * d j * e j = 1) :
    (O * diagonal e * Oᵀ) * (O * diagonal d * Oᵀ) * (O * diagonal e * Oᵀ) = 1 := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hdiag : diagonal e * diagonal d * diagonal e = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; exact hde j
  calc (O * diagonal e * Oᵀ) * (O * diagonal d * Oᵀ) * (O * diagonal e * Oᵀ)
      = O * diagonal e * (Oᵀ * O) * diagonal d * (Oᵀ * O) * diagonal e * Oᵀ := by noncomm_ring
    _ = O * (diagonal e * diagonal d * diagonal e) * Oᵀ := by rw [hO]; noncomm_ring
    _ = 1 := by rw [hdiag, Matrix.mul_one, hO']

/-- Half phases: `e^{−iθ/2} e^{iθ} e^{−iθ/2} = 1`. -/
theorem half_phase (θ : ℝ) :
    Complex.exp (-(θ / 2) * Complex.I) * Complex.exp (θ * Complex.I) *
      Complex.exp (-(θ / 2) * Complex.I) = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf; simp

/-- A matrix with `RᵀR = 1` and `R†R = 1` is real. -/
theorem real_of_orthogonal_unitary (R : Matrix (Fin 3) (Fin 3) ℂ) (h1 : Rᵀ * R = 1)
    (h2 : star R * R = 1) : ∀ i j, (R i j).im = 0 := by
  have hinv : IsUnit R := by
    have : IsUnit (Rᵀ * R) := by rw [h1]; exact isUnit_one
    exact isUnit_of_mul_isUnit_right this
  have heq : Rᵀ = star R := by
    have hR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hinv)
    calc Rᵀ = Rᵀ * (R * R⁻¹) := by rw [hR, Matrix.mul_one]
      _ = (Rᵀ * R) * R⁻¹ := by rw [Matrix.mul_assoc]
      _ = (star R * R) * R⁻¹ := by rw [h1, h2]
      _ = star R * (R * R⁻¹) := by rw [Matrix.mul_assoc]
      _ = star R := by rw [hR, Matrix.mul_one]
  intro i j
  have := congrFun₂ heq j i
  simp [Matrix.star_apply] at this
  have h := congrArg Complex.im this
  simp at h; linarith

/-- Cotangent descent: for a surjective linear map, the covectors vanishing on its kernel are
exactly the pullbacks `L*β`. -/
theorem horizontal_eq_range {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (L : V →ₗ[K] W) :
    LinearMap.range L.dualMap = L.ker.dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker L

/-- The pullback is injective for a surjective map, so each horizontal covector has a unique
representation `L*β`. -/
theorem dual_injective {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (L : V →ₗ[K] W) (hL : Function.Surjective L) :
    Function.Injective L.dualMap :=
  LinearMap.dualMap_injective_of_surjective hL

/-- The tautological pairing pulls back: `⟨L*β, δ⟩ = ⟨β, Lδ⟩`. -/
theorem tautological {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (L : V →ₗ[K] W) (β : Module.Dual K W) (δ : V) :
    L.dualMap β δ = β (L δ) := rfl

/-- Assembly of the surjectivity proof: let `U` be unitary and `UᵀU = O diag(e^{iθ}) Oᵀ` with `O`
real orthogonal (the cited simultaneous diagonalization of the commuting real symmetric parts,
`sym_unitary_parts`). With `E = O diag(e^{−iθ/2}) Oᵀ` and `F = O diag(e^{iθ/2}) Oᵀ`, `R = UE` is real
orthogonal-unitary and `U = RF`. -/
theorem surjective_assembly (U O : Matrix (Fin 3) (Fin 3) ℂ) (θ : Fin 3 → ℝ)
    (hU : star U * U = 1) (hO : Oᵀ * O = 1) (hOr : ∀ i j, (O i j).im = 0)
    (hW : Uᵀ * U = O * diagonal (fun j => Complex.exp (θ j * Complex.I)) * Oᵀ) :
    let E := O * diagonal (fun j => Complex.exp (-(θ j / 2) * Complex.I)) * Oᵀ
    let F := O * diagonal (fun j => Complex.exp ((θ j / 2) * Complex.I)) * Oᵀ
    (U * E)ᵀ * (U * E) = 1 ∧ star (U * E) * (U * E) = 1 ∧ (∀ i j, ((U * E) i j).im = 0) ∧
      U = (U * E) * F := by
  intro E F
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hET : Eᵀ = E := by
    simp only [E, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hstarO : star O = Oᵀ := by
    ext i j; simp only [Matrix.star_apply, transpose_apply]
    apply Complex.ext <;> simp [hOr j i]
  have hstarOT : star Oᵀ = O := by
    ext i j; simp only [Matrix.star_apply, transpose_apply]
    apply Complex.ext <;> simp [hOr i j]
  have hstarE : star E * E = 1 := by
    have hsE : star E = O * star (diagonal fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I)) * Oᵀ := by
      simp only [E, star_mul, hstarO, hstarOT, Matrix.mul_assoc]
    rw [hsE]
    calc O * star (diagonal fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I)) * Oᵀ *
          (O * diagonal (fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I)) * Oᵀ)
        = O * (star (diagonal fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I)) * (Oᵀ * O) *
          diagonal (fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I))) * Oᵀ := by noncomm_ring
      _ = 1 := by
        rw [hO, Matrix.mul_one, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
        have : (fun j => (star fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I)) j *
            Complex.exp (-(↑(θ j) / 2) * Complex.I)) = fun _ => 1 := by
          funext j
          simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          simp [Complex.conj_ofReal]
          have : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
          rw [this]; ring_nf; simp
        rw [this, diagonal_one, Matrix.mul_one, hO']
  have hEWE : E * (Uᵀ * U) * E = 1 := by
    rw [hW]; exact half_phase_inverse O hO _ _ (fun j => by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf; simp)
  have hEF : E * F = 1 := by
    simp only [E, F]
    calc O * diagonal (fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I)) * Oᵀ *
          (O * diagonal (fun j => Complex.exp (↑(θ j) / 2 * Complex.I)) * Oᵀ)
        = O * (diagonal (fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I)) * (Oᵀ * O) *
          diagonal (fun j => Complex.exp (↑(θ j) / 2 * Complex.I))) * Oᵀ := by noncomm_ring
      _ = 1 := by
        rw [hO, Matrix.mul_one, diagonal_mul_diagonal]
        have : (fun j => Complex.exp (-(↑(θ j) / 2) * Complex.I) * Complex.exp (↑(θ j) / 2 * Complex.I))
            = fun _ => 1 := by
          funext j; rw [← Complex.exp_add]; ring_nf; simp
        rw [this, diagonal_one, Matrix.mul_one, hO']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_mul, hET]
    calc E * Uᵀ * (U * E) = E * (Uᵀ * U) * E := by noncomm_ring
      _ = 1 := hEWE
  · rw [star_mul]
    calc star E * star U * (U * E) = star E * (star U * U) * E := by noncomm_ring
      _ = 1 := by rw [hU, Matrix.mul_one, hstarE]
  · apply real_of_orthogonal_unitary
    · rw [transpose_mul, hET]
      calc E * Uᵀ * (U * E) = E * (Uᵀ * U) * E := by noncomm_ring
        _ = 1 := hEWE
    · rw [star_mul]
      calc star E * star U * (U * E) = star E * (star U * U) * E := by noncomm_ring
        _ = 1 := by rw [hU, Matrix.mul_one, hstarE]
  · rw [Matrix.mul_assoc, hEF, Matrix.mul_one]

/-- The phases can be chosen with `Σθ = 0`: if `e^{iΣθ} = 1`, shifting `θ₀` by a multiple of `2π`
keeps every `e^{iθⱼ}` and gives `Σθ' = 0`. -/
theorem theta_shift (θ : Fin 3 → ℝ) (h : Complex.exp ((∑ j, θ j : ℝ) * Complex.I) = 1) :
    ∃ θ' : Fin 3 → ℝ, (∀ j, Complex.exp (θ' j * Complex.I) = Complex.exp (θ j * Complex.I)) ∧
      ∑ j, θ' j = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hsum : (∑ j, θ j : ℝ) = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn; simp at this
    have h2 := congrArg Complex.re hn; simp at h2
    nlinarith [Real.pi_pos, this]
  refine ⟨Function.update θ 0 (θ 0 - n * (2 * Real.pi)), fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]
      rw [show ((θ 0 - n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        θ 0 * Complex.I + (-n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · simp [Function.update_of_ne hj]
  · rw [Fin.sum_univ_three] at hsum ⊢
    simp [Function.update]; linarith

/-- `det E = e^{−iΣθ/2}`, hence `1` when `Σθ = 0`, for `E = O diag(e^{−iθ/2}) Oᵀ` with `OᵀO = 1`. -/
theorem det_half (O : Matrix (Fin 3) (Fin 3) ℂ) (hO : Oᵀ * O = 1) (θ : Fin 3 → ℝ)
    (hθ : ∑ j, θ j = 0) :
    (O * diagonal (fun j => Complex.exp (-(θ j / 2) * Complex.I)) * Oᵀ).det = 1 := by
  have hdet : O.det * O.det = 1 := by
    have := congrArg Matrix.det hO; rwa [det_mul, det_transpose, det_one] at this
  rw [det_mul, det_mul, det_transpose, det_diagonal]
  have : ∏ j, Complex.exp (-(θ j / 2 : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_sum, Fin.sum_univ_three]
    have h3 : θ 0 + θ 1 + θ 2 = 0 := by rw [Fin.sum_univ_three] at hθ; exact hθ
    have : (-(↑(θ 0) / 2) * Complex.I + -(↑(θ 1) / 2) * Complex.I + -(↑(θ 2) / 2) * Complex.I) =
        -(((θ 0 + θ 1 + θ 2 : ℝ) : ℂ) / 2) * Complex.I := by push_cast; ring
    rw [this, h3]; simp
  push_cast at this ⊢
  rw [this, mul_one, mul_comm]; linear_combination hdet

end QEG.PaperIV.ColourDescent
