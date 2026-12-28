module

public import Mathlib

/-!
# Quantum gravity, tanda 9: consequences derived rather than quoted

* `rotation_invariant_scalar`: a rank-two tensor invariant under every rotation is a multiple
  of the identity. Only the scalar trace channel can carry a stress proportional to the metric,
  which is why the vacuum density alone feeds the cosmological coefficient.
* `vacuum_channel`: matching the volume density of the vacuum channel with the volume term of
  the minimal closure gives `Λ = 8πGρ/c⁴`.
* `fp_symbol_tt`, `tensor_null_iff`, `tensor_speed`: the Fierz–Pauli symbol acts on a transverse
  traceless polarization as `k²`, so the tensor pole sits on the null cone and the tensor speed is
  `c`.
* `restrict_bilinear`: the restriction of a bilinear form along a linear inclusion is the
  pullback form (the algebraic content of `Ω_grav = ι* Ω_carrier`).
-/

@[expose] public section

namespace QEG.N.Gravity.Consequences

open Matrix

/-! ## The trace channel -/

/-- Rotation by `π` about the first axis. -/
def rx : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
/-- Rotation by `π` about the second axis. -/
def ry : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
/-- The cyclic rotation `e₁ → e₂ → e₃ → e₁`. -/
def rc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

theorem rx_mem : rx ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rx, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [rx, Matrix.det_fin_three]

theorem ry_mem : ry ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ry, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [ry, Matrix.det_fin_three]

theorem rc_mem : rc ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rc, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [rc, Matrix.det_fin_three]

/-- **Only the trace channel is rotation invariant.** A rank-two tensor invariant under every
rotation is a multiple of the identity. -/
theorem rotation_invariant_scalar (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R * M * Rᵀ = M) :
    M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h1 := hM rx rx_mem
  have h2 := hM ry ry_mem
  have h3 := hM rc rc_mem
  have E : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ), R * M * Rᵀ = M → ∀ i j,
      ∑ a, ∑ b, R i a * M a b * R j b = M i j := by
    intro R h i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at this
    rw [← this, Finset.sum_comm]
  have rx01 := E rx h1 0 1
  simp [Fin.sum_univ_three, rx] at rx01
  have rx02 := E rx h1 0 2
  simp [Fin.sum_univ_three, rx] at rx02
  have rx10 := E rx h1 1 0
  simp [Fin.sum_univ_three, rx] at rx10
  have rx20 := E rx h1 2 0
  simp [Fin.sum_univ_three, rx] at rx20
  have ry01 := E ry h2 0 1
  simp [Fin.sum_univ_three, ry] at ry01
  have ry10 := E ry h2 1 0
  simp [Fin.sum_univ_three, ry] at ry10
  have ry12 := E ry h2 1 2
  simp [Fin.sum_univ_three, ry] at ry12
  have ry21 := E ry h2 2 1
  simp [Fin.sum_univ_three, ry] at ry21
  have rc00 := E rc h3 0 0
  simp [Fin.sum_univ_three, rc] at rc00
  have rc11 := E rc h3 1 1
  simp [Fin.sum_univ_three, rc] at rc11
  have rc22 := E rc h3 2 2
  simp [Fin.sum_univ_three, rc] at rc22
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    linarith [rx01, rx02, rx10, rx20, ry01, ry10, ry12, ry21, rc00, rc11, rc22]

/-! ## The vacuum channel -/

/-- **The cosmological coefficient is the vacuum channel.** The primitive closure has volume
coefficient `-2ζΛ`; the vacuum channel of density `ρ` contributes `-ρ/c` per unit of
`c dt d³x`. Equality of the two volume terms is equivalent to `Λ = 8πGρ/c⁴` when `ζ` is the
tensor stiffness `c³/(16πG)`. -/
theorem vacuum_channel (G c ρ Λ : ℝ) (hG : 0 < G) (hc : 0 < c) :
    (c ^ 3 / (16 * Real.pi * G)) * (-2 * Λ) = -ρ / c ↔ Λ = 8 * Real.pi * G * ρ / c ^ 4 := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    subst h
    field_simp
    ring

/-! ## The tensor pole and the tensor speed -/

/-- The Minkowski metric, signature `(-,+,+,+)`. -/
def eta (μ : Fin 4) : ℝ := if μ.val = 0 then -1 else 1

/-- `k² = η^{μν} k_μ k_ν`. -/
def ksq (k : Fin 4 → ℝ) : ℝ := ∑ μ, eta μ * k μ ^ 2

/-- The Fierz–Pauli symbol at momentum `k` acting on a polarization `ε`. -/
def fpSymbol (k : Fin 4 → ℝ) (ε : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ksq k * ε μ ν
    - k μ * (∑ α, eta α * k α * ε α ν) - k ν * (∑ α, eta α * k α * ε μ α)
    + k μ * k ν * (∑ α, eta α * ε α α)
    + (if μ = ν then eta μ else 0) *
        ((∑ α, ∑ β, eta α * eta β * k α * k β * ε α β) - ksq k * ∑ α, eta α * ε α α)

/-- **The Fierz–Pauli symbol on the transverse traceless block is `k²`.** -/
theorem fp_symbol_tt (k : Fin 4 → ℝ) (ε : Fin 4 → Fin 4 → ℝ)
    (htr : ∀ ν, ∑ α, eta α * k α * ε α ν = 0) (htr' : ∀ μ, ∑ α, eta α * k α * ε μ α = 0)
    (htl : ∑ α, eta α * ε α α = 0) (μ ν : Fin 4) :
    fpSymbol k ε μ ν = ksq k * ε μ ν := by
  have hkk : ∑ α, ∑ β, eta α * eta β * k α * k β * ε α β = 0 := by
    have : ∀ α, ∑ β, eta α * eta β * k α * k β * ε α β
        = eta α * k α * ∑ β, eta β * k β * ε α β := by
      intro α; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
    simp [this, htr']
  simp [fpSymbol, htr, htr', htl, hkk]

/-- The tensor pole on a polarization `ε ≠ 0` lies on the null cone. -/
theorem tensor_pole_null (k : Fin 4 → ℝ) (ε : Fin 4 → Fin 4 → ℝ)
    (htr : ∀ ν, ∑ α, eta α * k α * ε α ν = 0) (htr' : ∀ μ, ∑ α, eta α * k α * ε μ α = 0)
    (htl : ∑ α, eta α * ε α α = 0) (hε : ε ≠ 0) (hpole : ∀ μ ν, fpSymbol k ε μ ν = 0) :
    ksq k = 0 := by
  by_contra h
  apply hε
  funext μ ν
  have := hpole μ ν
  rw [fp_symbol_tt k ε htr htr' htl] at this
  simpa [h] using this

/-- **The tensor speed is `c`.** With `k₀ = ω/c`, the null condition is `ω = c |k|`. -/
theorem tensor_speed (ω c : ℝ) (k : Fin 3 → ℝ) (hc : 0 < c) (hω : 0 ≤ ω) :
    ksq ![ω / c, k 0, k 1, k 2] = 0 ↔ ω = c * Real.sqrt (∑ i, k i ^ 2) := by
  simp only [ksq, eta, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  have hnn : 0 ≤ k 0 ^ 2 + (k 1 ^ 2 + k 2 ^ 2) := by positivity
  have hc0 : c ≠ 0 := hc.ne'
  constructor
  · intro h
    have hω2 : ω ^ 2 = c ^ 2 * (k 0 ^ 2 + (k 1 ^ 2 + k 2 ^ 2)) := by
      have : (ω / c) ^ 2 = k 0 ^ 2 + (k 1 ^ 2 + k 2 ^ 2) := by linarith
      rw [div_pow] at this; field_simp at this; linarith
    rw [← Real.sqrt_sq hω, hω2, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  · intro h
    have hω2 : ω ^ 2 = c ^ 2 * (k 0 ^ 2 + (k 1 ^ 2 + k 2 ^ 2)) := by
      rw [h, mul_pow, Real.sq_sqrt hnn]
    rw [div_pow, hω2]
    field_simp
    ring

/-! ## Restriction of the symplectic form -/

/-- **Restriction commutes with the form.** For a linear inclusion `ι`, the form restricted to
the image is the pullback form; antisymmetry is inherited. -/
theorem restrict_bilinear {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (Ω : LinearMap.BilinForm K V) (ι : W →ₗ[K] V)
    (hΩ : ∀ x y, Ω x y = -Ω y x) :
    (∀ u v, (Ω.compl₁₂ ι ι) u v = Ω (ι u) (ι v)) ∧
    (∀ u v, (Ω.compl₁₂ ι ι) u v = -(Ω.compl₁₂ ι ι) v u) :=
  ⟨fun _ _ => rfl, fun u v => hΩ (ι u) (ι v)⟩

/-! ## Newton's constant and the quantum-gravitational length read from the stiffness -/

/-- Newton's constant read in the SI chart from the tensor stiffness `ζ`. -/
noncomputable def newtonOf (ζ c : ℝ) : ℝ := c ^ 3 / (((16 : ℕ) : ℝ) * Real.pi * ζ)

/-- The quantum-gravitational area: the ratio of the action element to the tensor stiffness. -/
noncomputable def qgArea (ħ ζ : ℝ) : ℝ := ħ / (((16 : ℕ) : ℝ) * Real.pi * ζ)

/-- The stiffness is recovered from Newton's constant: `ζ = c³ / (16π G)`. -/
theorem stiffness_of_newton (ζ c : ℝ) (hζ : 0 < ζ) (hc : 0 < c) :
    c ^ 3 / (16 * Real.pi * newtonOf ζ c) = ζ := by
  unfold newtonOf
  push_cast
  have : (0 : ℝ) < Real.pi := Real.pi_pos
  field_simp

/-- **`ℓ_QG² = ħ G / c³` is a theorem**, with `G` read from the stiffness. -/
theorem qgArea_eq (ħ ζ c : ℝ) (hζ : 0 < ζ) (hc : 0 < c) :
    qgArea ħ ζ = ħ * newtonOf ζ c / c ^ 3 := by
  unfold qgArea newtonOf
  push_cast
  have : (0 : ℝ) < Real.pi := Real.pi_pos
  field_simp

/-- Invariance of the quantum-gravitational area under a change of the action unit. -/
theorem qgArea_unit_invariant (ħ ζ s : ℝ) (hs : 0 < s) : qgArea (s * ħ) (s * ζ) = qgArea ħ ζ := by
  unfold qgArea
  push_cast
  rcases eq_or_ne ζ 0 with h | h
  · simp [h]
  · field_simp

/-! ## Suppression of the generated terms by the gap -/

/-- **Resolvent suppression.** If the fast block changes from `D₀` to `D = D₀ + Δ`, the
generated term `B D⁻¹ C` changes by at most `‖B‖ ‖D⁻¹‖ ‖Δ‖ ‖D₀⁻¹‖ ‖C‖`. With `Δ = k² E`
and `‖D⁻¹‖, ‖D₀⁻¹‖ ≤ M⁻²` this is of relative order `(k/M)²`. -/
theorem schur_suppression {A : Type*} [NormedRing A] (B C : A) (D₀ D : Aˣ) (Δ : A)
    (hD : (D : A) = D₀ + Δ) :
    ‖B * (↑D⁻¹ : A) * C - B * (↑D₀⁻¹ : A) * C‖ ≤
      ‖B‖ * ‖(↑D⁻¹ : A)‖ * ‖Δ‖ * ‖(↑D₀⁻¹ : A)‖ * ‖C‖ := by
  have key : (↑D⁻¹ : A) - ↑D₀⁻¹ = -((↑D⁻¹ : A) * Δ * ↑D₀⁻¹) := by
    have e1 : (↑D⁻¹ : A) * (D : A) = 1 := D.inv_mul
    have e2 : (D₀ : A) * ↑D₀⁻¹ = 1 := D₀.mul_inv
    have : (↑D⁻¹ : A) * Δ * ↑D₀⁻¹ = ↑D₀⁻¹ - ↑D⁻¹ := by
      have hΔ : Δ = (D : A) - D₀ := by rw [hD]; abel
      rw [hΔ, mul_sub, sub_mul, e1, one_mul, mul_assoc, e2, mul_one]
    rw [this]; abel
  have : B * (↑D⁻¹ : A) * C - B * (↑D₀⁻¹ : A) * C = B * ((↑D⁻¹ : A) - ↑D₀⁻¹) * C := by
    noncomm_ring
  rw [this, key]
  calc ‖B * -((↑D⁻¹ : A) * Δ * ↑D₀⁻¹) * C‖
      ≤ ‖B‖ * ‖-((↑D⁻¹ : A) * Δ * ↑D₀⁻¹)‖ * ‖C‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = ‖B‖ * ‖(↑D⁻¹ : A) * Δ * ↑D₀⁻¹‖ * ‖C‖ := by rw [norm_neg]
    _ ≤ ‖B‖ * (‖(↑D⁻¹ : A)‖ * ‖Δ‖ * ‖(↑D₀⁻¹ : A)‖) * ‖C‖ := by
        gcongr
        exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = _ := by ring

/-- With the gap bounds `‖D⁻¹‖, ‖D₀⁻¹‖ ≤ M⁻²` and `‖Δ‖ ≤ k² e`, the change of the generated term
is bounded by `‖B‖ ‖C‖ e k² / M⁴`. -/
theorem gap_suppression {A : Type*} [NormedRing A] (B C : A) (D₀ D : Aˣ) (Δ : A)
    (hD : (D : A) = D₀ + Δ) (M k e : ℝ) (hM : 0 < M)
    (h1 : ‖(↑D⁻¹ : A)‖ ≤ 1 / M ^ 2) (h0 : ‖(↑D₀⁻¹ : A)‖ ≤ 1 / M ^ 2) (hΔ : ‖Δ‖ ≤ k ^ 2 * e) :
    ‖B * (↑D⁻¹ : A) * C - B * (↑D₀⁻¹ : A) * C‖ ≤ ‖B‖ * ‖C‖ * e * k ^ 2 / M ^ 4 := by
  refine (schur_suppression B C D₀ D Δ hD).trans ?_
  have hke : 0 ≤ k ^ 2 * e := (norm_nonneg _).trans hΔ
  calc ‖B‖ * ‖(↑D⁻¹ : A)‖ * ‖Δ‖ * ‖(↑D₀⁻¹ : A)‖ * ‖C‖
      ≤ ‖B‖ * (1 / M ^ 2) * (k ^ 2 * e) * (1 / M ^ 2) * ‖C‖ := by
        gcongr
    _ = ‖B‖ * ‖C‖ * e * k ^ 2 / M ^ 4 := by field_simp

end QEG.N.Gravity.Consequences
