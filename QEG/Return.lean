module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Section 7: Lorentzian cone and the return in three dimensions

* `lorentzian_split`: if the transverse part of the characteristic gives a real
  frequency in every direction, `c(ξ) = -a ω_ξ²` with `ω_ξ > 0`, then `c / a` is
  negative definite: the history direction and its transversal have opposite
  signs, which is the Lorentzian inertia `(1, D-1)` up to an overall sign.
* Theorem 7.3, case `D = 4`: on the transverse-traceless block
  `W = Sym²₀(ℝ²)` the quarter-turn `I₊ h = J h` (with `J` the rotation by `π/2`)
  maps `W` to itself, squares to `-1`, commutes with every transverse rotation,
  is skew for the positive comparison `tr(h h')`, and is conjugated to `-I₊` by a
  reflection. A transverse rotation by `φ` acts on `W` as a rotation by `2φ`.
-/

namespace QEG.Return

/-! ## Lorentzian signature -/

/-- **Lorentzian signature.** With `a ≠ 0` the coefficient of the history
direction, and every nonzero transverse covector having a positive real
frequency, `c(ξ) = -a ω²`, the transverse form has the sign opposite to `a`. -/
theorem lorentzian_split {T : Type*} (a : ℝ) (ha : a ≠ 0) (c : T → ℝ)
    (hfreq : ∀ ξ, ∃ ω : ℝ, 0 < ω ∧ c ξ = -a * ω ^ 2) (ξ : T) :
    a * c ξ < 0 := by
  obtain ⟨ω, hω, hc⟩ := hfreq ξ
  rw [hc]
  have h1 : 0 < a ^ 2 := by positivity
  have h2 : 0 < ω ^ 2 := by positivity
  nlinarith [mul_pos h1 h2]

/-! ## The quarter-turn of the transverse-traceless block in `D = 4` -/

open Matrix

/-- The rotation by `π/2` in the transverse plane. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- A transverse rotation, `c = cos φ`, `s = sin φ`. -/
def rot (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]

/-- The reflection `diag(1, -1)`. -/
def refl : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- A transverse-traceless tensor `a E₊ + b E×` (up to the normalization `1/√2`). -/
def tt (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, -a]

/-- The polarization quarter-turn. -/
def Iplus (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := J * h

/-- `I₊ E₊ = E×` and `I₊ E× = -E₊`: on `W` the quarter-turn is `(a, b) ↦ (-b, a)`. -/
theorem Iplus_tt (a b : ℝ) : Iplus (tt a b) = tt (-b) a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Iplus, J, tt]

/-- `I₊² = -1` on `W`. -/
theorem Iplus_sq (a b : ℝ) : Iplus (Iplus (tt a b)) = -tt a b := by
  rw [Iplus_tt, Iplus_tt]; ext i j; fin_cases i <;> fin_cases j <;> simp [tt]

/-- A transverse rotation by `φ` acts on `W` as a rotation by `2φ`:
`R (a E₊ + b E×) Rᵀ = (C a - S b) E₊ + (S a + C b) E×` with `C = c² - s²`,
`S = 2cs`. -/
theorem rot_tt (c s a b : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    rot c s * tt a b * (rot c s)ᵀ
      = tt ((c ^ 2 - s ^ 2) * a - 2 * c * s * b) (2 * c * s * a + (c ^ 2 - s ^ 2) * b) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rot, tt, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply] <;>
    nlinarith [hcs]

/-- **`I₊` commutes with every transverse rotation.** -/
theorem Iplus_comm_rot (c s a b : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Iplus (rot c s * tt a b * (rot c s)ᵀ) = rot c s * Iplus (tt a b) * (rot c s)ᵀ := by
  rw [rot_tt c s a b hcs, Iplus_tt, Iplus_tt, rot_tt c s (-b) a hcs]
  congr 1 <;> ring

/-- **`I₊` is skew for the positive comparison** `⟨h, h'⟩ = tr(h h')`. -/
theorem Iplus_skew (a b : ℝ) : trace (tt a b * Iplus (tt a b)) = 0 := by
  rw [Iplus_tt]; simp [tt, trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The positive comparison on `W` is `2(a² + b²)`. -/
theorem comparison_pos (a b : ℝ) : trace (tt a b * tt a b) = 2 * (a ^ 2 + b ^ 2) := by
  simp [tt, trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **Reversal.** The reflection conjugates `I₊` to `-I₊`. -/
theorem refl_conj_Iplus (a b : ℝ) :
    refl * Iplus (tt a b) * reflᵀ = -Iplus (refl * tt a b * reflᵀ) := by
  have hT : reflᵀ = refl := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [refl, transpose_apply]
  rw [hT]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [refl, Iplus, J, tt, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The compact polarization phase.** `R_pol(s) = cos(ωs) + sin(ωs) I₊` preserves
the comparison on `W`: it is a rotation of the polarization plane. -/
theorem pol_phase_preserves (θ a b : ℝ) :
    let h' := Real.cos θ • tt a b + Real.sin θ • Iplus (tt a b)
    trace (h' * h') = trace (tt a b * tt a b) := by
  intro h'
  have e : h' = tt (Real.cos θ * a - Real.sin θ * b) (Real.cos θ * b + Real.sin θ * a) := by
    simp only [h', Iplus_tt]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [tt] <;> ring
  rw [e, comparison_pos, comparison_pos]
  have := Real.cos_sq_add_sin_sq θ
  nlinarith [this]

end QEG.Return

namespace QEG.Return

open Matrix

/-! ## Lemma 7.1: persistent primitive return -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lemma 7.1.** Write the generator of the return as `B = b + B₀` with `B₀`
in the commutant of the stabilizer, `B₀² = -ω²` (an element of a real division
algebra: `ℝ`, `ℂ` or `ℍ`), and `B₀` skew for the recorded inertia `M`. If the
return preserves the inertia (`Bᵀ M + M B = 0`) and `M ≠ 0`, the dilation part
vanishes, `b = 0`. If moreover every returned history solves `M ü + K u = 0`
(`M B² + K = 0`), then `K = ω² M`. -/
theorem persistent_return (M K B₀ : Matrix n n ℝ) (b ω : ℝ) (hM : M ≠ 0)
    (hsq : B₀ * B₀ = -(ω ^ 2) • (1 : Matrix n n ℝ))
    (hskew0 : B₀ᵀ * M + M * B₀ = 0)
    (hpres : (b • (1 : Matrix n n ℝ) + B₀)ᵀ * M + M * (b • (1 : Matrix n n ℝ) + B₀) = 0)
    (hosc : M * ((b • (1 : Matrix n n ℝ) + B₀) * (b • (1 : Matrix n n ℝ) + B₀)) + K = 0) :
    b = 0 ∧ K = ω ^ 2 • M := by
  have h2b : (2 * b) • M = 0 := by
    have e : (b • (1 : Matrix n n ℝ) + B₀)ᵀ * M + M * (b • (1 : Matrix n n ℝ) + B₀)
        = (2 * b) • M + (B₀ᵀ * M + M * B₀) := by
      simp only [transpose_add, transpose_smul, transpose_one, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      rw [two_mul, add_smul]; abel
    rw [← hpres, e, hskew0, add_zero]
  have hb : b = 0 := by
    rcases smul_eq_zero.mp h2b with h | h
    · linarith
    · exact absurd h hM
  refine ⟨hb, ?_⟩
  subst hb
  simp only [zero_smul, zero_add] at hosc
  rw [hsq] at hosc
  have : K = -(M * (-(ω ^ 2) • (1 : Matrix n n ℝ))) := eq_neg_of_add_eq_zero_right hosc
  rw [this]; simp

/-! ## Proposition 7.2: the dimension of the transverse-traceless block -/

/-- `dim Sym²₀(ℝ^{D-2}) = (D-2)(D-1)/2 - 1 = D(D-3)/2`, written without division. -/
theorem tt_dim_identity (D : ℤ) : (D - 2) * (D - 1) - 2 = D * (D - 3) := by ring

/-- **The return block has dimension two exactly in `D = 4`**, among `D ≥ 3`:
`D(D-3)/2 = 2 ⇔ D = 4`. -/
theorem tt_dim_two_iff (D : ℤ) (hD : 3 ≤ D) : D * (D - 3) = 4 ↔ D = 4 := by
  constructor
  · intro h
    have h1 : (D - 4) * (D + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith
  · rintro rfl; norm_num

end QEG.Return
