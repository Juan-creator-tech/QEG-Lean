module

public import Mathlib

/-!
# Paper V, Section 14: gap–vacuum closure and parity selection

* Thm. 14.1 (trace–phase conditional expectation): `haar_character`.
* Prop. 14.2 (gap–vacuum cell identity): `gap_vacuum`.
* Prop. 14.3 (cosmological vacuum channel): `vacuum_channel`, `rotation_invariant_trace`.
* Prop. 14.4 (packing coordinate): `packing_coordinate`.
* Thm. 14.5 and Cor. 14.6 (parity protection): `nonzero_character_odd`, with
  `parity_selection` of `PaperV.DarkSector`.
-/

@[expose] public section

open Real Complex intervalIntegral Matrix

namespace QEG.PaperV

/-! ## Thm. 14.1: microscopic trace–phase conditional expectation -/

/-- **The Haar average kills every nonzero phase character.** -/
theorem haar_character (n : ℤ) :
    (1 / (2 * π) : ℂ) * ∫ θ in (0 : ℝ)..2 * π, Complex.exp (n * θ * Complex.I) =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
    field_simp
  · have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    have h := integral_exp_mul_complex (a := 0) (b := 2 * π) hc
    have e : (fun θ : ℝ => Complex.exp (n * θ * Complex.I)) =
        fun θ : ℝ => Complex.exp ((n : ℂ) * Complex.I * θ) := by
      funext θ; ring_nf
    rw [e, h]
    have h2 : Complex.exp ((n : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show (n : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) = (n : ℂ) * (2 * π * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    push_cast at h2
    simp [h2]

/-- **The vacuum cell** receives the mean per unit phase: the Haar average of a phase-resolved
energy of one-orbit integral `E_*` is `E_*/(2π)`, so `E_* = 2π ρ_vac V_ref` (Prop. 14.2). -/
theorem gap_vacuum (ε : ℝ → ℝ) (E V : ℝ) (hE : ∫ θ in (0 : ℝ)..2 * π, ε θ = E) (hV : V ≠ 0) :
    let ρ := (1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, ε θ) / V
    ρ * V = E / (2 * π) ∧ E = 2 * π * ρ * V := by
  intro ρ
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [ρ, hE]
  constructor <;> field_simp

/-! ## Prop. 14.3: the cosmological vacuum channel -/

/-- **Coefficient.** Matching `-(ρ_vac/c)` to the volume term `2 ζ Λ` with
`ζ = c³/(16π G)` gives `Λ = 8π G ρ_vac/c⁴`. -/
theorem vacuum_channel (G c ρ Λ : ℝ) (hG : G ≠ 0) (hc : c ≠ 0)
    (h : 2 * (c ^ 3 / (16 * π * G)) * Λ = ρ / c) : Λ = 8 * π * G / c ^ 4 * ρ := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp at h
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 hc)]
  linarith

/-- The quarter turns about the third and the first axis. -/
def rotZ : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
def rotX : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]

/-- **Only the trace channel is rotation invariant.** A symmetric stress invariant under the
quarter turns about two axes is a multiple of `δ_{ij}`. -/
theorem rotation_invariant_trace (S : Matrix (Fin 3) (Fin 3) ℝ) (hs : Sᵀ = S)
    (hz : rotZ * S * rotZᵀ = S) (hx : rotX * S * rotXᵀ = S) : S = S 0 0 • 1 := by
  have z00 := congrFun (congrFun hz 0) 0
  have z01 := congrFun (congrFun hz 0) 1
  have z02 := congrFun (congrFun hz 0) 2
  have z10 := congrFun (congrFun hz 1) 0
  have z11 := congrFun (congrFun hz 1) 1
  have z12 := congrFun (congrFun hz 1) 2
  have z20 := congrFun (congrFun hz 2) 0
  have z21 := congrFun (congrFun hz 2) 1
  have z22 := congrFun (congrFun hz 2) 2
  have x00 := congrFun (congrFun hx 0) 0
  have x01 := congrFun (congrFun hx 0) 1
  have x02 := congrFun (congrFun hx 0) 2
  have x10 := congrFun (congrFun hx 1) 0
  have x11 := congrFun (congrFun hx 1) 1
  have x12 := congrFun (congrFun hx 1) 2
  have x20 := congrFun (congrFun hx 2) 0
  have x21 := congrFun (congrFun hx 2) 1
  have x22 := congrFun (congrFun hx 2) 2
  have s01 := congrFun (congrFun hs 0) 1
  have s02 := congrFun (congrFun hs 0) 2
  have s12 := congrFun (congrFun hs 1) 2
  simp [rotZ, rotX, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.vecMul,
    dotProduct] at z00 z01 z02 z10 z11 z12 z20 z21 z22 x00 x01 x02 x10 x11 x12 x20 x21 x22 s01 s02 s12
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> linarith

/-! ## Prop. 14.4: vacuum-density and packing coordinates -/

/-- **The packing coordinate.** With `ρ = E_*/(2π L³)`, `E_* = L/c` and
`ħ = L²/(c⁴ S (1 - 7α²))`: `1/(2π c⁵ ħ ρ) = S (1 - 7α²)`. -/
theorem packing_coordinate (L c S' : ℝ) (hL : L ≠ 0) (hc : c ≠ 0) (hS : S' ≠ 0) :
    let ρ := (L / c) / (2 * π * L ^ 3)
    let ħ := L ^ 2 / (c ^ 4 * S')
    1 / (2 * π * c ^ 5 * ħ * ρ) = S' := by
  intro ρ ħ
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [ρ, ħ]
  field_simp

/-! ## Thm. 14.5: exact parity protection of the first fast gap -/

/-- **Every nonzero character is odd under some cell exchange.** -/
theorem nonzero_character_odd (s : Fin 3 → ZMod 2) (hs : s ≠ 0) : ∃ j, s j = 1 := by
  revert s
  decide

end QEG.PaperV
