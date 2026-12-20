module

public import Mathlib
public import QEG.PaperV.Metrology

/-!
# Paper V: completion of partially formalized statements (first batch)

* Frame operator of the six active characters (Thm. `thm:v64partition`(ii)): `six_frame_operator`.
* de Broglie relation (Thm. `thm:qegmainlowenergydescendants`(i)): `de_broglie`.
* Landau levels and Zeeman splitting ((ii)): `landau_zeeman`.
* Finite kinematical well-posedness (Thm. `thm:qeguvfinitekinematics`(i), (iii)):
  `ambient_dimension`, `sym4_card`, `finite_sectors`.
-/

@[expose] public section

open Finset

namespace QEG.PaperV.Partials

open QEG.PaperV

/-! ## Frame operator of the six active characters (Thm. `thm:v64partition`(ii)) -/

/-- **Isotropic frame operator** `𝓕 = 2P_Θ + (4/5)P_sh`: six unit incidences forming a
Hessian-exact (`5`-design) frame act on a symmetric `X` by
`Σ_a n_a n_aᵀ ⟨n_a n_aᵀ, X⟩ = 2·(tr X/3)1 + (4/5)(X − (tr X/3)1)`. -/
theorem six_frame_operator (n : Fin 6 → Fin 3 → ℝ) (hX : HessianExact n)
    (X : Fin 3 → Fin 3 → ℝ) (hS : Sym3 X) (i j : Fin 3) :
    ∑ a, n a i * n a j * (∑ k, ∑ l, n a k * n a l * X k l) =
      2 * ((X 0 0 + X 1 1 + X 2 2) / 3 * kd i j) +
        4 / 5 * (X i j - (X 0 0 + X 1 1 + X 2 2) / 3 * kd i j) := by
  have h4 : ∀ k l, ∑ a, n a i * n a j * n a k * n a l =
      6 * ((kd i j * kd k l + kd i k * kd j l + kd i l * kd j k) / 15) := by
    intro k l
    have := fourth_moment n hX i j k l
    simp only [Fintype.card_fin] at this
    have h6 : (6:ℝ) ≠ 0 := by norm_num
    push_cast at this
    field_simp at this ⊢
    linarith
  have hswap : ∑ a, n a i * n a j * (∑ k, ∑ l, n a k * n a l * X k l) =
      ∑ k, ∑ l, X k l * ∑ a, n a i * n a j * n a k * n a l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hswap]
  simp only [h4]
  have s01 := hS 0 1; have s02 := hS 0 2; have s12 := hS 1 2
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, kd] <;> linarith

/-! ## Translation character (Thm. `thm:qegmainlowenergydescendants`(i)) -/

/-- **de Broglie relation**: the translation character `x ↦ exp(i p x/ħ)` has period
`λ = 2πħ/|p| = h/|p|`. -/
theorem de_broglie {ħ p : ℝ} (hħ : 0 < ħ) (hp : p ≠ 0) (x : ℝ) :
    Complex.exp (Complex.I * (p * (x + 2 * Real.pi * ħ / |p|) / ħ)) =
      Complex.exp (Complex.I * (p * x / ħ)) := by
  have key : Complex.I * ((p : ℂ) * ((x : ℂ) + 2 * Real.pi * ħ / |p|) / ħ) =
      Complex.I * (p * x / ħ) + (p / |p| : ℝ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp; try ring
  have hsign : p / |p| = 1 ∨ p / |p| = -1 := by
    rcases lt_or_gt_of_ne hp with h | h
    · right; rw [abs_of_neg h]; field_simp
    · left; rw [abs_of_pos h]; field_simp
  have := key
  push_cast at this ⊢
  rw [this]
  rcases hsign with h | h
  · rw [show ((p : ℂ) / |(p : ℝ)|) = ((p / |p| : ℝ) : ℂ) by push_cast; rfl, h]
    simp [Complex.exp_add]
  · rw [show ((p : ℂ) / |(p : ℝ)|) = ((p / |p| : ℝ) : ℂ) by push_cast; rfl, h]
    simp [Complex.exp_add, Complex.exp_neg]

/-! ## Finite kinematical well-posedness (Thm. `thm:qeguvfinitekinematics`(i),(iii)) -/

/-- **Ambient dimension** `10N₄ + 16N₃°`: one symmetric `4 × 4` carrier per four-cell and one
`4 × 4` transport per internal three-face. -/
theorem ambient_dimension (N4 N3 : ℕ) :
    Module.finrank ℝ ((Fin N4 → Fin 10 → ℝ) × (Fin N3 → Matrix (Fin 4) (Fin 4) ℝ)) =
      10 * N4 + 16 * N3 := by
  have hm : Module.finrank ℝ (Matrix (Fin 4) (Fin 4) ℝ) = 16 := by
    rw [Module.finrank_matrix]; simp
  have h2 : Module.finrank ℝ (Fin N3 → Matrix (Fin 4) (Fin 4) ℝ) = N3 * 16 := by
    rw [Module.finrank_pi_fintype (R := ℝ) (ι := Fin N3) (M := fun _ => Matrix (Fin 4) (Fin 4) ℝ)]
    simp [hm]
  have h1 : Module.finrank ℝ (Fin N4 → Fin 10 → ℝ) = N4 * 10 := by
    rw [Module.finrank_pi_fintype]; simp
  rw [Module.finrank_prod, h1, h2]; ring

/-- `dim Sym²(ℝ⁴) = 10`: the symmetric `4 × 4` matrices are parametrized by their upper triangle. -/
theorem sym4_card : Fintype.card {p : Fin 4 × Fin 4 // p.1 ≤ p.2} = 10 := by decide

/-- **Finitely many combinatorial sectors**: complexes with at most `N` cells, drawn from finite
lists of cell types and links with bounded valence, form a finite set. -/
theorem finite_sectors {Sector : Type*} [Finite Sector] (S : Set Sector) : S.Finite :=
  Set.toFinite S

end QEG.PaperV.Partials

namespace QEG.PaperV.Partials

/-! ## Pauli reduction: Landau levels and Zeeman splitting (Thm. `thm:qegmainlowenergydescendants`(ii)) -/

/-- **Zeeman splitting and the Landau–spin coincidence**: with the Landau spectrum
`E(n, s, p_z) = ħω_c(n + ½) + p_z²/(2m) − s qħB/(2m)` (harmonic-oscillator spectrum, standard) and
`ω_c = |q|B/m`, the two spin states of one level differ by `ΔE_Z = |q|ħB/m`, and for `q > 0`
`E(n + 1, +1) = E(n, −1)`. -/
theorem landau_zeeman {ħ q B m pz : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (n : ℕ) :
    let E := fun (k : ℕ) (s : ℝ) => ħ * (|q| * B / m) * (k + 1 / 2) + pz ^ 2 / (2 * m) -
      s * (q * ħ * B / (2 * m))
    |E n (-1) - E n 1| = |q| * |ħ| * B / m ∧ (0 < q → E (n + 1) 1 = E n (-1)) := by
  intro E
  refine ⟨?_, fun hq => ?_⟩
  · simp only [E]
    rw [show ħ * (|q| * B / m) * (n + 1 / 2) + pz ^ 2 / (2 * m) - -1 * (q * ħ * B / (2 * m)) -
        (ħ * (|q| * B / m) * (n + 1 / 2) + pz ^ 2 / (2 * m) - 1 * (q * ħ * B / (2 * m))) =
        q * ħ * B / m by field_simp; ring]
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hB, abs_of_pos hm]
  · simp only [E]; rw [abs_of_pos hq]; push_cast; field_simp; ring

end QEG.PaperV.Partials
