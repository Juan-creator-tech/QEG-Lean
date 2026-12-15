module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 6: the Hilbert source of the phase sector

With `g` the carrier metric, `gi = g⁻¹` and `f` the antisymmetric phase curvature, the
Hilbert source of the minimal phase action `-(Z/4) ∫ f_{μν} f^{μν} μ_G` is
`T_{μν} = cZ (f_{μρ} g^{ρσ} f_{σν} + ¼ g_{μν} f_{ρσ} f^{ρσ})`.

* `phase_stress_trace`: `g^{μν} T_{μν} = 0` (the phase source is traceless in four
  dimensions).
* `phase_energy`: in a carrier-orthonormal frame of the `(+---)` convention, with
  `f_{0i} = E_i` and `f_{ij} = -ε_{ijk} B_k`, the energy density is
  `T_{00} = (cZ/2)(|E|² + |B|²)`: the Hilbert monopole is the canonical phase energy, with
  the same coefficient `Z` as the action.
* `phase_stress_quadratic`: the source is quadratic in `f`, so it and its first variation
  vanish at the flat phase vacuum.
-/

namespace QEG.PaperII

open Matrix

/-- The invariant `f_{ρσ} f^{ρσ}`. -/
def ffInv (gi f : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ μ, ∑ ν, ∑ α, ∑ β, gi μ α * gi ν β * f μ ν * f α β

/-- The Hilbert source of the minimal phase action. -/
noncomputable def phaseStress (cZ : ℝ) (g gi f : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : ℝ :=
  cZ * ((f * gi * f) μ ν + (1 / 4) * g μ ν * ffInv gi f)

/-- **The phase source is traceless.** -/
theorem phase_stress_trace (cZ : ℝ) (g gi f : Matrix (Fin 4) (Fin 4) ℝ) (hgi : gi * g = 1)
    (hf : fᵀ = -f) (hs : giᵀ = gi) (hg : gᵀ = g) :
    ∑ μ, ∑ ν, gi μ ν * phaseStress cZ g gi f μ ν = 0 := by
  have hfa : ∀ i j, f j i = -f i j := fun i j => by
    have := congrFun (congrFun hf i) j; simpa using this
  have hsy : ∀ i j, gi j i = gi i j := fun i j => by
    have := congrFun (congrFun hs i) j; simpa using this
  have htr : ∑ μ, ∑ ν, gi μ ν * g μ ν = 4 := by
    have h := congrArg Matrix.trace hgi
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    have hgs : ∀ i j, g j i = g i j := fun i j => by
      have := congrFun (congrFun hg i) j; simpa using this
    rw [nsmul_eq_mul, mul_one] at h
    norm_num at h
    rw [← h]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hgs]
  have hff : ∑ μ, ∑ ν, gi μ ν * (f * gi * f) μ ν = -ffInv gi f := by
    simp only [ffInv, Matrix.mul_apply, Fin.sum_univ_four]
    have hd : ∀ i, f i i = 0 := fun i => by have := hfa i i; linarith
    simp only [hfa 1 0, hfa 2 0, hfa 3 0, hfa 2 1, hfa 3 1, hfa 3 2, hsy 1 0, hsy 2 0, hsy 3 0,
      hsy 2 1, hsy 3 1, hsy 3 2, hd]
    ring
  simp only [phaseStress]
  have : ∑ μ, ∑ ν, gi μ ν * (cZ * ((f * gi * f) μ ν + 1 / 4 * g μ ν * ffInv gi f)) =
      cZ * (∑ μ, ∑ ν, gi μ ν * (f * gi * f) μ ν) +
        cZ * (1 / 4) * ffInv gi f * ∑ μ, ∑ ν, gi μ ν * g μ ν := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [this, hff, htr]; ring

/-- The `(+---)` carrier-orthonormal metric. -/
def etaM : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- The phase curvature with electric part `E` and magnetic part `B`. -/
def fEB (E B : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, E 0, E 1, E 2; -E 0, 0, -B 2, B 1; -E 1, B 2, 0, -B 0; -E 2, -B 1, B 0, 0]

/-- **The Hilbert energy is the canonical phase energy.** -/
theorem phase_energy (cZ : ℝ) (E B : Fin 3 → ℝ) :
    phaseStress cZ etaM etaM (fEB E B) 0 0 =
      cZ / 2 * (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2 + B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) := by
  simp [phaseStress, ffInv, etaM, fEB, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- **The source is quadratic in the curvature.** -/
theorem phase_stress_quadratic (cZ : ℝ) (g gi f : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) (μ ν : Fin 4) :
    phaseStress cZ g gi (s • f) μ ν = s ^ 2 * phaseStress cZ g gi f μ ν := by
  simp only [phaseStress, ffInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum]
  ring_nf

end QEG.PaperII
