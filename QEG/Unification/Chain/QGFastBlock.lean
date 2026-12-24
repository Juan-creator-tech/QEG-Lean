module

public import QEG.PaperIII.CubeSpectra
public import Mathlib

/-!
# The fast block of the cell: its frequencies (Paper V, Definition «Fixed-topology spatial–temporal operator» and
Theorem «Walsh block»)

The fast block of CJP is the spatial block of nonzero Walsh character: 42 coordinates (seven characters times the trace
and the five shear components); the zero character (the cell mean) is retained. The temporal coordinates `t_c` (no
on-site mass, gap `E_*` on every nonzero character, Lemma «Exact spatial–temporal factorization») and the compact phase
sector are treated separately.

**Starting points**: the definition of the fixed-topology operator of Paper V: on the cube `{0,1}³`, the edge term
`¼ Σ_{⟨cd⟩} |E_c − E_d|²` and the on-site masses `ν(3a/2)τ² + ν(b/2)|S|²` of the spatial components; the spectrum of the
cube Laplacian (`PaperIII.Cube.vertex_spectrum`: the Walsh vectors with eigenvalues `2|σ|`).

* `edge_form`: `¼ Σ_e |(d₀x)_e|² = ½ xᵀ(½ d₀ᵀd₀)x`: the edge term is the potential of the matrix `½ L`.
* `fast_mode`: on every spatial component of mass `m`, the Walsh vector `w_σ` is a normal mode of `½ L + m` with
  squared frequency `|σ| + m`, `|σ| = walshEig σ / 2`.
* `fast_char_range`: on the nonzero characters `1 ≤ |σ| ≤ 3`.
* `fast_data`: the 42 fast modes (seven nonzero characters times six spatial components) have squared frequencies
  `s_j + e_j` with `1 ≤ s_j ≤ 3` and `e_j` the mass of the component, `3νa` on the trace and `νb` on the shear; with
  `0 ≤ a ≤ 2`, `-10⁻⁴⁰ ≤ b ≤ 0`, `0 < ν ≤ 2.2·10⁻⁵²`, `-10⁻⁹⁰ ≤ e_j ≤ 6·10⁻⁵⁰`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperIII.Cube

/-- the cube Laplacian `L = d₀ᵀd₀` over `ℝ` -/
def cubeL : Matrix (Fin 8) (Fin 8) ℝ := ((d0ᵀ * d0).map (Int.cast : ℤ → ℝ))

/-- the Walsh vectors over `ℝ` -/
def walshR (k : Fin 8) : Fin 8 → ℝ := fun c => (walshVec k c : ℝ)

/-- the character weight `|σ| = walshEig/2` -/
noncomputable def charWeight (k : Fin 8) : ℝ := (walshEig k : ℝ) / 2

theorem cubeL_walsh (k : Fin 8) : cubeL *ᵥ walshR k = (walshEig k : ℝ) • walshR k := by
  have h := congrArg (fun v : Fin 8 → ℤ => fun c => (v c : ℝ)) (vertex_spectrum.1 k)
  funext c
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul] at hc
  simp only [cubeL, walshR, mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
  rw [← hc]; push_cast; rfl

/-- **The edge term is the potential of `½ L`.** -/
theorem edge_form (x : Fin 8 → ℝ) :
    (1 / 4 : ℝ) * ∑ e, ((d0.map (Int.cast : ℤ → ℝ)) *ᵥ x) e ^ 2 = (1 / 2) * (x ⬝ᵥ (((1 / 2 : ℝ) • cubeL) *ᵥ x)) := by
  have h : cubeL = (d0.map (Int.cast : ℤ → ℝ))ᵀ * d0.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [cubeL, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
    push_cast; rfl
  rw [h, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, smul_eq_mul, sq]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- **The normal modes of a component**: `(½ L + m) w_σ = (|σ| + m) w_σ`. -/
theorem fast_mode (k : Fin 8) (m : ℝ) :
    ((1 / 2 : ℝ) • cubeL + m • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ walshR k = (charWeight k + m) • walshR k := by
  rw [add_mulVec, smul_mulVec, cubeL_walsh, smul_mulVec, one_mulVec, smul_smul, ← add_smul, charWeight]
  ring_nf

/-- **On the nonzero characters `1 ≤ |σ| ≤ 3`.** -/
theorem fast_char_range (k : Fin 8) (hk : k ≠ 0) : 1 ≤ charWeight k ∧ charWeight k ≤ 3 := by
  fin_cases k <;> simp_all [charWeight, walshEig] <;> norm_num

/-- the 42 fast modes: a nonzero character and a spatial component (`0` the trace, `1…5` the shear) -/
def fastIndex : Fin 42 ≃ Fin 7 × Fin 6 := (finProdFinEquiv (m := 7) (n := 6)).symm

/-- their character weights and masses -/
noncomputable def fastS (j : Fin 42) : ℝ := charWeight (fastIndex j).1.succ
noncomputable def fastE (ν a b : ℝ) (j : Fin 42) : ℝ := if (fastIndex j).2 = 0 then 3 * ν * a else ν * b

/-- **The data of the fast block**: `1 ≤ s_j ≤ 3` and `-10⁻⁹⁰ ≤ e_j ≤ 6·10⁻⁵⁰`. -/
theorem fast_data {ν a b : ℝ} (hν : 0 < ν) (hν' : ν ≤ 2.2e-52) (ha0 : 0 ≤ a) (ha : a ≤ 2) (hb0 : -(1 / 10 ^ 40) ≤ b)
    (hb : b ≤ 0) (j : Fin 42) :
    1 ≤ fastS j ∧ fastS j ≤ 3 ∧ -(1 / 10 ^ 90) ≤ fastE ν a b j ∧ fastE ν a b j ≤ 6e-50 := by
  obtain ⟨h1, h2⟩ := fast_char_range (fastIndex j).1.succ (Fin.succ_ne_zero _)
  have hb' : -(1 / 10 ^ 90) ≤ ν * b := by
    have : ν * (-(1 / 10 ^ 40)) ≤ ν * b := mul_le_mul_of_nonneg_left hb0 hν.le
    nlinarith
  refine ⟨h1, h2, ?_, ?_⟩ <;> unfold fastE <;> split_ifs
  · have : 0 ≤ 3 * ν * a := by positivity
    linarith
  · exact hb'
  · nlinarith
  · nlinarith

end QEG.Unification.Chain
