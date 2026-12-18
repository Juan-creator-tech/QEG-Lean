module

public import Mathlib
public import QEG.PaperV.SupplementI

/-!
# Paper V, Supplemental Material: fifth block

* Exact propagation chart of one symmetric carrier: `propChart`, `propChartInv`,
  `propChart_isometry`, `propChart_left_inv`, `propChart_right_inv`, `propChart_symm`,
  `propChart_dims` (`1+1+2+1+2+1+2 = 10`, `(2,2,6)`).
* Compatibility of the propagation and trace–shear charts: `tt_in_spatial_traceless`.
* Second-order quartic block beta: `quarticTensor`, `quartic_tensor_potential`,
  `deltaQuartic`, `quartic_beta` (`−18, −5/2`; `−2u_τS(3,2,7)`; `−1/2, −26`),
  `quartic_beta_sign` (marginal irrelevance).
* Unique massless TT representation: `tt_mode_count`, `retained_trace_gap`.
* Exact spatial–temporal factorization: `spatial_temporal_split`, `temporal_gap`.
-/

@[expose] public section

open Real Finset

namespace QEG.PaperV

/-- Propagation chart of one symmetric carrier for `n = e₃` (index `0` time, `1, 2` transverse,
`3` longitudinal), with orthonormal coordinates
`(A, √2 B, √2 B⊥, C_nn, √2 C⊥, C_⊥, h^TT)`. -/
noncomputable def propChart (H : Fin 4 → Fin 4 → ℝ) : Fin 10 → ℝ :=
  ![H 0 0, √2 * H 0 3, √2 * H 0 1, √2 * H 0 2, H 3 3, √2 * H 1 3, √2 * H 2 3,
    (H 1 1 + H 2 2) / √2, (H 1 1 - H 2 2) / √2, √2 * H 1 2]

noncomputable def propChartInv (v : Fin 10 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![v 0, v 2 / √2, v 3 / √2, v 1 / √2],
    ![v 2 / √2, (v 7 + v 8) / √2, v 9 / √2, v 5 / √2],
    ![v 3 / √2, v 9 / √2, (v 7 - v 8) / √2, v 6 / √2],
    ![v 1 / √2, v 5 / √2, v 6 / √2, v 4]]

def SymM4 (H : Fin 4 → Fin 4 → ℝ) : Prop := ∀ i j, H i j = H j i

/-- **Exact propagation chart**: the chart is an isometry for the Frobenius norm. -/
theorem propChart_isometry (H : Fin 4 → Fin 4 → ℝ) (hH : SymM4 H) :
    ∑ k, propChart H k ^ 2 = ∑ i, ∑ j, H i j ^ 2 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2' : √2 ≠ 0 := by positivity
  simp only [propChart, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  rw [hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1, hH 3 2]
  field_simp
  have h4 : √2 ^ 4 = 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  simp only [h4, h2]
  ring

/-- The chart is bijective on symmetric tensors: left inverse. -/
theorem propChart_left_inv (H : Fin 4 → Fin 4 → ℝ) (hH : SymM4 H) :
    propChartInv (propChart H) = H := by
  have h2' : √2 ≠ 0 := by positivity
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e10 := hH 1 0
  have e20 := hH 2 0
  have e30 := hH 3 0
  have e21 := hH 2 1
  have e31 := hH 3 1
  have e32 := hH 3 2
  funext i j
  fin_cases i <;> fin_cases j <;> simp [propChart, propChartInv, e10, e20, e30, e21, e31, e32] <;>
    field_simp <;> (try rw [h2]) <;> ring

/-- Right inverse. -/
theorem propChart_right_inv (v : Fin 10 → ℝ) : propChart (propChartInv v) = v := by
  have h2' : √2 ≠ 0 := by positivity
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  funext k
  fin_cases k <;> simp [propChart, propChartInv] <;> field_simp <;> (try rw [h2]) <;> ring

/-- The inverse chart produces symmetric tensors. -/
theorem propChart_symm (v : Fin 10 → ℝ) : SymM4 (propChartInv v) := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Dimension count of the propagation chart and of `TT ⊕ ph ⊕ ⊥`. -/
theorem propChart_dims : 1 + 1 + 2 + 1 + 2 + 1 + 2 = 10 ∧ 2 + 2 + 6 = 10 ∧
    (1 + 1 + 1 + 2 + 1 = 6) := by norm_num

/-- **Compatibility of the propagation and trace–shear charts**: the TT plane lies in the spatial
traceless block. -/
theorem tt_in_spatial_traceless (p q : ℝ) :
    let H := propChartInv ![0, 0, 0, 0, 0, 0, 0, 0, p, q]
    (∀ k : Fin 4, H 0 k = 0) ∧ (∀ k : Fin 4, H 3 k = 0) ∧ H 1 1 + H 2 2 + H 3 3 = 0 := by
  intro H
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · fin_cases k <;> simp [H, propChartInv]
  · fin_cases k <;> simp [H, propChartInv]
  · simp [H, propChartInv]; ring


/-- Index `0` is the trace, `1, …, 5` the shears. -/
def isS (i : Fin 6) : Prop := i ≠ 0

instance : DecidablePred isS := fun i => inferInstanceAs (Decidable (i ≠ 0))

def kd6 (i j : Fin 6) : ℝ := if i = j then 1 else 0

/-- The symmetric four-leg tensor of `V₄ = ¼(u_ττ τ⁴ + u_τS τ²|S|² + u_SS |S|⁴)`. -/
def quarticTensor (uττ uτS uSS : ℝ) (a b c d : Fin 6) : ℝ :=
  if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 6 * uττ
  else if a = 0 ∧ b = 0 ∧ c ≠ 0 ∧ d ≠ 0 then uτS * kd6 c d
  else if a = 0 ∧ c = 0 ∧ b ≠ 0 ∧ d ≠ 0 then uτS * kd6 b d
  else if a = 0 ∧ d = 0 ∧ b ≠ 0 ∧ c ≠ 0 then uτS * kd6 b c
  else if b = 0 ∧ c = 0 ∧ a ≠ 0 ∧ d ≠ 0 then uτS * kd6 a d
  else if b = 0 ∧ d = 0 ∧ a ≠ 0 ∧ c ≠ 0 then uτS * kd6 a c
  else if c = 0 ∧ d = 0 ∧ a ≠ 0 ∧ b ≠ 0 then uτS * kd6 a b
  else if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then
    2 * uSS * (kd6 a b * kd6 c d + kd6 a c * kd6 b d + kd6 a d * kd6 b c)
  else 0

/-- Internal-line factor: `J_ττ`, `J_τS` or `J_SS` according to the types of the two legs. -/
def lineJ (Jττ JτS JSS : ℝ) (e f : Fin 6) : ℝ :=
  if e = 0 ∧ f = 0 then Jττ else if e = 0 ∨ f = 0 then JτS else JSS

/-- Second Feshbach term contracted in its three channels. -/
def deltaQuartic (uττ uτS uSS Jττ JτS JSS : ℝ) (a b c d : Fin 6) : ℝ :=
  -(∑ e : Fin 6, ∑ f : Fin 6,
      (quarticTensor uττ uτS uSS a b e f * lineJ Jττ JτS JSS e f * quarticTensor uττ uτS uSS e f c d
      + quarticTensor uττ uτS uSS a c e f * lineJ Jττ JτS JSS e f * quarticTensor uττ uτS uSS e f b d
      + quarticTensor uττ uτS uSS a d e f * lineJ Jττ JτS JSS e f * quarticTensor uττ uτS uSS e f b c))

theorem quartic_beta (uττ uτS uSS Jττ JτS JSS : ℝ) :
    deltaQuartic uττ uτS uSS Jττ JτS JSS 0 0 0 0 / 6 = -18 * Jττ * uττ ^ 2 - 5 / 2 * JSS * uτS ^ 2 ∧
    deltaQuartic uττ uτS uSS Jττ JτS JSS 0 0 1 1
      = -2 * uτS * (3 * Jττ * uττ + 2 * JτS * uτS + 7 * JSS * uSS) ∧
    deltaQuartic uττ uτS uSS Jττ JτS JSS 1 1 1 1 / 6 = -1 / 2 * Jττ * uτS ^ 2 - 26 * JSS * uSS ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [deltaQuartic, quarticTensor, lineJ, kd6, Fin.sum_univ_succ] <;> ring

/-- **Marginal irrelevance**: for nonnegative quartics and shell factors every displayed quadratic
beta coefficient decreases the coupling. -/
theorem quartic_beta_sign {uττ uτS uSS Jττ JτS JSS : ℝ} (h1 : 0 ≤ uττ) (h2 : 0 ≤ uτS)
    (h3 : 0 ≤ uSS) (j1 : 0 ≤ Jττ) (j2 : 0 ≤ JτS) (j3 : 0 ≤ JSS) :
    -18 * Jττ * uττ ^ 2 - 5 / 2 * JSS * uτS ^ 2 ≤ 0 ∧
    -2 * uτS * (3 * Jττ * uττ + 2 * JτS * uτS + 7 * JSS * uSS) ≤ 0 ∧
    -1 / 2 * Jττ * uτS ^ 2 - 26 * JSS * uSS ^ 2 ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg j1 (sq_nonneg uττ), mul_nonneg j3 (sq_nonneg uτS)]
  · have : 0 ≤ 3 * Jττ * uττ + 2 * JτS * uτS + 7 * JSS * uSS := by positivity
    nlinarith [mul_nonneg h2 this]
  · nlinarith [mul_nonneg j1 (sq_nonneg uτS), mul_nonneg j3 (sq_nonneg uSS)]

/-- The orbit representatives `6u_ττ`, `u_τS δ_ij`, `2u_SS(δδ + δδ + δδ)` reproduce the quartic
potential. -/
theorem quartic_tensor_potential (uττ uτS uSS : ℝ) (z : Fin 6 → ℝ) :
    1 / 24 * ∑ a, ∑ b, ∑ c, ∑ d, quarticTensor uττ uτS uSS a b c d * z a * z b * z c * z d
      = 1 / 4 * (uττ * z 0 ^ 4 + uτS * z 0 ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2)
        + uSS * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2) ^ 2) := by
  simp [quarticTensor, kd6, Fin.sum_univ_succ]
  ring

/-- **Unique massless TT representation**: mode bookkeeping of the cube. -/
theorem tt_mode_count :
    (univ.filter (fun σ : Fin 3 → Bool => (univ.filter (fun i => σ i = true)).card = 0)).card = 1 ∧
    (univ.filter (fun σ : Fin 3 → Bool => (univ.filter (fun i => σ i = true)).card = 1)).card = 3 ∧
    (univ.filter (fun σ : Fin 3 → Bool => (univ.filter (fun i => σ i = true)).card = 2)).card = 3 ∧
    (univ.filter (fun σ : Fin 3 → Bool => (univ.filter (fun i => σ i = true)).card = 3)).card = 1 ∧
    10 * 8 = (5 + 1 + 4) + 6 * (3 + 3 + 1) + 4 * (3 + 3 + 1) ∧ 5 = 2 + 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num⟩

/-- Retained trace level `√(3ν) = 2.5645347·10⁻²⁶` on the unit-normalized branch. -/
theorem retained_trace_gap :
    2.56453472e-26 < √(3 * (1 / (2 * π * (299792458 : ℝ) ^ 6))) ∧
      √(3 * (1 / (2 * π * (299792458 : ℝ) ^ 6))) < 2.56453474e-26 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hx : 0 < 3 * (1 / (2 * π * (299792458 : ℝ) ^ 6)) := by positivity
  constructor
  · rw [lt_sqrt (by norm_num)]
    rw [show 3 * (1 / (2 * π * (299792458 : ℝ) ^ 6)) = 3 / (2 * π * 299792458 ^ 6) by ring,
      lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [sqrt_lt' (by norm_num)]
    rw [show 3 * (1 / (2 * π * (299792458 : ℝ) ^ 6)) = 3 / (2 * π * 299792458 ^ 6) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith


/-- **Exact spatial–temporal factorization**: the edge form of a ten-component carrier field
splits into its six spatial and four temporal components, and the temporal factor has the gap
`E_*` on every nonzero Walsh character. -/
theorem spatial_temporal_split (X : Fin (6 + 4) → Bool → Bool → Bool → ℝ) :
    ∑ k, cubeEdge (X k) = ∑ k : Fin 6, cubeEdge (X (Fin.castAdd 4 k))
      + ∑ k : Fin 4, cubeEdge (X (Fin.natAdd 6 k)) :=
  Fin.sum_univ_add (fun k => cubeEdge (X k))

/-- The temporal factor is gapped by `E_*` off the zero character. -/
theorem temporal_gap (X : Fin 4 → Bool → Bool → Bool → ℝ)
    (h0 : ∀ k, walshC false false false (X k) = 0) :
    2 * ∑ k, ∑ a, ∑ b, ∑ c, X k a b c ^ 2 ≤ ∑ k, cubeEdge (X k) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => walsh_gap (X k) (h0 k)

end QEG.PaperV
