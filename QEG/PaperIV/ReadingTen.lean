module

public import Mathlib

/-!
# Paper IV, Proposition 10.8 and Supplemental Theorem S1.16: unit weights

* `reflection_orthogonal`, `reflection_swaps`, `invariant_weight_const` (10.8 (P1)): the reflection in
  `u − v` is orthogonal and exchanges two unit vectors, so a weight invariant under the orthogonal group
  is constant on unit incidences.
* `proj_split`, `proj_norm_eq_iff` (S1.16 (ii)): for a symmetric idempotent `P`,
  `|y|² = |Py|² + |y − Py|²`, and `|Py|² = |y|²` iff `Py = y`.
* `second_order_product` (S1.16 (iii)).
-/

@[expose] public section

open Matrix Filter Topology Asymptotics

namespace QEG.PaperIV.ReadingTen

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The reflection `H_w = 1 − (2/|w|²) w wᵀ`. -/
noncomputable def refl (w : n → ℝ) : Matrix n n ℝ := 1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

theorem refl_mulVec (w x : n → ℝ) :
    refl w *ᵥ x = x - ((2 / (w ⬝ᵥ w)) * (w ⬝ᵥ x)) • w := by
  have hv : vecMulVec w w *ᵥ x = (w ⬝ᵥ x) • w := by
    ext i; simp [vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [refl, sub_mulVec, one_mulVec, smul_mulVec, hv, smul_smul]

theorem reflection_orthogonal (w : n → ℝ) (hw : w ⬝ᵥ w ≠ 0) (x : n → ℝ) :
    (refl w *ᵥ x) ⬝ᵥ (refl w *ᵥ x) = x ⬝ᵥ x := by
  rw [refl_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm w x]
  field_simp
  ring

/-- For unit `u ≠ v`, the reflection in `u − v` sends `u` to `v`. -/
theorem reflection_swaps {u v : n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ≠ v) :
    refl (u - v) *ᵥ u = v := by
  have hw : (u - v) ⬝ᵥ (u - v) ≠ 0 := by
    intro h
    apply huv
    have := (dotProduct_self_eq_zero (v := u - v)).mp h
    exact sub_eq_zero.mp this
  have hsym : u ⬝ᵥ v = v ⬝ᵥ u := dotProduct_comm u v
  have hww : (u - v) ⬝ᵥ (u - v) = 2 - 2 * (u ⬝ᵥ v) := by
    simp only [sub_dotProduct, dotProduct_sub]; rw [hu, hv, ← hsym]; ring
  have hwu : (u - v) ⬝ᵥ u = 1 - u ⬝ᵥ v := by
    simp only [sub_dotProduct]; rw [hu, ← hsym]
  rw [refl_mulVec, hwu, hww]
  have h2 : 2 - 2 * (u ⬝ᵥ v) ≠ 0 := by rw [← hww]; exact hw
  have h1 : 1 - u ⬝ᵥ v ≠ 0 := fun h => h2 (by linear_combination 2 * h)
  have : 2 / (2 - 2 * (u ⬝ᵥ v)) * (1 - u ⬝ᵥ v) = 1 := by
    rw [show 2 - 2 * (u ⬝ᵥ v) = 2 * (1 - u ⬝ᵥ v) by ring]; field_simp
  rw [this, one_smul]; abel

/-- **(P1)**: a weight on unit vectors invariant under every norm-preserving linear map is constant. -/
theorem invariant_weight_const (f : (n → ℝ) → ℝ)
    (hf : ∀ (Q : Matrix n n ℝ), (∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x) → ∀ x, f (Q *ᵥ x) = f x)
    {u v : n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : f u = f v := by
  by_cases huv : u = v
  · rw [huv]
  have hw : (u - v) ⬝ᵥ (u - v) ≠ 0 := by
    intro h; apply huv
    exact sub_eq_zero.mp ((dotProduct_self_eq_zero (v := u - v)).mp h)
  have := hf (refl (u - v)) (reflection_orthogonal _ hw) u
  rw [reflection_swaps hu hv huv] at this
  exact this.symm

/-- `|y|² = |Py|² + |y − Py|²` for a symmetric idempotent `P`. -/
theorem proj_split {P : Matrix n n ℝ} (hP : Pᵀ = P) (hidem : P * P = P) (y : n → ℝ) :
    y ⬝ᵥ y = (P *ᵥ y) ⬝ᵥ (P *ᵥ y) + (y - P *ᵥ y) ⬝ᵥ (y - P *ᵥ y) := by
  have hadj : ∀ a b : n → ℝ, (P *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (P *ᵥ b) := by
    intro a b
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]
  have hPP : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ y) := by
    rw [hadj, mulVec_mulVec, hidem]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [hPP, dotProduct_comm (P *ᵥ y) y]; ring

/-- **S1.16 (ii), equality case**: `|Py|² = |y|²` iff `Py = y`. -/
theorem proj_norm_eq_iff {P : Matrix n n ℝ} (hP : Pᵀ = P) (hidem : P * P = P) (y : n → ℝ) :
    (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ y ↔ P *ᵥ y = y := by
  have h := proj_split hP hidem y
  constructor
  · intro he
    have : (y - P *ᵥ y) ⬝ᵥ (y - P *ᵥ y) = 0 := by linarith
    exact (sub_eq_zero.mp ((dotProduct_self_eq_zero).mp this)).symm
  · intro he; rw [he]

/-- **S1.16 (iii)**: `(1 + ⅘α + 8/25 α² + O(α³))(1 + wα² + O(α³)) = 1 + ⅘α + (8/25 + w)α² + O(α³)`. -/
theorem second_order_product {D R : ℝ → ℝ} (w : ℝ)
    (hD : (fun a => D a - (1 + 4 / 5 * a + 8 / 25 * a ^ 2)) =O[𝓝 0] fun a => a ^ 3)
    (hR : (fun a => R a - (1 + w * a ^ 2)) =O[𝓝 0] fun a => a ^ 3) :
    (fun a => D a * R a - (1 + 4 / 5 * a + (8 / 25 + w) * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
  set d := fun a => D a - (1 + 4 / 5 * a + 8 / 25 * a ^ 2)
  set r := fun a => R a - (1 + w * a ^ 2)
  have hb1 : (fun a : ℝ => 1 + w * a ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) :=
    ((by fun_prop : Continuous fun a : ℝ => 1 + w * a ^ 2).tendsto 0).isBigO_one ℝ
  have hb2 : (fun a : ℝ => 1 + 4 / 5 * a + 8 / 25 * a ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) :=
    ((by fun_prop : Continuous fun a : ℝ => 1 + 4 / 5 * a + 8 / 25 * a ^ 2).tendsto 0).isBigO_one ℝ
  have hr1 : r =O[𝓝 0] fun _ => (1 : ℝ) := hR.trans
    (((by fun_prop : Continuous fun a : ℝ => a ^ 3).tendsto 0).isBigO_one ℝ)
  have hpoly : (fun a : ℝ => (1 + 4 / 5 * a + 8 / 25 * a ^ 2) * (1 + w * a ^ 2)
      - (1 + 4 / 5 * a + (8 / 25 + w) * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
    have hc : Continuous fun a : ℝ => 4 / 5 * w + 8 / 25 * w * a := by fun_prop
    refine ((hc.tendsto 0).isBigO_one ℝ).mul (isBigO_refl (fun a : ℝ => a ^ 3) _) |>.congr ?_ ?_
    · intro a; ring
    · intro a; simp
  have e : ∀ a, D a * R a - (1 + 4 / 5 * a + (8 / 25 + w) * a ^ 2) =
      d a * (1 + w * a ^ 2) + (1 + 4 / 5 * a + 8 / 25 * a ^ 2) * r a + d a * r a +
      ((1 + 4 / 5 * a + 8 / 25 * a ^ 2) * (1 + w * a ^ 2)
        - (1 + 4 / 5 * a + (8 / 25 + w) * a ^ 2)) := by
    intro a; simp only [d, r]; ring
  have h1 : (fun a => d a * (1 + w * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
    simpa using hD.mul hb1
  have h2 : (fun a => (1 + 4 / 5 * a + 8 / 25 * a ^ 2) * r a) =O[𝓝 0] fun a => a ^ 3 := by
    simpa using hb2.mul hR
  have h3 : (fun a => d a * r a) =O[𝓝 0] fun a => a ^ 3 := by
    simpa using hD.mul hr1
  exact (((h1.add h2).add h3).add hpoly).congr_left fun a => (e a).symm

end QEG.PaperIV.ReadingTen
