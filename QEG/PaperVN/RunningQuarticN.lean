module

public import Mathlib
public import QEG.UnifN.QGRemainderDressed

/-!
# Paper V: the running cell quartic and its convexity

Supp. Prop. S1.30 (higher-order parts) on `n ≤ n_*`. The cell quartic of the source is rank one,
`(Q_c)² = (3τ² + κ|S|²)²`, i.e. the quartic ray `(9, 6, 1)`. Along the flow the three quartic
coordinates move independently within the window of Thm S1.43 (ii), so the cell quartic is
`A p² + 2B p s + C s²`, `p = 3τ²`, `s = κ|S|²`, with factors `A, B, C` relative to the source ray.

* `design`: the average over the 32 sign vectors of `(x + t Σ ε_i z_i)⁴`.
* `qcell_decomp`: for `A > 0`, `κ ≥ 0`, the exact decomposition
  `A p² + 2Bps + Cs² = A·avg_ε (x + tL_ε)⁴ + (C − B²/(3A)) s² + (2B²/(9A)) Σ_i (κ v_i²)²`,
  `x = √3 τ`, `z_i = √κ S_i`, `t² = B/(3A)`.
* `qcell_convex`: hence the running cell quartic is convex whenever `B² ≤ 3AC` (each piece is a
  fourth power of a linear form or the square of a nonnegative convex quadratic). In the window the
  factors lie in `[7/9, 1]`, so `B² ≤ 1 ≤ 3·(7/9)² ≤ 3AC`.
* `qcell_one`: at `A = B = C = 1` it is the source quartic `(v·Wv)²`.
-/

@[expose] public section

open Finset Matrix

namespace QEG.PaperVN.RunningQuartic

/-- A sign. -/
noncomputable def sg (a : Bool) : ℝ := if a then 1 else -1

set_option maxRecDepth 20000 in
/-- **The sign design**: the average over the 32 sign vectors of `(x + t Σ ε_i z_i)⁴`. -/
theorem design (x t z0 z1 z2 z3 z4 : ℝ) :
    (1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
      (x + t * (sg a * z0 + sg b * z1 + sg c * z2 + sg d * z3 + sg e * z4)) ^ 4 =
    x ^ 4 + 6 * t ^ 2 * x ^ 2 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) +
      t ^ 4 * ((z0 ^ 4 + z1 ^ 4 + z2 ^ 4 + z3 ^ 4 + z4 ^ 4) +
        6 * (z0 ^ 2 * z1 ^ 2 + z0 ^ 2 * z2 ^ 2 + z0 ^ 2 * z3 ^ 2 + z0 ^ 2 * z4 ^ 2 + z1 ^ 2 * z2 ^ 2 +
          z1 ^ 2 * z3 ^ 2 + z1 ^ 2 * z4 ^ 2 + z2 ^ 2 * z3 ^ 2 + z2 ^ 2 * z4 ^ 2 + z3 ^ 2 * z4 ^ 2)) := by
  simp only [Fintype.sum_bool, sg, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The shear square `|S|² = Σ_{i ≥ 1} v_i²` of a cell. -/
def shearSq (v : Fin 6 → ℝ) : ℝ := v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2

/-- **The running cell quartic** `A p² + 2B p s + C s²`, `p = 3τ²`, `s = κ|S|²`. -/
noncomputable def qcell (A B C κ : ℝ) (v : Fin 6 → ℝ) : ℝ :=
  A * (3 * v 0 ^ 2) ^ 2 + 2 * B * (3 * v 0 ^ 2) * (κ * shearSq v) + C * (κ * shearSq v) ^ 2

theorem weight_form (κ : ℝ) (v : Fin 6 → ℝ) :
    v ⬝ᵥ (QEG.PaperV.Partials.weightC κ *ᵥ v) = 3 * v 0 ^ 2 + κ * shearSq v := by
  simp only [QEG.PaperV.Partials.weightC, mulVec_diagonal, dotProduct, Fin.sum_univ_six, shearSq]
  simp; ring

/-- At the source ray the running quartic is the rank-one source quartic. -/
theorem qcell_one (κ : ℝ) (v : Fin 6 → ℝ) :
    qcell 1 1 1 κ v = (v ⬝ᵥ (QEG.PaperV.Partials.weightC κ *ᵥ v)) ^ 2 := by
  rw [weight_form]; unfold qcell; ring

/-- The 32 linear forms of the design. -/
noncomputable def lin (κ t : ℝ) (a b c d e : Bool) (v : Fin 6 → ℝ) : ℝ :=
  √3 * v 0 + t * (sg a * (√κ * v 1) + sg b * (√κ * v 2) + sg c * (√κ * v 3) + sg d * (√κ * v 4) +
    sg e * (√κ * v 5))

/-- **The exact decomposition of the running cell quartic.** -/
theorem qcell_decomp {A B C κ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (v : Fin 6 → ℝ) :
    qcell A B C κ v =
      A * ((1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
        lin κ (√(B / (3 * A))) a b c d e v ^ 4) +
      (C - B ^ 2 / (3 * A)) * (κ * shearSq v) ^ 2 +
      2 * B ^ 2 / (9 * A) * ((κ * v 1 ^ 2) ^ 2 + (κ * v 2 ^ 2) ^ 2 + (κ * v 3 ^ 2) ^ 2 +
        (κ * v 4 ^ 2) ^ 2 + (κ * v 5 ^ 2) ^ 2) := by
  unfold lin
  rw [design]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk : √κ ^ 2 = κ := Real.sq_sqrt hκ
  have ht : √(B / (3 * A)) ^ 2 = B / (3 * A) := Real.sq_sqrt (by positivity)
  have e4 : ∀ w : ℝ, w ^ 4 = (w ^ 2) ^ 2 := fun w => by ring
  simp only [mul_pow, e4, h3, hk, ht]
  unfold qcell shearSq
  field_simp
  ring

/-- the fourth power of a linear form is convex -/
theorem convexOn_pow4_linear {F : Type*} [AddCommGroup F] [Module ℝ F] (ℓ : F →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x => (ℓ x) ^ 4) :=
  (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 4)).comp_linearMap ℓ

theorem lin_convex (κ t : ℝ) (a b c d e : Bool) :
    ConvexOn ℝ Set.univ (fun v => lin κ t a b c d e v ^ 4) := by
  let ℓ : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
    √3 • LinearMap.proj 0 + (t * sg a * √κ) • LinearMap.proj 1 + (t * sg b * √κ) • LinearMap.proj 2 +
      (t * sg c * √κ) • LinearMap.proj 3 + (t * sg d * √κ) • LinearMap.proj 4 +
      (t * sg e * √κ) • LinearMap.proj 5
  have h : (fun v => lin κ t a b c d e v ^ 4) = fun v => (ℓ v) ^ 4 := by
    funext v; simp only [lin, ℓ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]; ring
  rw [h]; exact convexOn_pow4_linear ℓ

theorem shear_convex (κ : ℝ) (hκ : 0 ≤ κ) : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => κ * shearSq v) := by
  have hq : ∀ i : Fin 6, ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => (v i) ^ 2) := fun i =>
    QEG.UnifN.convexOn_sq_linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i)
  have := ((((hq 1).add (hq 2)).add (hq 3)).add (hq 4)).add (hq 5)
  exact this.smul hκ

theorem pow4_coord_convex (i : Fin 6) : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => (v i) ^ 4) :=
  convexOn_pow4_linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i)

/-- **The running cell quartic is convex** for `B² ≤ 3AC`. -/
theorem qcell_convex {A B C κ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hBC : B ^ 2 ≤ 3 * A * C) :
    ConvexOn ℝ Set.univ (qcell A B C κ) := by
  have e : qcell A B C κ = fun v => _ := funext (qcell_decomp (C := C) hA hB hκ)
  rw [e]
  have h1 : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => (1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool,
      ∑ c : Bool, ∑ d : Bool, ∑ e : Bool, lin κ (√(B / (3 * A))) a b c d e v ^ 4) := by
    refine ConvexOn.smul (by norm_num) ?_
    refine QEG.UnifN.convexOn_finsum _ _ fun a => ?_
    refine QEG.UnifN.convexOn_finsum _ _ fun b => ?_
    refine QEG.UnifN.convexOn_finsum _ _ fun c => ?_
    refine QEG.UnifN.convexOn_finsum _ _ fun d => ?_
    refine QEG.UnifN.convexOn_finsum _ _ fun e => ?_
    exact lin_convex _ _ a b c d e
  have hc : 0 ≤ C - B ^ 2 / (3 * A) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  have h2 : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => (κ * shearSq v) ^ 2) :=
    (shear_convex κ hκ).pow (fun v _ => by unfold shearSq; positivity) 2
  have h3 : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => (κ * v 1 ^ 2) ^ 2 + (κ * v 2 ^ 2) ^ 2 +
      (κ * v 3 ^ 2) ^ 2 + (κ * v 4 ^ 2) ^ 2 + (κ * v 5 ^ 2) ^ 2) := by
    have hq : ∀ i : Fin 6, ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => (κ * v i ^ 2) ^ 2) := fun i => by
      have := (pow4_coord_convex i).smul (sq_nonneg κ)
      refine this.congr fun v _ => ?_
      simp only [smul_eq_mul]; ring
    exact ((((hq 1).add (hq 2)).add (hq 3)).add (hq 4)).add (hq 5)
  exact ((h1.smul hA.le).add (h2.smul hc)).add (h3.smul (by positivity))

end QEG.PaperVN.RunningQuartic
