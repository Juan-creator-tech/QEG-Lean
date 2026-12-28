module

public import Mathlib
public import QEG.PaperVN.RunningEnvelopesN

/-!
# Paper V: convexity and parity of the running quartic and of its second derivative

For the dressed gap (Feynman–Kac–Prékopa, Brascamp–Lieb) and Hargé's comparison the realization
needs the running quartic convex and even, and its second derivative `H₂` nonnegative, even and
with `H₂²` convex. From the sign-design decomposition (`qcell_decomp`) the second derivative is
`A·avg_ε 12 ℓ_ε(v)² ℓ_ε(h)² + (C − B²/(3A))(2 ds² + 4 s(v) s(h)) + (2B²/(9A)) Σ_i 12 κ² v_i² h_i²`,
a nonnegative combination of convex functions of `v` (`qcell2_decomp`).
-/

@[expose] public section

open Finset Matrix

namespace QEG.PaperVN.RunningQuartic

set_option maxRecDepth 40000 in
/-- the sign design for the mixed fourth moment -/
theorem design2 (x t z0 z1 z2 z3 z4 x' z0' z1' z2' z3' z4' : ℝ) :
    (1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
      (x + t * (sg a * z0 + sg b * z1 + sg c * z2 + sg d * z3 + sg e * z4)) ^ 2 *
      (x' + t * (sg a * z0' + sg b * z1' + sg c * z2' + sg d * z3' + sg e * z4')) ^ 2 =
    x ^ 2 * x' ^ 2 + t ^ 2 * (x ^ 2 * (z0' ^ 2 + z1' ^ 2 + z2' ^ 2 + z3' ^ 2 + z4' ^ 2) +
      x' ^ 2 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) +
      4 * (x * x') * (z0 * z0' + z1 * z1' + z2 * z2' + z3 * z3' + z4 * z4')) +
    t ^ 4 * ((z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) * (z0' ^ 2 + z1' ^ 2 + z2' ^ 2 + z3' ^ 2 + z4' ^ 2) +
      2 * ((z0 * z0' + z1 * z1' + z2 * z2' + z3 * z3' + z4 * z4') ^ 2 -
        (z0 ^ 2 * z0' ^ 2 + z1 ^ 2 * z1' ^ 2 + z2 ^ 2 * z2' ^ 2 + z3 ^ 2 * z3' ^ 2 + z4 ^ 2 * z4' ^ 2))) := by
  simp only [Fintype.sum_bool, sg, ite_true, Bool.false_eq_true, ite_false]
  ring


/-- **Decomposition of the second derivative** into nonnegative multiples of convex functions of `v`. -/
theorem qcell2_decomp {A B C κ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (v h : Fin 6 → ℝ) :
    qcell2 A B C κ v h =
      A * ((1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
        12 * (lin κ (√(B / (3 * A))) a b c d e v ^ 2 * lin κ (√(B / (3 * A))) a b c d e h ^ 2)) +
      (C - B ^ 2 / (3 * A)) * (2 * ds κ v h ^ 2 + 4 * ss κ v * ss κ h) +
      2 * B ^ 2 / (9 * A) * (12 * κ ^ 2 * (v 1 ^ 2 * h 1 ^ 2 + v 2 ^ 2 * h 2 ^ 2 + v 3 ^ 2 * h 3 ^ 2 +
        v 4 ^ 2 * h 4 ^ 2 + v 5 ^ 2 * h 5 ^ 2)) := by
  have e12 : ∀ X : ℝ, (1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
      12 * (lin κ X a b c d e v ^ 2 * lin κ X a b c d e h ^ 2) =
      12 * ((1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
        lin κ X a b c d e v ^ 2 * lin κ X a b c d e h ^ 2) := fun X => by
    simp only [← Finset.mul_sum]; ring
  rw [e12]
  unfold lin
  rw [design2]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk : √κ ^ 2 = κ := Real.sq_sqrt hκ
  have ht : √(B / (3 * A)) ^ 2 = B / (3 * A) := Real.sq_sqrt (by positivity)
  have m3 : ∀ a b : ℝ, (√3 * a) * (√3 * b) = 3 * a * b := fun a b => by
    rw [show (√3 * a) * (√3 * b) = √3 ^ 2 * a * b by ring, h3]
  have mk : ∀ a b : ℝ, (√κ * a) * (√κ * b) = κ * a * b := fun a b => by
    rw [show (√κ * a) * (√κ * b) = √κ ^ 2 * a * b by ring, hk]
  have e4 : ∀ w : ℝ, w ^ 4 = (w ^ 2) ^ 2 := fun w => by ring
  simp only [m3, mk, mul_pow, e4, h3, hk, ht]
  unfold qcell2 pp ss dp ds shearSq
  field_simp
  ring

theorem lin_sq_convex (κ t : ℝ) (a b c d e : Bool) :
    ConvexOn ℝ Set.univ (fun v => lin κ t a b c d e v ^ 2) := by
  let ℓ : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
    √3 • LinearMap.proj 0 + (t * sg a * √κ) • LinearMap.proj 1 + (t * sg b * √κ) • LinearMap.proj 2 +
      (t * sg c * √κ) • LinearMap.proj 3 + (t * sg d * √κ) • LinearMap.proj 4 +
      (t * sg e * √κ) • LinearMap.proj 5
  have h : (fun v => lin κ t a b c d e v ^ 2) = fun v => (ℓ v) ^ 2 := by
    funext v; simp only [lin, ℓ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]; ring
  rw [h]; exact QEG.UnifN.convexOn_sq_linear ℓ

theorem ds_sq_convex (κ : ℝ) (h : Fin 6 → ℝ) : ConvexOn ℝ Set.univ (fun v => ds κ v h ^ 2) := by
  let ℓ : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
    (2 * κ * h 1) • LinearMap.proj 1 + (2 * κ * h 2) • LinearMap.proj 2 + (2 * κ * h 3) • LinearMap.proj 3 +
      (2 * κ * h 4) • LinearMap.proj 4 + (2 * κ * h 5) • LinearMap.proj 5
  have e : (fun v => ds κ v h ^ 2) = fun v => (ℓ v) ^ 2 := by
    funext v; simp only [ds, ℓ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]; ring
  rw [e]; exact QEG.UnifN.convexOn_sq_linear ℓ

theorem coord_sq_convex (i : Fin 6) : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => v i ^ 2) :=
  QEG.UnifN.convexOn_sq_linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i)

/-- **The second derivative of the running cell quartic is a nonnegative convex function of the cell**
for `B² ≤ 3AC`. -/
theorem qcell2_convex_nonneg {A B C κ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hBC : B ^ 2 ≤ 3 * A * C) (h : Fin 6 → ℝ) :
    ConvexOn ℝ Set.univ (fun v => qcell2 A B C κ v h) ∧ ∀ v, 0 ≤ qcell2 A B C κ v h := by
  have hc : 0 ≤ C - B ^ 2 / (3 * A) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  have e : (fun v => qcell2 A B C κ v h) = fun v => _ := funext fun v => qcell2_decomp (C := C) hA hB hκ v h
  have ph := pp_nonneg h; have sh := ss_nonneg hκ h
  constructor
  · rw [e]
    have h1 : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => (1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool,
        ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
        12 * (lin κ (√(B / (3 * A))) a b c d e v ^ 2 * lin κ (√(B / (3 * A))) a b c d e h ^ 2)) := by
      refine ConvexOn.smul (by norm_num) ?_
      refine QEG.UnifN.convexOn_finsum _ _ fun a => ?_
      refine QEG.UnifN.convexOn_finsum _ _ fun b => ?_
      refine QEG.UnifN.convexOn_finsum _ _ fun c => ?_
      refine QEG.UnifN.convexOn_finsum _ _ fun d => ?_
      refine QEG.UnifN.convexOn_finsum _ _ fun e => ?_
      have := (lin_sq_convex κ (√(B / (3 * A))) a b c d e).smul
        (by positivity : (0 : ℝ) ≤ 12 * lin κ (√(B / (3 * A))) a b c d e h ^ 2)
      refine this.congr fun v _ => ?_
      simp only [smul_eq_mul]; ring
    have h2 : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => 2 * ds κ v h ^ 2 + 4 * ss κ v * ss κ h) := by
      have a := (ds_sq_convex κ h).smul (by norm_num : (0 : ℝ) ≤ 2)
      have b := (shear_convex κ hκ).smul (by positivity : (0 : ℝ) ≤ 4 * ss κ h)
      refine (a.add b).congr fun v _ => ?_
      simp only [smul_eq_mul, Pi.add_apply, ss]; ring
    have h3 : ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => 12 * κ ^ 2 * (v 1 ^ 2 * h 1 ^ 2 + v 2 ^ 2 * h 2 ^ 2 +
        v 3 ^ 2 * h 3 ^ 2 + v 4 ^ 2 * h 4 ^ 2 + v 5 ^ 2 * h 5 ^ 2)) := by
      have q : ∀ i : Fin 6, ConvexOn ℝ Set.univ (fun v : Fin 6 → ℝ => v i ^ 2 * h i ^ 2) := fun i => by
        have := (coord_sq_convex i).smul (sq_nonneg (h i))
        refine this.congr fun v _ => ?_
        simp only [smul_eq_mul]; ring
      have := ((((q 1).add (q 2)).add (q 3)).add (q 4)).add (q 5)
      exact this.smul (by positivity)
    exact ((h1.smul hA.le).add (h2.smul hc)).add (h3.smul (by positivity))
  · intro v
    rw [qcell2_decomp (C := C) hA hB hκ v h]
    have s1 : 0 ≤ (1 / 32 : ℝ) * ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
        12 * (lin κ (√(B / (3 * A))) a b c d e v ^ 2 * lin κ (√(B / (3 * A))) a b c d e h ^ 2) := by
      refine mul_nonneg (by norm_num) ?_
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
        Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => by positivity
    have sv := ss_nonneg hκ v
    have s2 : 0 ≤ 2 * ds κ v h ^ 2 + 4 * ss κ v * ss κ h := by positivity
    have s3 : 0 ≤ 12 * κ ^ 2 * (v 1 ^ 2 * h 1 ^ 2 + v 2 ^ 2 * h 2 ^ 2 + v 3 ^ 2 * h 3 ^ 2 +
        v 4 ^ 2 * h 4 ^ 2 + v 5 ^ 2 * h 5 ^ 2) := by positivity
    have := mul_nonneg hc s2
    have := mul_nonneg hA.le s1
    have : 0 ≤ 2 * B ^ 2 / (9 * A) := by positivity
    nlinarith

/-- **The running quartic of the eight cells is convex**, and **`H₂ ≥ 0` with `H₂²` convex**. -/
theorem V0r_convex {A B C κ q : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hBC : B ^ 2 ≤ 3 * A * C)
    (hq : 0 ≤ q) : ConvexOn ℝ Set.univ (V0r A B C κ q) := by
  unfold V0r
  refine ConvexOn.smul (by positivity) ?_
  refine QEG.UnifN.convexOn_finsum _ _ fun c => ?_
  exact (qcell_convex hA hB hκ hBC).comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => Fin 6 → ℝ) c)

theorem H2r_nonneg {A B C κ q : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hBC : B ^ 2 ≤ 3 * A * C)
    (hq : 0 ≤ q) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ H2r A B C κ q e y := by
  unfold H2r
  have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) =>
    (qcell2_convex_nonneg hA hB hκ hBC (dir8 e)).2 (y c)
  positivity

theorem H2r_convex {A B C κ q : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hBC : B ^ 2 ≤ 3 * A * C)
    (hq : 0 ≤ q) (e : Fin 6 → ℝ) : ConvexOn ℝ Set.univ (H2r A B C κ q e) := by
  unfold H2r
  refine ConvexOn.smul (by positivity) ?_
  refine QEG.UnifN.convexOn_finsum _ _ fun c => ?_
  exact (qcell2_convex_nonneg hA hB hκ hBC (dir8 e)).1.comp_linearMap
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => Fin 6 → ℝ) c)

theorem H2r_sq_convex {A B C κ q : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hBC : B ^ 2 ≤ 3 * A * C)
    (hq : 0 ≤ q) (e : Fin 6 → ℝ) : ConvexOn ℝ Set.univ (fun y => H2r A B C κ q e y ^ 2) :=
  (H2r_convex hA hB hκ hBC hq e).pow (fun y _ => H2r_nonneg hA hB hκ hBC hq e y) 2

/-- parity -/
theorem qcell_even (A B C κ : ℝ) (v : Fin 6 → ℝ) : qcell A B C κ (-v) = qcell A B C κ v := by
  simp only [qcell, shearSq, Pi.neg_apply]; ring

theorem qcell2_even (A B C κ : ℝ) (v h : Fin 6 → ℝ) : qcell2 A B C κ (-v) h = qcell2 A B C κ v h := by
  simp only [qcell2, pp, ss, dp, ds, shearSq, Pi.neg_apply]; ring

theorem V0r_even (A B C κ q : ℝ) (y : Fin 8 → Fin 6 → ℝ) : V0r A B C κ q (-y) = V0r A B C κ q y := by
  simp only [V0r, Pi.neg_apply, qcell_even]

theorem H2r_even (A B C κ q : ℝ) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    H2r A B C κ q e (-y) = H2r A B C κ q e y := by
  simp only [H2r, Pi.neg_apply, qcell2_even]

end QEG.PaperVN.RunningQuartic
