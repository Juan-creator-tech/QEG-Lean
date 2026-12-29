module

public import Mathlib
public import QEG.PaperV.Quasilocality

/-!
# Finite range of a translation-invariant interaction on the cubic chart (toward Paper V, Thm 14.11, Prop 14.13)

**Scope.** This module works on the cubic lattice `ℤ³`, which in the text is an auxiliary blocking chart (Supplemental
Remark `rem:qegsupportversusblock`); the physical support topology is the icosahedral tight-design incidence class.
The results here are the cubic-chart instance of the finite-range input of Theorem 14.11: they do not yet construct the
quantum lattice system from the terms of the fixed-connectivity operator, nor derive the window bound of each term from
the occupation and flux cutoffs. Rows 6220 and 6257 stay P for that reason.

* `finiteRange_of_translates`: an interaction whose nonzero terms are translates of the shapes of a finite family `B`
  has finite range, with diameter bound `R` the largest pair distance inside a shape, `k = max |Y|` and
  `N = Σ_{Y ∈ B} |Y|` terms meeting each site (a translate `v + Y` contains `x` only for `v = x − y`, `y ∈ Y`).
* `cubic`: the cell, edge and plaquette shapes; `cubic_card_le` (`k = 4`), `cubic_sum_card` (`N = 19`),
  `cubic_pair_le` (`R = 2` in the graph distance `ℓ¹`).
* `expSummable_cubic`: the cubic lattice is exponentially summable, `Σ_y e^{−μ|x−y|₁} ≤ (2/(1−e^{−μ}))³`.
* `cubic_finiteRange`: the concrete finite-range data, the hypothesis of `uniform_causal_locality` and
  `thermodynamic_real_time_limit`.
-/

@[expose] public section

open QEG.Cited Finset

namespace QEG.PaperVN.LatticeRange

/-- The cubic lattice. -/
abbrev Z3 := Fin 3 → ℤ

/-- Graph (`ℓ¹`) distance on `ℤ³`, integer valued. -/
def l1Z (x y : Z3) : ℤ := ∑ i, |x i - y i|

/-- Translate of a shape. -/
def shift (v : Z3) (Y : Finset Z3) : Finset Z3 := Y.map (addLeftEmbedding v)

theorem mem_shift {v x : Z3} {Y : Finset Z3} : x ∈ shift v Y ↔ x - v ∈ Y := by
  simp only [shift, mem_map, addLeftEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x - v, h, by abel⟩

theorem l1Z_shift (v x y : Z3) : l1Z (v + x) (v + y) = l1Z x y := by
  simp [l1Z]

variable {A : Type} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]
  [StarModule ℂ A] [CompleteSpace A]

/-- **Finite range from finitely many shapes.** If every nonzero term of `Q` sits on a translate of a shape of `B`, the
pair distances inside each shape are at most `R ≥ 0`, each shape has at most `k` sites, the distance is the
translation-invariant `ℓ¹` distance and every term has norm at most `M`, then `Q` has finite range `(R, M, k, Σ|Y|)`. -/
theorem finiteRange_of_translates (Q : QLS Z3 A) (B : Finset (Finset Z3)) {R M : ℝ} {k : ℕ} (hR0 : 0 ≤ R)
    (hdist : ∀ x y, Q.dist x y = l1Z x y)
    (hsupp : ∀ X, Q.Φ X ≠ 0 → ∃ v, ∃ Y ∈ B, X = shift v Y)
    (hpair : ∀ Y ∈ B, ∀ p ∈ Y ×ˢ Y, l1Z p.1 p.2 ≤ R) (hcard : ∀ Y ∈ B, Y.card ≤ k)
    (hM : ∀ X, ‖Q.Φ X‖ ≤ M) :
    QEG.PaperV.FiniteRange Q R M k (∑ Y ∈ B, Y.card) := by
  classical
  refine ⟨fun X hX => ?_, fun X hX => ?_, hM, fun x F hF => ?_⟩
  · obtain ⟨v, Y, hY, rfl⟩ := hsupp X hX
    unfold QLS.diam
    have : ((shift v Y ×ˢ shift v Y).sup fun p => (Q.dist p.1 p.2).toNNReal) ≤ R.toNNReal := by
      refine Finset.sup_le fun p hp => ?_
      rw [Finset.mem_product, mem_shift, mem_shift] at hp
      apply Real.toNNReal_le_toNNReal
      rw [hdist]
      have h := hpair Y hY (p.1 - v, p.2 - v) (Finset.mem_product.mpr hp)
      have e : l1Z (p.1 - v) (p.2 - v) = l1Z p.1 p.2 := by
        have := l1Z_shift v (p.1 - v) (p.2 - v); simpa using this.symm
      rw [e] at h; exact h
    calc (((shift v Y ×ˢ shift v Y).sup fun p => (Q.dist p.1 p.2).toNNReal : NNReal) : ℝ)
        ≤ (R.toNNReal : ℝ) := by exact_mod_cast this
      _ = R := Real.coe_toNNReal R hR0
  · obtain ⟨v, Y, hY, rfl⟩ := hsupp X hX
    simpa [shift] using hcard Y hY
  · -- each term through `x` is `shift (x − y) Y` with `y ∈ Y ∈ B`
    have hch : ∀ X ∈ F, ∃ p : Σ _ : Finset Z3, Z3, p ∈ B.sigma id ∧ X = shift (x - p.2) p.1 := by
      intro X hX
      obtain ⟨hx, h0⟩ := hF X hX
      obtain ⟨v, Y, hY, rfl⟩ := hsupp X h0
      refine ⟨⟨Y, x - v⟩, Finset.mem_sigma.mpr ⟨hY, mem_shift.mp hx⟩, by simp⟩
    choose! g hg using hch
    calc F.card ≤ (B.sigma id).card := by
          refine Finset.card_le_card_of_injOn g (fun X hX => (hg X hX).1) ?_
          intro X hX X' hX' he
          rw [(hg X hX).2, (hg X' hX').2, he]
      _ = ∑ Y ∈ B, Y.card := by rw [Finset.card_sigma]; rfl

/-! ## The cubic cell complex -/

/-- Unit vector. -/
def e (i : Fin 3) : Z3 := Pi.single i 1

/-- The base shapes: the cell (one site), the three edges and the three plaquettes at the origin. -/
def cubic : Finset (Finset Z3) :=
  {{0}, {0, e 0}, {0, e 1}, {0, e 2}, {0, e 0, e 1, e 0 + e 1}, {0, e 0, e 2, e 0 + e 2},
    {0, e 1, e 2, e 1 + e 2}}

theorem cubic_card_le : ∀ Y ∈ cubic, Y.card ≤ 4 := by decide

theorem cubic_sum_card : ∑ Y ∈ cubic, Y.card = 19 := by decide

theorem cubic_pair_le : ∀ Y ∈ cubic, ∀ p ∈ Y ×ˢ Y, l1Z p.1 p.2 ≤ 2 := by decide

/-! ## Exponential summability of `ℤ³` -/

/-- The two-sided geometric series of `e^{−μ|n|}` over `ℤ`. -/
theorem hasSum_exp_int {μ : ℝ} (hμ : 0 < μ) :
    HasSum (fun n : ℤ => Real.exp (-μ * |(n : ℝ)|))
      ((1 - Real.exp (-μ))⁻¹ + Real.exp (-μ) * (1 - Real.exp (-μ))⁻¹) := by
  set r := Real.exp (-μ) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hg : HasSum (fun k : ℕ => r ^ k) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hpow : ∀ k : ℕ, Real.exp (-μ * k) = r ^ k := by
    intro k; rw [hr, ← Real.exp_natCast_mul]; ring_nf
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1; funext n
    rw [← hpow n]; congr 2; push_cast; exact abs_of_nonneg (by positivity)
  · convert hg.mul_left r using 1; funext n
    rw [← hpow n]; push_cast
    rw [abs_neg, abs_of_nonneg (by positivity), hr, ← Real.exp_add]; ring_nf

theorem sum_exp_int_le {μ : ℝ} (hμ : 0 < μ) (T : Finset ℤ) :
    ∑ n ∈ T, Real.exp (-μ * |(n : ℝ)|) ≤
      (1 - Real.exp (-μ))⁻¹ + Real.exp (-μ) * (1 - Real.exp (-μ))⁻¹ :=
  sum_le_hasSum T (fun _ _ => (Real.exp_pos _).le) (hasSum_exp_int hμ)

/-- **`ℤ³` is exponentially summable** in the graph distance: `Σ_{y ∈ F} e^{−μ|x−y|₁} ≤ s³` with
`s = (1 + e^{−μ})/(1 − e^{−μ})`, for every site `x` and finite set `F`. -/
theorem sum_exp_l1_le {μ : ℝ} (hμ : 0 < μ) (x : Z3) (F : Finset Z3) :
    ∑ y ∈ F, Real.exp (-μ * (l1Z x y : ℝ)) ≤
      ((1 - Real.exp (-μ))⁻¹ + Real.exp (-μ) * (1 - Real.exp (-μ))⁻¹) ^ 3 := by
  classical
  set s := (1 - Real.exp (-μ))⁻¹ + Real.exp (-μ) * (1 - Real.exp (-μ))⁻¹
  set f : ℤ → ℝ := fun n => Real.exp (-μ * |(n : ℝ)|)
  have hf0 : ∀ n, 0 ≤ f n := fun n => (Real.exp_pos _).le
  set t : Fin 3 → Finset ℤ := fun i => F.image fun y => x i - y i
  have hφ : ∀ y, Real.exp (-μ * (l1Z x y : ℝ)) = ∏ i, f (x i - y i) := by
    intro y
    simp only [f, l1Z, Int.cast_sum, Int.cast_abs, Int.cast_sub, ← Real.exp_sum, Finset.mul_sum]
  have hinj : Set.InjOn (fun y : Z3 => fun i => x i - y i) F := by
    intro a _ b _ h; funext i; have := congrFun h i; simp at this; omega
  calc ∑ y ∈ F, Real.exp (-μ * (l1Z x y : ℝ)) = ∑ y ∈ F, ∏ i, f (x i - y i) := by simp_rw [hφ]
    _ = ∑ z ∈ F.image (fun y : Z3 => fun i => x i - y i), ∏ i, f (z i) := by rw [Finset.sum_image hinj]
    _ ≤ ∑ z ∈ Fintype.piFinset t, ∏ i, f (z i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => Finset.prod_nonneg fun i _ => hf0 _
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨y, hy, rfl⟩
    _ = ∏ i, ∑ n ∈ t i, f n := (Finset.prod_univ_sum t fun _ n => f n).symm
    _ ≤ ∏ _i : Fin 3, s :=
        Finset.prod_le_prod₀ (h0 := fun i _ => Finset.sum_nonneg fun n _ => hf0 n)
          (h1 := fun i _ => sum_exp_int_le hμ (t i))
    _ = s ^ 3 := by simp

/-! ## The concrete finite-range data -/

/-- **Finite range of the fixed-connectivity interaction** (Thm 14.11, Prop 14.13): with the graph distance on `ℤ³`,
nonzero terms on translates of the cell, edge and plaquette shapes, and a common window bound `M` of the finitely many
base terms, the interaction has finite range `(R, k, N) = (2, 4, 19)`, and the lattice is exponentially summable. -/
theorem cubic_finiteRange (Q : QLS Z3 A) {M μ : ℝ} (hμ : 0 < μ) (hdist : ∀ x y, Q.dist x y = l1Z x y)
    (hsupp : ∀ X, Q.Φ X ≠ 0 → ∃ v, ∃ Y ∈ cubic, X = shift v Y) (hM : ∀ X, ‖Q.Φ X‖ ≤ M) :
    QEG.PaperV.FiniteRange Q 2 M 4 19 ∧
      Q.ExpSummable μ (((1 - Real.exp (-μ))⁻¹ + Real.exp (-μ) * (1 - Real.exp (-μ))⁻¹) ^ 3) := by
  refine ⟨?_, fun x F => ?_⟩
  · have h := finiteRange_of_translates Q cubic (R := 2) (k := 4) (by norm_num) hdist hsupp
      (fun Y hY p hp => by exact_mod_cast cubic_pair_le Y hY p hp) cubic_card_le hM
    rwa [cubic_sum_card] at h
  · simp_rw [hdist]; exact sum_exp_l1_le hμ x F

/-- **The window bound from the uniform coefficients**: if the term on each translate of a base shape has the norm of the
base term `Φ₀ Y` (the same local term in every position; on the per-cell window `Φ₀ Y` is an element of the
observable algebra, hence bounded), every term is bounded by `M = Σ_{Y ∈ cubic} ‖Φ₀ Y‖`. -/
theorem norm_le_of_translates (Q : QLS Z3 A) (Φ₀ : Finset Z3 → A)
    (hsupp : ∀ X, Q.Φ X ≠ 0 → ∃ v, ∃ Y ∈ cubic, X = shift v Y)
    (hcov : ∀ v, ∀ Y ∈ cubic, ‖Q.Φ (shift v Y)‖ = ‖Φ₀ Y‖) (X : Finset Z3) :
    ‖Q.Φ X‖ ≤ ∑ Y ∈ cubic, ‖Φ₀ Y‖ := by
  by_cases h : Q.Φ X = 0
  · rw [h, norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · obtain ⟨v, Y, hY, rfl⟩ := hsupp X h
    rw [hcov v Y hY]
    exact Finset.single_le_sum (f := fun Y => ‖Φ₀ Y‖) (fun _ _ => norm_nonneg _) hY

/-- **Uniform causal locality and thermodynamic limit of the cubic interaction** (Thm 14.11, Prop 14.13, with the
finite-range data derived): the Lieb–Robinson bound with `v_LR = 2·19·4·M e^{2μ}/μ`. -/
theorem cubic_causal_locality (hLR : LiebRobinson) (Q : QLS Z3 A) (Φ₀ : Finset Z3 → A) {μ : ℝ} (hμ : 0 < μ)
    (hdist : ∀ x y, Q.dist x y = l1Z x y)
    (hsupp : ∀ X, Q.Φ X ≠ 0 → ∃ v, ∃ Y ∈ cubic, X = shift v Y)
    (hcov : ∀ v, ∀ Y ∈ cubic, ‖Q.Φ (shift v Y)‖ = ‖Φ₀ Y‖) (Λ X Y : Finset Z3) (a b : A) (t d : ℝ)
    (hXY : Disjoint X Y) (ha : a ∈ Q.loc X) (hb : b ∈ Q.loc Y) (hY : Y.Nonempty)
    (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ Q.dist x y) :
    ‖Q.τ Λ t a * b - b * Q.τ Λ t a‖ ≤
      2 * ‖a‖ * ‖b‖ * X.card * Y.card *
        Real.exp (-μ * (d - 2 * ((19 : ℕ) * (4 : ℕ) * (∑ Y ∈ cubic, ‖Φ₀ Y‖) * Real.exp (μ * 2)) / μ * |t|)) :=
  QEG.PaperV.uniform_causal_locality hLR Q hμ
    (cubic_finiteRange Q hμ hdist hsupp (norm_le_of_translates Q Φ₀ hsupp hcov)).1 Λ X Y a b t d hXY ha hb hY hd

end QEG.PaperVN.LatticeRange
