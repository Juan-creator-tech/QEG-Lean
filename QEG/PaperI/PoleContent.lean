module

public import QEG.PaperI.Spectral

/-!
# Paper I, Definition «Pole content» and Theorem «Minimal spectral closure», general symbols

The candidates are all nonzero real symbols `Φ ∈ ℝ[z]` (`z = ω²`), with arbitrary real or non-real
zeros and arbitrary multiplicities; the history equation is `Φ(−∂_s²) u = 0`. The pole content of a
scalar block is `ν = deg Φ` (zeros counted with multiplicity; on an isotypic block the local Smith
form reduces the count to scalar factors, Gohberg–Lancaster–Rodman). By the classical dimension
theorem a symbol of degree `k` carries exactly `2k` independent history data
(`history_dim`), so

* level `j` is closed exactly when `j ≥ 1` (`gen_closed_iff`);
* a symbol of degree `k > j` carries more history data than any level-`j` realization: the factor
  property (`genGrading`);
* `minimal_spectral_closure_general`: a primitive unmarked symbol has degree one, i.e. one simple
  real zero, `Φ = a(z − z₁)`; non-real pairs and repeated zeros are excluded by the count, not by
  the type of candidates.
-/

@[expose] public section

namespace QEG.PaperI.PoleContent

open Polynomial QEG.PaperI

/-- The history equation of a symbol: `Φ(−∂²) u = 0`, as the constant-coefficient equation of
`q = Φ ∘ (−X²)`. -/
noncomputable def histPoly (Φ : ℝ[X]) : ℝ[X] := Φ.comp (-X ^ 2)

/-- The histories of a symbol: smooth solutions of its history equation. -/
def IsHist (Φ : ℝ[X]) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ ∀ s, (∑ i ∈ Finset.range ((histPoly Φ).natDegree + 1),
    (histPoly Φ).coeff i * iteratedDeriv i u s) = 0

theorem histPoly_ne (Φ : ℝ[X]) (hΦ : Φ ≠ 0) : histPoly Φ ≠ 0 := by
  intro h
  have hd : (-X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_neg, natDegree_X_pow]
  have := natDegree_comp (p := Φ) (q := -X ^ 2)
  unfold histPoly at h
  rw [h, natDegree_zero, hd] at this
  have h0 : Φ.natDegree = 0 := by omega
  rw [natDegree_eq_zero] at h0
  obtain ⟨c, rfl⟩ := h0
  have hc : c ≠ 0 := fun hc => hΦ (by rw [hc, map_zero])
  rw [C_comp] at h
  exact hc (C_eq_zero.mp h)

theorem histPoly_degree (Φ : ℝ[X]) : (histPoly Φ).natDegree = 2 * Φ.natDegree := by
  unfold histPoly
  rw [natDegree_comp, natDegree_neg, natDegree_X_pow, mul_comm]

/-- **A symbol of degree `k` carries `2k` independent histories, and no more.** -/
theorem history_dim (hODE : Cited.ConstantCoefficientDimension) (Φ : ℝ[X]) (hΦ : Φ ≠ 0) :
    ∃ B : Fin (2 * Φ.natDegree) → ℝ → ℝ, LinearIndependent ℝ B ∧
      ∀ u, IsHist Φ u ↔ u ∈ Submodule.span ℝ (Set.range B) := by
  obtain ⟨B, hB, hsol⟩ := hODE _ (histPoly_ne Φ hΦ)
  have hd := histPoly_degree Φ
  refine ⟨fun i => B (Fin.cast hd.symm i), hB.comp _ (Fin.cast_injective _), fun u => ?_⟩
  rw [IsHist, hsol u]
  have hsurj : Function.Surjective (Fin.cast hd.symm) := fun i => ⟨Fin.cast hd i, by simp⟩
  have : Set.range (fun i => B (Fin.cast hd.symm i)) = Set.range B :=
    Function.Surjective.range_comp hsurj B
  rw [this]

/-- The nonzero symbols. -/
abbrev Sym : Type := {Φ : ℝ[X] // Φ ≠ 0}

/-- **The pole-content grading on all symbols.** Level `j` is closed when some symbol of degree `j`
carries a nontrivial history; a symbol carries free coordinates over level `j` when it carries
`2j + 1` independent histories, more than the `2j` data of any level-`j` realization. -/
noncomputable def genGrading (hODE : Cited.ConstantCoefficientDimension) : Graded Sym where
  gr Φ := Φ.1.natDegree
  closed j := ∃ Φ : Sym, Φ.1.natDegree = j ∧ ∃ u, u ≠ 0 ∧ IsHist Φ.1 u
  freeOver Φ j := ∃ B : Fin (2 * j + 1) → ℝ → ℝ, LinearIndependent ℝ B ∧ ∀ i, IsHist Φ.1 (B i)
  factor j k _ hjk Φ hΦ := by
    obtain ⟨B, hB, hsol⟩ := history_dim hODE Φ.1 Φ.2
    have hle : 2 * j + 1 ≤ 2 * Φ.1.natDegree := by
      have h' : Φ.1.natDegree = k := hΦ
      omega
    refine ⟨fun i => B (Fin.castLE hle i), hB.comp _ (Fin.castLE_injective hle), fun i => ?_⟩
    exact (hsol _).mpr (Submodule.subset_span ⟨_, rfl⟩)

/-- **Level `j` is closed exactly when `j ≥ 1`.** -/
theorem gen_closed_iff (hODE : Cited.ConstantCoefficientDimension) (j : ℕ) :
    (genGrading hODE).closed j ↔ 1 ≤ j := by
  constructor
  · rintro ⟨Φ, hdeg, u, hu, hh⟩
    by_contra hj
    obtain ⟨B, -, hsol⟩ := history_dim hODE Φ.1 Φ.2
    have h0 : 2 * Φ.1.natDegree = 0 := by omega
    have hmem := (hsol u).mp hh
    have hempty : Set.range B = ∅ := by
      rw [Set.range_eq_empty_iff]
      rw [h0]; exact Fin.isEmpty'
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hu hmem
  · intro hj
    refine ⟨⟨X ^ j, pow_ne_zero _ X_ne_zero⟩, natDegree_X_pow j, fun _ => 1, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · refine ⟨contDiff_const, fun s => ?_⟩
      apply Finset.sum_eq_zero
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · -- the constant coefficient of `(−X²)^j` vanishes for `j ≥ 1`
        have : (histPoly (X ^ j)).coeff 0 = 0 := by
          unfold histPoly
          rw [X_pow_comp, coeff_zero_eq_eval_zero]
          simp [zero_pow (by omega : j ≠ 0)]
        simp [this]
      · have : iteratedDeriv i (fun _ : ℝ => (1 : ℝ)) s = 0 := by
          rw [iteratedDeriv_const]; simp [hi0.ne']
        rw [this, mul_zero]

/-- **Theorem «Minimal spectral closure», for all symbols.** A primitive unmarked symbol has pole
content one: one simple real zero, `Φ = a (z − z₁)` with `a ≠ 0`. -/
theorem minimal_spectral_closure_general (hODE : Cited.ConstantCoefficientDimension) {Φ : Sym}
    (hΦ : (genGrading hODE).PrimitiveUnmarked Φ) :
    Φ.1.natDegree = 1 ∧ ∃ a z₁ : ℝ, a ≠ 0 ∧ Φ.1 = C a * (X - C z₁) := by
  classical
  have hne : ∃ j, 0 < j ∧ (genGrading hODE).closed j :=
    ⟨1, one_pos, (gen_closed_iff hODE 1).mpr le_rfl⟩
  have h := first_closed_level (genGrading hODE) hne hΦ
  have h1 : Nat.find (p := fun j => 0 < j ∧ (genGrading hODE).closed j) hne = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨one_pos, (gen_closed_iff hODE 1).mpr le_rfl⟩
    · exact (Nat.find_spec (p := fun j => 0 < j ∧ (genGrading hODE).closed j) hne).1
  have hdeg : Φ.1.natDegree = 1 := h.trans h1
  refine ⟨hdeg, Φ.1.coeff 1, -(Φ.1.coeff 0 / Φ.1.coeff 1), ?_, ?_⟩
  · have := Φ.2
    intro h0
    have hlc : Φ.1.leadingCoeff = 0 := by rw [leadingCoeff, hdeg, h0]
    exact this (leadingCoeff_eq_zero.mp hlc)
  · have hc1 : Φ.1.coeff 1 ≠ 0 := by
      intro h0
      have hlc : Φ.1.leadingCoeff = 0 := by rw [leadingCoeff, hdeg, h0]
      exact Φ.2 (leadingCoeff_eq_zero.mp hlc)
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdeg.le]
    rw [map_neg, sub_neg_eq_add, mul_add, ← C_mul, mul_div_cancel₀ _ hc1]

/-- **Prop. «Pole counting reduces a polynomial higher-derivative response to second order»,
composed with the general closure**: a scalar symbol `p(ω²)` that is primitive unmarked among all
real symbols is affine, so the local polynomial normal form is second order. -/
theorem ostrogradsky_general (hODE : Cited.ConstantCoefficientDimension) {Φ : Sym}
    (hΦ : (genGrading hODE).PrimitiveUnmarked Φ) : Φ.1.natDegree = 1 :=
  (minimal_spectral_closure_general hODE hΦ).1

end QEG.PaperI.PoleContent
