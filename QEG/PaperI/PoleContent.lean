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

/-- The number of independent histories of a symbol: the dimension of its space of histories. -/
noncomputable def histDim (Φ : ℝ[X]) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {u : ℝ → ℝ | IsHist Φ u})

/-- **A zero of multiplicity counted `k` times gives `2k` data**: a symbol of degree `k` has a
`2k`-dimensional space of histories. -/
theorem histDim_eq (hODE : Cited.ConstantCoefficientDimension) (Φ : Sym) :
    histDim Φ.1 = 2 * Φ.1.natDegree := by
  obtain ⟨B, hB, hsol⟩ := history_dim hODE Φ.1 Φ.2
  have : {u : ℝ → ℝ | IsHist Φ.1 u} = (Submodule.span ℝ (Set.range B) : Set (ℝ → ℝ)) :=
    Set.ext fun u => hsol u
  rw [histDim, this, Submodule.span_eq, finrank_span_eq_card hB, Fintype.card_fin]

/-- A symbol without zeros has no nonzero history. -/
theorem no_hist_of_degree_zero (hODE : Cited.ConstantCoefficientDimension) {Φ : Sym}
    (h0 : Φ.1.natDegree = 0) {u : ℝ → ℝ} (hh : IsHist Φ.1 u) : u = 0 := by
  obtain ⟨B, -, hsol⟩ := history_dim hODE Φ.1 Φ.2
  have hmem := (hsol u).mp hh
  have hempty : Set.range B = ∅ := by
    rw [Set.range_eq_empty_iff, h0]; exact Fin.isEmpty'
  rwa [hempty, Submodule.span_empty, Submodule.mem_bot] at hmem

/-- **The pole-content grading on all symbols.** The coordinates of the response are its independent
histories. The generated class of the propagating operation requires one nontrivial homogeneous
history; «one simple pole pair is a faithful nontrivial realization of the generated terms» (l. 2204):
two coordinates. -/
noncomputable def genGrading (hODE : Cited.ConstantCoefficientDimension) : Graded Sym where
  gr Φ := Φ.1.natDegree
  coords Φ := histDim Φ.1
  gen := 2
  realizes Φ := ∃ u, u ≠ 0 ∧ IsHist Φ.1 u
  gen_le Φ := by
    rintro ⟨u, hu, hh⟩
    have : Φ.1.natDegree ≠ 0 := fun h0 => hu (no_hist_of_degree_zero hODE h0 hh)
    change 2 ≤ histDim Φ.1; rw [histDim_eq hODE]; omega
  factor a b _ h := by rw [histDim_eq hODE, histDim_eq hODE]; omega

/-- **Level `j` is closed exactly when `j ≥ 1`.** -/
theorem gen_closed_iff (hODE : Cited.ConstantCoefficientDimension) (j : ℕ) :
    (genGrading hODE).closed j ↔ 1 ≤ j := by
  constructor
  · rintro ⟨Φ, hdeg, u, hu, hh⟩
    by_contra hj
    obtain ⟨B, -, hsol⟩ := history_dim hODE Φ.1 Φ.2
    have h0 : 2 * Φ.1.natDegree = 0 := by change Φ.1.natDegree = j at hdeg; omega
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

/-! ## The pole content of a completely reduced block -/

/-- A completely reduced block: `N ≥ 1` irreducible summands carrying one symbol `Φ`. The pole
content counts each irreducible summand once (Definition «Pole content»: a summand `V_i^{r_i}`
contributes `r_i` times the order of the zero of its scalar symbol). -/
abbrev BlockCand : Type := {p : ℕ × Sym // 0 < p.1}

/-- The histories of a block: one scalar history of `Φ` in each irreducible summand. -/
def IsBlockHist (p : BlockCand) (u : Fin p.1.1 → ℝ → ℝ) : Prop := ∀ i, IsHist p.1.2.1 (u i)

/-- **A block of `N` summands with a symbol of degree `k` carries `2Nk` independent histories.** -/
theorem block_history_dim (hODE : Cited.ConstantCoefficientDimension) (p : BlockCand) :
    ∃ B : Fin (2 * (p.1.1 * p.1.2.1.natDegree)) → (Fin p.1.1 → ℝ → ℝ), LinearIndependent ℝ B ∧
      ∀ i, IsBlockHist p (B i) := by
  classical
  obtain ⟨b, hb, hsol⟩ := history_dim hODE p.1.2.1 p.1.2.2
  -- the family `(i, j) ↦ Pi.single i (b j)`
  let F : Fin p.1.1 × Fin (2 * p.1.2.1.natDegree) → (Fin p.1.1 → ℝ → ℝ) :=
    fun q => Pi.single q.1 (b q.2)
  have hF : LinearIndependent ℝ F := by
    rw [linearIndependent_iff']
    intro s g hg q hq
    have hcomp := congrFun hg q.1
    have hsplit : (∑ x ∈ s, g x • F x) q.1 =
        ∑ x ∈ s.filter (fun x => x.1 = q.1), g x • b x.2 := by
      rw [Finset.sum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : x.1 = q.1
      · simp only [F, Pi.smul_apply, h, Pi.single_eq_same, if_true]
      · simp only [F, Pi.smul_apply, h, if_false, Pi.single_apply, Ne.symm h, if_false,
          smul_zero]
    rw [hsplit] at hcomp
    have hre : ∑ j ∈ (s.filter fun x => x.1 = q.1).image Prod.snd, g (q.1, j) • b j =
        ∑ x ∈ s.filter (fun x => x.1 = q.1), g x • b x.2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have : x.1 = q.1 := (Finset.mem_filter.mp hx).2
        rw [← this]
      · intro x hx y hy hxy
        have h1 : x.1 = q.1 := (Finset.mem_filter.mp hx).2
        have h2 : y.1 = q.1 := (Finset.mem_filter.mp hy).2
        exact Prod.ext (h1.trans h2.symm) hxy
    have := linearIndependent_iff'.mp hb ((s.filter fun x => x.1 = q.1).image Prod.snd)
      (fun j => g (q.1, j)) (by rw [hre]; exact hcomp) q.2
      (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩)
    simpa using this
  have hcard : Fintype.card (Fin p.1.1 × Fin (2 * p.1.2.1.natDegree)) =
      2 * (p.1.1 * p.1.2.1.natDegree) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  let e : Fin (2 * (p.1.1 * p.1.2.1.natDegree)) ≃ Fin p.1.1 × Fin (2 * p.1.2.1.natDegree) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => F (e i), hF.comp _ e.injective, fun i j => ?_⟩
  by_cases h : j = (e i).1
  · subst h
    simp only [F, Pi.single_eq_same]
    exact (hsol _).mpr (Submodule.subset_span ⟨_, rfl⟩)
  · simp only [F, Pi.single_apply, h, if_false]
    exact (hsol 0).mpr (Submodule.zero_mem _)

/-- **The pole-content grading on completely reduced blocks.** The grade of `N` summands with a
symbol of degree `k` is `N k`; the coordinates are the independent histories, those of `Φ` in each
summand. The generated class requires one nontrivial homogeneous history. -/
noncomputable def blockGrading (hODE : Cited.ConstantCoefficientDimension) : Graded BlockCand where
  gr p := p.1.1 * p.1.2.1.natDegree
  coords p := p.1.1 * histDim p.1.2.1
  gen := 2
  realizes p := ∃ u, u ≠ 0 ∧ IsBlockHist p u
  gen_le p := by
    rintro ⟨u, hu, hh⟩
    have h0 : p.1.2.1.natDegree ≠ 0 := fun h0 =>
      hu (funext fun i => no_hist_of_degree_zero hODE h0 (hh i))
    have := Nat.mul_le_mul p.2 (show 2 ≤ 2 * p.1.2.1.natDegree by omega)
    rw [histDim_eq hODE]; simpa using this
  factor a b _ h := by
    rw [histDim_eq hODE, histDim_eq hODE, Nat.mul_left_comm, Nat.mul_left_comm a.1.1]; exact Nat.mul_lt_mul_of_pos_left h two_pos

/-- **Level `j` of the block grading is closed exactly when `j ≥ 1`.** -/
theorem block_closed_iff (hODE : Cited.ConstantCoefficientDimension) (j : ℕ) :
    (blockGrading hODE).closed j ↔ 1 ≤ j := by
  constructor
  · rintro ⟨p, hdeg, u, hu, hh⟩
    by_contra hj
    have hk : p.1.2.1.natDegree = 0 := by
      have : p.1.1 * p.1.2.1.natDegree = 0 := by change p.1.1 * p.1.2.1.natDegree = j at hdeg; omega
      rcases Nat.mul_eq_zero.mp this with h | h
      · exact absurd h p.2.ne'
      · exact h
    apply hu
    funext i
    obtain ⟨B, -, hsol⟩ := history_dim hODE p.1.2.1 p.1.2.2
    have hmem := (hsol (u i)).mp (hh i)
    have hempty : Set.range B = ∅ := by
      rw [Set.range_eq_empty_iff, hk]; exact Fin.isEmpty'
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hmem
  · intro hj
    obtain ⟨Φ, hΦ, u, hu, hh⟩ := (gen_closed_iff hODE j).mpr hj
    refine ⟨⟨(1, Φ), one_pos⟩, (one_mul _).trans hΦ, fun _ => u, fun h => hu (congrFun h 0),
      fun _ => hh⟩

/-- **Theorem «Minimal spectral closure», on blocks.** A primitive unmarked completely reduced block
has pole content one: one irreducible summand, carrying one simple pole. -/
theorem block_minimal_closure (hODE : Cited.ConstantCoefficientDimension) {p : BlockCand}
    (hp : (blockGrading hODE).PrimitiveUnmarked p) : p.1.1 = 1 ∧ p.1.2.1.natDegree = 1 := by
  classical
  have hne : ∃ j, 0 < j ∧ (blockGrading hODE).closed j :=
    ⟨1, one_pos, (block_closed_iff hODE 1).mpr le_rfl⟩
  have h := first_closed_level (blockGrading hODE) hne hp
  have h1 : Nat.find (p := fun j => 0 < j ∧ (blockGrading hODE).closed j) hne = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨one_pos, (block_closed_iff hODE 1).mpr le_rfl⟩
    · exact (Nat.find_spec (p := fun j => 0 < j ∧ (blockGrading hODE).closed j) hne).1
  have hgr : p.1.1 * p.1.2.1.natDegree = 1 := h.trans h1
  exact ⟨Nat.eq_one_of_mul_eq_one_right hgr, Nat.eq_one_of_mul_eq_one_left hgr⟩

/-- The simple pole `z`, the normalized symbol of a one-pole block. -/
noncomputable def simplePole : Sym := ⟨X, X_ne_zero⟩

end QEG.PaperI.PoleContent
