module

public import QEG.PaperI.Principle
public import QEG.PaperII.ActionLine

/-!
# Paper I, §2: minimal physical closure, canonical gradings, faithful character

* Definition «Φ-generated closure, candidate moduli and canonical grading»: `CarriesCoupling`,
  `Rigid`, `Graded`.
* `rigid_no_coupling`: a continuous invariant function on a rigid set takes finitely many values
  and is locally constant, so a rigid set carries no coupling.
* Theorem «Minimal physical closure selects the rigid first closed level»:
  - (i) `PrimitiveOperation.rigid_level_selected`: clause (f) read on the realization (no
    supplied continuous choice: near `a` every candidate of its level is equivalent to `a`,
    `PrimitiveOperation.no_supplied_choice`); a level whose orbits are non-isolated would require
    such a choice, so if every nontrivial level other than the rigid one has non-isolated orbits,
    the realization lies in the rigid level and is fixed up to congruence by the discrete label of
    its orbit; near the realization no invariant distinguishes candidates
    (`PrimitiveOperation.no_coupling_at`).
  - (ii) `first_closed_level`: with the factor property, the realization is at the first closed
    grade; a component generated simultaneously at grade `k` forces `j_* ≥ k`
    (`simultaneous_component`).
* Proposition «The two canonical gradings»: `comparison_grade_invariant`,
  `comparison_grade_disjoint` (the number of arguments of a homogeneous response is invariant
  under chart changes and levels are disjoint), `spectral_grade_unit`, `spectral_grade_reparam`
  (zero multiplicity is invariant under analytic units and analytic reparametrizations with
  nonzero derivative).
* Theorem «Primitive faithful character of a derived circle»: `faithful_character` (with the
  classification of continuous characters of `ℝ`, cited).
-/

@[expose] public section

namespace QEG.PaperI

open Set Filter Topology

section Coupling

variable (G : Type*) [Group G] {A : Type*} [MulAction G A] [TopologicalSpace A]

/-- A set of candidates *carries a coupling* when some continuous invariant function on an
invariant open part of it is not locally constant. -/
def CarriesCoupling (L : Set A) : Prop :=
  ∃ U ⊆ L, IsOpen U ∧ (∀ g : G, ∀ a ∈ U, g • a ∈ U) ∧ ∃ c : A → ℝ, ContinuousOn c U ∧
    (∀ g : G, ∀ a ∈ U, c (g • a) = c a) ∧ ¬ ∀ a ∈ U, ∀ᶠ b in 𝓝 a, c b = c a

/-- A set of candidates is *rigid* when it is a finite union of orbits. -/
def Rigid (L : Set A) : Prop := ∃ s : Finset A, L ⊆ ⋃ a ∈ s, MulAction.orbit G a

/-- **A rigid set carries no coupling.** -/
theorem rigid_no_coupling {L : Set A} (hL : Rigid G L) : ¬ CarriesCoupling G L := by
  rintro ⟨U, hUL, hUo, hUinv, c, hc, hcinv, hnl⟩
  obtain ⟨s, hs⟩ := hL
  apply hnl
  intro x hx
  -- the values of `c` on `U` lie in the finite set `c '' s`
  have hval : ∀ b ∈ U, c b ∈ (s.image c : Set ℝ) := fun b hb => by
    have := hs (hUL hb)
    simp only [mem_iUnion] at this
    obtain ⟨a, ha, g, rfl⟩ := this
    have haU : a ∈ U := by simpa using hUinv g⁻¹ _ hb
    simpa using ⟨a, ha, (hcinv g a haU).symm⟩
  set F : Set ℝ := (s.image c : Set ℝ) \ {c x}
  have hF : IsClosed F := (Finset.finite_toSet _).diff.isClosed
  have hopen : IsOpen (U ∩ c ⁻¹' Fᶜ) := hc.isOpen_inter_preimage hUo hF.isOpen_compl
  have hxmem : x ∈ U ∩ c ⁻¹' Fᶜ := ⟨hx, by simp [F]⟩
  filter_upwards [hopen.mem_nhds hxmem] with b hb
  by_contra hne
  exact hb.2 ⟨hval b hb.1, hne⟩

end Coupling

section Closure

variable {G : Type*} [Group G] {A : Type*} [MulAction G A] [TopologicalSpace A]

/-- **Theorem «Minimal physical closure», part (i): the primitive level carries no coupling.**
A primitive unmarked realization has no supplied datum: the rule that selects it uses only the
generated structure, which sees the level and not the candidate within it (`hlevel`), and it
determines the realization up to congruence (`hunique`). If its level carried a coupling `c`, two
candidates of the level with different values of `c` would both be selected, hence congruent,
while `c` is invariant: a contradiction. -/
theorem primitive_no_coupling (gr : A → ℕ) (P : A → Prop) {a : A} (ha : P a)
    (hlevel : ∀ b, gr b = gr a → P b) (hunique : ∀ b, P b → ∃ g : G, g • a = b) :
    ¬ CarriesCoupling G (gr ⁻¹' {gr a}) := by
  rintro ⟨U, hUL, hUo, hUinv, c, -, hcinv, hnl⟩
  apply hnl
  intro x hx
  -- every point of `U` is congruent to `a`, so `c` is constant on `U`
  have hconst : ∀ y ∈ U, c y = c x := by
    intro y hy
    obtain ⟨g, hg⟩ := hunique x (hlevel x (by simpa using hUL hx))
    obtain ⟨h, hh⟩ := hunique y (hlevel y (by simpa using hUL hy))
    have haU : a ∈ U := by
      have := hUinv g⁻¹ x hx; rwa [← hg, inv_smul_smul] at this
    rw [← hh, ← hg, hcinv h a haU, hcinv g a haU]
  filter_upwards [hUo.mem_nhds hx] with y hy
  exact hconst y hy

/-- **A primitive operation and its realization, read from clause (f).** The candidates of the
operation form a space `A` acted on by the automorphisms of the stage data, graded by `gr`; the
primitive unmarked realization is `a`. Clause (f), «Nothing supplied», read on the realization: no
continuous datum distinguishes the realization from inequivalent candidates of its level, so the
candidates of its level near `a` are all equivalent to `a` (the stage data make the choice, up to a
discrete label). -/
structure PrimitiveOperation (G : Type*) [Group G] (A : Type*) [MulAction G A] [TopologicalSpace A]
    where
  gr : A → ℕ
  a : A
  no_supplied_choice : ∃ V ∈ 𝓝 a, ∀ b ∈ V, gr b = gr a → b ∈ MulAction.orbit G a

/-- In a level every orbit is non-isolated: arbitrarily close to each candidate there are
inequivalent candidates of the same level (as in the levels carrying a coupling of Lemma «Moduli
rigidity of grade two», whose orbits have measure zero). -/
def NonIsolatedOrbits (G : Type*) [Group G] {A : Type*} [MulAction G A] [TopologicalSpace A]
    (L : Set A) : Prop :=
  ∀ b ∈ L, ∀ V ∈ 𝓝 b, ∃ b' ∈ V, b' ∈ L ∧ b' ∉ MulAction.orbit G b

/-- **Theorem «Minimal physical closure», part (i), from clause (f).** Realizing the operation at
a level whose orbits are non-isolated would be a choice within a continuum of inequivalent
realizations, a supplied continuous datum; clause (f) excludes it. If every nontrivial level other
than the rigid level `r` has non-isolated orbits, the realization lies at `r` and is congruent to one
of finitely many representatives (the discrete label of its orbit). -/
theorem PrimitiveOperation.rigid_level_selected (Op : PrimitiveOperation G A) (N : Set ℕ) (r : ℕ)
    (hr : Rigid G (Op.gr ⁻¹' {r}))
    (hothers : ∀ k ∈ N, k ≠ r → NonIsolatedOrbits G (Op.gr ⁻¹' {k})) (haN : Op.gr Op.a ∈ N) :
    Op.gr Op.a = r ∧ ∃ s : Finset A, ∃ b ∈ s, Op.a ∈ MulAction.orbit G b := by
  have hgr : Op.gr Op.a = r := by
    by_contra hne
    obtain ⟨V, hV, hVo⟩ := Op.no_supplied_choice
    obtain ⟨b', hb'V, hb'L, hb'o⟩ := hothers _ haN hne Op.a (by simp) V hV
    exact hb'o (hVo b' hb'V (by simpa using hb'L))
  refine ⟨hgr, ?_⟩
  obtain ⟨s, hs⟩ := hr
  have := hs (show Op.a ∈ Op.gr ⁻¹' {r} by simp [hgr])
  simp only [mem_iUnion] at this
  obtain ⟨b, hb, hab⟩ := this
  exact ⟨s, b, hb, hab⟩

/-- **The realization carries no coupling near it**: every continuous invariant on an invariant
open part of its level containing `a` is locally constant at `a`. -/
theorem PrimitiveOperation.no_coupling_at (Op : PrimitiveOperation G A) (c : A → ℝ)
    (hc : ∀ g : G, ∀ b, c (g • b) = c b) :
    ∀ᶠ b in 𝓝 Op.a, Op.gr b = Op.gr Op.a → c b = c Op.a := by
  obtain ⟨V, hV, hVo⟩ := Op.no_supplied_choice
  filter_upwards [hV] with b hb hgr
  obtain ⟨g, rfl⟩ := hVo b hb hgr
  exact hc g Op.a

/-- **The rigid quadratic level is admissible**: by `rigid_no_coupling` a rigid level satisfies
the no-coupling condition of part (i). -/
theorem rigid_admissible (gr : A → ℕ) {r : ℕ} (hr : Rigid G (gr ⁻¹' {r})) :
    ¬ CarriesCoupling G (gr ⁻¹' {r}) :=
  rigid_no_coupling G hr

/-- **A primitive operation `Φ` with a canonical grading that has the factor property** (Definition
«Φ-generated closure, candidate moduli and canonical grading»). `coords a` is the number of
independent coordinates of the response of the candidate `a`, and `gen` the number of those that are
terms of the generated class `𝔊_Φ(𝔇)`. -/
structure Graded (A : Type*) where
  gr : A → ℕ
  coords : A → ℕ
  gen : ℕ
  /-- The candidate realizes the whole generated class faithfully. -/
  realizes : A → Prop
  /-- A faithful realization contains every term of the generated class. -/
  gen_le : ∀ a, realizes a → gen ≤ coords a
  /-- The factor property: a candidate contains one of every lower grade, and the passage to the whole
  candidate adds freely specifiable coordinates of the response. -/
  factor : ∀ a b, 0 < gr b → gr b < gr a → coords b < coords a

/-- The level `𝔉_j` is *`Φ`-closed*: the whole generated class is realized faithfully at grade `j`. -/
def Graded.closed {A : Type*} (C : Graded A) (j : ℕ) : Prop := ∃ a, C.gr a = j ∧ C.realizes a

/-- A realization is *primitive unmarked* when its complete data are the stage data together with those of
the generated class, with no supplied datum: it realizes the generated class and has no coordinate
besides its terms. -/
def Graded.PrimitiveUnmarked {A : Type*} (C : Graded A) (a : A) : Prop :=
  C.realizes a ∧ 0 < C.gr a ∧ C.coords a = C.gen

/-- **Coordinates above a closed grade are supplied data.** If a level `0 < j < gr a` is closed, `a` has
coordinates that are not terms of the generated class: the grade-`j` subresponse already realizes the
whole class, and the passage to `a` adds coordinates. -/
theorem Graded.supplied {A : Type*} (C : Graded A) {j : ℕ} (hj : 0 < j) (hcl : C.closed j) {a : A}
    (hlt : j < C.gr a) : C.gen < C.coords a := by
  obtain ⟨b, rfl, hb⟩ := hcl
  exact (C.gen_le b hb).trans_lt (C.factor a b hj hlt)

open Classical in
/-- **Theorem «Minimal physical closure», part (ii).** The primitive unmarked realization is at the
first nontrivial closed grade `j_*`. Below `j_*` the generated class is not realized; above `j_*` the
added coordinates are supplied data (`Graded.supplied`), which a primitive unmarked realization does
not have. -/
theorem first_closed_level {A : Type*} (C : Graded A) (hne : ∃ j, 0 < j ∧ C.closed j)
    {a : A} (ha : C.PrimitiveUnmarked a) :
    C.gr a = Nat.find (p := fun j => 0 < j ∧ C.closed j) hne := by
  obtain ⟨hj, hcl⟩ := Nat.find_spec (p := fun j => 0 < j ∧ C.closed j) hne
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    exact absurd ha.2.2 (C.supplied hj hcl hlt).ne'
  · exact Nat.find_min' (p := fun j => 0 < j ∧ C.closed j) hne ⟨ha.2.1, a, rfl, ha.1⟩

open Classical in
/-- **Simultaneously generated data are never discarded.** If a component produced in the same
application of the operation cannot be realized below grade `k`, then no closed grade is below
`k`, and the first closed grade is at least `k`. -/
theorem simultaneous_component {A : Type*} (C : Graded A) (hne : ∃ j, 0 < j ∧ C.closed j)
    {k : ℕ} (hk : ∀ j, C.closed j → k ≤ j) :
    k ≤ Nat.find (p := fun j => 0 < j ∧ C.closed j) hne :=
  hk _ (Nat.find_spec (p := fun j => 0 < j ∧ C.closed j) hne).2

end Closure

/-! ## The two canonical gradings -/

section Gradings

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A response of homogeneous degree `r`. -/
def HomogeneousOf (r : ℕ) (P : V → ℝ) : Prop := ∀ (t : ℝ) (v : V), P (t • v) = t ^ r * P v

/-- **The comparison grade is invariant under changes of chart.** -/
theorem comparison_grade_invariant {r : ℕ} {P : V → ℝ} (hP : HomogeneousOf r P)
    (g : V →ₗ[ℝ] V) : HomogeneousOf r (P ∘ g) := fun t v => by
  simp only [Function.comp, map_smul]; exact hP t (g v)

/-- **Different degrees give disjoint levels.** -/
theorem comparison_grade_disjoint {r s : ℕ} {P : V → ℝ} (hr : HomogeneousOf r P)
    (hs : HomogeneousOf s P) (hne : P ≠ 0) : r = s := by
  obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have h2 : (2 : ℝ) ^ r * P v = 2 ^ s * P v := by rw [← hr, ← hs]
  have : (2 : ℝ) ^ r = 2 ^ s := mul_right_cancel₀ hv h2
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)

/-- **The spectral grade is invariant under analytic units.** -/
theorem spectral_grade_unit {f u : ℝ → ℝ} {z₀ : ℝ} (hf : AnalyticAt ℝ f z₀)
    (hu : AnalyticAt ℝ u z₀) (hu0 : u z₀ ≠ 0) :
    analyticOrderAt (f * u) z₀ = analyticOrderAt f z₀ := by
  rw [analyticOrderAt_mul hf hu, hu.analyticOrderAt_eq_zero.mpr hu0, add_zero]

/-- **The spectral grade is invariant under analytic reparametrizations with nonzero derivative.**
A zero of finite multiplicity `n` of `f` at `φ z₀` is a zero of multiplicity `n` of `f ∘ φ`. -/
theorem spectral_grade_reparam {f φ : ℝ → ℝ} {z₀ : ℝ} {n : ℕ} (hf : AnalyticAt ℝ f (φ z₀))
    (hφ : AnalyticAt ℝ φ z₀) (hφ' : deriv φ z₀ ≠ 0) (hn : analyticOrderAt f (φ z₀) = n) :
    analyticOrderAt (f ∘ φ) z₀ = n := by
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hn
  -- `φ z - φ z₀ = (z - z₀) · h z`, `h z₀ = φ' z₀`
  have hψ : AnalyticAt ℝ (fun z => φ z - φ z₀) z₀ := hφ.sub analyticAt_const
  have hψord : analyticOrderAt (fun z => φ z - φ z₀) z₀ = (1 : ℕ) := by
    rw [hψ.analyticOrderAt_eq_natCast]
    obtain ⟨h, hh, hh0, hψh⟩ : ∃ h : ℝ → ℝ, AnalyticAt ℝ h z₀ ∧ h z₀ = deriv φ z₀ ∧
        ∀ᶠ z in 𝓝 z₀, φ z - φ z₀ = (z - z₀) * h z := by
      refine ⟨dslope φ z₀, ?_, by simp [dslope_same], Eventually.of_forall fun z => ?_⟩
      · exact hφ.dslope z₀
      · by_cases hz : z = z₀
        · subst hz; simp
        · rw [dslope_of_ne _ hz, slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]
    exact ⟨h, hh, hh0 ▸ hφ', hψh.mono fun z hz => by simp [hz, pow_one]⟩
  obtain ⟨h, hh, hh0, hψh⟩ := hψ.analyticOrderAt_eq_natCast.mp hψord
  have hcomp : AnalyticAt ℝ (f ∘ φ) z₀ := hf.comp hφ
  rw [hcomp.analyticOrderAt_eq_natCast]
  refine ⟨fun z => h z ^ n * g (φ z), (hh.pow n).mul (hg.comp hφ), ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ hh0) hg0
  · have hfg' : ∀ᶠ z in 𝓝 z₀, f (φ z) = (φ z - φ z₀) ^ n * g (φ z) :=
      (hφ.continuousAt.eventually hfg).mono fun z hz => by simpa [smul_eq_mul] using hz
    filter_upwards [hfg', hψh] with z h1 h2
    simp only [Function.comp, smul_eq_mul, pow_one] at h1 h2 ⊢
    rw [h1, h2, mul_pow]; ring

end Gradings

/-! ## Theorem «Primitive faithful character of a derived circle» -/

/-- **Continuous characters of `ℝ`** (classical): every continuous homomorphism `ℝ → U(1)` is
`A ↦ exp(i λ A)` for some real `λ`. Cited. -/
def Cited.RealCharacters : Prop :=
  ∀ χ : ℝ → ℂ, Continuous χ → (∀ a b, χ (a + b) = χ a * χ b) → (∀ a, ‖χ a‖ = 1) →
    ∃ lam : ℝ, ∀ a, χ a = Complex.exp (Complex.I * (lam * a : ℝ))

/-- **Primitive faithful character of a derived circle.** A continuous `U(1)` phase representing
the return of the circle `ℝ/A_*ℤ` descends to the circle (equivalent representatives are the same
return), hence is `χ_n(A) = exp(2π i n A/A_*)`; if it is faithful on the circle (it preserves the
recorded distinctions between its points), then `n = ±1`; the chosen orientation selects `n = 1`. -/
theorem faithful_character (hC : Cited.RealCharacters) {Astar : ℝ} (hA : 0 < Astar)
    (χ : ℝ → ℂ) (hχc : Continuous χ) (hχm : ∀ a b, χ (a + b) = χ a * χ b)
    (hχu : ∀ a, ‖χ a‖ = 1) (hdesc : ∀ a, χ (a + Astar) = χ a)
    (hfaith : ∀ a, χ a = 1 → ∃ m : ℤ, a = m * Astar) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ a, χ a = Complex.exp (2 * Real.pi * Complex.I * ((n * a / Astar : ℝ) : ℂ)) := by
  obtain ⟨lam, hlam⟩ := hC χ hχc hχm hχu
  -- descent: `exp(i λ A_*) = 1`, so `λ A_* = 2π n`
  have h1 : χ Astar = 1 := by
    have := hdesc 0
    rw [zero_add] at this
    have h0 : χ 0 = 1 := by
      have := hχm 0 0
      rw [add_zero] at this
      have hne : χ 0 ≠ 0 := by
        intro h; have := hχu 0; rw [h, norm_zero] at this; exact zero_ne_one this
      exact (mul_right_eq_self₀.mp this.symm).resolve_right hne
    rw [this, h0]
  rw [hlam, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hlamn : lam * Astar = n * (2 * Real.pi) := by
    have : Complex.I * ((lam * Astar : ℝ) : ℂ) = Complex.I * ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero this
  have hform : ∀ a, χ a = Complex.exp (2 * Real.pi * Complex.I * ((n * a / Astar : ℝ) : ℂ)) :=
    fun a => by
      rw [hlam]; congr 1
      have : lam = n * (2 * Real.pi) / Astar := by field_simp; linarith
      rw [this]; push_cast; ring
  refine ⟨n, ?_, hform⟩
  apply (QEG.PaperII.char_faithful_iff Astar hA n).mp
  intro x hx
  exact hfaith x (by rw [hform]; exact hx)

end QEG.PaperI
