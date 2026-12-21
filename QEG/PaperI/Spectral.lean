module

public import QEG.PaperI.Reciprocity
public import QEG.FPGeneral

/-!
# Paper I, §4: minimal spectral content, flatness, the Fierz–Pauli symbol

* Proposition «Zeros count independent linear history data»: `kernel_comp_injective` (a zero-free
  factor changes no homogeneous history datum), `oscillatory_pair`, `exponential_pair`,
  `history_degree` (the history operator `∏ (∂² + z_j)^{m_j}` has degree `2 Σ m_j`; the dimension
  of the solution space of a constant-coefficient equation equals its degree, cited).
* Theorem «Minimal spectral closure»: `minimal_spectral_closure` (pole content one, through part
  (ii) of minimal closure) and `zero_ratio_coupling` (the ratio of two zeros is a continuous
  invariant of the rescaling of the history coordinate, not locally constant: a coupling).
* Lemma «Refinement dilation of carrier states»: `leviCivita_scale`, `mul_char_rpow`,
  `action_dilation_power`, `stationary_dilation`.
* Corollary «The unmarked stationary carrier is flat»: `scalar_curvature_zero`,
  `flat_of_constant_curvature`, `no_cosmological_term`.
* Lemma «Relabelling-invariant analytic tensor symbol»: `symbol_zero_order` (`𝕂₀ = 0`),
  `symbol_odd_zero`, `symbol_fierz_pauli` (with the first fundamental theorem for `O(G)`, cited).
* Proposition «The analytic one-pole tangent is quadratic»: `one_pole_factor`.
* Lemma «History parity and the one-pole normal form»: `even_symbol`, `one_pole_normal_form`.
* Corollary «The scale-free primitive Hessian is the local Fierz–Pauli form»:
  `scale_free_quadratic`.
-/

@[expose] public section

namespace QEG.PaperI

open Filter Topology Polynomial Matrix

/-! ## Zeros count independent linear history data -/

/-- **A zero-free factor changes no homogeneous history datum**: composing the history operator
with an injective (invertible) factor leaves its kernel unchanged. -/
theorem kernel_comp_injective {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z] (P : X →ₗ[ℝ] Y) (F : Y →ₗ[ℝ] Z)
    (hF : Function.Injective F) : LinearMap.ker (F ∘ₗ P) = LinearMap.ker P := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h; exact hF (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

/-- **A simple positive zero gives an oscillatory pair**: `cos(√z s)`, `sin(√z s)` solve
`ü + z u = 0`. -/
theorem oscillatory_pair {z : ℝ} (hz : 0 < z) (a b s : ℝ) :
    HasDerivAt (fun s => a * Real.cos (Real.sqrt z * s) + b * Real.sin (Real.sqrt z * s))
      (-a * Real.sqrt z * Real.sin (Real.sqrt z * s) + b * Real.sqrt z * Real.cos (Real.sqrt z * s)) s ∧
    HasDerivAt (fun s => -a * Real.sqrt z * Real.sin (Real.sqrt z * s) +
        b * Real.sqrt z * Real.cos (Real.sqrt z * s))
      (-z * (a * Real.cos (Real.sqrt z * s) + b * Real.sin (Real.sqrt z * s))) s := by
  have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz.le
  have hl := (hasDerivAt_id s).const_mul (Real.sqrt z)
  simp only [id, mul_one] at hl
  constructor
  · convert ((hl.cos.const_mul a).add (hl.sin.const_mul b)) using 1; ring
  · convert ((hl.sin.const_mul (-a * Real.sqrt z)).add (hl.cos.const_mul (b * Real.sqrt z)))
      using 1
    linear_combination (a * Real.cos (Real.sqrt z * s) + b * Real.sin (Real.sqrt z * s)) * hsq

/-- **A simple negative zero gives an exponential pair**: `e^{±√(−z) s}` solve `ü + z u = 0`. -/
theorem exponential_pair {z : ℝ} (hz : z < 0) (a b s : ℝ) :
    HasDerivAt (fun s => a * Real.exp (Real.sqrt (-z) * s) + b * Real.exp (-Real.sqrt (-z) * s))
      (a * Real.sqrt (-z) * Real.exp (Real.sqrt (-z) * s) -
        b * Real.sqrt (-z) * Real.exp (-Real.sqrt (-z) * s)) s ∧
    HasDerivAt (fun s => a * Real.sqrt (-z) * Real.exp (Real.sqrt (-z) * s) -
        b * Real.sqrt (-z) * Real.exp (-Real.sqrt (-z) * s))
      (-z * (a * Real.exp (Real.sqrt (-z) * s) + b * Real.exp (-Real.sqrt (-z) * s))) s := by
  have hsq : Real.sqrt (-z) * Real.sqrt (-z) = -z := Real.mul_self_sqrt (by linarith)
  have h1 := (hasDerivAt_id s).const_mul (Real.sqrt (-z))
  have h2 := (hasDerivAt_id s).const_mul (-Real.sqrt (-z))
  simp only [id, mul_one] at h1 h2
  constructor
  · convert ((h1.exp.const_mul a).add (h2.exp.const_mul b)) using 1; ring
  · convert ((h1.exp.const_mul (a * Real.sqrt (-z))).sub (h2.exp.const_mul (b * Real.sqrt (-z))))
      using 1
    linear_combination (-(a * Real.exp (Real.sqrt (-z) * s) + b * Real.exp (-Real.sqrt (-z) * s))) * hsq

/-- **The history operator of the zeros `z_j` with multiplicities `m_j`** has degree `2 Σ m_j`. -/
theorem history_degree {ι : Type*} (s : Finset ι) (z : ι → ℝ) (m : ι → ℕ) :
    (∏ j ∈ s, (X ^ 2 + C (z j)) ^ m j).natDegree = 2 * ∑ j ∈ s, m j := by
  rw [natDegree_prod _ _ fun j _ => pow_ne_zero _ (X_pow_add_C_ne_zero (by norm_num) _)]
  simp only [natDegree_pow, natDegree_X_pow_add_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Linear constant-coefficient equations** (classical; cited): the solution space of
`p(∂_s) u = 0` for a real polynomial `p ≠ 0` of degree `d` has dimension `d`. -/
def Cited.ConstantCoefficientDimension : Prop :=
  ∀ p : ℝ[X], p ≠ 0 → ∃ (B : Fin p.natDegree → ℝ → ℝ), LinearIndependent ℝ B ∧
    ∀ u : ℝ → ℝ, (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ ∀ s, (∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * iteratedDeriv i u s) = 0) ↔ u ∈ Submodule.span ℝ (Set.range B)

/-- **History data of a symbol with zeros `z_j` of multiplicities `m_j`**: with the classical
dimension theorem, the smooth solutions of the history equation `∏ (∂² + z_j)^{m_j} u = 0` form the
span of `2 Σ m_j` linearly independent histories. -/
theorem history_data_count (hODE : Cited.ConstantCoefficientDimension) {ι : Type*}
    (s : Finset ι) (z : ι → ℝ) (m : ι → ℕ) :
    let p := ∏ j ∈ s, (X ^ 2 + C (z j)) ^ m j
    ∃ B : Fin (2 * ∑ j ∈ s, m j) → ℝ → ℝ, LinearIndependent ℝ B ∧
      ∀ u : ℝ → ℝ, (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ ∀ t, (∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * iteratedDeriv i u t) = 0) ↔ u ∈ Submodule.span ℝ (Set.range B) := by
  intro p
  have hp : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_pow_add_C_ne_zero (by norm_num) _)
  obtain ⟨B, hB, hsol⟩ := hODE _ hp
  have hd : p.natDegree = 2 * ∑ j ∈ s, m j := history_degree s z m
  refine ⟨fun i => B (Fin.cast hd.symm i), hB.comp _ (Fin.cast_injective _), fun u => ?_⟩
  rw [hsol u]
  have hsurj : Function.Surjective (Fin.cast hd.symm) := fun i => ⟨Fin.cast hd i, by simp⟩
  have : Set.range (fun i => B (Fin.cast hd.symm i)) = Set.range B :=
    Function.Surjective.range_comp hsurj B
  rw [this]

/-! ## Minimal spectral closure -/

/-- The one-pole history operator `u ↦ ü + z u`. -/
noncomputable def poleOp (z : ℝ) (u : ℝ → ℝ) : ℝ → ℝ := fun s => deriv (deriv u) s + z * u s

/-- The history operator of a list of zeros `∏ (∂² + z_i)`. -/
noncomputable def histOp (zs : List ℝ) (u : ℝ → ℝ) : ℝ → ℝ := zs.foldr poleOp u

theorem deriv_cos_mul (k r : ℝ) :
    deriv (fun s => k * Real.cos (r * s)) = fun s => -(k * r) * Real.sin (r * s) := by
  funext s
  have := (((hasDerivAt_id s).const_mul r).cos).const_mul k
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

theorem deriv_sin_mul (k r : ℝ) :
    deriv (fun s => k * Real.sin (r * s)) = fun s => (k * r) * Real.cos (r * s) := by
  funext s
  have := (((hasDerivAt_id s).const_mul r).sin).const_mul k
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

/-- A pole operator acts on the oscillation `k cos(r s)` by the factor `z − r²`. -/
theorem poleOp_cos (z k r : ℝ) :
    poleOp z (fun s => k * Real.cos (r * s)) = fun s => (k * (z - r ^ 2)) * Real.cos (r * s) := by
  funext s
  simp only [poleOp, deriv_cos_mul]
  have : deriv (fun s => -(k * r) * Real.sin (r * s)) = fun s => (-(k * r) * r) * Real.cos (r * s) :=
    deriv_sin_mul _ r
  rw [this]; ring

/-- The history operator of `zs` acts on `cos(r s)` by `∏ (z − r²)`. -/
theorem histOp_cos (zs : List ℝ) (r : ℝ) :
    histOp zs (fun s => Real.cos (r * s)) =
      fun s => (zs.map (fun z => z - r ^ 2)).prod * Real.cos (r * s) := by
  induction zs with
  | nil => funext s; simp [histOp]
  | cons z zs ih =>
    have e : histOp (z :: zs) (fun s => Real.cos (r * s)) =
        poleOp z (histOp zs (fun s => Real.cos (r * s))) := rfl
    rw [e, ih, poleOp_cos]
    funext s; simp only [List.map_cons, List.prod_cons]; ring

/-- The empty history operator is the identity. -/
theorem histOp_nil (u : ℝ → ℝ) : histOp [] u = u := rfl

/-- Candidate primitive symbols: finitely many simple positive zeros. -/
def PoleCand : Type := {zs : List ℝ // zs.Nodup ∧ ∀ z ∈ zs, 0 < z}

/-- **The pole-count grading, derived.** Level `j` is closed when some candidate with `j` zeros
carries a nontrivial homogeneous history (the propagating operation requires one); a candidate
`a` is a level-`j` subresponse with free coordinates when it carries a history that its first
`j` zeros do not carry. -/
noncomputable def poleGrading : Graded PoleCand where
  gr a := a.1.length
  closed j := ∃ a : PoleCand, a.1.length = j ∧ ∃ u : ℝ → ℝ, u ≠ 0 ∧ histOp a.1 u = 0
  freeOver a j := ∃ u : ℝ → ℝ, histOp a.1 u = 0 ∧ histOp (a.1.take j) u ≠ 0
  factor j k _ hjk a ha := by
    obtain ⟨zs, hnd, hpos⟩ := a
    simp only at ha ⊢
    -- the history `cos(√z s)` of the zero `z = zs[j]`, not among the first `j` zeros
    have hj : j < zs.length := by omega
    set z := zs.get ⟨j, hj⟩
    refine ⟨fun s => Real.cos (Real.sqrt z * s), ?_, ?_⟩
    · rw [histOp_cos]
      have hz : 0 < z := hpos z (List.get_mem _ _)
      have hmem : z ∈ zs := List.get_mem _ _
      have : (zs.map fun w => w - Real.sqrt z ^ 2).prod = 0 := by
        rw [List.prod_eq_zero_iff]
        exact List.mem_map.mpr ⟨z, hmem, by rw [Real.sq_sqrt hz.le, sub_self]⟩
      funext s; simp [this]
    · rw [histOp_cos]
      have hz : 0 < z := hpos z (List.get_mem _ _)
      have hprod : ((zs.take j).map fun w => w - Real.sqrt z ^ 2).prod ≠ 0 := by
        rw [Ne, List.prod_eq_zero_iff]
        rintro hmem
        obtain ⟨w, hw, hw0⟩ := List.mem_map.mp hmem
        rw [Real.sq_sqrt hz.le, sub_eq_zero] at hw0
        subst hw0
        -- `zs[j]` occurs among the first `j` entries: impossible for a list without repetition
        obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hw
        rw [List.length_take] at hi
        have hi' : i < j := lt_of_lt_of_le hi (min_le_left _ _)
        have heq : zs[i] = zs[j] := by
          simpa [List.getElem_take, z] using hiw
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      intro h0
      have := congrFun h0 0
      simp only [mul_zero, Real.cos_zero, mul_one, Pi.zero_apply] at this
      exact hprod this

/-- **Level `j` is closed exactly when `j ≥ 1`** (derived: a candidate with no zero carries only
the zero history; one positive zero carries `cos(√z s)`). -/
theorem poleGrading_closed_iff (j : ℕ) : poleGrading.closed j ↔ 1 ≤ j := by
  constructor
  · rintro ⟨⟨zs, hnd, hpos⟩, hlen, u, hu, hh⟩
    by_contra hj
    have : zs = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst this
    exact hu (by simpa [histOp_nil] using hh)
  · intro hj
    let zs : List ℝ := List.map (fun i : ℕ => (i : ℝ) + 1) (List.range j)
    have hnd : zs.Nodup := (List.nodup_range).map (fun a b h => by
      have : (a : ℝ) = b := by linarith
      exact_mod_cast this)
    have hpos : ∀ z ∈ zs, 0 < z := by
      intro z hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    refine ⟨⟨zs, hnd, hpos⟩, by simp [zs], fun s => Real.cos (1 * s), ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [histOp_cos]
      have hmem : (1 : ℝ) ∈ zs := List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by norm_num⟩
      have : (zs.map fun w => w - (1 : ℝ) ^ 2).prod = 0 :=
        List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨1, hmem, by norm_num⟩)
      funext s; rw [this, zero_mul]; rfl

/-- **Theorem «Minimal spectral closure».** The primitive unmarked realization of the propagating
block has exactly one simple pole pair. -/
theorem minimal_spectral_closure {a : PoleCand} (ha : poleGrading.PrimitiveUnmarked a) :
    a.1.length = 1 := by
  classical
  have hne : ∃ j, 0 < j ∧ poleGrading.closed j := ⟨1, one_pos, (poleGrading_closed_iff 1).mpr le_rfl⟩
  have h := first_closed_level poleGrading hne ha
  have h1 : Nat.find (p := fun j => 0 < j ∧ poleGrading.closed j) hne = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨one_pos, (poleGrading_closed_iff 1).mpr le_rfl⟩
    · exact (Nat.find_spec (p := fun j => 0 < j ∧ poleGrading.closed j) hne).1
  exact h.trans h1

/-- **The ratio of two zeros is a coupling.** The history coordinate is fixed up to a positive
factor, which rescales `z`; the ratio `z₂/z₁` is invariant under the rescaling and takes a
continuum of values near any pair: it is a continuous invariant separating inequivalent
realizations. -/
theorem zero_ratio_coupling (z₁ z₂ : ℝ) (hz₁ : z₁ ≠ 0) (lam : ℝ) (hlam : 0 < lam) :
    (lam * z₂) / (lam * z₁) = z₂ / z₁ ∧
      ¬ ∀ᶠ w in 𝓝 z₂, w / z₁ = z₂ / z₁ := by
  refine ⟨by field_simp, fun h => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  have := hball (show dist (z₂ + ε / 2) z₂ < ε by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  field_simp at this
  linarith

/-! ## Refinement dilation of carrier states -/

section Dilation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open QEG.Naturality

/-- **A constant factor leaves the Levi-Civita connection unchanged.** -/
theorem leviCivita_scale (J : Jet ι) (hJ : J.g.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    leviCivita ⟨c • J.g, fun k a b => c * J.dg k a b⟩ = leviCivita J := by
  have hinv : (c • J.g)⁻¹ = c⁻¹ • J.g⁻¹ := by
    have := Matrix.inv_smul' (k := Units.mk0 c hc) (h := isUnit_iff_ne_zero.mpr hJ)
    simpa [Units.smul_def] using this
  funext ρ μ ν
  simp only [leviCivita, hinv]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- **The scalar curvature scales by `λ⁻²`**: the contraction with `(λ² G)⁻¹ = λ⁻² G⁻¹` of an
unchanged Ricci tensor. -/
theorem scalar_dilation (Ginv Ric : Matrix ι ι ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ((lam ^ 2)⁻¹ • Ginv * Ric).trace = (lam ^ 2)⁻¹ * (Ginv * Ric).trace := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end Dilation

/-- **A continuous multiplicative character of the positive reals is a power.** -/
theorem mul_char_rpow (c : ℝ → ℝ) (hc1 : c 1 = 1) (hmul : ∀ s t, 0 < s → 0 < t → c (s * t) = c s * c t)
    (hcont : ContinuousOn c (Set.Ioi 0)) (hne : ∀ t, 0 < t → c t ≠ 0) :
    ∃ p : ℝ, ∀ t, 0 < t → c t = t ^ p := by
  have hpos : ∀ t, 0 < t → 0 < c t := fun t ht => by
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h := hmul _ _ hs hs
    rw [Real.mul_self_sqrt ht.le] at h
    rw [h]; exact mul_self_pos.mpr (hne _ hs)
  set ψ : ℝ →+ ℝ :=
    { toFun := fun σ => Real.log (c (Real.exp σ))
      map_zero' := by simp [hc1]
      map_add' := fun a b => by
        rw [Real.exp_add, hmul _ _ (Real.exp_pos a) (Real.exp_pos b),
          Real.log_mul (hpos _ (Real.exp_pos a)).ne' (hpos _ (Real.exp_pos b)).ne'] }
  have hψc : Continuous ψ := by
    show Continuous fun σ => Real.log (c (Real.exp σ))
    exact (Real.continuousOn_log.comp hcont fun t ht => (hpos t ht).ne').comp_continuous
      Real.continuous_exp fun σ => Real.exp_pos σ
  refine ⟨ψ 1, fun t ht => ?_⟩
  have hψ : ψ (Real.log t) = ψ 1 * Real.log t := by
    have := map_real_smul ψ hψc (Real.log t) 1
    simpa [smul_eq_mul, mul_comm] using this
  have h1 : Real.log (c t) = ψ 1 * Real.log t := by
    simpa [ψ, Real.exp_log ht] using hψ
  rw [Real.rpow_def_of_pos ht, mul_comm, ← h1, Real.exp_log (hpos t ht)]

/-- **Lemma «Refinement dilation of carrier states», the action.** If a common dilation of all
increments changes no ratio of values of the carrier law (no dimensional ruler),
`Δ𝒮 ∘ σ_λ = c(λ) Δ𝒮` with `c` continuous; then `c(λ) = λ^p`. -/
theorem action_dilation_power {X : Type*} (σ : ℝ → X → X) (hσ : ∀ s t x, σ (s * t) x = σ s (σ t x))
    (hσ1 : ∀ x, σ 1 x = x) (ΔS : X → ℝ) (c : ℝ → ℝ) (hc : ∀ t, 0 < t → ∀ x, ΔS (σ t x) = c t * ΔS x)
    (hcont : ContinuousOn c (Set.Ioi 0)) {x₀ : X} (hx₀ : ΔS x₀ ≠ 0) :
    ∃ p : ℝ, ∀ t, 0 < t → ∀ x, ΔS (σ t x) = t ^ p * ΔS x := by
  have hc1 : c 1 = 1 := by
    have := hc 1 one_pos x₀; rw [hσ1] at this
    exact (mul_eq_right₀ hx₀).mp this.symm
  have hmul : ∀ s t, 0 < s → 0 < t → c (s * t) = c s * c t := fun s t hs ht => by
    have h1 := hc (s * t) (mul_pos hs ht) x₀
    rw [hσ, hc s hs, hc t ht] at h1
    exact mul_right_cancel₀ hx₀ (by rw [← h1]; ring)
  have hne : ∀ t, 0 < t → c t ≠ 0 := fun t ht h0 => by
    have h := hmul t t⁻¹ ht (inv_pos.mpr ht)
    rw [mul_inv_cancel₀ ht.ne', hc1, h0, zero_mul] at h
    exact one_ne_zero h
  obtain ⟨p, hp⟩ := mul_char_rpow c hc1 hmul hcont hne
  exact ⟨p, fun t ht x => by rw [hc t ht, hp t ht]⟩

/-- **Dilations map stationary states to stationary states**: `D𝒮_{σ_λ G} ∘ Dσ_λ = λ^p D𝒮_G`
vanishes exactly when `D𝒮_G` does. -/
theorem stationary_dilation {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (S : C → ℝ)
    (p lam : ℝ) (hlam : 0 < lam) (G : C) (dS dSσ : C →L[ℝ] ℝ) (Dσ : C →L[ℝ] C)
    (hchain : dSσ.comp Dσ = (lam ^ p) • dS) (hDσ : Function.Surjective Dσ) :
    dSσ = 0 ↔ dS = 0 := by
  have hpow : lam ^ p ≠ 0 := (Real.rpow_pos_of_pos hlam p).ne'
  constructor
  · intro h; rw [h, ContinuousLinearMap.zero_comp] at hchain
    exact (smul_eq_zero.mp hchain.symm).resolve_left hpow
  · intro h
    ext v
    obtain ⟨w, rfl⟩ := hDσ v
    have := congrArg (fun L => L w) hchain
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, h,
      ContinuousLinearMap.zero_apply, smul_zero] at this
    simpa using this

/-! ## The unmarked stationary carrier is flat -/

/-- **The scalar curvature of the unmarked stationary state vanishes.** The states `σ_λ Ḡ` have
scalar curvature `λ⁻² R̄`. A nonzero `R̄` fixes a comparison length `|R̄|^{-1/2}`, a dimensional
ruler; the unmarked state is therefore fixed, up to isometry, by every dilation, and an isometry
invariant `R̄` with `R̄ = λ⁻² R̄` for `λ = 2` vanishes. -/
theorem scalar_curvature_zero {X : Type*} (σ : ℝ → X → X) (iso : X → X → Prop)
    (R : X → ℝ) (hR : ∀ x y, iso x y → R x = R y) (hscale : ∀ t, 0 < t → ∀ x, R (σ t x) = t⁻¹ ^ 2 * R x)
    {G : X} (hphys : ∀ t, 0 < t → iso (σ t G) G) : R G = 0 := by
  have h := hR _ _ (hphys 2 two_pos)
  rw [hscale 2 two_pos] at h
  nlinarith [h]

/-- **The first fundamental theorem for orthogonal groups, curvature tensors** (cited): an
`O(G)`-invariant algebraic curvature tensor is a multiple of the constant-curvature tensor
`G_{ac}G_{bd} − G_{ad}G_{bc}`. -/
def Cited.FFTCurvature : Prop :=
  ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (Rm : Fin n → Fin n → Fin n → Fin n → ℝ),
    Gᵀ = G → G.det ≠ 0 →
    (∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ * G * A = G → ∀ a b c d,
      ∑ a' , ∑ b', ∑ c', ∑ d', A a' a * A b' b * A c' c * A d' d * Rm a' b' c' d' = Rm a b c d) →
    (∀ a b c d, Rm a b c d = -Rm b a c d) → (∀ a b c d, Rm a b c d = Rm c d a b) →
    (∀ a b c d, Rm a b c d + Rm a c d b + Rm a d b c = 0) →
    ∃ κ : ℝ, ∀ a b c d, Rm a b c d = κ * (G a c * G b d - G a d * G b c)

/-- **A constant-curvature tensor with vanishing scalar curvature is flat** (`D ≥ 2`): the scalar
curvature of `κ (G_{ac}G_{bd} − G_{ad}G_{bc})` is `κ D (D − 1)`. -/
theorem flat_of_constant_curvature {D : ℕ} (hD : 2 ≤ D) (κ : ℝ)
    (hR : κ * (D * (D - 1) : ℝ) = 0) : κ = 0 := by
  have h1 : (D : ℝ) * (D - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have : (0 : ℝ) < D * (D - 1) := by nlinarith
    exact this.ne'
  exact (mul_eq_zero.mp hR).resolve_right h1

/-- **No cosmological term.** At a flat state the first variation of the action is a translation-
and `O(G)`-invariant symmetric tensor density, `Λ G⁻¹ μ_G`; stationarity gives `Λ = 0`. -/
theorem no_cosmological_term {ι : Type*} [Fintype ι] (Ginv : Matrix ι ι ℝ) (hG : Ginv ≠ 0)
    (Λ : ℝ) (hstat : Λ • Ginv = 0) : Λ = 0 :=
  (smul_eq_zero.mp hstat).resolve_right hG

/-! ## The relabelling-invariant analytic tensor symbol -/

section Symbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetric product `k ⊙ ζ = k ζᵀ + ζ kᵀ`. -/
def symProd (k ζ : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun a b => k a * ζ b + ζ a * k b

/-- **`𝕂₀ = 0`.** A linear map on symmetric tensors annihilating every `k ⊙ ζ` vanishes: the
products `e_a ⊙ e_b` span the symmetric tensors. -/
theorem symbol_zero_order {W : Type*} [AddCommGroup W] [Module ℝ W]
    (K₀ : Matrix ι ι ℝ →ₗ[ℝ] W) (hK : ∀ k ζ, K₀ (symProd k ζ) = 0) (H : Matrix ι ι ℝ)
    (hH : Hᵀ = H) : K₀ H = 0 := by
  have hdecomp : H = ∑ a, ∑ b, (H a b / 2) • symProd (Pi.single a 1) (Pi.single b 1) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, symProd, Matrix.of_apply, Pi.single_apply,
      smul_eq_mul]
    have hs : H j i = H i j := by
      have := congrFun (congrFun hH i) j; simpa [Matrix.transpose_apply] using this
    simp only [mul_add, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, hs]
  rw [hdecomp]
  simp only [map_sum, map_smul, hK, smul_zero, Finset.sum_const_zero]

/-- **Odd terms vanish.** `−1 ∈ O(G)` acts trivially on symmetric tensors and by `−1` on `k`, so the
symbol is even; a homogeneous term of odd degree `n` is then zero. -/
theorem symbol_odd_zero {W : Type*} [AddCommGroup W] [Module ℝ W] (Kn : (ι → ℝ) → W) (n : ℕ)
    (hodd : Odd n) (hhom : ∀ (t : ℝ) k, Kn (t • k) = t ^ n • Kn k) (heven : ∀ k, Kn (-k) = Kn k)
    (k : ι → ℝ) : (2 : ℝ) • Kn k = 0 := by
  have h := hhom (-1) k
  rw [neg_one_smul, heven, hodd.neg_one_pow, neg_one_smul] at h
  rw [two_smul]
  nth_rewrite 1 [h]
  exact neg_add_cancel _

open QEG.TT QEG.FPGeneral

/-- **`𝕂₂ = c 𝕂_FP`.** By the first fundamental theorem of invariant theory for `O(G)` (cited), an
`O(G)`-equivariant symmetric bilinear symbol on `Sym²` quadratic in `k` is a combination of the four
contractions whose diagonal is `QEG.FPGeneral.Lgen`. Relabelling invariance of the second variation, `𝕂₂(k)(k ⊙ ζ) = 0`, is the
symbol of invariance under `δ₀ h = 2∂_(μ ζ_ν)`, and on the four contractions it leaves the
one-dimensional Fierz–Pauli line `(−1, 2, −2, 1)`. -/
theorem symbol_fierz_pauli {n : ℕ} (a : Fin 4 → ℝ)
    (hinv : ∀ (k ξ : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      Lgen (M := Gm n) a k (H + gaugeM k ξ) - Lgen (M := Gm n) a k H -
        Lgen (M := Gm n) a k (gaugeM k ξ) = 0) :
    a = ![-a 3, 2 * a 3, -2 * a 3, a 3] := by
  obtain ⟨h0, h1, h2⟩ := fp_unique_null a hinv
  funext i; fin_cases i <;> simp [h0, h1, h2]

end Symbol

/-! ## The analytic one-pole tangent and the normal form -/

/-- **Proposition «The analytic one-pole tangent is quadratic».** A real analytic scalar germ
`Φ` with a simple zero at `0` is `Φ(q) = q U(q)` with `U` analytic and `U(0) ≠ 0`. -/
theorem one_pole_factor {Φ : ℝ → ℝ} (hΦ : AnalyticAt ℝ Φ 0)
    (hsimple : analyticOrderAt Φ 0 = (1 : ℕ)) :
    ∃ U : ℝ → ℝ, AnalyticAt ℝ U 0 ∧ U 0 ≠ 0 ∧ ∀ᶠ q in 𝓝 0, Φ q = q * U q := by
  obtain ⟨U, hU, hU0, hΦU⟩ := hΦ.analyticOrderAt_eq_natCast.mp hsimple
  exact ⟨U, hU, hU0, hΦU.mono fun q hq => by simpa using hq⟩

/-- **Lemma «History parity», evenness.** A reflection fixing the transverse covector and
reversing the history covector, `(ω, k_⊥) ↦ (−ω, k_⊥)`, is a relabelling; stage-wise naturality
makes the symbol invariant under it, and an invariant symbol is a function of `ω²`. -/
theorem even_symbol {E W : Type*} (K : ℝ × E → W)
    (hnat : ∀ ω k, K (-ω, k) = K (ω, k)) :
    ∃ F : ℝ × E → W, ∀ ω k, K (ω, k) = F (ω ^ 2, k) := by
  refine ⟨fun p => K (Real.sqrt p.1, p.2), fun ω k => ?_⟩
  simp only [Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 ω with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, hnat]

/-- **The one-pole normal form.** A symbol in `z = ω²` with one simple zero `z_*` is, after
multiplication by the invertible dressing `F⁻¹`, `z − z_*`: on the reduced block `M ω² − K` with
`M = 1`, `K = z_*`. -/
theorem one_pole_normal_form (Φ F : ℝ → ℝ) (zs : ℝ) (hΦ : ∀ z, Φ z = (z - zs) * F z)
    (hF : ∀ z, F z ≠ 0) (ω : ℝ) : Φ (ω ^ 2) / F (ω ^ 2) = 1 * ω ^ 2 - zs := by
  rw [hΦ, mul_div_assoc, div_self (hF _), mul_one, one_mul]

/-- **Corollary «The scale-free primitive Hessian is the local Fierz–Pauli form».** On a block,
`Φ(q) = q U(q)` with `U` continuous and `U(0) ≠ 0`; if the symbol is homogeneous,
`Φ(μ q) = μ^m Φ(q)` for `μ > 0` (from `𝕂(λk) = λ^{D−p} 𝕂(k)`, `m = (D − p)/2`), then `m = 1` and
`U` is constant: the exponent is `p = D − 2` and the dressing is trivial. -/
theorem scale_free_quadratic (Φ U : ℝ → ℝ) (hΦ : ∀ q, Φ q = q * U q) (hU : ContinuousAt U 0)
    (hU0 : U 0 ≠ 0) (m : ℝ) (hhom : ∀ μ, 0 < μ → ∀ q, Φ (μ * q) = μ ^ m * Φ q) :
    m = 1 ∧ ∀ q, q ≠ 0 → U q = U 0 := by
  -- `U (μ q) = μ^{m-1} U q` for `q ≠ 0`
  have hUhom : ∀ μ, 0 < μ → ∀ q, q ≠ 0 → U (μ * q) = μ ^ (m - 1) * U q := fun μ hμ q hq => by
    have h := hhom μ hμ q
    rw [hΦ, hΦ] at h
    have hμq : μ * q ≠ 0 := mul_ne_zero hμ.ne' hq
    have : μ * q * U (μ * q) = μ * q * (μ ^ (m - 1) * U q) := by
      rw [h, Real.rpow_sub hμ, Real.rpow_one]; field_simp
    exact mul_left_cancel₀ hμq this
  -- letting `μ → 0⁺` with `q = 1`: `U(μ) → U(0) ≠ 0`, so `μ^{m-1} U 1` has a nonzero limit
  have hlim : Tendsto (fun μ : ℝ => U (μ * 1)) (𝓝[>] 0) (𝓝 (U 0)) := by
    have : Tendsto (fun μ : ℝ => μ * 1) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const (1 : ℝ)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact hU.tendsto.comp this
  have hU1 : U 1 ≠ 0 := by
    intro h1
    have h2 : ∀ μ, 0 < μ → U (μ * 1) = 0 := fun μ hμ => by rw [hUhom μ hμ 1 one_ne_zero, h1, mul_zero]
    have : Tendsto (fun μ : ℝ => U (μ * 1)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun μ hμ => (h2 μ hμ).symm)
    exact hU0 (tendsto_nhds_unique hlim this)
  have hm : m = 1 := by
    by_contra hm1
    have hpow : Tendsto (fun μ : ℝ => μ ^ (m - 1)) (𝓝[>] 0) (𝓝 (U 0 / U 1)) := by
      refine (hlim.div_const (U 1)).congr' (eventually_nhdsWithin_of_forall fun μ hμ => ?_)
      rw [hUhom μ hμ 1 one_ne_zero]; field_simp
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hm1) with hneg | hposm
    · -- `μ^{m-1} → +∞`
      have := tendsto_rpow_neg_nhdsGT_zero (show m - 1 < 0 by linarith)
      exact not_tendsto_nhds_of_tendsto_atTop this _ hpow
    · -- `μ^{m-1} → 0`, so `U 0 = 0`
      have h0 : Tendsto (fun μ : ℝ => μ ^ (m - 1)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (m - 1) (Or.inr hposm.le)).tendsto
        rw [Real.zero_rpow hposm.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := tendsto_nhds_unique hpow h0
      exact hU0 (by field_simp at this; simpa using this)
  refine ⟨hm, fun q hq => ?_⟩
  -- `U (μ q) = U q` for all `μ > 0`; continuity at `0` gives `U q = U 0`
  have hc : ∀ μ, 0 < μ → U (μ * q) = U q := fun μ hμ => by
    rw [hUhom μ hμ q hq, hm, sub_self, Real.rpow_zero, one_mul]
  have hlimq : Tendsto (fun μ : ℝ => U (μ * q)) (𝓝[>] 0) (𝓝 (U 0)) := by
    have : Tendsto (fun μ : ℝ => μ * q) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const q).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact hU.tendsto.comp this
  have : Tendsto (fun μ : ℝ => U (μ * q)) (𝓝[>] 0) (𝓝 (U q)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun μ hμ => (hc μ hμ).symm)
  exact tendsto_nhds_unique this hlimq

end QEG.PaperI
