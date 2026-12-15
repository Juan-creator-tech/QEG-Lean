module

public import Mathlib

@[expose] public section

/-!
# Paper II, Sections 4 and 5: admissible reparametrizations and the regular locus

* `admissible_generators`: an admissible reparametrization preserves the canonical source
  pairing, the variational action up to the action scale `σ`, the unit-flux phase and the
  field itself. On uniform positive rescalings these conditions force every transformation
  law of the list of Definition 4.x: the list is a theorem.
* `regular_locus_open_dense`: for a lower semicontinuous bounded rank function, the locus
  where the rank is locally constant is open and dense. With the rank of the reconstructed
  carrier and of its pole family, this is `M_reg`.
-/

namespace QEG.PaperII

/-- **The transformation laws of an admissible reparametrization are forced.**
Inputs: the passive rescalings `A' = aA`, `x' = ℓx`, `Φ' = fΦ`, `e' = m e`, `t' = τ t` and
the action scale `σ`; the preserved structures are the source pairings `J A`, `q Φ`, the
quadratic actions `c_A A²`, `κ ∫ |∇Φ|² d³x`, `∫ M q̇² dt`, the mode field `q e`, the phase
`ω t` and the unit-flux ratio `S/ħ`. -/
theorem admissible_generators {a f ℓ m σ τ : ℝ} (ha : 0 < a) (hf : 0 < f) (hl : 0 < ℓ)
    (hm : 0 < m) (hσ : 0 < σ) (hτ : 0 < τ)
    {A J J' cA cA' Φ q q' κ κ' qA qA' e M M' ω ω' t S S' ħ ħ' : ℝ}
    (hA : A ≠ 0) (hΦ : Φ ≠ 0) (hq : qA ≠ 0) (he : e ≠ 0) (ht : t ≠ 0) (hħ : ħ ≠ 0)
    (hpairA : J' * (a * A) = σ * (J * A))
    (hactA : cA' * (a * A) ^ 2 = σ * (cA * A ^ 2))
    (hpairΦ : q' * (f * Φ) = σ * (q * Φ))
    (hstat : κ' * (f / ℓ) ^ 2 * ℓ ^ 3 = σ * κ)
    (hfield : qA' * (m * e) = qA * e)
    (hkin : M' * (qA' / τ) ^ 2 * τ = σ * (M * qA ^ 2))
    (hphase : ω' * (τ * t) = ω * t)
    (hS : S' = σ * S) (hflux : S' / ħ' = S / ħ) (hS0 : S ≠ 0) :
    J' = σ * a⁻¹ * J ∧ cA' = σ * a⁻¹ ^ 2 * cA ∧ q' = σ * f⁻¹ * q ∧
    κ' = σ * f⁻¹ ^ 2 * ℓ⁻¹ * κ ∧ qA' = m⁻¹ * qA ∧ M' = σ * m ^ 2 * τ * M ∧
    ω' = τ⁻¹ * ω ∧ ħ' = σ * ħ := by
  have hqA' : qA' = m⁻¹ * qA := by
    have h1 : qA' = qA * e / (m * e) := by
      rw [eq_div_iff (mul_ne_zero hm.ne' he)]; exact hfield
    rw [h1]; field_simp
  refine ⟨?_, ?_, ?_, ?_, hqA', ?_, ?_, ?_⟩
  · have h1 : J' = σ * (J * A) / (a * A) := by
      rw [eq_div_iff (mul_ne_zero ha.ne' hA)]; exact hpairA
    rw [h1]; field_simp
  · have h1 : cA' = σ * (cA * A ^ 2) / (a * A) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 (mul_ne_zero ha.ne' hA))]; exact hactA
    rw [h1]; field_simp
  · have h1 : q' = σ * (q * Φ) / (f * Φ) := by
      rw [eq_div_iff (mul_ne_zero hf.ne' hΦ)]; exact hpairΦ
    rw [h1]; field_simp
  · have hc : (f / ℓ) ^ 2 * ℓ ^ 3 ≠ 0 := by positivity
    have h1 : κ' = σ * κ / ((f / ℓ) ^ 2 * ℓ ^ 3) := by
      rw [eq_div_iff hc, ← mul_assoc]; exact hstat
    rw [h1]; field_simp
  · have hc : (qA' / τ) ^ 2 * τ ≠ 0 := by
      rw [hqA']; have := inv_ne_zero hm.ne'; positivity
    have h1 : M' = σ * (M * qA ^ 2) / ((qA' / τ) ^ 2 * τ) := by
      rw [eq_div_iff hc, ← mul_assoc]; exact hkin
    rw [h1, hqA']; field_simp
  · have h1 : ω' = ω * t / (τ * t) := by
      rw [eq_div_iff (mul_ne_zero hτ.ne' ht)]; exact hphase
    rw [h1]; field_simp
  · rw [hS] at hflux
    have hħ' : ħ' ≠ 0 := by
      intro h0; rw [h0, div_zero] at hflux
      exact (div_ne_zero hS0 hħ) hflux.symm
    rw [div_eq_div_iff hħ' hħ] at hflux
    have := mul_left_cancel₀ hS0 (by linarith [hflux] : S * (σ * ħ) = S * ħ')
    linarith

/-- **The regular locus is open and dense.** -/
theorem regular_locus_open_dense {X : Type*} [TopologicalSpace X] (r : X → ℕ) (N : ℕ)
    (hlsc : ∀ k, IsOpen {x | k ≤ r x}) (hbd : ∀ x, r x ≤ N) :
    IsOpen {x | ∀ᶠ y in nhds x, r y = r x} ∧ Dense {x | ∀ᶠ y in nhds x, r y = r x} := by
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    have h2 := hx.eventually_nhds
    filter_upwards [h2, hx] with y hy hyx
    show ∀ᶠ z in nhds y, r z = r y
    filter_upwards [hy] with z hz
    rw [hz, hyx]
  · rw [dense_iff_inter_open]
    intro W hW ⟨w, hw⟩
    have hne : (r '' W).Nonempty := ⟨r w, w, hw, rfl⟩
    have hbdd : BddAbove (r '' W) := ⟨N, by rintro _ ⟨x, _, rfl⟩; exact hbd x⟩
    obtain ⟨y, hyW, hy⟩ := Nat.sSup_mem hne hbdd
    refine ⟨y, hyW, ?_⟩
    have hV : W ∩ {x | sSup (r '' W) ≤ r x} ∈ nhds y :=
      (hW.inter (hlsc _)).mem_nhds ⟨hyW, by show sSup (r '' W) ≤ r y; rw [hy]⟩
    filter_upwards [hV] with z hz
    have h1 : r z ≤ sSup (r '' W) := le_csSup hbdd ⟨z, hz.1, rfl⟩
    have h2 := hz.2
    simp only [Set.mem_setOf_eq] at h2
    omega

section Rank

open Module Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

/-- The rank of a finite family is at least `k` exactly when `k` of its vectors are
independent. -/
theorem le_rank_iff (v : ι → E) (k : ℕ) :
    k ≤ finrank ℝ (span ℝ (Set.range v)) ↔ ∃ s : Fin k → ι, LinearIndependent ℝ (v ∘ s) := by
  classical
  constructor
  · intro hk
    obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range v)
    have hfin : b.Finite := (Set.finite_range v).subset hbt
    haveI : Fintype b := hfin.fintype
    have hcard : finrank ℝ (span ℝ (Set.range v)) = Fintype.card b := by
      rw [← hspan, finrank_span_set_eq_card hli, Set.toFinset_card]
    rw [hcard] at hk
    let e : Fin k ↪ b := (Fin.castLEEmb hk).trans (Fintype.equivFin b).symm.toEmbedding
    have hpre : ∀ j, ∃ i, v i = ((e j : b) : E) := fun j => hbt (e j).2
    refine ⟨fun j => Classical.choose (hpre j), ?_⟩
    have heq : (v ∘ fun j => Classical.choose (hpre j)) = (fun x : b => (x : E)) ∘ e := by
      funext j; exact Classical.choose_spec (hpre j)
    rw [heq]
    exact hli.comp e e.injective
  · rintro ⟨s, hs⟩
    have h1 : finrank ℝ (span ℝ (Set.range (v ∘ s))) = k := by
      rw [finrank_span_eq_card hs, Fintype.card_fin]
    rw [← h1]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range s v))

/-- **The rank of a continuous family is lower semicontinuous.** -/
theorem rank_lsc {X : Type*} [TopologicalSpace X] (v : X → ι → E) (hv : Continuous v) (k : ℕ) :
    IsOpen {x | k ≤ finrank ℝ (span ℝ (Set.range (v x)))} := by
  have : {x | k ≤ finrank ℝ (span ℝ (Set.range (v x)))} =
      ⋃ s : Fin k → ι, {x | LinearIndependent ℝ (v x ∘ s)} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion]; exact le_rank_iff (v x) k
  rw [this]
  refine isOpen_iUnion fun s => ?_
  have hc : Continuous fun x => v x ∘ s :=
    continuous_pi fun j => (continuous_apply (s j)).comp hv
  exact isOpen_setOfPred_linearIndependent.preimage hc

/-- **The regular locus of a continuous family is open and dense**, with no further
hypothesis. -/
theorem regular_locus_of_family {X : Type*} [TopologicalSpace X] (v : X → ι → E)
    (hv : Continuous v) :
    IsOpen {x | ∀ᶠ y in nhds x, finrank ℝ (span ℝ (Set.range (v y))) =
        finrank ℝ (span ℝ (Set.range (v x)))} ∧
      Dense {x | ∀ᶠ y in nhds x, finrank ℝ (span ℝ (Set.range (v y))) =
        finrank ℝ (span ℝ (Set.range (v x)))} :=
  regular_locus_open_dense (fun x => finrank ℝ (span ℝ (Set.range (v x)))) (finrank ℝ E)
    (rank_lsc v hv) (fun x => Submodule.finrank_le _)

end Rank

end QEG.PaperII
