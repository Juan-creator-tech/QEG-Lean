module

public import Mathlib

/-!
# Paper III, Prop. 5.1: completeness of the resolved Weyl event algebra

For a `*`-closed set `S` of bounded operators on a complex Hilbert space whose only closed
invariant subspaces are `⊥` and `⊤` (the irreducibility of the regular Weyl representation),

* `selfAdjoint_scalar`: a self-adjoint operator commuting with `S` is a real scalar. If its spectrum
  had two points, two continuous functions `f, g` with `g·f = 0` and `f(A), g(A) ≠ 0` would make
  `ker g(A)` a closed invariant subspace that is neither `⊥` (it contains the range of `f(A)`) nor
  `⊤` (as `g(A) ≠ 0`). Only the continuous functional calculus is used;
* `commutant_eq_scalars` (Schur): `S' = ℂ·I`, through the real and imaginary parts;
* `bicommutant_eq_univ`: `S'' = B(H)` and `Proj(S'') = Proj(H)`.

With `RecordsBorn.spectral_plus_one` (`A_P = 2P - I` has `P` as its `+1` spectral projector),
every finite resolved event is a spectral event of the Weyl algebra.
-/

@[expose] public section

open ComplexConjugate ComplexStarModule

namespace QEG.PaperIII.Weyl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Irreducibility of a set of operators: its only closed invariant subspaces are `⊥` and `⊤`. -/
def Irreducible (S : Set (H →L[ℂ] H)) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a ∈ S, ∀ x ∈ K, a x ∈ K) → K = ⊥ ∨ K = ⊤

/-- Schur's lemma, self-adjoint case: a self-adjoint operator commuting with an irreducible set is
a real scalar. Two continuous functions with disjoint supports on its spectrum would give a
nontrivial closed invariant subspace, the kernel of one of them. -/
theorem selfAdjoint_scalar (S : Set (H →L[ℂ] H)) (hirr : Irreducible S)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hc : ∀ s ∈ S, Commute A s) :
    ∃ r : ℝ, A = algebraMap ℝ (H →L[ℂ] H) r := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨0, by ext x; exact Subsingleton.elim _ _⟩
  by_cases hsing : ∃ r : ℝ, spectrum ℝ A ⊆ {r}
  · obtain ⟨r, hr⟩ := hsing
    exact ⟨r, CFC.eq_algebraMap_of_spectrum_subset_singleton A r hr⟩
  exfalso
  push Not at hsing
  obtain ⟨a, ha⟩ : (spectrum ℝ A).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) (p := IsSelfAdjoint) A hA
  obtain ⟨b, hb, hab⟩ := Set.not_subset.mp (hsing a)
  have hab' : a ≠ b := fun h => hab (h ▸ rfl)
  -- order the two points
  obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q, p ∈ spectrum ℝ A ∧ q ∈ spectrum ℝ A ∧ p < q := by
    rcases lt_or_gt_of_ne hab' with h | h
    · exact ⟨a, b, ha, hb, h⟩
    · exact ⟨b, a, hb, ha, h⟩
  set m := (p + q) / 2
  set f : ℝ → ℝ := fun x => max (x - m) 0
  set g : ℝ → ℝ := fun x => max (m - x) 0
  have hfc : Continuous f := by fun_prop
  have hgc : Continuous g := by fun_prop
  have hfg : ∀ x, g x * f x = 0 := by
    intro x
    by_cases h : x ≤ m
    · simp [f, max_eq_right (by linarith : x - m ≤ 0)]
    · simp [g, max_eq_right (by linarith : m - x ≤ 0)]
  have hF : cfc f A ≠ 0 := by
    intro h0
    rw [← cfc_zero ℝ A, cfc_eq_cfc_iff_eqOn] at h0
    have := h0 hq
    simp only [f, Pi.zero_apply] at this
    have : q - m ≤ 0 := by rw [← this]; exact le_max_left _ _
    linarith [show m = (p + q) / 2 from rfl]
  have hG : cfc g A ≠ 0 := by
    intro h0
    rw [← cfc_zero ℝ A, cfc_eq_cfc_iff_eqOn] at h0
    have := h0 hp
    simp only [g, Pi.zero_apply] at this
    have : m - p ≤ 0 := by rw [← this]; exact le_max_left _ _
    linarith [show m = (p + q) / 2 from rfl]
  have hGF : cfc g A * cfc f A = 0 := by
    rw [← cfc_mul g f A, ← cfc_zero ℝ A, cfc_eq_cfc_iff_eqOn]
    intro x _; simp [hfg x]
  set K : Submodule ℂ H := LinearMap.ker (cfc g A : H →L[ℂ] H).toLinearMap
  have hK : IsClosed (K : Set H) := (cfc g A).isClosed_ker
  have hinv : ∀ s ∈ S, ∀ x ∈ K, s x ∈ K := by
    intro s hs x hx
    have hcomm : Commute (cfc g A) s := Commute.cfc_real (hc s hs) g
    simp only [K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have := congrArg (fun T : H →L[ℂ] H => T x) hcomm.eq
    change cfc g A (s x) = s (cfc g A x) at this
    rw [this, hx, map_zero]
  rcases hirr K hK hinv with hbot | htop
  · apply hF
    ext y
    have hy : cfc f A y ∈ K := by
      simp only [K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have := congrArg (fun T : H →L[ℂ] H => T y) hGF
      change cfc g A (cfc f A y) = 0 at this
      exact this
    rw [hbot] at hy
    simpa using hy
  · apply hG
    ext y
    have hy : y ∈ K := by rw [htop]; trivial
    simpa [K] using hy


/-- Schur's lemma: a `*`-closed irreducible set of operators has commutant `ℂ·I`. -/
theorem commutant_eq_scalars (S : Set (H →L[ℂ] H)) (hstar : ∀ a ∈ S, star a ∈ S)
    (hirr : Irreducible S) :
    Set.centralizer S = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  ext T
  constructor
  · intro hT
    have hT' : star T ∈ Set.centralizer S := Set.star_mem_centralizer' hstar hT
    have cT : ∀ s ∈ S, Commute T s := fun s hs => (Set.mem_centralizer_iff.mp hT s hs).symm
    have cT' : ∀ s ∈ S, Commute (star T) s := fun s hs =>
      (Set.mem_centralizer_iff.mp hT' s hs).symm
    have cRe : ∀ s ∈ S, Commute ((ℜ T : H →L[ℂ] H)) s := fun s hs => by
      rw [realPart_apply_coe]; exact ((cT s hs).add_left (cT' s hs)).smul_left _
    have cIm : ∀ s ∈ S, Commute ((ℑ T : H →L[ℂ] H)) s := fun s hs => by
      rw [imaginaryPart_apply_coe]
      exact (((cT s hs).sub_left (cT' s hs)).smul_left _).smul_left _
    obtain ⟨r₁, h₁⟩ := selfAdjoint_scalar S hirr _ (ℜ T).property cRe
    obtain ⟨r₂, h₂⟩ := selfAdjoint_scalar S hirr _ (ℑ T).property cIm
    refine ⟨(r₁ : ℂ) + (r₂ : ℂ) * Complex.I, ?_⟩
    rw [← realPart_add_I_smul_imaginaryPart T, h₁, h₂]
    simp only [Algebra.algebraMap_eq_smul_one, add_smul]
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm]
  · rintro ⟨c, rfl⟩
    exact Set.mem_centralizer_iff.mpr fun m _ => (Algebra.commutes c m).symm

/-- Prop 5.1: the von Neumann algebra `π(𝔚)''` generated by an irreducible `*`-closed set is
`B(H)`, so its projection lattice is the full projection lattice of `H`. -/
theorem bicommutant_eq_univ (S : Set (H →L[ℂ] H)) (hstar : ∀ a ∈ S, star a ∈ S)
    (hirr : Irreducible S) :
    Set.centralizer (Set.centralizer S) = Set.univ ∧
      {P | IsStarProjection P ∧ P ∈ Set.centralizer (Set.centralizer S)} =
        {P : H →L[ℂ] H | IsStarProjection P} := by
  have h : Set.centralizer (Set.centralizer S) = Set.univ := by
    rw [commutant_eq_scalars S hstar hirr]
    ext X
    simp only [Set.mem_univ, iff_true]
    rw [Set.mem_centralizer_iff]
    rintro _ ⟨c, rfl⟩
    exact Algebra.commutes c X
  refine ⟨h, ?_⟩
  rw [h]; ext P; simp

end QEG.PaperIII.Weyl
