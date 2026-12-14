module

public import QEG.TTKernel
public import QEG.Tail
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# Closing inputs: the Euler symbol from the action, and conservation from relabelling

* `fp_null`: in null coordinates at `k² = 0`, the Fierz–Pauli action
  `-k² h·h + 2 (hk)² - 2 (khk) tr h + k² (tr h)²` is `2κ² (Σ h₋A² - h₋₋ Σ h_AA)`.
* `fp_polarization`: its first variation is `-2 E(h)·δh^♯`, with `E` the Euler symbol of
  Proposition 7.2: the symbol is derived from the action.
* `stationary_iff_euler`: `h` is stationary for the action exactly when `E(h) = 0`.
* `conservation_of_relabelling`: if the coupling `∫ J^{μν} δh_{μν}` of a `C¹` symmetric
  source is invariant under every relabelling `δh = ∂_μ ξ_ν + ∂_ν ξ_μ` with compactly
  supported smooth `ξ`, then `∂_μ J^{μν} = 0` at every point.
* `staticStress_of_relabelling`: a static source whose coupling is relabelling invariant
  is a conserved static stress (the hypothesis `StaticStress.cons` is derived).
-/

namespace QEG.TT

variable {n : ℕ}

/-- Raising both indices with `G` (its own inverse). -/
def raise2 (δ : Idx n → Idx n → ℝ) (μ ν : Idx n) : ℝ := ∑ α, ∑ β, G μ α * G ν β * δ α β

/-- `(hk)_ν = k^ρ h_{ρν}`. -/
noncomputable def hk (κ : ℝ) (h : Idx n → Idx n → ℝ) (ν : Idx n) : ℝ := ∑ ρ, ku κ ρ * h ρ ν

/-- The Fierz–Pauli action at momentum `k` with coefficients `(-1, 2, -2, 1)`
(Section 6), with every contraction made by `G`. -/
noncomputable def kk (n : ℕ) (κ : ℝ) : ℝ := ∑ μ : Idx n, kl κ μ * ku κ μ

noncomputable def LFP (κ : ℝ) (h : Idx n → Idx n → ℝ) : ℝ :=
  (-kk n κ) * (∑ μ, ∑ ν, h μ ν * raise2 h μ ν) + 2 * (∑ ν, ∑ ν', G ν ν' * hk κ h ν * hk κ h ν')
    - 2 * (∑ ν, ku κ ν * hk κ h ν) * tr h + kk n κ * tr h ^ 2

/-- **The action at a null momentum.** -/
theorem fp_null (κ : ℝ) (h : Idx n → Idx n → ℝ) (hs : Symm h) :
    LFP κ h = 2 * κ ^ 2 * ((∑ A, h (.inl 1) (.inr A) ^ 2) -
      h (.inl 1) (.inl 1) * ∑ A, h (.inr A) (.inr A)) := by
  have hnull : kk n κ = 0 := null κ
  unfold LFP
  simp only [hnull, neg_zero, zero_mul, zero_add, add_zero]
  rw [tr_symm h hs]
  simp [hk, ku, G, Fintype.sum_sum_type, Fin.sum_univ_two, Finset.sum_ite_eq]
  rw [hs (.inl 1) (.inl 0)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, sq]
  ring_nf
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  ring_nf

/-- The first variation `L(h + δ) - L(h) - L(δ)`. -/
noncomputable def pol (κ : ℝ) (h δ : Idx n → Idx n → ℝ) : ℝ :=
  LFP κ (fun μ ν => h μ ν + δ μ ν) - LFP κ h - LFP κ δ

theorem pol_formula (κ : ℝ) (h δ : Idx n → Idx n → ℝ) (hs : Symm h) (hd : Symm δ) :
    pol κ h δ = 2 * κ ^ 2 * (2 * (∑ A, h (.inl 1) (.inr A) * δ (.inl 1) (.inr A)) -
      h (.inl 1) (.inl 1) * (∑ A, δ (.inr A) (.inr A)) -
      δ (.inl 1) (.inl 1) * ∑ A, h (.inr A) (.inr A)) := by
  have hsd : Symm (fun μ ν => h μ ν + δ μ ν) := fun μ ν => by simp only [hs μ ν, hd μ ν]
  unfold pol
  rw [fp_null κ _ hsd, fp_null κ h hs, fp_null κ δ hd]
  simp only [Finset.sum_add_distrib, add_sq, Finset.mul_sum]
  ring_nf
  simp only [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  ring_nf

theorem euler_pairing (κ : ℝ) (h δ : Idx n → Idx n → ℝ) (hs : Symm h) (hd : Symm δ) :
    ∑ μ, ∑ ν, E κ h μ ν * raise2 δ μ ν =
      κ ^ 2 * (h (.inl 1) (.inl 1) * (∑ A, δ (.inr A) (.inr A)) -
        2 * (∑ A, h (.inl 1) (.inr A) * δ (.inl 1) (.inr A)) +
        δ (.inl 1) (.inl 1) * ∑ A, h (.inr A) (.inr A)) := by
  obtain ⟨hAB, hpA, hAp, hpp, hpm, hmp, hmm, hmA, hAm⟩ := E_comp κ h hs
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, hpp, hpm, hmp, hmm, hpA, hAp,
    hmA, hAm, hAB]
  have h1 : ∀ A, δ (.inr A) (.inl 1) = δ (.inl 1) (.inr A) := fun A => hd _ _
  simp [raise2, G, Fintype.sum_sum_type, Fin.sum_univ_two, h1]
  simp only [mul_assoc, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- **The Euler symbol is the variation of the action**: `δL = -2 E(h)·δh^♯`. -/
theorem fp_polarization (κ : ℝ) (h δ : Idx n → Idx n → ℝ) (hs : Symm h) (hd : Symm δ) :
    pol κ h δ = -2 * ∑ μ, ∑ ν, E κ h μ ν * raise2 δ μ ν := by
  rw [pol_formula κ h δ hs hd, euler_pairing κ h δ hs hd]
  ring

/-- **Stationary points of the action are the kernel of the Euler symbol.** -/
theorem stationary_iff_euler (hn : 0 < n) (κ : ℝ) (hκ : κ ≠ 0) (h : Idx n → Idx n → ℝ)
    (hs : Symm h) :
    (∀ δ, Symm δ → pol κ h δ = 0) ↔ ∀ μ ν, E κ h μ ν = 0 := by
  constructor
  · intro hst
    rw [euler_kernel_iff hn κ hκ h hs]
    have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
    classical
    let A₀ : Fin n := ⟨0, hn⟩
    let f1 : Idx n → ℝ := fun μ => if μ = .inr A₀ then 1 else 0
    let f3 : Idx n → ℝ := fun μ => if μ = .inl 1 then 1 else 0
    let d1 : Idx n → Idx n → ℝ := fun μ ν => f1 μ * f1 ν
    let d3 : Idx n → Idx n → ℝ := fun μ ν => f3 μ * f3 ν
    have s1 : Symm d1 := fun μ ν => mul_comm _ _
    have s3 : Symm d3 := fun μ ν => mul_comm _ _
    have e1 := hst d1 s1
    have e3 := hst d3 s3
    rw [pol_formula κ h _ hs s1] at e1
    rw [pol_formula κ h _ hs s3] at e3
    simp [d1, d3, f1, f3] at e1 e3
    refine ⟨?_, ?_, ?_⟩
    · exact e1.resolve_left hκ
    · intro A
      let g : Idx n → ℝ := fun μ => if μ = .inr A then 1 else 0
      let d2 : Idx n → Idx n → ℝ := fun μ ν => f3 μ * g ν + g μ * f3 ν
      have s2 : Symm d2 := fun μ ν => by simp only [d2]; ring
      have e2 := hst d2 s2
      rw [pol_formula κ h _ hs s2] at e2
      simp [d2, f3, g] at e2
      exact e2.resolve_left hκ
    · exact e3.resolve_left hκ
  · intro hE δ hd
    rw [fp_polarization κ h δ hs hd]
    simp [hE]

end QEG.TT

/-! ## Conservation from relabelling invariance -/

namespace QEG.Conservation

open MeasureTheory QEG.Moments

variable {N : ℕ}

/-- **Conservation from relabelling invariance.** Let `J` be a `C¹` symmetric source on
`ℝ^N`. If its coupling is invariant under every relabelling with compactly supported
smooth parameter `ξ`, `∫ J^{μν}(∂_μ ξ_ν + ∂_ν ξ_μ) = 0`, then `∂_μ J^{μν} = 0`
everywhere. -/
theorem conservation_of_relabelling (J : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hJ : ∀ μ ν, ContDiff ℝ 1 (fun x => J x μ ν)) (hsym : ∀ x μ ν, J x μ ν = J x ν μ)
    (hinv : ∀ ξ : (Fin N → ℝ) → Fin N → ℝ, (∀ ν, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ξ x ν)) →
      (∀ ν, HasCompactSupport (fun x => ξ x ν)) →
      ∫ x, ∑ μ, ∑ ν, J x μ ν * (fderiv ℝ (fun y => ξ y ν) x (e μ) +
        fderiv ℝ (fun y => ξ y μ) x (e ν)) = 0)
    (x : Fin N → ℝ) (ν : Fin N) :
    ∑ μ, fderiv ℝ (fun y => J y μ ν) x (e μ) = 0 := by
  classical
  set divJ : (Fin N → ℝ) → ℝ := fun x => ∑ μ, fderiv ℝ (fun y => J y μ ν) x (e μ)
  have hcont_d : ∀ μ, Continuous fun x => fderiv ℝ (fun y => J y μ ν) x (e μ) := fun μ =>
    ((hJ μ ν).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont : Continuous divJ := continuous_finsetSum _ fun μ _ => hcont_d μ
  -- for every test function φ, ∫ φ divJ = 0
  have htest : ∀ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, φ x • divJ x = 0 := by
    intro φ hφ hφc
    let ξ : (Fin N → ℝ) → Fin N → ℝ := fun y ν' => if ν' = ν then φ y else 0
    have hξd : ∀ ν', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ξ y ν') := by
      intro ν'; by_cases h : ν' = ν
      · simp only [ξ, h, if_true]; exact hφ
      · simp only [ξ, h, if_false]; exact contDiff_const
    have hξc : ∀ ν', HasCompactSupport (fun y => ξ y ν') := by
      intro ν'; by_cases h : ν' = ν
      · simp only [ξ, h, if_true]; exact hφc
      · simp only [ξ, h, if_false]; exact HasCompactSupport.zero
    have h0 := hinv ξ hξd hξc
    -- the integrand is `2 Σ_μ J^{μν} ∂_μ φ`
    have hint : ∀ y, (∑ μ, ∑ ν', J y μ ν' * (fderiv ℝ (fun z => ξ z ν') y (e μ) +
        fderiv ℝ (fun z => ξ z μ) y (e ν'))) =
        2 * ∑ μ, J y μ ν * fderiv ℝ φ y (e μ) := by
      intro y
      have hfz : ∀ ν', fderiv ℝ (fun z => ξ z ν') y = if ν' = ν then fderiv ℝ φ y else 0 := by
        intro ν'; by_cases h : ν' = ν
        · simp [ξ, h]
        · simp [ξ, h]
      simp only [hfz]
      simp only [mul_add, Finset.sum_add_distrib]
      have e1 : ∀ μ, (∑ ν', J y μ ν' * (if ν' = ν then fderiv ℝ φ y else 0) (e μ)) =
          J y μ ν * fderiv ℝ φ y (e μ) := by
        intro μ; rw [Finset.sum_eq_single ν]; · simp
        · intro b _ hb; simp [hb]
        · simp
      have e2 : (∑ μ, ∑ ν', J y μ ν' * (if μ = ν then fderiv ℝ φ y else 0) (e ν')) =
          ∑ ν', J y ν ν' * fderiv ℝ φ y (e ν') := by
        rw [Finset.sum_eq_single ν]; · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [Finset.sum_congr rfl (fun μ _ => e1 μ), e2]
      rw [two_mul]; congr 1
      apply Finset.sum_congr rfl; intro μ _; rw [hsym]
    simp only [hint] at h0
    rw [integral_const_mul] at h0
    have h1 : ∫ y, ∑ μ, J y μ ν * fderiv ℝ φ y (e μ) = 0 := by linarith
    have hφcont : Continuous fun y => φ y := hφ.continuous
    have hint2 : ∀ μ ∈ Finset.univ, Integrable fun y => J y μ ν * fderiv ℝ φ y (e μ) := by
      intro μ _
      exact ((hJ μ ν).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) (e μ)).mul_left
    rw [integral_finsetSum _ hint2] at h1
    -- integrate by parts each term
    have hibp : ∀ μ, ∫ y, J y μ ν * fderiv ℝ φ y (e μ) =
        -∫ y, fderiv ℝ (fun z => J z μ ν) y (e μ) * φ y := by
      intro μ
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      · exact ((hcont_d μ).mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
      · exact ((hJ μ ν).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
          continuous_const)).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) (e μ)).mul_left
      · exact ((hJ μ ν).continuous.mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
      · exact fun y _ => ((hJ μ ν).differentiable one_ne_zero) y
      · exact fun y _ => (hφ.differentiable (by simp)) y
    rw [Finset.sum_congr rfl (fun μ _ => hibp μ), Finset.sum_neg_distrib] at h1
    have hint3 : ∀ μ ∈ Finset.univ, Integrable fun y => fderiv ℝ (fun z => J z μ ν) y (e μ) * φ y :=
      fun μ _ => ((hcont_d μ).mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
    rw [← integral_finsetSum _ hint3] at h1
    have : ∫ y, φ y • divJ y = ∫ y, ∑ μ, fderiv ℝ (fun z => J z μ ν) y (e μ) * φ y := by
      congr 1; funext y; simp only [divJ, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro μ _; ring
    rw [this]; linarith
  have hae : ∀ᵐ y ∂(volume : Measure (Fin N → ℝ)), divJ y = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable htest
  have hfun : divJ = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume hcont continuous_const).mp hae
  exact congrFun hfun x

/-- **The conservation hypothesis of the static tail is derived.** A static symmetric
`C¹` source supported in a compact set, whose coupling is invariant under every
relabelling, is a conserved static stress. -/
theorem staticStress_of_relabelling {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    (S : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hS : ∀ i j, ContDiff ℝ 1 (fun x => S x i j)) (hsupp : ∀ x i j, x ∉ K → S x i j = 0)
    (hsym : ∀ x i j, S x i j = S x j i)
    (hinv : ∀ ξ : (Fin N → ℝ) → Fin N → ℝ, (∀ ν, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ξ x ν)) →
      (∀ ν, HasCompactSupport (fun x => ξ x ν)) →
      ∫ x, ∑ μ, ∑ ν, S x μ ν * (fderiv ℝ (fun y => ξ y ν) x (e μ) +
        fderiv ℝ (fun y => ξ y μ) x (e ν)) = 0) :
    QEG.Tail.StaticStress K S :=
  ⟨hK, hS, hsupp, hsym, fun x j => conservation_of_relabelling S hS hsym hinv x j⟩

end QEG.Conservation
