module

public import QEG.PaperI.GreenTail
public import QEG.Principle.Compositions

/-!
# Paper I, §5: inertia and free fall of a localized source

Corollary «Inertia and free fall of a localized source».

* (i) `Q₀ Ẍ = F` is `QEG.Moments.newton` (the source is conserved by relabelling invariance,
  `QEG.Conservation.localizedSource_of_relabelling`).
* (ii) `free_fall_leading`: at leading order in the size of the source the external field is its
  first Taylor polynomial `φ(X) + a·(x − X)`, whose gradient is `a` on the whole support; the
  source at the instant considered is a bound body, its stress static and conserved, so its
  integrated stress vanishes (`QEG.Tail.virial_zero`); relabelling invariance of the coupling then
  gives `Ẍ = ½ a = ½ ∂φ_ext`, independently of `Q₀`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Function QEG.Moments QEG.Conservation QEG.Principle

variable {D : ℕ}

/-- The first Taylor polynomial of the external field about the centre. -/
def linearField (c : ℝ) (a : Fin D → ℝ) (x : Fin D → ℝ) : ℝ := c + ∑ j, a j * x j

theorem linearField_contDiff (c : ℝ) (a : Fin D → ℝ) : ContDiff ℝ 1 (linearField c a) := by
  unfold linearField
  exact contDiff_const.add (ContDiff.sum fun j _ =>
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin D => ℝ) j))

theorem linearField_grad (c : ℝ) (a : Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) :
    fderiv ℝ (linearField c a) x (e j) = a j := by
  have hL : linearField c a = fun y => c + (∑ k, a k • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin D => ℝ) k) y := by
    funext y; simp [linearField, smul_eq_mul]
  rw [hL, fderiv_const_add, ContinuousLinearMap.fderiv]
  simp [e, Pi.single_apply, Finset.sum_ite_eq']

/-- **Corollary «Inertia and free fall», (ii).** -/
theorem free_fall_leading {K : Set (Fin D → ℝ)} (hK : IsCompact K)
    {ρ : ℝ → (Fin D → ℝ) → ℝ} {P : ℝ → (Fin D → ℝ) → Fin D → ℝ}
    {S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ}
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j) (c : ℝ) (a : Fin D → ℝ)
    (hinv : ∀ ξ : ℝ × (Fin D → ℝ) → Option (Fin D) → ℝ,
      (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l)) →
      (∀ l, HasCompactSupport (fun p => ξ p l)) →
      ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * lieMetric stDir (newtonMetric (linearField c a)) ξ p μ ν = 0)
    (hρK : ∀ t x, x ∉ K → ρ t x = 0) (hPK : ∀ t x i, x ∉ K → P t x i = 0)
    (hSK : ∀ t x j i, x ∉ K → S t x j i = 0) (i : Fin D) (t₀ : ℝ)
    (hQ : ∫ x, wρ ρ (linearField c a) t₀ x ≠ 0)
    (hbound : QEG.Tail.StaticStress K (S t₀)) :
    HasDerivAt (fun s => deriv (fun r => (∫ x, x i * wρ ρ (linearField c a) r x) /
      ∫ x, wρ ρ (linearField c a) t₀ x) s) ((1 / 2) * a i) t₀ := by
  have hstress : ∑ j, a j * ∫ x, S t₀ x j i = 0 := by
    simp [QEG.Tail.virial_zero hbound]
  exact free_fall_composed hK hρ hP hS hSsym (linearField_contDiff c a) hinv hρK hPK hSK a
    (fun x _ j => linearField_grad c a x j) i t₀ hQ hstress

/-- **Corollary «Inertia and free fall», (ii), without assuming a bound body.** At leading order in
the external field (its first Taylor polynomial), the centre obeys the exact law
`Ẍ^i = ½ a^i − (Σ_j a_j ∫ S^{ji}) / Q₀`: the only correction to the universal `½ ∂^iφ_ext` is the
integrated stress weighted by the field, which is second order in the velocity of the source
(`S^{ij} ∼ ρ v^i v^j`) and so absent at leading order in the velocity, as in the paper; it vanishes
exactly for a bound body (`free_fall_leading`, virial theorem). -/
theorem free_fall_with_stress {K : Set (Fin D → ℝ)} (hK : IsCompact K)
    {ρ : ℝ → (Fin D → ℝ) → ℝ} {P : ℝ → (Fin D → ℝ) → Fin D → ℝ}
    {S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ}
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j) (c : ℝ) (a : Fin D → ℝ)
    (hinv : ∀ ξ : ℝ × (Fin D → ℝ) → Option (Fin D) → ℝ,
      (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l)) →
      (∀ l, HasCompactSupport (fun p => ξ p l)) →
      ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * lieMetric stDir (newtonMetric (linearField c a)) ξ p μ ν = 0)
    (hρK : ∀ t x, x ∉ K → ρ t x = 0) (hPK : ∀ t x i, x ∉ K → P t x i = 0)
    (hSK : ∀ t x j i, x ∉ K → S t x j i = 0) (i : Fin D) (t₀ : ℝ)
    (hQ : ∫ x, wρ ρ (linearField c a) t₀ x ≠ 0) :
    HasDerivAt (fun s => deriv (fun r => (∫ x, x i * wρ ρ (linearField c a) r x) /
      ∫ x, wρ ρ (linearField c a) t₀ x) s)
      ((1 / 2) * a i - (∑ j, a j * ∫ x, S t₀ x j i) / ∫ x, wρ ρ (linearField c a) t₀ x) t₀ :=
  free_fall_exact hK hρ hP hS hSsym (linearField_contDiff c a) hinv hρK hPK hSK a
    (fun x _ j => linearField_grad c a x j) i t₀ hQ

/-- **The source coupling annihilates the relabellings** (proof of Corollary «Inertia and free
fall»: relabelling invariance of the carrier action and the sourced law). If the carrier action `S`
is invariant along the flow `γ` of a relabelling through `g` (`γ 0 = g`, velocity `v = L_ξ g`), and `g`
solves the sourced law `DS_g(h) + ⟨J, h⟩ = 0`, then `⟨J, L_ξ g⟩ = 0`: this is the weak covariant
conservation `∇_μ J^{μν} = 0` used as `hinv` in `free_fall_leading` and `free_fall_with_stress`. -/
theorem coupling_annihilates_relabellings {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (S : C → ℝ) (DS : C →L[ℝ] ℝ) (g : C) (hS : HasFDerivAt S DS g) (pair : C → ℝ)
    (hEL : ∀ h, DS h + pair h = 0) (γ : ℝ → C) (v : C) (hγ0 : γ 0 = g) (hγ : HasDerivAt γ v 0)
    (hinvS : ∀ t, S (γ t) = S g) : pair v = 0 := by
  have h1 : HasDerivAt (fun t => S (γ t)) (DS v) 0 := by
    rw [← hγ0] at hS
    exact hS.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun t => S (γ t)) 0 0 := by
    have : (fun t => S (γ t)) = fun _ => S g := funext hinvS
    rw [this]; exact hasDerivAt_const 0 _
  have hDS : DS v = 0 := h1.unique h2
  have := hEL v
  linarith

end QEG.PaperI
