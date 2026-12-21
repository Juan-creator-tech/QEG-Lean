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

end QEG.PaperI
