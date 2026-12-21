module

public import QEG.PaperI.GreenTail
public import QEG.Tail
public import QEG.Derived

/-!
# Paper I, Proposition «Universal infrared static Green tail», composed

The static scalar `φ` sourced by a localized static density `ρ` and its stress `S` (conserved,
compactly supported) is, almost everywhere, the Newtonian potential of the effective density
`ρ + Σ S_ii` (`static_scalar_unique`, with Weyl–Liouville cited); and that potential has the
universal tail `Q₀/(8πz r) + O(r⁻²)` with `Q₀ = ∫ ρ` (`Tail.static_tail`, the stress integrating to
zero by the virial theorem). Together: the static scalar has the universal Green tail.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory QEG.Green

/-- **Proposition «Universal infrared static Green tail» (iii), in one statement.** -/
theorem universal_green_tail (hWL : Cited.WeylLiouville) {K : Set (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} (hS : Tail.StaticStress K S) {ρ : (Fin 3 → ℝ) → ℝ}
    (hρ : Continuous ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : Fin 3 → ℝ, R < ‖WithLp.toLp 2 x‖ → ρ x = 0 ∧ ∀ i, S x i i = 0)
    {z : ℝ} (hz : 0 < z) {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : LocallyIntegrable φ)
    (hdec : ∃ C R' : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R' ≤ ‖x‖ → |φ x| ≤ C / ‖x‖)
    (hweak : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      ∫ x, φ x * (-2 * z * lap f x) =
        ∫ y, (ρ (WithLp.ofLp y) + ∑ i, S (WithLp.ofLp y) i i) * f y) :
    ∀ᵐ x, 2 * R ≤ ‖x‖ →
      |φ x - (∫ y, ρ y) / (8 * Real.pi * z * ‖x‖)| ≤
        2 * R * (∫ y : EuclideanSpace ℝ (Fin 3), |ρ (WithLp.ofLp y) + ∑ i, S (WithLp.ofLp y) i i|) /
          (8 * Real.pi * z * ‖x‖ ^ 2) := by
  set ρeff : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => ρ (WithLp.ofLp y) + ∑ i, S (WithLp.ofLp y) i i
  have hcont : Continuous ρeff := by
    have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => WithLp.ofLp y := PiLp.continuous_ofLp 2 _
    exact (hρ.comp h0).add (continuous_finsetSum _ fun i _ => ((hS.smooth i i).continuous).comp h0)
  have hsupp' : ∀ y : EuclideanSpace ℝ (Fin 3), R < ‖y‖ → ρeff y = 0 := by
    intro y hy
    have := hsupp (WithLp.ofLp y) (by simpa using hy)
    simp [ρeff, this.1, this.2]
  have hcs : HasCompactSupport ρeff :=
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
      (fun y hy => hsupp' y (by simpa using hy))
  have hae := static_scalar_unique hWL hcont hcs hR hsupp' hz hφ hdec hweak
  filter_upwards [hae] with x hx hxR
  rw [hx]
  exact Tail.static_tail hS hρ hR hsupp z hz x hxR

/-- **Proposition «Universal infrared static Green tail», from the static Euler–Lagrange
equations**: the weak scalar equation is the combination of the variations of the static action in
`φ` and in `τ` (`weak_scalar_equation`), so the tail follows from the field equations themselves. -/
theorem universal_green_tail_EL (hWL : Cited.WeylLiouville) {K : Set (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} (hS : Tail.StaticStress K S) {ρ : (Fin 3 → ℝ) → ℝ}
    (hρ : Continuous ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : Fin 3 → ℝ, R < ‖WithLp.toLp 2 x‖ → ρ x = 0 ∧ ∀ i, S x i i = 0)
    {z : ℝ} (hz : 0 < z) {φ τ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : LocallyIntegrable φ)
    (hdec : ∃ C R' : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R' ≤ ‖x‖ → |φ x| ≤ C / ‖x‖)
    (hEφ : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      z * (∫ x, τ x * lap f x) + (∫ x, ρ (WithLp.ofLp x) * f x) = 0)
    (hEτ : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      -(1 / 2) * z * (∫ x, τ x * lap f x) + z * (∫ x, φ x * lap f x) +
        (1 / 2) * (∫ x, (∑ i, S (WithLp.ofLp x) i i) * f x) = 0) :
    ∀ᵐ x, 2 * R ≤ ‖x‖ →
      |φ x - (∫ y, ρ y) / (8 * Real.pi * z * ‖x‖)| ≤
        2 * R * (∫ y : EuclideanSpace ℝ (Fin 3), |ρ (WithLp.ofLp y) + ∑ i, S (WithLp.ofLp y) i i|) /
          (8 * Real.pi * z * ‖x‖ ^ 2) := by
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => WithLp.ofLp y := PiLp.continuous_ofLp 2 _
  have hsupp' : ∀ y : EuclideanSpace ℝ (Fin 3), R < ‖y‖ →
      ρ (WithLp.ofLp y) = 0 ∧ ∑ i, S (WithLp.ofLp y) i i = 0 := by
    intro y hy
    have := hsupp (WithLp.ofLp y) (by simpa using hy)
    exact ⟨this.1, by simp [this.2]⟩
  have hcsρ : HasCompactSupport fun y : EuclideanSpace ℝ (Fin 3) => ρ (WithLp.ofLp y) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
      (fun y hy => (hsupp' y (by simpa using hy)).1)
  have hcsJ : HasCompactSupport fun y : EuclideanSpace ℝ (Fin 3) => ∑ i, S (WithLp.ofLp y) i i :=
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
      (fun y hy => (hsupp' y (by simpa using hy)).2)
  have hJc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => ∑ i, S (WithLp.ofLp y) i i :=
    continuous_finsetSum _ fun i _ => ((hS.smooth i i).continuous).comp h0
  refine universal_green_tail hWL hS hρ hR hsupp hz hφ hdec fun f hf hcs => ?_
  exact weak_scalar_equation (hρ.comp h0) hcsρ hJc hcsJ hEφ hEτ f hf hcs

/-- **Proposition «Universal infrared static Green tail», with the conservation of the source
derived.** The static stress is not assumed conserved: a static symmetric `C¹` source of compact
support whose coupling is invariant under every relabelling is conserved
(`Conservation.staticStress_of_relabelling`), and the tail follows from the static Euler–Lagrange
equations. -/
theorem universal_green_tail_relab (hWL : Cited.WeylLiouville) {K : Set (Fin 3 → ℝ)}
    (hK : IsCompact K) {S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    (hSs : ∀ i j, ContDiff ℝ 1 (fun x => S x i j)) (hSK : ∀ x i j, x ∉ K → S x i j = 0)
    (hsym : ∀ x i j, S x i j = S x j i)
    (hinv : ∀ ξ : (Fin 3 → ℝ) → Fin 3 → ℝ,
      (∀ ν, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ξ x ν)) →
      (∀ ν, HasCompactSupport (fun x => ξ x ν)) →
      ∫ x, ∑ μ, ∑ ν, S x μ ν * (fderiv ℝ (fun y => ξ y ν) x (QEG.Moments.e μ) +
        fderiv ℝ (fun y => ξ y μ) x (QEG.Moments.e ν)) = 0)
    {ρ : (Fin 3 → ℝ) → ℝ}
    (hρ : Continuous ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : Fin 3 → ℝ, R < ‖WithLp.toLp 2 x‖ → ρ x = 0 ∧ ∀ i, S x i i = 0)
    {z : ℝ} (hz : 0 < z) {φ τ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : LocallyIntegrable φ)
    (hdec : ∃ C R' : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R' ≤ ‖x‖ → |φ x| ≤ C / ‖x‖)
    (hEφ : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      z * (∫ x, τ x * lap f x) + (∫ x, ρ (WithLp.ofLp x) * f x) = 0)
    (hEτ : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      -(1 / 2) * z * (∫ x, τ x * lap f x) + z * (∫ x, φ x * lap f x) +
        (1 / 2) * (∫ x, (∑ i, S (WithLp.ofLp x) i i) * f x) = 0) :
    ∀ᵐ x, 2 * R ≤ ‖x‖ →
      |φ x - (∫ y, ρ y) / (8 * Real.pi * z * ‖x‖)| ≤
        2 * R * (∫ y : EuclideanSpace ℝ (Fin 3), |ρ (WithLp.ofLp y) + ∑ i, S (WithLp.ofLp y) i i|) /
          (8 * Real.pi * z * ‖x‖ ^ 2) :=
  universal_green_tail_EL hWL (QEG.Conservation.staticStress_of_relabelling hK S hSs hSK hsym hinv)
    hρ hR hsupp hz hφ hdec hEφ hEτ

end QEG.PaperI
