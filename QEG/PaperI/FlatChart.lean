module

public import QEG.FlatField

/-!
# Paper I, Corollary «The unmarked stationary carrier is flat»: the flat chart

The unmarked stationary carrier has vanishing Riemann tensor (`Connection.stationary_flat_field'`,
from clause (f) and the unmarked homogeneity). A smooth metric with vanishing Riemann tensor admits,
around every point, a chart in which it is constant (`Cited.FlatCoordinates`: Riemann; Lee,
*Introduction to Riemannian Manifolds*, Thm. 7.10, for any signature). Hence the unmarked
stationary carrier has a flat chart (`flat_chart`): the constant carrier comparison `G` of a flat
realization is the value of `Ḡ` in such a chart.
-/

@[expose] public section

namespace QEG.Connection

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the derivative of a chart map. -/
noncomputable def jac (φ : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ φ y : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

/-- **Flat coordinates** (cited: Riemann; Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
Thm. 7.10; the proof holds for every nondegenerate signature). A `C²` field of nondegenerate
symmetric matrices with vanishing Riemann tensor admits, around every point, a smooth chart in which
it is a constant matrix. -/
def Cited.FlatCoordinates : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : (ι → ℝ) → Matrix ι ι ℝ),
    (∀ a b, ContDiff ℝ 2 (fun y => G y a b)) → (∀ y, (G y)ᵀ = G y) → (∀ y, (G y).det ≠ 0) →
    (∀ x, riemann G x = 0) → ∀ x₀ : ι → ℝ,
      ∃ U : Set (ι → ℝ), IsOpen U ∧ ∃ φ : (ι → ℝ) → (ι → ℝ), x₀ ∈ φ '' U ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ U ∧ ∃ G₀ : Matrix ι ι ℝ,
          ∀ y ∈ U, (jac φ y)ᵀ * G (φ y) * jac φ y = G₀

/-- **The unmarked stationary carrier has a flat chart.** -/
theorem flat_chart (hFC : Cited.FlatCoordinates) {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ a b, ContDiff ℝ 2 (fun y => G y a b)) (hsym : ∀ y, (G y)ᵀ = G y)
    (hdet : ∀ y, (G y).det ≠ 0)
    (hisotropic : ∀ x, Isotropic (G x) (fun a b c d => ∑ α, G x a α * riemann G x α b c d))
    (Rel : ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → (ι → ℝ)) → Prop)
    (hiso : ∀ G₁ G₂ φ, Rel G₁ G₂ φ → ∀ x, scalar G₂ (φ x) = scalar G₁ x)
    (hunmarked : ∀ x y, ∃ φ, Rel G G φ ∧ φ x = y)
    (hfree : ∀ c : ℝ, 0 < c → ∃ φ, Rel G (fun y => c • G y) φ)
    (hn : 2 ≤ Fintype.card ι) (x₀ : ι → ℝ) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ ∃ φ : (ι → ℝ) → (ι → ℝ), x₀ ∈ φ '' U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ U ∧ ∃ G₀ : Matrix ι ι ℝ,
        ∀ y ∈ U, (jac φ y)ᵀ * G (φ y) * jac φ y = G₀ :=
  hFC ι G hG hsym hdet (stationary_flat_field' G hG hsym hdet hisotropic Rel hiso hunmarked hfree hn)
    x₀

end QEG.Connection
