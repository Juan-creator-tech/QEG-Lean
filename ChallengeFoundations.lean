module

public import Mathlib

/-!
# Advertised statements: the cited foundations of the carrier

Results that the papers on Quantum-Elastic Geometry previously cited from the literature,
now proved from Mathlib:

1. `hadamard_param`: in a complete normed algebra over `ℝ` or `ℂ`, conjugation by `exp (tA)` is
   the commutator series `Σ tⁿ/n! adₐⁿ X` (Hadamard);
2. `lorentz_generation`: every linear map preserving the carrier pairing, with determinant one
   and future-directed image of `e₀`, is a product of coordinate rotations and coordinate boosts;
3. `lovelock_linear`: a symmetric tensor linear in `h` and quadratic in the momentum is
   identically divergence free and gauge invariant exactly when it is a multiple of the
   linearized Einstein tensor (Lovelock at linear order);
4. `conserved_charge`: a divergence-free current vanishing on the spatial faces of a spacetime
   box has the same flux through the initial and final slices (Noether identity in integral
   form; slice independence of the symplectic form);
5. `harmonic_decay_eq_zero`, `static_unique`: a `C²` harmonic function on `ℝ³` tending to zero
   at infinity vanishes, so the static solution vanishing at infinity is unique (Liouville);
6. `lieb_robinson_exp`: for a nearest-neighbour generator with row sums at most `M`,
   `|exp(tA)ₓᵧ| ≤ (|t|M)^d/d! · e^{|t|M}`, uniformly in the size of the complex;
7. `kay_unique`, `mode_unique`: on a finite family of modes the positive-frequency complex
   structure commuting with the flow is unique (Kay), and on a mode it is `J_freq`.

Each statement is proved in `SolutionFoundations.lean` from the full development, with no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

@[expose] public section

namespace QEG.Frames

def gpair (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3

end QEG.Frames

namespace QEG.Foundations

def t0 : Fin 4 := ⟨0, by decide⟩

end QEG.Foundations

namespace QEG.Green

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def lap (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

end QEG.Green

/-! ## Hadamard expansion -/

open NormedSpace
open scoped Nat

namespace QEG.Foundations

section Hadamard

variable {𝕜 : Type*} [RCLike 𝕜] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]

noncomputable def ad (A : 𝔸) : 𝔸 →L[𝕜] 𝔸 :=
  ContinuousLinearMap.mul 𝕜 𝔸 A - (ContinuousLinearMap.mul 𝕜 𝔸).flip A

theorem hadamard_param (t : 𝕜) (A X : 𝔸) :
    exp (t • A) * X * exp (-(t • A)) =
      ∑' n : ℕ, (t ^ n * (n ! : 𝕜)⁻¹) • ((ad (𝕜 := 𝕜) A) ^ n) X := by
  sorry

end Hadamard

/-! ## Rotations and boosts generate the proper orthochronous Lorentz group -/

open QEG.Frames

def rot (i j : Fin 4) (c s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => if k = i then c * x i - s * x j else if k = j then s * x i + c * x j else x k

/-- Boost in the coordinate plane `(0, k)`. -/
def bst (k : Fin 4) (ch sh : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun l => if l = t0 then ch * x t0 + sh * x k else if l = k then sh * x t0 + ch * x k else x l

/-- The coordinate rotation as a linear map. -/
def rotL (i j : Fin 4) (c s : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := rot i j c s
  map_add' x y := by ext k; simp only [rot, Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext k; simp only [rot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- The coordinate boost as a linear map. -/
def bstL (k : Fin 4) (ch sh : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := bst k ch sh
  map_add' x y := by ext l; simp only [bst, Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext l; simp only [bst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

abbrev V4 := Fin 4 → ℝ

/-- Coordinate rotations and coordinate boosts. -/
def generators : Set (Module.End ℝ V4) :=
  {g | (∃ i j : Fin 4, ∃ c s : ℝ, i ≠ t0 ∧ j ≠ t0 ∧ i ≠ j ∧ c ^ 2 + s ^ 2 = 1 ∧ g = rotL i j c s) ∨
    (∃ k : Fin 4, ∃ ch sh : ℝ, k ≠ t0 ∧ 0 < ch ∧ ch ^ 2 - sh ^ 2 = 1 ∧ g = bstL k ch sh)}

/-- Lorentz condition: the pairing is preserved and the determinant is one. -/
def IsProperLorentz (Λ : Module.End ℝ V4) : Prop :=
  (∀ x y, gpair (Λ x) (Λ y) = gpair x y) ∧ LinearMap.det Λ = 1

theorem lorentz_generation (Λ : Module.End ℝ V4) (hΛ : IsProperLorentz Λ)
    (hpos : 0 < Λ (Pi.single 0 1) 0) : Λ ∈ Submonoid.closure generators := by
  sorry

/-! ## Conserved charge in integral form -/

open MeasureTheory Set

theorem conserved_charge (a b : Fin 4 → ℝ) (hle : a ≤ b)
    (J : Fin 4 → (Fin 4 → ℝ) → ℝ) (J' : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ)
    (Hc : ∀ i, ContinuousOn (J i) (Icc a b))
    (Hd : ∀ x ∈ Set.pi univ (fun i => Ioo (a i) (b i)), ∀ i, HasFDerivAt (J i) (J' i x) x)
    (Hdiv : ∀ x ∈ Icc a b, ∑ i, J' i x (Pi.single i 1) = 0)
    (Hside : ∀ i : Fin 4, i ≠ 0 → ∀ y : Fin 3 → ℝ,
      J i (Fin.insertNth i (b i) y) = 0 ∧ J i (Fin.insertNth i (a i) y) = 0) :
    (∫ y in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0), J 0 (Fin.insertNth 0 (b 0) y)) =
      ∫ y in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0), J 0 (Fin.insertNth 0 (a 0) y) := by
  sorry

/-! ## Uniqueness of the static solution vanishing at infinity -/

open Filter Topology InnerProductSpace
open QEG.Green

theorem harmonic_decay_eq_zero {u : E3 → ℝ} (hu : ContDiff ℝ 2 u) (hlap : ∀ x, lap u x = 0)
    (hdec : Tendsto u (cocompact E3) (𝓝 0)) (x : E3) : u x = 0 := by
  sorry

theorem static_unique {u w f : E3 → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (hlu : ∀ x, lap u x = f x) (hlw : ∀ x, lap w x = f x)
    (hdu : Tendsto u (cocompact E3) (𝓝 0)) (hdw : Tendsto w (cocompact E3) (𝓝 0)) :
    u = w := by
  sorry

end QEG.Foundations

/-! ## Lovelock's theorem at linear order -/

namespace QEG.Foundations.Lovelock

open QEG.Foundations

/-- Diagonal of the carrier metric. -/
def eta (μ : Fin 4) : ℝ := if μ = t0 then 1 else -1

/-- `k²`. -/
def sq (κ : Fin 4 → ℝ) : ℝ := ∑ μ, eta μ * κ μ ^ 2

/-- `tr h`. -/
def tr (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, eta μ * h μ μ

/-- `(h k)_ν`. -/
def hk (h : Fin 4 → Fin 4 → ℝ) (κ : Fin 4 → ℝ) (ν : Fin 4) : ℝ := ∑ α, eta α * h ν α * κ α

/-- `k h k`. -/
def khk (h : Fin 4 → Fin 4 → ℝ) (κ : Fin 4 → ℝ) : ℝ := ∑ α, eta α * κ α * hk h κ α

/-- The general covariant ansatz. -/
def T (a b c d e : ℝ) (κ : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  a * sq κ * h μ ν + b * κ μ * κ ν * tr h + c * (κ μ * hk h κ ν + κ ν * hk h κ μ) +
    (if μ = ν then eta μ else 0) * (d * khk h κ + e * sq κ * tr h)

/-- Divergence `k^μ T_{μν}`. -/
def div (t : Fin 4 → Fin 4 → ℝ) (κ : Fin 4 → ℝ) (ν : Fin 4) : ℝ := ∑ μ, eta μ * κ μ * t μ ν

/-- Pure gauge perturbation `k ξ + ξ k`. -/
def gaugeH (κ ξ : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := κ μ * ξ ν + ξ μ * κ ν

theorem lovelock_linear (a b c d e' : ℝ) :
    ((∀ κ h, (∀ μ ν, h μ ν = h ν μ) → ∀ ν, div (T a b c d e' κ h) κ ν = 0) ∧
      (∀ κ ξ μ ν, T a b c d e' κ (gaugeH κ ξ) μ ν = 0)) ↔
      (b = a ∧ c = -a ∧ d = a ∧ e' = -a) := by
  sorry

end QEG.Foundations.Lovelock

/-! ## Lieb–Robinson bound -/

namespace QEG.Foundations.LiebRobinson

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem lieb_robinson_exp (d : n → n → ℕ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (A : Matrix n n ℝ)
    (hA : ∀ x y, 1 < d x y → A x y = 0) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, ∑ y, |A x y| ≤ M) (t : ℝ) (x y : n) :
    |exp (t • A) x y| ≤ (|t| * M) ^ d x y / (d x y)! * Real.exp (|t| * M) := by
  sorry

end QEG.Foundations.LiebRobinson

/-! ## Uniqueness of the positive-frequency structure -/

namespace QEG.Foundations.Kay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

/-- A positive-frequency complex structure for the flow generator `A`. -/
structure PositiveFrequency (A J : E →ₗ[ℝ] E) : Prop where
  sq : J * J = -1
  comm : J * A = A * J
  symm : (-(J * A)).IsSymmetric
  pos : ∀ x, 0 ≤ ⟪(-(J * A)) x, x⟫

theorem kay_unique (A J₁ J₂ : E →ₗ[ℝ] E) (hA : Function.Injective A)
    (h₁ : PositiveFrequency A J₁) (h₂ : PositiveFrequency A J₂) : J₁ = J₂ := by
  sorry

theorem mode_unique (J J' : E →ₗ[ℝ] E) (hJ : J * J = -1) (ω : ℝ) (hω : 0 < ω)
    (h' : PositiveFrequency (ω • J) J') : J' = J := by
  sorry

end QEG.Foundations.Kay
