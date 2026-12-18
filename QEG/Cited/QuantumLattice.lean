module

public import Mathlib

/-!
# Cited classical theorems: quantum lattice systems

The setting of quantum lattice systems (sites with a distance, a C*-algebra with commuting local
subalgebras, a self-adjoint local interaction, finite-region Hamiltonians and Heisenberg
evolutions), the uniform quasilocality norm of Paper V, and two cited theorems stated as
propositions: the Lieb–Robinson bound (`LiebRobinson`) and the thermodynamic limit of the
dynamics (`ThermodynamicLimit`). Proved: finite-range interactions with bounded terms on a graph
of bounded term multiplicity are uniformly quasilocal (`uniformlyQuasilocal_of_finiteRange`).
-/

@[expose] public section

open Filter Topology

namespace QEG.Cited

/-- A quantum lattice system: sites with a distance, a C*-algebra of observables with local
subalgebras that commute on disjoint supports, and a self-adjoint interaction `Φ(X) ∈ 𝔄_X`. -/
structure QLS (S : Type) (A : Type) [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] where
  dist : S → S → ℝ
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  loc : Finset S → StarSubalgebra ℂ A
  loc_mono : ∀ {X Y}, X ⊆ Y → loc X ≤ loc Y
  loc_comm : ∀ {X Y a b}, Disjoint X Y → a ∈ loc X → b ∈ loc Y → a * b = b * a
  Φ : Finset S → A
  Φ_mem : ∀ X, Φ X ∈ loc X
  Φ_sa : ∀ X, star (Φ X) = Φ X

namespace QLS
variable {S A : Type} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
  (Q : QLS S A)

/-- Diameter of a finite support. -/
noncomputable def diam (X : Finset S) : ℝ := ((X ×ˢ X).sup fun p => (Q.dist p.1 p.2).toNNReal : NNReal)

/-- Finite-region Hamiltonian `H_Λ = Σ_{X ⊆ Λ} Φ(X)`. -/
noncomputable def H (Λ : Finset S) : A := ∑ X ∈ Λ.powerset, Q.Φ X

/-- Finite-region Heisenberg evolution `τ_t^Λ(a) = e^{itH_Λ} a e^{-itH_Λ}`. -/
noncomputable def τ (Λ : Finset S) (t : ℝ) (a : A) : A :=
  NormedSpace.exp ((t * Complex.I) • Q.H Λ) * a * NormedSpace.exp ((-(t * Complex.I)) • Q.H Λ)

/-- **Uniform quasilocality** (Paper V, Def. `qeguvlocalinteraction`):
`sup_x Σ_{X ∋ x} |X| e^{μ diam X} ‖Φ(X)‖ ≤ J`, written on every finite family of supports. -/
def UniformlyQuasilocal (μ J : ℝ) : Prop :=
  ∀ (x : S) (F : Finset (Finset S)), (∀ X ∈ F, x ∈ X) →
    ∑ X ∈ F, (X.card : ℝ) * Real.exp (μ * Q.diam X) * ‖Q.Φ X‖ ≤ J

/-- Exponential summability of the sites (growth condition of the graph). -/
def ExpSummable (μ C : ℝ) : Prop :=
  ∀ (x : S) (F : Finset S), ∑ y ∈ F, Real.exp (-μ * Q.dist x y) ≤ C

/-- **Applicability: finite range.** An interaction whose nonzero terms have diameter `≤ R`,
at most `k` sites and norm `≤ M`, with at most `N` nonzero terms meeting each site, is uniformly
quasilocal with `J_μ = N k M e^{μR}`, independently of any region. -/
theorem uniformlyQuasilocal_of_finiteRange {μ R M : ℝ} {k N : ℕ} (hμ : 0 ≤ μ)
    (hR : ∀ X, Q.Φ X ≠ 0 → Q.diam X ≤ R) (hk : ∀ X, Q.Φ X ≠ 0 → X.card ≤ k)
    (hM : ∀ X, ‖Q.Φ X‖ ≤ M)
    (hN : ∀ (x : S) (F : Finset (Finset S)), (∀ X ∈ F, x ∈ X ∧ Q.Φ X ≠ 0) → F.card ≤ N) :
    Q.UniformlyQuasilocal μ (N * k * M * Real.exp (μ * R)) := by
  classical
  intro x F hF
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ∅)
  set F' := F.filter fun X => Q.Φ X ≠ 0
  have hsplit : ∑ X ∈ F, (X.card : ℝ) * Real.exp (μ * Q.diam X) * ‖Q.Φ X‖ =
      ∑ X ∈ F', (X.card : ℝ) * Real.exp (μ * Q.diam X) * ‖Q.Φ X‖ := by
    refine (Finset.sum_filter_of_ne (p := fun X => Q.Φ X ≠ 0) ?_).symm
    intro X _ h hX; apply h; rw [hX, norm_zero, mul_zero]
  rw [hsplit]
  have hterm : ∀ X ∈ F', (X.card : ℝ) * Real.exp (μ * Q.diam X) * ‖Q.Φ X‖ ≤
      k * Real.exp (μ * R) * M := by
    intro X hX
    have hX' := (Finset.mem_filter.mp hX).2
    have h1 : (X.card : ℝ) ≤ k := by exact_mod_cast hk X hX'
    have h2 : Real.exp (μ * Q.diam X) ≤ Real.exp (μ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR X hX') hμ)
    have := mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) (hM X)
      (norm_nonneg _) (by positivity)
    linarith
  have hcard : F'.card ≤ N := hN x F' fun X hX =>
    ⟨hF X (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2⟩
  calc ∑ X ∈ F', (X.card : ℝ) * Real.exp (μ * Q.diam X) * ‖Q.Φ X‖
      ≤ ∑ X ∈ F', (k : ℝ) * Real.exp (μ * R) * M := Finset.sum_le_sum hterm
    _ = F'.card * (k * Real.exp (μ * R) * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (k * Real.exp (μ * R) * M) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard); positivity
    _ = N * k * M * Real.exp (μ * R) := by ring

end QLS

/-- **Lieb–Robinson bound** (Lieb–Robinson, CMP 28 (1972); in this form Nachtergaele–Ogata–Sims,
J. Stat. Phys. 124 (2006), Thm. 2.1): for a uniformly quasilocal interaction,
`‖[τ_t^Λ(a), b]‖ ≤ 2‖a‖‖b‖|X| e^{-μ(d(X,Y) - (2J/μ)|t|)}`, independently of the region `Λ`. -/
def LiebRobinson : Prop :=
  ∀ (S A : Type) [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
    [CompleteSpace A] (Q : QLS S A) (μ J : ℝ), 0 < μ → Q.UniformlyQuasilocal μ J →
    ∀ (Λ X Y : Finset S) (a b : A) (t d : ℝ), Disjoint X Y → a ∈ Q.loc X → b ∈ Q.loc Y →
      (∀ x ∈ X, ∀ y ∈ Y, d ≤ Q.dist x y) →
      ‖Q.τ Λ t a * b - b * Q.τ Λ t a‖ ≤
        2 * ‖a‖ * ‖b‖ * X.card * Real.exp (-μ * (d - 2 * J / μ * |t|))

/-- **Thermodynamic limit of the dynamics** (Bratteli–Robinson, *Operator Algebras and Quantum
Statistical Mechanics 2*, Thm. 6.2.11; Nachtergaele–Ogata–Sims 2006, Thm. 3.1): for a uniformly
quasilocal interaction on an exponentially summable graph whose local algebras generate `A`, the
finite-region evolutions of every local observable converge uniformly on compact time intervals,
and the limit is a strongly continuous one-parameter group of isometric `*`-automorphisms. -/
def ThermodynamicLimit : Prop :=
  ∀ (S A : Type) [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
    [CompleteSpace A] (Q : QLS S A) (μ J C : ℝ), 0 < μ → Q.UniformlyQuasilocal μ J →
    Q.ExpSummable μ C → Dense (⋃ X, (Q.loc X : Set A)) →
    ∃ τinf : ℝ → (A ≃⋆ₐ[ℂ] A),
      (∀ s t a, τinf (s + t) a = τinf s (τinf t a)) ∧ (∀ a, τinf 0 a = a) ∧
      (∀ t a, ‖τinf t a‖ = ‖a‖) ∧ (∀ a, Continuous fun t => τinf t a) ∧
      ∀ (X : Finset S) (a : A), a ∈ Q.loc X → ∀ T : ℝ,
        TendstoUniformlyOn (fun Λ t => Q.τ Λ t a) (fun t => τinf t a) atTop (Set.Icc (-T) T)

end QEG.Cited
