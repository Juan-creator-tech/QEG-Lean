module

public import Mathlib
public import QEG.N.Gravity.CarrierPoint
public import QEG.Cited.PerronFrobenius

/-!
# Paper V: the compact block of the cube

Supplemental Proposition `qeguvcompactspectrum`. The harmonic frequencies `(2,2,2,√6,√6)` follow
from `QEG.N.Gravity.octahedron_spectrum`; this file derives the octahedral Gram matrix itself from the
cube and the parity of the ground state:

* `boundary`, `boundary_gram`: the oriented face–edge incidence `d` of the closed cube surface
  `Γ₂` gives `d dᵀ = faceGram` (`4` diagonal, `-1` adjacent faces, `0` opposite faces);
* `closed_surface`, `sixth_face`: the oriented boundary of the closed surface vanishes, so the
  sixth face holonomy is minus the sum of the other five (the gauge-invariant reduction to five
  holonomies);
* `hoppings_generate`: the electric hoppings `±e_i` generate `ℤ⁵`;
* `ground_even`, `ground_state_even`: with the Perron–Frobenius theorem (cited), the ground state is
  simple, strictly positive and even under every parity `Π_j` that permutes the electric basis.
-/

@[expose] public section

namespace QEG.PaperVN.CubeBlock

open Matrix

/-- Oriented face–edge incidence of the cube surface `Γ₂`: faces `0,1` (`x = 0, 1`), `2,3`
(`y = 0, 1`), `4,5` (`z = 0, 1`), each oriented by its outward normal; edges in lexicographic order
of their endpoints. -/
def boundary : Matrix (Fin 6) (Fin 12) ℚ :=
  !![1, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1;
     -1, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, -1;
     0, 1, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0;
     0, 0, 0, -1, 1, 0, 0, -1, 0, 0, 1, 0]

/-- **The Gram matrix of the oriented face boundaries** (Prop. `qeguvcompactspectrum`(i)):
`M = d dᵀ` has `4` on the diagonal, `-1` between adjacent faces and `0` between opposite faces —
the octahedral Laplacian of `QEG.N.Gravity.faceGram`. -/
theorem boundary_gram : boundary * boundaryᵀ = QEG.N.Gravity.faceGram := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boundary, QEG.N.Gravity.faceGram, QEG.N.Gravity.opposite, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> norm_num

/-- **The oriented boundary of the closed cube surface vanishes**: every edge is traversed once in
each direction, so the six face holonomies obey one relation and the sixth is minus the sum of the
other five. -/
theorem closed_surface (e : Fin 12) : ∑ f, boundary f e = 0 := by
  fin_cases e <;> simp [boundary, Fin.sum_univ_succ]

theorem sixth_face (φ : Fin 12 → ℚ) :
    (boundary *ᵥ φ) 5 = -∑ f : Fin 5, (boundary *ᵥ φ) f.castSucc := by
  have h : ∑ f : Fin 6, (boundary *ᵥ φ) f = 0 := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, closed_surface]
  rw [Fin.sum_univ_castSucc] at h
  have h' : (boundary *ᵥ φ) 5 + ∑ f : Fin 5, (boundary *ᵥ φ) f.castSucc = 0 := by
    rw [add_comm]; exact h
  linarith

/-- **The electric hoppings connect `ℤ⁵`**: the shifts `±e_i` generate the lattice, so the cosine
terms of the compact block connect every pair of electric configurations (the irreducibility
hypothesis of Perron–Frobenius). -/
theorem hoppings_generate :
    AddSubgroup.closure (Set.range fun i : Fin 5 => (Pi.single i 1 : Fin 5 → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i, v i • (Pi.single i 1 : Fin 5 → ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact AddSubgroup.sum_mem _ fun i _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

/-- **A simple positive ground state is invariant under every symmetry permutation**
(Prop. `qeguvcompactspectrum`(iii)): if a permutation `σ` of the basis with `σ² = 1` commutes with
`H`, and the ground eigenspace is spanned by a strictly positive vector `ψ`, then `ψ ∘ σ = ψ`. -/
theorem ground_even {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (σ : Equiv.Perm ι)
    (hσ : ∀ i, σ (σ i) = i) (hH : ∀ i j, H (σ i) (σ j) = H i j) (E : ℝ) (ψ : ι → ℝ)
    (hpos : ∀ i, 0 < ψ i) (hψ : H *ᵥ ψ = E • ψ)
    (hsimple : ∀ φ : ι → ℝ, H *ᵥ φ = E • φ → ∃ c : ℝ, φ = c • ψ) :
    ψ ∘ σ = ψ := by
  have heig : H *ᵥ (ψ ∘ σ) = E • (ψ ∘ σ) := by
    ext i
    have := congrFun hψ (σ i)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    rw [← this]
    exact (Equiv.sum_comp σ (fun k => H (σ i) k * ψ k)).symm.trans (by simp [hH]) |>.symm
  obtain ⟨c, hc⟩ := hsimple _ heig
  by_cases hne : IsEmpty ι
  · ext i; exact (hne.false i).elim
  rw [not_isEmpty_iff] at hne
  obtain ⟨i₀⟩ := hne
  have hci : ∀ i, ψ (σ i) = c * ψ i := fun i => by simpa using congrFun hc i
  have hc2 : c * c = 1 := by
    have h1 := hci (σ i₀)
    rw [hσ, hci i₀] at h1
    have := hpos i₀
    nlinarith
  have hc0 : 0 < c := by
    have := hci i₀; have := hpos i₀; have := hpos (σ i₀)
    by_contra h; push Not at h; nlinarith
  have hc1 : c = 1 := by nlinarith
  ext i; simp [hci, hc1]

/-- **Ground state of the compact block** (Prop. `qeguvcompactspectrum`(iii)): under the
Perron–Frobenius theorem, an operator with nonpositive connecting hoppings has a simple, strictly
positive ground state, and that state is even under every basis involution that commutes with the
operator (the parities `Π_j`). -/
theorem ground_state_even {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (hPF : QEG.Cited.PerronFrobeniusGround H) (hS : H.IsSymm) (hoff : ∀ i j, i ≠ j → H i j ≤ 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => H a b ≠ 0) i j)
    (σ : Equiv.Perm ι) (hσ : ∀ i, σ (σ i) = i) (hH : ∀ i j, H (σ i) (σ j) = H i j) :
    ∃ (E : ℝ) (ψ : ι → ℝ), (∀ i, 0 < ψ i) ∧ H *ᵥ ψ = E • ψ ∧
      (∀ (E' : ℝ) (φ : ι → ℝ), φ ≠ 0 → H *ᵥ φ = E' • φ → E ≤ E') ∧ ψ ∘ σ = ψ := by
  obtain ⟨E, ψ, hpos, hψ, hmin, hsimple⟩ := hPF hS hoff hconn
  exact ⟨E, ψ, hpos, hψ, hmin, ground_even H σ hσ hH E ψ hpos hψ hsimple⟩

end QEG.PaperVN.CubeBlock
