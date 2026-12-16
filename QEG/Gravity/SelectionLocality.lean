module

public import QEG.Generation
public import QEG.Gravity.StorageDomain
public import QEG.Gravity.AtlasDerivation

/-!
# Quantum gravity, tanda 32: locality and origin-freedom in the selection chain

This file derives the diagonal form of the order-zero storage and the constant kernel of the
endpoint form from two properties of the carrier.

* **Locality.** The Hamiltonian is a sum of terms supported on single cells and adjacencies, so a
  storage of order zero, which carries no adjacency, adds over disjoint supports.
* **No origin.** The incidence response compares the data at the two endpoints of a relation and
  records no origin, so it is unchanged when the same constant is added at both endpoints.

* `additive_diagonal`: a quadratic storage that adds over disjoint supports has a diagonal matrix;
* `ultralocal_additive`: with a physical self-storage coefficient it is `c Σ f_i²`;
* `endpoint_shift`: an endpoint form unchanged by a common shift has zero row sums;
* `endpoint_from_shift`: with exchange invariance it is `a (f x - f x̄)`;
* `flips_free`: a nontrivial composite of endpoint exchanges moves every cell;
* `antipodal_weight`: under unmarked reversal a physical weight is even, so the shell is a union
  of antipodal pairs of equal weight.
-/

@[expose] public section

namespace QEG.Gravity.SelectionLocality

open Finset QEG.Gravity.Alpha QEG.Gravity.Atlas

/-- Quadratic storage of a symmetric matrix. -/
def quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (f : ι → ℝ) : ℝ := ∑ i, ∑ j, f i * M i j * f j

/-- **Additivity over disjoint supports gives a diagonal storage.** -/
theorem additive_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hsym : ∀ i j, M i j = M j i)
    (hadd : ∀ f g : ι → ℝ, (∀ i, f i = 0 ∨ g i = 0) → quad M (f + g) = quad M f + quad M g)
    (i j : ι) (hij : i ≠ j) : M i j = 0 := by
  have h := hadd (Pi.single i 1) (Pi.single j 1) (fun k => by
    by_cases hk : k = i
    · right; rw [hk]; simp [hij]
    · left; simp [hk])
  simp only [quad, Pi.add_apply, Pi.single_apply] at h
  simp only [Finset.sum_add_distrib, add_mul, mul_add] at h
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, hij, Ne.symm hij] at h
  rw [hsym j i] at h
  linarith

/-- **Ultralocal storage from locality.** An additive quadratic storage with a self-storage
coefficient physical before the cells are distinguished is `c Σ f_i²`. -/
theorem ultralocal_additive (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, M i j = M j i)
    (hadd : ∀ f g : Fin n → ℝ, (∀ i, f i = 0 ∨ g i = 0) → quad M (f + g) = quad M f + quad M g)
    (hphys : QEG.Physical (QEG.initialStage (Fin n)) (fun i => M i i)) (i₀ : Fin n)
    (f : Fin n → ℝ) :
    quad M f = M i₀ i₀ * ∑ i, f i ^ 2 :=
  QEG.Gravity.StorageDomain.ultralocal_storage n M
    (fun i j hij => additive_diagonal M hsym hadd i j hij) hphys i₀ f

/-- **No origin: an endpoint form unchanged by a common shift has zero row sums.** -/
theorem endpoint_shift (K : Matrix Bool Bool ℝ) (hsym : ∀ x y, K x y = K y x)
    (hshift : ∀ (f : Bool → ℝ) (t : ℝ), quad K (fun x => f x + t) = quad K f) :
    ∀ x, K x true + K x false = 0 := by
  have h0 := hshift (fun _ => 0) 1
  have h1 := hshift (fun x => if x then 1 else 0) 1
  have h2 := hshift (fun x => if x then 0 else 1) 1
  simp only [quad, Fintype.sum_bool] at h0 h1 h2
  norm_num at h0 h1 h2
  have hs := hsym true false
  intro x; cases x <;> linarith

/-- **Endpoint form from exchange invariance and the absence of an origin.** -/
theorem endpoint_from_shift (K : Matrix Bool Bool ℝ) (hsym : ∀ x y, K x y = K y x)
    (hex : ∀ x y, K (!x) (!y) = K x y)
    (hshift : ∀ (f : Bool → ℝ) (t : ℝ), quad K (fun x => f x + t) = quad K f)
    (f : Bool → ℝ) (x : Bool) :
    K.mulVec f x = K true true * (f x - f (!x)) :=
  endpoint_form K hex (endpoint_shift K hsym hshift) f x

/-- **The endpoint exchanges act freely.** A composite of exchanges that is not the identity
moves every cell. -/
theorem flips_free (a b e : Bool) (h : a = true ∨ b = true ∨ e = true) (c : Fin 3 → Bool) :
    flipIf a 2 (flipIf b 1 (flipIf e 0 c)) ≠ c := by
  revert a b e c; decide

/-- **Antipodal pairs of equal weight.** Under unmarked reversal a physical weight on the
increments satisfies `W(-v) = W(v)`. -/
theorem antipodal_weight {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : QEG.Stage (V ≃ₗ[ℝ] V)) (hrev : (QEG.reversal : V ≃ₗ[ℝ] V) ∈ S.Aut)
    (W : V → ℝ) (hW : QEG.Physical S W) (v : V) : W (-v) = W v :=
  QEG.physical_even S hrev W hW v

end QEG.Gravity.SelectionLocality
