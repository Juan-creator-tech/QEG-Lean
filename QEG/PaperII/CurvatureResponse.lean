module

public import QEG.FlatField

@[expose] public section

/-!
# Paper II, Section 6: the first curvature response is the scalar curvature

A response linear in the curvature pairs it with a coefficient tensor `C` built from the
carrier alone, so `C` is invariant under every transformation that preserves the carrier
(`Isotropic`). Only the part of `C` antisymmetric in each pair of slots meets a curvature
tensor.

* `pairing_anti`: a pair-antisymmetric curvature sees only the pair-antisymmetric part of `C`.
* `act4_anti`: antisymmetrization commutes with the action of the carrier group.
* `linear_curvature_response`: in a Sylvester frame `g = diag(ε)`, every response linear in
  the curvature with a carrier-built coefficient is a multiple of the scalar curvature
  `Σ ε_a ε_b R_{abab}`. With the cosmological term excluded (`Cosmological`), the first
  closed level of the curvature grading is the Einstein–Hilbert density.
-/

namespace QEG.PaperII

open Matrix QEG.Connection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pairing of a coefficient tensor with a curvature tensor. -/
def pairing (C R : ι → ι → ι → ι → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, C a b c d * R a b c d

/-- The part antisymmetric in each pair of slots. -/
noncomputable def anti (C : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  (C a b c d - C b a c d - C a b d c + C b a d c) / 4

theorem anti_pairAntisymm (C : ι → ι → ι → ι → ℝ) : PairAntisymm (anti C) :=
  ⟨fun a b c d => by simp only [anti]; ring, fun a b c d => by simp only [anti]; ring⟩

theorem pairing_swap12 (C R : ι → ι → ι → ι → ℝ) :
    pairing (fun a b c d => C b a c d) R = pairing C (fun a b c d => R b a c d) := by
  unfold pairing; exact Finset.sum_comm

theorem pairing_swap34 (C R : ι → ι → ι → ι → ℝ) :
    pairing (fun a b c d => C a b d c) R = pairing C (fun a b c d => R a b d c) := by
  unfold pairing
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_comm

theorem pairing_sub (C D R : ι → ι → ι → ι → ℝ) :
    pairing (fun a b c d => C a b c d - D a b c d) R = pairing C R - pairing D R := by
  simp only [pairing, sub_mul, Finset.sum_sub_distrib]

/-- **A pair-antisymmetric curvature sees only the pair-antisymmetric part.** -/
theorem pairing_anti (C R : ι → ι → ι → ι → ℝ) (hR : PairAntisymm R) :
    pairing (anti C) R = pairing C R := by
  have n1 : ∀ D : ι → ι → ι → ι → ℝ, pairing D (fun a b c d => R b a c d) = -pairing D R := by
    intro D; simp only [pairing, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hR.1]; ring
  have n2 : ∀ D : ι → ι → ι → ι → ℝ, pairing D (fun a b c d => R a b d c) = -pairing D R := by
    intro D; simp only [pairing, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hR.2]; ring
  have h1 : pairing (fun a b c d => C b a c d) R = -pairing C R := by
    rw [pairing_swap12, n1]
  have h2 : pairing (fun a b c d => C a b d c) R = -pairing C R := by
    rw [pairing_swap34, n2]
  have h3 : pairing (fun a b c d => C b a d c) R = pairing C R := by
    have : pairing (fun a b c d => C b a d c) R =
        pairing (fun a b c d => C b a c d) (fun a b c d => R a b d c) := pairing_swap34 _ _
    rw [this, n2, pairing_swap12, n1, neg_neg]
  have e : anti C = fun a b c d => (1/4 : ℝ) * C a b c d - (1/4) * C b a c d
      - (1/4) * C a b d c + (1/4) * C b a d c := by
    funext a b c d; simp only [anti]; ring
  have hlin : ∀ (s : ℝ) (D : ι → ι → ι → ι → ℝ),
      pairing (fun a b c d => s * D a b c d) R = s * pairing D R := by
    intro s D; simp only [pairing, Finset.mul_sum, mul_assoc]
  have hadd : ∀ (D E : ι → ι → ι → ι → ℝ),
      pairing (fun a b c d => D a b c d + E a b c d) R = pairing D R + pairing E R := by
    intro D E; simp only [pairing, add_mul, Finset.sum_add_distrib]
  rw [e, hadd, pairing_sub, pairing_sub, hlin, hlin, hlin, hlin, h1, h2, h3]
  ring

theorem act4_swap12 (A : Matrix ι ι ℝ) (C : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    act4 A (fun p q r s => C q p r s) a b c d = act4 A C b a c d := by
  unfold act4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem act4_swap34 (A : Matrix ι ι ℝ) (C : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    act4 A (fun p q r s => C p q s r) a b c d = act4 A C a b d c := by
  unfold act4
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem act4_lin (A : Matrix ι ι ℝ) (C D E F : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    act4 A (fun p q r s => (C p q r s - D p q r s - E p q r s + F p q r s) / 4) a b c d =
      (act4 A C a b c d - act4 A D a b c d - act4 A E a b c d + act4 A F a b c d) / 4 := by
  simp only [act4, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Antisymmetrization commutes with the carrier group.** -/
theorem act4_anti (A : Matrix ι ι ℝ) (C : ι → ι → ι → ι → ℝ) :
    act4 A (anti C) = anti (act4 A C) := by
  funext a b c d
  have h2 := act4_swap12 A C a b c d
  have h3 := act4_swap34 A C a b c d
  have h4 : act4 A (fun p q r s => C q p s r) a b c d = act4 A C b a d c := by
    have := act4_swap12 A (fun p q r s => C p q s r) a b c d
    rw [this, act4_swap34]
  unfold anti
  rw [act4_lin, h2, h3, h4]

/-- **The first curvature response is the scalar curvature.** -/
theorem linear_curvature_response (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (C : ι → ι → ι → ι → ℝ) (hC : Isotropic (diagonal ε) C) :
    ∃ K : ℝ, ∀ R : ι → ι → ι → ι → ℝ, PairAntisymm R →
      pairing C R = K * ∑ a, ∑ b, ε a * ε b * R a b a b := by
  have hI : Isotropic ((1 : Matrix ι ι ℝ)ᵀ * diagonal ε * 1) (anti C) := by
    intro A hA a b c d
    rw [act4_anti]
    have hA' : Aᵀ * diagonal ε * A = diagonal ε := by simpa using hA
    have := hC A hA'
    simp only [anti, this]
  obtain ⟨K, hK⟩ := isotropic_const_curv_general ε hε 1 (by simp) (anti C)
    (anti_pairAntisymm C) hI
  refine ⟨2 * K, fun R hR => ?_⟩
  rw [← pairing_anti C R hR]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at hK
  have e : anti C = fun a b c d => K * (diagonal ε a c * diagonal ε b d) -
      K * (diagonal ε a d * diagonal ε b c) := by
    funext a b c d; rw [hK]; ring
  have g1 : ∀ a b, ∑ c, ∑ d, K * (diagonal ε a c * diagonal ε b d) * R a b c d =
      K * (ε a * ε b * R a b a b) := by
    intro a b
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun c _ hc => by
      simp [diagonal_apply, Ne.symm hc])]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun d _ hd => by
      simp [diagonal_apply, Ne.symm hd])]
    simp [diagonal_apply]; ring
  have g2 : ∀ a b, ∑ c, ∑ d, K * (diagonal ε a d * diagonal ε b c) * R a b c d =
      -(K * (ε a * ε b * R a b a b)) := by
    intro a b
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun c _ hc => by
      simp [diagonal_apply, Ne.symm hc])]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun d _ hd => by
      simp [diagonal_apply, Ne.symm hd])]
    simp [diagonal_apply]; rw [hR.2 a b a b]; ring
  rw [e]
  simp only [pairing, sub_mul, Finset.sum_sub_distrib, g1, g2, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end QEG.PaperII
