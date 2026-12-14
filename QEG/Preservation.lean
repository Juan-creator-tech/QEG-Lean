module

public import QEG.Lemma71
public import QEG.Isotropy

@[expose] public section

/-!
# QEG, Paper I, Lemma 7.1: the infinitesimal form of the preservation of inertia

The return `R(s) = e^{sB}` preserves the recorded inertia form,
`R(s)ᵀ M R(s) = M` for every `s`. Differentiating at `s = 0` gives `Bᵀ M + M B = 0`,
the form used in `Lemma71.persistent_return_derived`.
-/

namespace QEG.Lemma71

open Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Infinitesimal preservation.** If `e^{sB}` preserves `M` for every `s`, then
`Bᵀ M + M B = 0`. -/
theorem infinitesimal_preservation (B M : Matrix n n ℝ)
    (h : ∀ s : ℝ, (exp (s • B))ᵀ * M * exp (s • B) = M) : Bᵀ * M + M * B = 0 := by
  have hT : ∀ s : ℝ, (exp (s • B))ᵀ = exp (s • Bᵀ) := by
    intro s; rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Bᵀ (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B (0 : ℝ)
  have hF := (h1.mul_const M).mul h2
  simp only [zero_smul, exp_zero, Matrix.mul_one, Matrix.one_mul] at hF
  have hF' : HasDerivAt (fun _ : ℝ => M) (Bᵀ * M + M * B) 0 := by
    apply hF.congr_of_eventuallyEq
    filter_upwards with s
    show M = exp (s • Bᵀ) * M * exp (s • B)
    rw [← hT s]; exact (h s).symm
  exact hF'.unique (hasDerivAt_const 0 M)

/-- **Lemma 7.1 from the group of returns.** The hypotheses are the irreducible block,
naturality, the preservation `e^{sB}ᵀ M e^{sB} = M` for every `s`, a nontrivial return
and the one-pole equation. -/
theorem persistent_return_group [Nonempty n] {S : Set (Matrix n n ℝ)}
    (hS : IrreducibleBlock S) {B : Matrix n n ℝ} (hB : ∀ A ∈ S, Commute A B)
    (M K : Matrix n n ℝ) (hM : M.det ≠ 0)
    (hpres : ∀ s : ℝ, (exp (s • B))ᵀ * M * exp (s • B) = M) (hB0 : B ≠ 0)
    (hosc : M * (B * B) + K = 0) :
    ∃ ω : ℝ, 0 < ω ∧ B * B = -(ω ^ 2) • (1 : Matrix n n ℝ) ∧ K = ω ^ 2 • M :=
  persistent_return_derived hS hB M K hM (infinitesimal_preservation B M hpres) hB0 hosc

end QEG.Lemma71

namespace QEG.Connection

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quad_sum (f g : ι → ι → ℝ) :
    ∑ p, ∑ q, ∑ r, ∑ s, f p r * g q s = (∑ p, ∑ r, f p r) * (∑ q, ∑ s, g q s) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [Finset.mul_sum]

theorem quad_sum' (f g : ι → ι → ℝ) :
    ∑ p, ∑ q, ∑ r, ∑ s, f p s * g q r = (∑ p, ∑ s, f p s) * (∑ q, ∑ r, g q r) := by
  have : ∀ p q, ∑ r, ∑ s, f p s * g q r = ∑ s, ∑ r, f p s * g q r := fun p q => Finset.sum_comm
  simp only [this]
  exact quad_sum f g

/-- The constant-curvature form transported by a frame `P`: with `g = Pᵀ D P`. -/
theorem act4_constForm (P D : Matrix ι ι ℝ) (K : ℝ) (a b c d : ι) :
    act4 P (fun p q r s => K * (D p r * D q s - D p s * D q r)) a b c d =
      K * ((Pᵀ * D * P) a c * (Pᵀ * D * P) b d - (Pᵀ * D * P) a d * (Pᵀ * D * P) b c) := by
  have hg : ∀ x y, (Pᵀ * D * P) x y = ∑ p, ∑ r, P p x * D p r * P r y := by
    intro x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have e : ∀ p q r s, P p a * P q b * P r c * P s d * (K * (D p r * D q s - D p s * D q r)) =
      K * ((P p a * D p r * P r c) * (P q b * D q s * P s d)) -
        K * ((P p a * D p s * P s d) * (P q b * D q r * P r c)) := by
    intro p q r s; ring
  have h1 : ∑ p, ∑ q, ∑ r, ∑ s, K * ((P p a * D p r * P r c) * (P q b * D q s * P s d)) =
      K * ((Pᵀ * D * P) a c * (Pᵀ * D * P) b d) := by
    rw [hg, hg, ← quad_sum (fun p r => P p a * D p r * P r c) (fun q s => P q b * D q s * P s d)]
    simp only [Finset.mul_sum]
  have h2 : ∑ p, ∑ q, ∑ r, ∑ s, K * ((P p a * D p s * P s d) * (P q b * D q r * P r c)) =
      K * ((Pᵀ * D * P) a d * (Pᵀ * D * P) b c) := by
    rw [hg, hg, ← quad_sum' (fun p s => P p a * D p s * P s d) (fun q r => P q b * D q r * P r c)]
    simp only [Finset.mul_sum]
  simp only [act4, e, Finset.sum_sub_distrib]
  rw [h1, h2, mul_sub]

/-- **Isotropy in an orthonormal frame gives constant sectional type for `g`.** If
`g = Pᵀ diag(ε) P` and the curvature is `R = P·R̃` with `R̃` its components in the frame,
antisymmetric in each pair and isotropic for `diag(ε)`, then
`R_{abcd} = K (g_{ac} g_{bd} - g_{ad} g_{bc})`. -/
theorem frame_const_curv (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (P : Matrix ι ι ℝ)
    (Rf : ι → ι → ι → ι → ℝ) (hA : PairAntisymm Rf) (hI : Isotropic (diagonal ε) Rf) :
    ∃ K : ℝ, ∀ a b c d, act4 P Rf a b c d =
      K * ((Pᵀ * diagonal ε * P) a c * (Pᵀ * diagonal ε * P) b d -
        (Pᵀ * diagonal ε * P) a d * (Pᵀ * diagonal ε * P) b c) := by
  obtain ⟨K, hK⟩ := isotropic_const_curv ε hε Rf hA hI
  refine ⟨K, fun a b c d => ?_⟩
  rw [← act4_constForm]
  have : Rf = fun p q r s => K * (diagonal ε p r * diagonal ε q s - diagonal ε p s * diagonal ε q r) :=
    funext fun p => funext fun q => funext fun r => funext fun s => hK p q r s
  rw [this]

end QEG.Connection
