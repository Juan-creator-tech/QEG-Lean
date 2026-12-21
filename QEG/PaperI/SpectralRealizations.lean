module

public import QEG.PaperI.Spectral
public import QEG.PaperI.PoleContent

/-!
# Paper I, Supplement, Section «Further realizations of the primitive spectral class»

* Prop. «Pole counting reduces a polynomial higher-derivative response to second order»:
  `symmetric_commutant_scalar` (a self-adjoint element of the commutant of an irreducible
  orthogonal representation is a real scalar), `symbol_scalar` (`P(ω) = p(ω²) I_V`) and
  `degree_one_of_single_root` (a real polynomial with a single complex zero is affine).
* Prop. «Matrix closure on an isotypic block»: `ker_mul_invertible` (an invertible factor changes
  neither kernels nor nullities).
* Prop. «Modal composition produces a matrix ladder»: `modal_ladder` (`T_n = T_1^n`, `n ∈ ℤ`).
* Prop. «Chernoff composition»: the first-order generator is skew (`generator_skew`) and the
  energy is conserved along it (`energy_conserved`); the product formula and the Laplace
  representation (Chernoff's theorem and the Hille–Yosida–Phillips Laplace formula, for closed
  generators on the energy space) are not formalized here.
-/

@[expose] public section

namespace QEG.PaperI.SpecReal

open Polynomial Matrix

/-- **A self-adjoint element of the commutant of an irreducible representation is a scalar**
(Schur): a real eigenvalue exists by the spectral theorem, and its eigenspace is invariant. -/
theorem symmetric_commutant_scalar {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] {G : Type*} (ρ : G → W →ₗ[ℝ] W)
    (hirr : ∀ U : Submodule ℝ W, (∀ g, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤)
    (T : W →ₗ[ℝ] W) (hT : T.IsSymmetric) (hcomm : ∀ g, ρ g ∘ₗ T = T ∘ₗ ρ g) :
    ∃ c : ℝ, T = c • LinearMap.id := by
  have hpos : 0 < Module.finrank ℝ W := Module.finrank_pos
  set μ := hT.eigenvalues rfl ⟨0, hpos⟩
  have hev := hT.hasEigenvalue_eigenvalues rfl ⟨0, hpos⟩
  have hinv : ∀ g, ∀ w ∈ Module.End.eigenspace T μ, ρ g w ∈ Module.End.eigenspace T μ := by
    intro g w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have := congrArg (fun F : W →ₗ[ℝ] W => F w) (hcomm g)
    simp only [LinearMap.comp_apply] at this
    rw [← this, hw, map_smul]
  rcases hirr _ hinv with h | h
  · exact absurd h hev
  · refine ⟨μ, LinearMap.ext fun w => ?_⟩
    have : w ∈ Module.End.eigenspace T μ := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at this
    simpa using this

/-- **The symbol is scalar**: `P(ω) = Σ (-1)^k ω^{2k} A_k = p(ω²) I_V`. -/
theorem symbol_scalar {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] {G : Type*} (ρ : G → W →ₗ[ℝ] W)
    (hirr : ∀ U : Submodule ℝ W, (∀ g, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤)
    {n : ℕ} (A : Fin (n + 1) → W →ₗ[ℝ] W) (hA : ∀ k, (A k).IsSymmetric)
    (hcomm : ∀ k g, ρ g ∘ₗ A k = A k ∘ₗ ρ g) :
    ∃ a : Fin (n + 1) → ℝ, ∀ ω : ℝ,
      ∑ k : Fin (n + 1), ((-1) ^ (k : ℕ) * ω ^ (2 * (k : ℕ))) • A k =
        (∑ k : Fin (n + 1), (-1) ^ (k : ℕ) * ω ^ (2 * (k : ℕ)) * a k) • LinearMap.id := by
  choose a ha using fun k => symmetric_commutant_scalar ρ hirr (A k) (hA k) (hcomm k)
  refine ⟨a, fun ω => ?_⟩
  simp only [ha, smul_smul, Finset.sum_smul]

/-- **A real polynomial with a single complex zero (counted with multiplicity) is affine.** -/
theorem degree_one_of_single_root (p : ℝ[X]) (h : (p.map (algebraMap ℝ ℂ)).roots.card = 1) :
    p.natDegree = 1 := by
  rw [← h, IsAlgClosed.card_roots_map_eq_natDegree_of_injective p (algebraMap ℝ ℂ).injective]

/-- **Composite with «Minimal spectral closure»**: when the complex zeros of `p` are the zeros of
a primitive unmarked candidate, `p` is affine and the local normal form is second order. -/
theorem ostrogradsky_from_closure {a : QEG.PaperI.PoleCand}
    (ha : QEG.PaperI.poleGrading.PrimitiveUnmarked a) (p : ℝ[X])
    (hroots : (p.map (algebraMap ℝ ℂ)).roots = ((a.1.map fun z : ℝ => (z : ℂ)) : Multiset ℂ)) :
    p.natDegree = 1 := by
  apply degree_one_of_single_root
  rw [hroots, Multiset.coe_card, List.length_map]
  exact QEG.PaperI.minimal_spectral_closure ha

/-- **Composite with «Minimal spectral closure», on all real symbols** (S10 with the pole-content
grading of all symbols): a primitive unmarked symbol is affine, so the local normal form is second
order. -/
theorem ostrogradsky_from_closure_general (hODE : QEG.PaperI.Cited.ConstantCoefficientDimension)
    {Φ : QEG.PaperI.PoleContent.Sym}
    (hΦ : (QEG.PaperI.PoleContent.genGrading hODE).PrimitiveUnmarked Φ) : Φ.1.natDegree = 1 :=
  (QEG.PaperI.PoleContent.minimal_spectral_closure_general hODE hΦ).1

/-- **Proposition «Pole counting reduces to second order», composed** (S10). On an irreducible block
the symmetric coefficients `A_k` of `P(ω) = Σ (−1)^k ω^{2k} A_k` commuting with the representation
are scalars (`symbol_scalar`), so `P(ω) = p(ω²) I`; when the reduced scalar symbol `p` is primitive
unmarked (minimal spectral closure), `p = a(X − z₁)` and `P(ω) = a(ω² − z₁) I`: the local normal form
is second order. -/
theorem pole_counting_second_order (hODE : QEG.PaperI.Cited.ConstantCoefficientDimension)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] {G : Type*} (ρ : G → W →ₗ[ℝ] W)
    (hirr : ∀ U : Submodule ℝ W, (∀ g, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤)
    {n : ℕ} (A : Fin (n + 1) → W →ₗ[ℝ] W) (hA : ∀ k, (A k).IsSymmetric)
    (hcomm : ∀ k g, ρ g ∘ₗ A k = A k ∘ₗ ρ g) (hne : ∃ k, A k ≠ 0)
    (hprim : ∀ (p : ℝ[X]) (hp : p ≠ 0),
      (∀ ω : ℝ, ∑ k : Fin (n + 1), ((-1) ^ (k : ℕ) * ω ^ (2 * (k : ℕ))) • A k =
        p.eval (ω ^ 2) • LinearMap.id) →
      (QEG.PaperI.PoleContent.genGrading hODE).PrimitiveUnmarked ⟨p, hp⟩) :
    ∃ c z₁ : ℝ, c ≠ 0 ∧ ∀ ω : ℝ,
      ∑ k : Fin (n + 1), ((-1) ^ (k : ℕ) * ω ^ (2 * (k : ℕ))) • A k =
        (c * (ω ^ 2 - z₁)) • LinearMap.id := by
  choose a ha using fun k => symmetric_commutant_scalar ρ hirr (A k) (hA k) (hcomm k)
  set p : ℝ[X] := ∑ k : Fin (n + 1), C ((-1) ^ (k : ℕ) * a k) * X ^ (k : ℕ)
  have hP : ∀ ω : ℝ, ∑ k : Fin (n + 1), ((-1) ^ (k : ℕ) * ω ^ (2 * (k : ℕ))) • A k =
      p.eval (ω ^ 2) • LinearMap.id := by
    intro ω
    simp only [p, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ha, smul_smul]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; rw [← pow_mul]; ring
  have hp : p ≠ 0 := by
    obtain ⟨k, hk⟩ := hne
    have hak : a k ≠ 0 := by
      intro h0; apply hk; rw [ha k, h0, zero_smul]
    intro h0
    have hc := congrArg (fun q : ℝ[X] => q.coeff (k : ℕ)) h0
    simp only [p, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hj) (by simp)] at hc
    simp only [if_true] at hc
    have : ((-1 : ℝ) ^ (k : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hak ((mul_eq_zero.mp hc).resolve_left this)
  obtain ⟨-, c, z₁, hc, hpe⟩ :=
    QEG.PaperI.PoleContent.minimal_spectral_closure_general hODE (hprim p hp hP)
  refine ⟨c, z₁, hc, fun ω => ?_⟩
  rw [hP ω]
  simp only at hpe
  rw [hpe]; simp

/-- **An invertible factor changes neither kernels nor nullities.** -/
theorem ker_mul_invertible {V : Type*} [AddCommGroup V] [Module ℝ V] (Z H : V →ₗ[ℝ] V)
    (hZ : Function.Injective Z) : LinearMap.ker (Z ∘ₗ H) = LinearMap.ker H := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun h => hZ (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

/-- **Modal composition produces a matrix ladder**: Toeplitz transfer composing without an
intermediate datum is `T_n = T_1^n` for every `n ∈ ℤ` when `T_1` is invertible. -/
theorem modal_ladder {M : Type*} [Monoid M] (T : ℤ → M) (hT : ∀ p q, T (p + q) = T p * T q)
    (u : Mˣ) (hu : (u : M) = T 1) : ∀ n : ℤ, T n = ((u ^ n : Mˣ) : M) := by
  have h0 : T 0 = 1 := by
    have := hT 0 1
    rw [zero_add, ← hu] at this
    have := congrArg (· * ((u⁻¹ : Mˣ) : M)) this
    simpa [mul_assoc] using this.symm
  have hnat : ∀ n : ℕ, T n = ((u ^ (n : ℤ) : Mˣ) : M) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.cast_succ, hT, ih, ← hu, _root_.zpow_add_one, Units.val_mul]
  intro n
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hnat m
  · have hsum := hT (-(m : ℤ)) m
    rw [neg_add_cancel, h0, hnat m] at hsum
    have := congrArg (· * ((u ^ (m : ℤ))⁻¹ : Mˣ).val) hsum
    simp only [one_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one] at this
    rw [← this, _root_.zpow_neg]

/-- The first-order generator on the energy space. -/
def gen {m : Type*} [Fintype m] [DecidableEq m] (Kh Mih : Matrix m m ℝ) :
    Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  fromBlocks 0 (Kh * Mih) (-(Mih * Kh)) 0

/-- **The generator is skew on the positive energy space.** -/
theorem generator_skew {m : Type*} [Fintype m] [DecidableEq m] (Kh Mih : Matrix m m ℝ)
    (hK : Khᵀ = Kh) (hM : Mihᵀ = Mih) : (gen Kh Mih)ᵀ = -gen Kh Mih := by
  simp only [gen, fromBlocks_transpose, transpose_zero, transpose_mul, transpose_neg, hK, hM,
    fromBlocks_neg, neg_zero, neg_neg]

/-- **The quadratic energy is conserved**: `⟨Ψ, 𝔄Ψ⟩ = 0` for a skew generator. -/
theorem energy_conserved {m : Type*} [Fintype m] (A : Matrix m m ℝ) (hA : Aᵀ = -A) (x : m → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (Aᵀ *ᵥ x) := by
    symm; rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  rw [hA, neg_mulVec, dotProduct_neg] at h
  linarith

end QEG.PaperI.SpecReal
