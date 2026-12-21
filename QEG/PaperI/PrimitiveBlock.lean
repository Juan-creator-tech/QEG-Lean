module

public import QEG.PaperI.AnalyticSymbol
public import QEG.PaperI.PoleContent

/-!
# Paper I: the degree of the tensor symbol is two (the primitive block)

The carrier comparison `G` is any nondegenerate symmetric form; its signature is not used. In a
sign frame of `G` (`exists_sign_frame`), the plane `(0,1)` carries covectors `k = a e⁰ + b e¹` with
`q_G(k) = σ₀ a² + σ₁ b²` (`frame_qG`), and the transverse traceless polarization
`ε = e_A ⊗ e_A − e_B ⊗ e_B` is fixed by the isometries of `G` acting on that plane (rotations when
`σ₀ = σ₁`, boosts when `σ₀ = −σ₁`; `block_iso`, from the derived isometry invariance). A
homogeneous analytic block symbol of degree `2j` invariant under them is `c q_G^j` on the plane
(`block_power`: by rotation to the axis, or on the null quadrant and the identity theorem). The
representing polynomial `C c X^j` in `q_G` has degree one by the history count of the primitive
unmarked block (`block_degree_le_one`) and is positive because a constant symbol vanishes on
symmetric tensors (`K_const_kills`), so `N = 2`, and `PrimitiveRealization.degree_two` closes the
tensor pole: the quadratic symbol is the Fierz–Pauli symbol of `G` up to one constant.
-/

@[expose] public section
open scoped FourierTransform RealInnerProductSpace
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral
namespace QEG.PaperI.Block
variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- A covector of the null plane: `k = a dx⁺ + b dx⁻`, with `q_G(k) = 2ab`. -/
def kv (a b : ℝ) : Idx n → ℝ
  | .inl 0 => a
  | .inl 1 => b
  | .inr _ => 0

noncomputable def ky (a b : ℝ) : W n := WithLp.toLp 2 (kv a b)

theorem ky_smul (t a b : ℝ) : t • (ky a b : W n) = ky (t * a) (t * b) := by
  apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
  funext μ; rcases μ with i | i <;> [fin_cases i; skip] <;> simp [ky, kv]

/-- A transverse traceless polarization `ε = e_A ⊗ e_A − e_B ⊗ e_B`. -/
def eps (A B : Fin n) : Idx n × Idx n → ℝ
  | (.inr i, .inr j) => if i = j then (if i = A then 1 else if i = B then -1 else 0) else 0
  | _ => 0

noncomputable def epsv (A B : Fin n) : Fin (Fintype.card (Idx n × Idx n)) → ℂ :=
  fun p => ((eps A B (eP.symm p) : ℝ) : ℂ)

/-- The scalar symbol of the transverse traceless block on the null plane. -/
noncomputable def blockSym (K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n)))
    (Fin (Fintype.card (Idx n × Idx n))) ℂ) (A B : Fin n) (a b : ℝ) : ℂ :=
  pair (epsv A B) (K (ky a b) *ᵥ epsv A B)

theorem ky_decomp (a b : ℝ) : (ky a b : W n) = a • ky 1 0 + b • ky 0 1 := by
  apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
  funext μ; rcases μ with i | i <;> [fin_cases i; skip] <;> simp [ky, kv]


/-- A linear map of covector space acting by `M` on the plane `(0,1)` and trivially on the
transverse directions. -/
noncomputable def blk (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.fromBlocks M 0 0 1

theorem blk_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) : (blk M : Matrix (Idx n) (Idx n) ℝ) * blk N = blk (M * N) := by
  simp [blk, Matrix.fromBlocks_multiply]

theorem blk_one : (blk 1 : Matrix (Idx n) (Idx n) ℝ) = 1 := by
  simp [blk, Matrix.fromBlocks_one]

theorem blk_det (M : Matrix (Fin 2) (Fin 2) ℝ) : (blk M : Matrix (Idx n) (Idx n) ℝ).det = M.det := by
  simp [blk]

theorem blk_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) : (blk M : Matrix (Idx n) (Idx n) ℝ)ᵀ = blk Mᵀ := by
  simp [blk, Matrix.fromBlocks_transpose]

theorem diag_split (σ : Idx n → ℝ) :
    Matrix.diagonal σ = Matrix.fromBlocks (Matrix.diagonal (σ ∘ Sum.inl)) 0 0
      (Matrix.diagonal (σ ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_diagonal]; congr 1; funext μ; rcases μ with i | i <;> rfl

/-- `blk M` is an isometry of the sign-diagonal form when `M` is one on the plane. -/
theorem blk_iso (σ : Idx n → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : Mᵀ * Matrix.diagonal (σ ∘ Sum.inl) * M = Matrix.diagonal (σ ∘ Sum.inl)) :
    (blk M)ᵀ * Matrix.diagonal σ * blk M = Matrix.diagonal σ := by
  rw [blk_transpose, diag_split]
  simp only [blk, Matrix.fromBlocks_multiply]
  simp [hM]

theorem blk_ky (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    lin (blk M)ᵀ (ky a b : W n) = ky (M 0 0 * a + M 1 0 * b) (M 0 1 * a + M 1 1 * b) := by
  apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
  funext μ
  rw [blk_transpose]
  simp only [lin, Matrix.toEuclideanLin, blk]
  rcases μ with i | i <;> [fin_cases i; skip] <;>
    simp [ky, kv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks, Matrix.one_apply] <;> ring

/-- The polarization matrix of `ε`. -/
def epsM (A B : Fin n) : Matrix (Idx n) (Idx n) ℝ := fun μ ν => eps A B (μ, ν)

theorem epsM_blocks (A B : Fin n) :
    epsM A B = Matrix.fromBlocks 0 0 0
      (Matrix.diagonal fun i => if i = A then 1 else if i = B then -1 else 0) := by
  ext μ ν
  rcases μ with i | i <;> rcases ν with j | j <;> simp [epsM, eps, Matrix.fromBlocks, Matrix.diagonal]

theorem Pt_vec (B : Matrix (Idx n) (Idx n) ℝ) (H : Matrix (Idx n) (Idx n) ℝ) :
    Pt B *ᵥ (fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ)) =
      fun p => (((Bᵀ * H * B) (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ) := by
  funext i
  have hv := congrFun (tmat_vec B H) (eP.symm i)
  simp only [mulVec, dotProduct, Matrix.transpose_apply] at hv
  rw [← hv]
  simp only [Pt, mulVec, dotProduct]
  rw [← Equiv.sum_comp eP]
  push_cast
  simp only [Equiv.symm_apply_apply]

/-- The plane maps fix the transverse polarization. -/
theorem Pt_blk_eps (A B : Fin n) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Pt (blk M) *ᵥ epsv A B = epsv A B := by
  have e : epsv A B = fun p => ((epsM A B (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ) := rfl
  rw [e, Pt_vec]
  congr 1; funext p; congr 2
  rw [blk_transpose, epsM_blocks]
  simp [blk, Matrix.fromBlocks_multiply]

theorem tmat_mul (B C : Matrix (Idx n) (Idx n) ℝ) : tmat (B * C) = tmat B * tmat C := by
  ext p r
  simp only [tmat, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem Pt_mul (B C : Matrix (Idx n) (Idx n) ℝ) : Pt (B * C) = Pt C * Pt B := by
  ext i j
  simp only [Pt, Matrix.mul_apply, tmat_mul]
  push_cast
  rw [← Equiv.sum_comp eP]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem Pt_one : Pt (1 : Matrix (Idx n) (Idx n) ℝ) = 1 := by
  ext i j
  simp only [Pt, tmat, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have : eP.symm j ≠ eP.symm i := fun e => h (eP.symm.injective e).symm
    rcases hj : eP.symm j with ⟨a1, a2⟩
    rcases hi : eP.symm i with ⟨b1, b2⟩
    rw [hj, hi] at this
    by_cases h1 : a1 = b1
    · have h2 : a2 ≠ b2 := fun h2 => this (by rw [h1, h2])
      simp [h, h2]
    · simp [h, h1]

/-- The symbol in a frame: `K_F(y) = Pt(F⁻¹)ᴴ K(F⁻ᵀ y) Pt(F⁻¹)`. -/
noncomputable def frameK (Finv : Matrix (Idx n) (Idx n) ℝ)
    (K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ)
    (y : W n) : Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ :=
  (Pt Finv)ᴴ * K (lin Finvᵀ y) * Pt Finv

/-- The rotations of the plane, `c² + s² = 1`. -/
noncomputable def rotM (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]

/-- The boosts of the plane, `λ ≠ 0`, acting as `λ`, `λ⁻¹` on `a + b`, `a − b`. -/
noncomputable def boostM (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(l + l⁻¹) / 2, (l - l⁻¹) / 2; (l - l⁻¹) / 2, (l + l⁻¹) / 2]

theorem rotM_iso (s0 c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (rotM c s)ᵀ * Matrix.diagonal ![s0, s0] * rotM c s = Matrix.diagonal ![s0, s0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> first | ring1 | linear_combination s0 * h | linear_combination (-s0) * h

theorem rotM_inv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rotM c (-s) * rotM c s = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotM, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h | linear_combination (-1 : ℝ) * h

theorem rotM_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : |(rotM c s).det| = 1 := by
  rw [rotM, Matrix.det_fin_two_of]; rw [show c * c - -s * s = 1 by linear_combination h]; simp

theorem boostM_iso (s0 l : ℝ) (hl : l ≠ 0) :
    (boostM l)ᵀ * Matrix.diagonal ![s0, -s0] * boostM l = Matrix.diagonal ![s0, -s0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boostM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> field_simp <;> ring

theorem boostM_inv (l : ℝ) (hl : l ≠ 0) : boostM l⁻¹ * boostM l = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostM, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem boostM_det (l : ℝ) (hl : l ≠ 0) : |(boostM l).det| = 1 := by
  rw [boostM, Matrix.det_fin_two_of]
  rw [show (l + l⁻¹) / 2 * ((l + l⁻¹) / 2) - (l - l⁻¹) / 2 * ((l - l⁻¹) / 2) = 1 by
    field_simp; ring]
  simp

/-- **Sign frames exist** for every nondegenerate symmetric comparison (spectral theorem and
rescaling by `|λ|^{-1/2}`): `Fᵀ G F = diag(σ)`, `σ = ±1`. -/
theorem exists_sign_frame {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (hs : Gᵀ = G) (hd : G.det ≠ 0) :
    ∃ F Finv : Matrix ι ι ℝ, ∃ σ : ι → ℝ, Finv * F = 1 ∧ (∀ μ, σ μ = 1 ∨ σ μ = -1) ∧
      Fᵀ * G * F = Matrix.diagonal σ := by
  have hH : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hs]
  obtain ⟨U, hU⟩ : ∃ U : Matrix ι ι ℝ, U = (hH.eigenvectorUnitary : Matrix ι ι ℝ) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ι → ℝ, l = hH.eigenvalues := ⟨_, rfl⟩
  have hspec : G = U * Matrix.diagonal l * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [hU, hl, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    convert this using 3
    congr 1
  have hUU : Uᵀ * U = 1 := by
    rw [hU, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hl0 : ∀ i, l i ≠ 0 := by
    intro i h0
    apply hd
    rw [hH.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← hl, h0])
  have hsq : ∀ i, 0 < Real.sqrt |l i| := fun i => Real.sqrt_pos.2 (abs_pos.2 (hl0 i))
  refine ⟨U * Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹),
    Matrix.diagonal (fun i => Real.sqrt |l i|) * Uᵀ, fun i => l i / |l i|, ?_, ?_, ?_⟩
  · calc Matrix.diagonal (fun i => Real.sqrt |l i|) * Uᵀ * (U * Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹))
        = Matrix.diagonal (fun i => Real.sqrt |l i|) * (Uᵀ * U) * Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i; exact mul_inv_cancel₀ (hsq i).ne'
  · intro μ
    rcases lt_or_gt_of_ne (hl0 μ) with h | h
    · right; show l μ / |l μ| = -1; rw [abs_of_neg h, div_neg, div_self (hl0 μ)]
    · left; show l μ / |l μ| = 1; rw [abs_of_pos h, div_self (hl0 μ)]
  · rw [hspec, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹) * Uᵀ * (U * Matrix.diagonal l * Uᵀ) *
          (U * Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹))
        = Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹) * (Uᵀ * U) * Matrix.diagonal l * (Uᵀ * U) *
          Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          congr 1; funext i
          have h1 := Real.mul_self_sqrt (abs_nonneg (l i))
          have h2 := (hsq i).ne'
          have h3 : Real.sqrt |l i| ^ 2 = |l i| := Real.sq_sqrt (abs_nonneg _)
          have h4 : |l i| ≠ 0 := abs_ne_zero.2 (hl0 i)
          field_simp
          rw [h3]; field_simp

/-- In a sign frame, the comparison of a plane covector is `q_G(k) = σ₀ a² + σ₁ b²`. -/
theorem frame_qG (G F Finv : Matrix (Idx n) (Idx n) ℝ) (hFi : Finv * F = 1) (σ : Idx n → ℝ)
    (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1) (hfr : Fᵀ * G * F = Matrix.diagonal σ) (a b : ℝ) :
    (Finvᵀ *ᵥ kv a b) ⬝ᵥ (G⁻¹ *ᵥ (Finvᵀ *ᵥ kv a b)) = σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2 := by
  have hFi' : F * Finv = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hFi
  have hσσ : Matrix.diagonal σ * Matrix.diagonal σ = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext μ
    rcases hσ μ with h | h <;> rw [h] <;> norm_num
  have hGF : G = Finvᵀ * Matrix.diagonal σ * Finv := by
    rw [← hfr]
    calc G = (F * Finv)ᵀ * G * (F * Finv) := by rw [hFi']; simp
      _ = Finvᵀ * (Fᵀ * G * F) * Finv := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hinv : G⁻¹ = F * Matrix.diagonal σ * Fᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hGF]
    calc F * Matrix.diagonal σ * Fᵀ * (Finvᵀ * Matrix.diagonal σ * Finv)
        = F * Matrix.diagonal σ * (Finv * F)ᵀ * Matrix.diagonal σ * Finv := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hFi, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc F, hσσ, Matrix.mul_one,
            hFi']
  have key : ∀ (P X : Matrix (Idx n) (Idx n) ℝ) (v : Idx n → ℝ),
      (Pᵀ *ᵥ v) ⬝ᵥ (X *ᵥ (Pᵀ *ᵥ v)) = v ⬝ᵥ ((P * X * Pᵀ) *ᵥ v) := by
    intro P X v
    symm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [key, hinv]
  have e : Finv * (F * Matrix.diagonal σ * Fᵀ) * Finvᵀ = Matrix.diagonal σ := by
    calc Finv * (F * Matrix.diagonal σ * Fᵀ) * Finvᵀ
        = (Finv * F) * Matrix.diagonal σ * (Finv * F)ᵀ := by
          rw [Matrix.transpose_mul Finv F]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hFi]; simp
  rw [e]
  simp [Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv]
  ring

end QEG.PaperI.Block

namespace QEG.PaperI

open Block Density Polynomial

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- **Two transverse directions of equal sign** (pigeonhole): in a sign frame with at least three
transverse directions, two of them carry the same sign. This is the existence of the choice
`A`, `B`, `σ_AB` of `PrimitiveRealization`. -/
theorem exists_equal_sign_pair {n : ℕ} (hn : 3 ≤ n) (σ : Idx n → ℝ)
    (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1) :
    ∃ A B : Fin n, A ≠ B ∧ σ (.inr A) = σ (.inr B) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  rcases hσ (.inr a) with h1 | h1 <;> rcases hσ (.inr b) with h2 | h2 <;>
    rcases hσ (.inr c) with h3 | h3
  all_goals first
    | exact ⟨a, b, hab, h1.trans h2.symm⟩
    | exact ⟨a, c, hac, h1.trans h3.symm⟩
    | exact ⟨b, c, hbc, h2.trans h3.symm⟩

/-- **The primitive block of an analytic flat realization** (`n ≥ 2` transverse directions).
The block is read in a sign frame `F` of the carrier comparison, `Fᵀ G F = diag(σ)` with
`σ = ±1` (such a frame exists for every nondegenerate symmetric `G`, `exists_sign_frame`; the
signature is not fixed here). In the frame, the covectors of the plane `(0,1)` are
`k = a e⁰ + b e¹` with `q_G(k) = σ₀ a² + σ₁ b²` (`frame_qG`), and the transverse traceless
polarization is `ε = e_A ⊗ e_A − e_B ⊗ e_B`. Two readings of the text (Theorem «Minimal spectral
closure», proof): «the generated term closure of the unmarked propagating operation requires one
nontrivial homogeneous history, since a block whose symbol has no zero carries no history and does
not propagate» (`block_ne`; that the symbol vanishes at `k = 0` is derived from the annihilation
of relabellings, `K_const_kills`); and the definition of a primitive unmarked realization
(Definition «Φ-closed»: «its complete data are the stage data together with those of the generated
class, with no supplied datum»), read on the Cauchy data of the block: every history of the block
symbol `Φ(q_G)` realizes the generated class with no freely specifiable coordinate over a lower
closed level, that is, `Φ` is a primitive unmarked candidate of the pole-content grading
(`block_prim`, Theorem «Minimal spectral closure»: «one simple pole pair … lies in the first
Φ-closed level of the pole-count grading»; further Cauchy data are unrecorded response coordinates,
clause (f)). That the block symbol is a function of `q_G` on the plane is derived from the
isometry invariance (`degree_two`), and that it has degree one is derived by counting histories
(`PoleContent.history_dim`), as in Part (ii) of Theorem «Minimal physical closure». -/
structure PrimitiveRealization (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (n : ℕ) extends AnalyticRealization M n where
  F : Matrix (Idx n) (Idx n) ℝ
  Finv : Matrix (Idx n) (Idx n) ℝ
  F_inv : Finv * F = 1
  σ : Idx n → ℝ
  σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1
  frame : Fᵀ * G * F = Matrix.diagonal σ
  A : Fin n
  B : Fin n
  hAB : A ≠ B
  /-- `ε` is traceless for `G` (transverse traceless block); in a sign frame of dimension at least
  four two transverse directions of equal sign can always be chosen. -/
  σ_AB : σ (.inr A) = σ (.inr B)
  block_ne : ∃ a b, blockSym (frameK Finv K) A B a b ≠ 0
  block_prim : ∀ Φ : PoleContent.Sym,
    (∀ a b, blockSym (frameK Finv K) A B a b =
      ((Φ.1.eval (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2) : ℝ) : ℂ)) →
      (PoleContent.genGrading hODE).PrimitiveUnmarked Φ

namespace AnalyticRealization

variable {M : CarrierModel} (R : AnalyticRealization M n)

/-- **Plane isometries in a sign frame** leave the frame symbol invariant (from the derived
isometry invariance of `D`). -/
theorem frame_iso (hU : Cited.SymbolUnique (W n)) (F Finv : Matrix (Idx n) (Idx n) ℝ)
    (hFi : Finv * F = 1) (σ : Idx n → ℝ) (hfr : Fᵀ * R.G * F = Matrix.diagonal σ)
    (Q Qinv : Matrix (Fin 2) (Fin 2) ℝ) (hQi : Qinv * Q = 1) (hQd : |Q.det| = 1)
    (hQ : Qᵀ * Matrix.diagonal (σ ∘ Sum.inl) * Q = Matrix.diagonal (σ ∘ Sum.inl)) (y : W n) :
    frameK Finv R.K y = (Pt (blk Q))ᴴ * frameK Finv R.K (lin (blk Q)ᵀ y) * Pt (blk Q) := by
  have hFi' : F * Finv = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hFi
  obtain ⟨B, hB⟩ : ∃ B, B = F * blk Q * Finv := ⟨_, rfl⟩
  have hBi : (F * blk Qinv * Finv) * B = 1 := by
    rw [hB]
    calc F * blk Qinv * Finv * (F * blk Q * Finv) = F * blk Qinv * (Finv * F) * blk Q * Finv := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hFi, Matrix.mul_one, Matrix.mul_assoc F, blk_mul, hQi, blk_one,
          Matrix.mul_one, hFi']
  have hdet : |B.det| = 1 := by
    have h1 : F.det * Finv.det = 1 := by rw [← Matrix.det_mul, hFi', Matrix.det_one]
    rw [hB, Matrix.det_mul, Matrix.det_mul, blk_det, abs_mul, abs_mul, hQd, mul_one, ← abs_mul,
      h1, abs_one]
  have hGF : R.G = Finvᵀ * Matrix.diagonal σ * Finv := by
    rw [← hfr]
    calc R.G = (F * Finv)ᵀ * R.G * (F * Finv) := by rw [hFi']; simp
      _ = Finvᵀ * (Fᵀ * R.G * F) * Finv := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hiso : Bᵀ * R.G * B = R.G := by
    have e1 : Bᵀ * R.G * B = Finvᵀ * ((blk Q)ᵀ * (Fᵀ * R.G * F) * blk Q) * Finv := by
      rw [hB, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e1, hfr, blk_iso σ Q hQ, ← hGF]
  have hinv := fun h (hh : h ∈ Test (W n) _) g (hg : g ∈ Test (W n) _) =>
    cplx_pull_invariant R.D (Pt B) (Pt_real _) B
      (fun h' hh' g' hg' => R.D_iso_invariant B hiso h' g' hh' hg') hh hg
  have e := symbol_linear hU (cplx R.D) R.K R.K_symbol R.K_cont R.K_bound (Pt B) B _ hBi hdet
    hinv (lin Finvᵀ y)
  have hlin : lin Bᵀ (lin Finvᵀ y) = lin Finvᵀ (lin (blk Q)ᵀ y) := by
    rw [lin_comp, lin_comp]; congr 1
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hB]; congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFi, Matrix.one_mul]
  have hPt : Pt B * Pt Finv = Pt Finv * Pt (blk Q) := by
    rw [hB, Pt_mul, Pt_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Pt_mul, hFi, Pt_one,
      Matrix.mul_one]
  unfold frameK
  rw [e, hlin]
  calc (Pt Finv)ᴴ * ((Pt B)ᴴ * R.K (lin Finvᵀ (lin (blk Q)ᵀ y)) * Pt B) * Pt Finv
      = (Pt B * Pt Finv)ᴴ * R.K (lin Finvᵀ (lin (blk Q)ᵀ y)) * (Pt B * Pt Finv) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPt, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- The frame block symbol is invariant under the plane isometries. -/
theorem block_iso (hU : Cited.SymbolUnique (W n)) (F Finv : Matrix (Idx n) (Idx n) ℝ)
    (hFi : Finv * F = 1) (σ : Idx n → ℝ) (hfr : Fᵀ * R.G * F = Matrix.diagonal σ)
    (A B : Fin n) (Q Qinv : Matrix (Fin 2) (Fin 2) ℝ) (hQi : Qinv * Q = 1) (hQd : |Q.det| = 1)
    (hQ : Qᵀ * Matrix.diagonal (σ ∘ Sum.inl) * Q = Matrix.diagonal (σ ∘ Sum.inl)) (a b : ℝ) :
    blockSym (frameK Finv R.K) A B a b =
      blockSym (frameK Finv R.K) A B (Q 0 0 * a + Q 1 0 * b) (Q 0 1 * a + Q 1 1 * b) := by
  unfold blockSym
  rw [R.frame_iso hU F Finv hFi σ hfr Q Qinv hQi hQd hQ, blk_ky, ← mulVec_mulVec,
    ← mulVec_mulVec, ← pair_mulVec, Pt_blk_eps]

/-- Pairing a real vector with a real matrix is real. -/
theorem pair_real {m : ℕ} (u : Fin m → ℂ) (hu : ∀ p, (u p).im = 0) (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : ∀ p q, (K p q).im = 0) : (pair u (K *ᵥ u)).im = 0 := by
  unfold pair
  simp only [mulVec, dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← Complex.re_add_im (u p), ← Complex.re_add_im (u q), ← Complex.re_add_im (K p q), hu p,
    hu q, hK p q]
  simp

theorem block_real (hU : Cited.SymbolUnique (W n)) (Finv : Matrix (Idx n) (Idx n) ℝ)
    (A B : Fin n) (a b : ℝ) : (blockSym (frameK Finv R.K) A B a b).im = 0 := by
  unfold blockSym frameK
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← pair_mulVec]
  refine pair_real _ (fun p => ?_) _ (R.K_real hU _)
  simp only [mulVec, dotProduct, Complex.im_sum, Pt, epsv]
  refine Finset.sum_eq_zero fun q _ => ?_
  simp

theorem polyBounded_relab
    (K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ)
    (hKb : PolyBounded K) : PolyBounded (fun k => K k * relabSym k) := by
  obtain ⟨C, N, hC⟩ := hKb
  refine ⟨Fintype.card (Idx n × Idx n) * (max C 0) * (4 * Real.pi), N + 1, fun k p a => ?_⟩
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ q, ‖K k p q * relabSym k q a‖ ≤
      max C 0 * (4 * Real.pi) * (1 + ‖k‖) ^ (N + 1) := by
    intro q
    rw [norm_mul, pow_succ]
    have h1 := hC k p q
    have h2 := relabSym_bound k q a
    have hp : 0 ≤ (1 + ‖k‖) ^ N := by positivity
    calc ‖K k p q‖ * ‖relabSym k q a‖ ≤ (max C 0 * (1 + ‖k‖) ^ N) * (4 * Real.pi * (1 + ‖k‖)) := by
          apply mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)) h2
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf; exact le_refl _

/-- **The symbol annihilates the relabellings**: `𝕂(k)(k ⊙ ·) = 0` (Lemma «Relabelling-invariant
analytic tensor symbol», first step). -/
theorem K_relab (hU : Cited.SymbolUnique (W n)) (y : W n) : R.K y * relabSym y = 0 :=
  symbol_annihilation hU (cplx R.D) R.K R.K_symbol R.K_cont R.K_bound relabOp relabSym
    (fun ζ hζ => relabOp_test ζ hζ) (fun ζ hζ k => relabOp_fourier ζ hζ k) relabSym_continuous
    (polyBounded_relab R.K R.K_bound)
    (fun h hh ζ hζ => cplx_relab_annihilates R.D
      (fun h' _ ζ' hζ' hr => R.D_relab_annihilates h' ζ' hζ' hr) hh hζ) y

/-- **`𝕂₀ = 0` on symmetric tensors**: a constant symbol annihilating every `k ⊙ ζ` annihilates
every symmetric tensor, since `2H = Σ_μ e^μ ⊙ H(e_μ, ·)`. -/
theorem K_const_kills (hU : Cited.SymbolUnique (W n)) (y : W n) (hc : ∀ z, R.K z = R.K y)
    (H : Matrix (Idx n) (Idx n) ℝ) (hH : Hᵀ = H) :
    R.K y *ᵥ (fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ)) = 0 := by
  set e : Idx n → W n := fun μ => EuclideanSpace.single μ 1
  set w : Idx n → Fin (Fintype.card (Idx n)) → ℂ := fun μ a => ((H μ (eι.symm a) : ℝ) : ℂ)
  have hsum : (∑ μ, relabSym (e μ) *ᵥ w μ) =
      ((2 * Real.pi * Complex.I) * 2) • fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ) := by
    funext p
    simp only [Finset.sum_apply, mulVec, dotProduct, relabSym, w, Pi.smul_apply, smul_eq_mul]
    obtain ⟨⟨i1, i2⟩, rfl⟩ := eP.surjective p
    simp only [Equiv.symm_apply_apply]
    have hs : ∀ c j : Idx n, (e c).ofLp j = if j = c then 1 else 0 := fun c j => by
      simp [e, EuclideanSpace.single]
    have hin : ∀ c, (∑ x : Idx n, gaugeSym (fun i => (e c).ofLp i) (i1, i2) x * H c x) =
        (if c = i1 then H c i2 else 0) + (if c = i2 then H c i1 else 0) := by
      intro c
      simp only [gaugeSym, hs, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rcases eq_or_ne c i1 with rfl | h1 <;> rcases eq_or_ne c i2 with rfl | h2 <;>
        simp [*, Ne.symm]
    have hμ : ∀ c, (∑ a : Fin (Fintype.card (Idx n)), 2 * (Real.pi : ℂ) * Complex.I *
        ((gaugeSym (fun i => (e c).ofLp i) (i1, i2) (eι.symm a) : ℝ) : ℂ) *
          ((H c (eι.symm a) : ℝ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I *
          ((∑ x : Idx n, gaugeSym (fun i => (e c).ofLp i) (i1, i2) x * H c x : ℝ) : ℂ) := by
      intro c
      rw [← Equiv.sum_comp eι]
      simp only [Equiv.symm_apply_apply]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_congr rfl fun c _ => hμ c, ← Finset.mul_sum]
    simp only [hin]
    rw [← Complex.ofReal_sum]
    have hr : (∑ c : Idx n, ((if c = i1 then H c i2 else 0) + (if c = i2 then H c i1 else 0))) =
        H i1 i2 + H i2 i1 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h12 : H i2 i1 = H i1 i2 := by simpa using congrFun (congrFun hH i1) i2
    rw [hr, h12]
    push_cast
    ring
  have hzero : R.K y *ᵥ (∑ μ, relabSym (e μ) *ᵥ w μ) = 0 := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [Matrix.mulVec_mulVec, ← hc (e μ), R.K_relab hU (e μ), Matrix.zero_mulVec]
  rw [hsum, Matrix.mulVec_smul] at hzero
  have hne : (2 * Real.pi * Complex.I * 2 : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact (smul_eq_zero.1 hzero).resolve_left hne

/-- Homogeneity of the frame symbol. -/
theorem frame_hom (Finv : Matrix (Idx n) (Idx n) ℝ) (N : ℕ)
    (hhom : ∀ t : ℝ, ∀ y, R.K (t • y) = ((t ^ N : ℝ) : ℂ) • R.K y) (t : ℝ) (y : W n) :
    frameK Finv R.K (t • y) = ((t ^ N : ℝ) : ℂ) • frameK Finv R.K y := by
  unfold frameK
  rw [map_smul, hhom, Matrix.mul_smul, Matrix.smul_mul]

/-- **On the plane the block symbol is a power of `q_G`** (the scalar germ of Proposition
«The analytic one-pole tangent is quadratic», on the plane of the frame): a homogeneous analytic
block symbol of even degree `2j` invariant under the plane isometries (rotations when `σ₀ = σ₁`,
boosts when `σ₀ = −σ₁`) is `f(1,0) σ₀ʲ q_G^j`. -/
theorem block_power_frame (hU : Cited.SymbolUnique (W n)) (F Finv : Matrix (Idx n) (Idx n) ℝ)
    (hFi : Finv * F = 1) (σ : Idx n → ℝ) (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1)
    (hfr : Fᵀ * R.G * F = Matrix.diagonal σ) (A B : Fin n) (j : ℕ)
    (hhom : ∀ t : ℝ, ∀ y, R.K (t • y) = ((t ^ (2 * j) : ℝ) : ℂ) • R.K y) (a b : ℝ) :
    blockSym (frameK Finv R.K) A B a b =
      blockSym (frameK Finv R.K) A B 1 0 *
        (((σ (.inl 0)) ^ j * (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2) ^ j : ℝ) : ℂ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℂ, f = fun a b => blockSym (frameK Finv R.K) A B a b :=
    ⟨_, rfl⟩
  have hfab : ∀ a b, blockSym (frameK Finv R.K) A B a b = f a b := by intro a b; rw [hf]
  rw [hfab, hfab]
  have hsc : ∀ t a b, f (t * a) (t * b) = ((t ^ (2 * j) : ℝ) : ℂ) * f a b := by
    intro t a b
    simp only [hf, blockSym]
    rw [← ky_smul, R.frame_hom Finv (2 * j) hhom, Matrix.smul_mulVec,
      pair, pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hiso : ∀ (Q Qinv : Matrix (Fin 2) (Fin 2) ℝ), Qinv * Q = 1 → |Q.det| = 1 →
      Qᵀ * Matrix.diagonal (σ ∘ Sum.inl) * Q = Matrix.diagonal (σ ∘ Sum.inl) →
      ∀ a b, f a b = f (Q 0 0 * a + Q 1 0 * b) (Q 0 1 * a + Q 1 1 * b) := by
    intro Q Qinv hQi hQd hQ a b
    rw [← hfab, ← hfab]
    exact R.block_iso hU F Finv hFi σ hfr A B Q Qinv hQi
      hQd hQ a b
  have hσ0 := hσ (.inl 0)
  have hσ1 := hσ (.inl 1)
  have hs2 : σ (.inl 0) ^ 2 = 1 := by rcases hσ0 with h | h <;> rw [h] <;> norm_num
  have hsj : (σ (.inl 0)) ^ j * (σ (.inl 0)) ^ j = 1 := by
    rw [← mul_pow, ← sq, hs2, one_pow]
  -- analyticity of the frame symbol entries and of `f`
  obtain ⟨N0, hN0⟩ : ∃ N0, N0 = 2 * j := ⟨_, rfl⟩
  have hKan : ∀ p q k, AnalyticAt ℝ (fun k => R.K k p q) k := by
    intro p q k
    refine homog_analyticAt (fun k => R.K k p q) (R.K_analytic p q) (2 * j : ℕ) ?_ k
    intro t ht k'
    have := congrFun (congrFun (hhom t k') p) q
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [this, Real.rpow_natCast, Complex.real_smul]
  have hlk : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => lin Finvᵀ (ky z.1 z.2 : W n)) Set.univ := by
    intro z _
    have e : (fun z : ℝ × ℝ => lin Finvᵀ (ky z.1 z.2 : W n)) =
        fun z => z.1 • lin Finvᵀ (ky 1 0) + z.2 • lin Finvᵀ (ky 0 1) := by
      funext z; rw [ky_decomp, map_add, map_smul, map_smul]
    rw [e]
    exact (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)
  have hfan : ∀ z : ℝ × ℝ, AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) z := by
    intro z
    simp only [hf, blockSym, frameK, pair, mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun p _ => analyticAt_const.mul ?_
    refine Finset.analyticAt_fun_sum _ fun q _ => AnalyticAt.mul ?_ analyticAt_const
    refine Finset.analyticAt_fun_sum _ fun b _ => AnalyticAt.mul ?_ analyticAt_const
    refine Finset.analyticAt_fun_sum _ fun c _ => analyticAt_const.mul ?_
    exact (hKan c b _).comp (hlk z trivial)
  -- the radial form `f(a,b) = (a²+b²)^j f(1,0)` (rotation case) and the null form (boost case)
  revert a b
  rcases eq_or_ne (σ (.inl 1)) (σ (.inl 0)) with heq | hne
  · -- rotations
    have hdiag : σ ∘ Sum.inl = ![σ (.inl 0), σ (.inl 0)] := by
      funext i; fin_cases i <;> simp [heq]
    intro a b
    have hrad : f a b = (((a ^ 2 + b ^ 2) ^ j : ℝ) : ℂ) * f 1 0 := by
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (a ^ 2 + b ^ 2) := ⟨_, rfl⟩
      have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by rw [hr, Real.sq_sqrt (by positivity)]
      have e2 := hsc r 1 0
      simp only [mul_one, mul_zero] at e2
      rw [show (a ^ 2 + b ^ 2) ^ j = r ^ (2 * j) by rw [pow_mul, hr2]]
      rcases eq_or_ne r 0 with h0 | h0
      · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        rw [ha, hb, ← e2, h0]
      · have hrp : 0 < r := lt_of_le_of_ne (by rw [hr]; positivity) (Ne.symm h0)
        have hcs : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
          rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 h0)]
        have e1 := hiso (rotM (a / r) (b / r)) (rotM (a / r) (-(b / r))) (rotM_inv _ _ hcs)
          (rotM_det _ _ hcs) (by rw [hdiag]; exact rotM_iso _ _ _ hcs) a b
        simp only [rotM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at e1
        have h1 : a / r * a + b / r * b = r := by
          field_simp; nlinarith [hr2]
        have h2 : -(b / r) * a + a / r * b = 0 := by field_simp; ring
        rw [h1, h2] at e1
        rw [show f a b = f r 0 from e1, ← e2]
    rw [hrad, heq]
    have : ((σ (.inl 0)) ^ j * (σ (.inl 0) * a ^ 2 + σ (.inl 0) * b ^ 2) ^ j) =
        (a ^ 2 + b ^ 2) ^ j := by
      rw [← mul_add, mul_pow, ← mul_assoc, hsj, one_mul]
    rw [this]; ring
  · -- boosts
    have hopp : σ (.inl 1) = - σ (.inl 0) := by
      rcases hσ0 with h0 | h0 <;> rcases hσ1 with h1 | h1
      · exact absurd (h1.trans h0.symm) hne
      · rw [h0, h1]
      · rw [h0, h1]; norm_num
      · exact absurd (h1.trans h0.symm) hne
    have hdiag : σ ∘ Sum.inl = ![σ (.inl 0), -σ (.inl 0)] := by
      funext i; fin_cases i <;> simp [hopp]
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℂ, g = fun s t => f ((s + t) / 2) ((s - t) / 2) := ⟨_, rfl⟩
    have gb : ∀ l : ℝ, l ≠ 0 → ∀ s t, g s t = g (l * s) (l⁻¹ * t) := by
      intro l hl s t
      have e1 := hiso (boostM l) (boostM l⁻¹) (boostM_inv l hl) (boostM_det l hl)
        (by rw [hdiag]; exact boostM_iso _ l hl) ((s + t) / 2) ((s - t) / 2)
      simp only [boostM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at e1
      rw [hg]
      simp only
      rw [e1]; congr 1 <;> field_simp <;> ring
    have gsc : ∀ t s u, g (t * s) (t * u) = ((t ^ (2 * j) : ℝ) : ℂ) * g s u := by
      intro t s u
      rw [hg]
      simp only
      rw [← hsc]; congr 1 <;> ring
    set c := g 1 1
    have hquad : ∀ s t, 0 < s → 0 < t → g s t = c * (((s * t) ^ j : ℝ) : ℂ) := by
      intro s t hs ht
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (s * t) := ⟨_, rfl⟩
      have hrp : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 (mul_pos hs ht)
      have hrr : r * r = s * t := by rw [hr]; exact Real.mul_self_sqrt (mul_pos hs ht).le
      have e1 := gb (r / s) (by positivity) s t
      have h1 : r / s * s = r := by field_simp
      have h2 : (r / s)⁻¹ * t = r := by rw [inv_div]; field_simp; nlinarith [hrr]
      rw [h1, h2] at e1
      have e2 := gsc r 1 1
      simp only [mul_one] at e2
      rw [e1, e2, pow_mul, ← hrr]
      push_cast; ring
    have hgan : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => g z.1 z.2 - c * (((z.1 * z.2) ^ j : ℝ) : ℂ))
        Set.univ := by
      intro z _
      refine AnalyticAt.sub ?_ (analyticAt_const.mul ?_)
      · have hφ : AnalyticAt ℝ (fun z : ℝ × ℝ => ((z.1 + z.2) / 2, (z.1 - z.2) / 2)) z :=
          ((analyticAt_fst.add analyticAt_snd).div_const).prod
            ((analyticAt_fst.sub analyticAt_snd).div_const)
        rw [hg]
        exact (hfan _).comp hφ
      · have : AnalyticAt ℝ (fun z : ℝ × ℝ => (z.1 * z.2) ^ j) z :=
          (analyticAt_fst.mul analyticAt_snd).pow j
        exact Complex.ofRealCLM.analyticAt _ |>.comp this
    have hzero : ∀ s t, g s t = c * (((s * t) ^ j : ℝ) : ℂ) := by
      have hev : (fun z : ℝ × ℝ => g z.1 z.2 - c * (((z.1 * z.2) ^ j : ℝ) : ℂ)) =ᶠ[nhds (1, 1)] 0 := by
        have hopen : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
          (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_fst).inter
            (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_snd)
        filter_upwards [hopen.mem_nhds (show (0:ℝ) < 1 ∧ (0:ℝ) < 1 from ⟨one_pos, one_pos⟩)]
          with z hz
        simp only [Pi.zero_apply, sub_eq_zero]
        exact hquad z.1 z.2 hz.1 hz.2
      intro s t
      have := hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ _) hev (Set.mem_univ (s, t))
      simpa [sub_eq_zero] using this
    have hc : c = f 1 0 := by simp only [c, hg]; norm_num
    intro a b
    have e := hzero (a + b) (a - b)
    simp only [hg] at e
    rw [show (a + b + (a - b)) / 2 = a by ring, show (a + b - (a - b)) / 2 = b by ring] at e
    rw [e, hc, hopp]
    have : ((σ (.inl 0)) ^ j * (σ (.inl 0) * a ^ 2 + -σ (.inl 0) * b ^ 2) ^ j) =
        ((a + b) * (a - b)) ^ j := by
      rw [show σ (.inl 0) * a ^ 2 + -σ (.inl 0) * b ^ 2 = σ (.inl 0) * ((a + b) * (a - b))
        by ring, mul_pow, ← mul_assoc, hsj, one_mul]
    rw [this]


end AnalyticRealization

namespace PrimitiveRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : PrimitiveRealization hODE M n)

/-- **Histories bound the degree**: if every history of `Φ` is a history of `Ψ`, then
`deg Φ ≤ deg Ψ` (a symbol of degree `k` carries `2k` independent histories). -/
theorem hist_degree_le (hODE : Cited.ConstantCoefficientDimension) (Φ Ψ : PoleContent.Sym)
    (h : ∀ u, PoleContent.IsHist Φ.1 u → PoleContent.IsHist Ψ.1 u) : Φ.1.natDegree ≤ Ψ.1.natDegree := by
  classical
  obtain ⟨B, hB, hsB⟩ := PoleContent.history_dim hODE Φ.1 Φ.2
  obtain ⟨C, -, hsC⟩ := PoleContent.history_dim hODE Ψ.1 Ψ.2
  have hspan : Set.range B ≤ Submodule.span ℝ (Set.range C) := by
    rintro _ ⟨i, rfl⟩
    exact (hsC _).1 (h _ ((hsB _).2 (Submodule.subset_span ⟨i, rfl⟩)))
  have hle := linearIndependent_le_span' B hB (Set.range C) hspan
  rw [Cardinal.mk_fintype, Fintype.card_fin] at hle
  have hc : Fintype.card (Set.range C) ≤ 2 * Ψ.1.natDegree := by
    simpa using Fintype.card_range_le C
  have : 2 * Φ.1.natDegree ≤ 2 * Ψ.1.natDegree := le_trans (by exact_mod_cast hle) hc
  omega

/-- **The block symbol has degree at most one**, derived: its histories are generated data realized
at the first closed level, which is level one (`gen_closed_iff`), and a symbol of degree `k`
carries `2k` independent histories (`hist_degree_le`). -/
theorem block_degree_le_one (Φ : PoleContent.Sym)
    (hrep : ∀ a b, blockSym (frameK R.Finv R.K) R.A R.B a b =
      ((Φ.1.eval (R.σ (.inl 0) * a ^ 2 + R.σ (.inl 1) * b ^ 2) : ℝ) : ℂ)) :
    Φ.1.natDegree ≤ 1 :=
  (PoleContent.minimal_spectral_closure_general hODE (R.block_prim Φ hrep)).1.le

/-- **A constant symbol carries no block**: if the Hessian symbol is constant, the block symbol
vanishes (`𝕂₀ = 0` from the annihilation of relabellings). -/
theorem block_zero_of_const (hU : Cited.SymbolUnique (W n)) (hc : ∀ z, R.K z = R.K 0) (a b : ℝ) :
    blockSym (frameK R.Finv R.K) R.A R.B a b = 0 := by
  have hE : (epsM R.A R.B)ᵀ = epsM R.A R.B := by
    ext μ ν; rcases μ with i | i <;> rcases ν with j | j <;> simp only [epsM, eps, Matrix.transpose_apply]
    split_ifs <;> simp_all
  obtain ⟨H, hH⟩ : ∃ H, H = R.Finvᵀ * epsM R.A R.B * R.Finv := ⟨_, rfl⟩
  have hHs : Hᵀ = H := by
    rw [hH, Matrix.transpose_mul, Matrix.transpose_mul, hE, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hv : Pt R.Finv *ᵥ epsv R.A R.B = fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ) := by
    rw [hH]; exact Pt_vec R.Finv (epsM R.A R.B)
  unfold blockSym frameK
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← pair_mulVec, hv, hc,
    R.toAnalyticRealization.K_const_kills hU 0 hc H hHs]
  simp [pair]

theorem block_power (hU : Cited.SymbolUnique (W n)) (j : ℕ)
    (hhom : ∀ t : ℝ, ∀ y, R.K (t • y) = ((t ^ (2 * j) : ℝ) : ℂ) • R.K y) (a b : ℝ) :
    blockSym (frameK R.Finv R.K) R.A R.B a b =
      blockSym (frameK R.Finv R.K) R.A R.B 1 0 *
        (((R.σ (.inl 0)) ^ j * (R.σ (.inl 0) * a ^ 2 + R.σ (.inl 1) * b ^ 2) ^ j : ℝ) : ℂ) :=
  R.toAnalyticRealization.block_power_frame hU R.F R.Finv R.F_inv R.σ R.σ_sign R.frame R.A R.B j
    hhom a b

/-- **The degree of the symbol is two** (Corollary «The scale-free primitive Hessian»: the
primitive block has a simple pole). -/
theorem degree_two (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n)) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
        symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H := by
  rcases R.toAnalyticRealization.tensor_pole_analytic hFFT hU with ⟨N, hev, h2, -, hhom⟩ | h
  · exfalso
    obtain ⟨j, rfl⟩ : ∃ j, N = 2 * j := by obtain ⟨j, hj⟩ := hev; exact ⟨j, by omega⟩
    have hp := R.block_power hU j hhom
    set c := blockSym (frameK R.Finv R.K) R.A R.B 1 0
    have hcr : c = (c.re : ℂ) := by
      have := R.toAnalyticRealization.block_real hU R.Finv R.A R.B 1 0
      conv_lhs => rw [← Complex.re_add_im c]
      simp only [c] at this ⊢; rw [this]; simp
    have hc0 : c.re ≠ 0 := by
      intro h0
      obtain ⟨a0, b0, hne⟩ := R.block_ne
      apply hne
      rw [hp, hcr, h0]; simp
    have hsj : (R.σ (.inl 0)) ^ j ≠ 0 := by
      rcases R.σ_sign (.inl 0) with h | h <;> rw [h] <;> simp
    set Φ : PoleContent.Sym := ⟨C (c.re * R.σ (.inl 0) ^ j) * X ^ j,
      mul_ne_zero (C_ne_zero.2 (mul_ne_zero hc0 hsj)) (pow_ne_zero _ X_ne_zero)⟩
    have hrep : ∀ a b, blockSym (frameK R.Finv R.K) R.A R.B a b =
        ((Φ.1.eval (R.σ (.inl 0) * a ^ 2 + R.σ (.inl 1) * b ^ 2) : ℝ) : ℂ) := by
      intro a b
      rw [hp, hcr]
      simp only [Φ, eval_mul, eval_C, eval_pow, eval_X]
      push_cast; ring
    have hdeg := R.block_degree_le_one Φ hrep
    have : Φ.1.natDegree = j := by
      simp only [Φ]
      exact natDegree_C_mul_X_pow j _ (mul_ne_zero hc0 hsj)
    have hj0 : j ≠ 0 := by
      rintro rfl
      have hconst : ∀ z, R.K z = R.K 0 := by
        intro z
        have := hhom 0 z
        rw [zero_smul] at this
        rw [this]; simp
      obtain ⟨a0, b0, hne⟩ := R.block_ne
      exact hne (R.block_zero_of_const hU hconst a0 b0)
    exact h2 (by omega)
  · exact h

/-- The pairing of a vectorized real tensor with a real matrix symbol is its quadratic form. -/
theorem pair_vec (Kr : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ) (z : W n)
    (H : Matrix (Idx n) (Idx n) ℝ) :
    pair (fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ))
      (Kc Kr z *ᵥ fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ)) =
      ((∑ i, ∑ j, H i.1 i.2 * Kr (fun i => z i) i j * H j.1 j.2 : ℝ) : ℂ) := by
  unfold pair
  simp only [mulVec, dotProduct, Kc, Complex.star_def, Complex.conj_ofReal]
  push_cast
  rw [← Equiv.sum_comp eP]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp eP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- **`U(0) ≠ 0`** (Corollary «The scale-free primitive Hessian»: the transverse traceless
restriction fixes the Fierz–Pauli coefficient, and the block carries a history): the coefficient
of the Fierz–Pauli symbol is not zero. -/
theorem fp_coefficient_ne
    (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ)
    (hcd : densitySym cd = R.K) (u : ℝ)
    (hu : ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H) : u ≠ 0 := by
  intro h0
  obtain ⟨a0, b0, hne⟩ := R.block_ne
  apply hne
  have hE : (epsM R.A R.B)ᵀ = epsM R.A R.B := by
    ext μ ν; rcases μ with i | i <;> rcases ν with j | j <;> simp only [epsM, eps, Matrix.transpose_apply]
    split_ifs <;> simp_all
  obtain ⟨H, hH⟩ : ∃ H, H = R.Finvᵀ * epsM R.A R.B * R.Finv := ⟨_, rfl⟩
  have hHs : Hᵀ = H := by
    rw [hH, Matrix.transpose_mul, Matrix.transpose_mul, hE, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hv : Pt R.Finv *ᵥ epsv R.A R.B = fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ) := by
    rw [hH]; exact Pt_vec R.Finv (epsM R.A R.B)
  unfold blockSym frameK
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← pair_mulVec, hv, ← hcd, ← Kc_Kd, pair_vec,
    ← symbolQ_c6, hu _ H hHs, h0, zero_mul]
  simp

/-- The Hessian symbol is not zero: the block carries a history. -/
theorem K_ne : ∃ y, R.K y ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a0, b0, hne⟩ := R.block_ne
  apply hne
  simp [blockSym, frameK, h, pair]

/-- **`p = D − 2`** (Corollary «The scale-free primitive Hessian»): the exponent of the refinement
dilation of a nonzero Hessian is `D − 2`, since its symbol is homogeneous of degree `D − p` and is the
quadratic density symbol. -/
theorem exponent_eq (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n)) (p : ℝ)
    (hp : ∀ lam : ℝ, 0 < lam → ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ k ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      R.D h k = lam ^ p * R.D (fun x => h (lam • x)) (fun x => k (lam • x))) :
    p = (Module.finrank ℝ (W n) : ℝ) - 2 := by
  have hK := R.K_ne
  have hp' : ∀ lam : ℝ, 0 < lam →
      ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)), ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
        cplx R.D h g = ((lam ^ p : ℝ) : ℂ) * cplx R.D (fun v => h (lam • v)) (fun v => g (lam • v)) := by
    intro lam hl h hh g hg
    have eR : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ,
        Rf (fun v => f (lam • v)) = fun v => Rf f (lam • v) := fun f => rfl
    have eI : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ,
        If (fun v => f (lam • v)) = fun v => If f (lam • v) := fun f => rfl
    unfold cplx
    rw [eR, eR, eI, eI, hp lam hl (Rf h) (Rf_test hh) (Rf g) (Rf_test hg),
      hp lam hl (If h) (If_test hh) (If g) (If_test hg),
      hp lam hl (Rf h) (Rf_test hh) (If g) (If_test hg),
      hp lam hl (If h) (If_test hh) (Rf g) (Rf_test hg)]
    push_cast; ring
  have hs := fun k => symbol_dilation hU (cplx R.D) R.K R.toAnalyticRealization.K_symbol
    R.K_cont R.K_bound p hp' (show (0:ℝ) < 2 by norm_num) k
  obtain ⟨cd, hcd, -⟩ := R.degree_two hFFT hU
  have h2 : ∀ k, R.K ((2:ℝ) • k) = ((2 ^ 2 : ℝ) : ℂ) • R.K k := by
    intro k; rw [← hcd]; ext a b
    simp only [densitySym, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← Complex.ofReal_mul]; congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  obtain ⟨y, hy⟩ := hK
  have e := (hs y).symm.trans (h2 y)
  have hc : ((2 : ℝ) ^ ((Module.finrank ℝ (W n) : ℝ) - p)) = 2 ^ (2 : ℝ) := by
    obtain ⟨a, b, hab⟩ : ∃ a b, R.K y a b ≠ 0 := by
      by_contra hc; push Not at hc; exact hy (Matrix.ext hc)
    have := congrFun (congrFun e a) b
    simp only [Matrix.smul_apply, Complex.real_smul] at this
    have := mul_right_cancel₀ hab this
    rw [Real.rpow_two]; exact_mod_cast this
  have hl := congrArg Real.log hc
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hl
  have hlog : Real.log 2 ≠ 0 := by positivity
  have := mul_right_cancel₀ hlog hl
  linarith

/-- **Master theorem 4: «The scale-free primitive Hessian is the local Fierz–Pauli form»**
(Corollary «The scale-free primitive Hessian», with Lemma «Relabelling-invariant analytic tensor
symbol», Proposition «The analytic one-pole tangent is quadratic» and Theorem «Minimal spectral
closure»), for an arbitrary nondegenerate carrier comparison `G`: the Hessian is a local density
whose quadratic symbol is `U(0)` times the Fierz–Pauli symbol of `G`, `U(0) ≠ 0`, and the exponent
of the refinement dilation is `p = D − 2`. -/
theorem tensor_pole_master (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n)) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∃ u : ℝ, u ≠ 0 ∧
        (∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
          symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H) ∧
        ∃ p : ℝ, (∀ lam : ℝ, 0 < lam → ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
          ∀ k ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
          R.D h k = lam ^ p * R.D (fun x => h (lam • x)) (fun x => k (lam • x))) ∧
          p = (Module.finrank ℝ (W n) : ℝ) - 2 := by
  obtain ⟨cd, hcd, u, hu⟩ := R.degree_two hFFT hU
  obtain ⟨p, hp⟩ := R.toScaledRealization.D_scale
  exact ⟨cd, hcd, u, R.fp_coefficient_ne cd hcd u hu, hu, p, hp,
    R.exponent_eq hFFT hU p hp⟩

end PrimitiveRealization

end QEG.PaperI
