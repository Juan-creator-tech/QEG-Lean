module

public import QEG.PaperI.PrimitiveBlock
public import QEG.PaperI.TensorPole
public import QEG.PaperI.Return
public import QEG.PaperI.StagedClosure

/-!
# Paper I: the history clause on the mode blocks and the Lorentzian signature, from the model

Theorem «Lorentzian signature and timelike history direction from the regular return». On a
primitive realization, let `ds` be the history covector (non-characteristic). For a transverse
covector `ξ ⊥ ds` with `c(ξ) = q_G(ξ) ≠ 0`, a sign frame adapted to `ds` and `ξ` carries the
helicity plane `W_ξ = {p ε₁ + q ε₂}` of transverse traceless polarizations. The block form of the
Hessian there is derived from Master theorem 4: `−2U(0) q_G(ω ds + ξ)(p² + q²)` (`tt_block_form`).
The history clause of Proposition «Formal content of the reflexive clause» (the return of the
block is a group of automorphisms natural under the unmarked automorphisms, preserving the
recorded inertia, whose orbits are histories of the block) is read once on each mode block
(`ModeData`); the history equation `a ü − c u = 0` of the orbits is then derived from the symbol
(`ModeData.history`), the return is nontrivial (`ModeData.B_ne`), and the mode block is a retained
block (`ModeData.retained`). `HistoryRealization.lorentzian` composes this with
`lorentzian_signature`: the carrier metric is Lorentzian with `ds` timelike, and the roots are real.
-/

@[expose] public section

open scoped FourierTransform RealInnerProductSpace
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral

namespace QEG.PaperI.Hist

variable {n : ℕ}

theorem diag_single {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) (i j : ι) (c : ℝ) :
    diagonal σ * single i j c = single i j (σ i * c) := by
  ext a b; by_cases h : a = i <;> by_cases h' : b = j <;> simp [single_apply, h, h'] <;>
    intro e <;> simp_all [eq_comm]

/-- The helicity-plane polarization `p ε₁ + q ε₂` in the frame. -/
noncomputable def polM (A B : Fin n) (p q : ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  p • (single (.inr A) (.inr A) 1 - single (.inr B) (.inr B) 1) +
    q • (single (.inr A) (.inr B) 1 + single (.inr B) (.inr A) 1)

theorem polM_symm (A B : Fin n) (p q : ℝ) : (polM A B p q)ᵀ = polM A B p q := by
  simp only [polM, transpose_add, transpose_smul, transpose_sub, transpose_single]
  abel

theorem polM_traces (A B : Fin n) (hAB : A ≠ B) (σ : Idx n → ℝ) (s : ℝ) (hA : σ (.inr A) = s)
    (hB : σ (.inr B) = s) (hs : s ^ 2 = 1) (p q : ℝ) :
    trace (diagonal σ * polM A B p q * diagonal σ * polM A B p q) = 2 * (p ^ 2 + q ^ 2) ∧
      trace (diagonal σ * polM A B p q) = 0 := by
  have hAB' : (Sum.inr A : Idx n) ≠ .inr B := fun h => hAB (Sum.inr_injective h)
  simp only [polM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, diag_single, Matrix.mul_assoc]
  simp [hAB', hAB'.symm, trace_single_eq_of_ne, hA, hB]
  linear_combination (2 * p ^ 2 + 2 * q ^ 2) * hs

theorem polM_kills (A B : Fin n) (σ : Idx n → ℝ) (p q a b : ℝ) :
    polM A B p q *ᵥ (diagonal σ *ᵥ Block.kv a b) = 0 := by
  funext μ
  simp only [polM, add_mulVec, sub_mulVec, smul_mulVec, mulVec_diagonal, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, mulVec, dotProduct, single_apply]
  simp [Block.kv]

/-- A transverse polarization `h` of the frame, as a matrix on all indices. -/
noncomputable def polH (h : Matrix (Fin n) (Fin n) ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.fromBlocks 0 0 0 h

theorem polH_symm (h : Matrix (Fin n) (Fin n) ℝ) (hs : hᵀ = h) : (polH h)ᵀ = polH h := by
  simp [polH, fromBlocks_transpose, hs]

theorem polH_add (h h' : Matrix (Fin n) (Fin n) ℝ) : polH (h + h') = polH h + polH h' := by
  simp [polH, fromBlocks_add]

theorem polH_kills (h : Matrix (Fin n) (Fin n) ℝ) (σ : Idx n → ℝ) (a b : ℝ) :
    polH h *ᵥ (diagonal σ *ᵥ Block.kv a b) = 0 := by
  funext μ
  rcases μ with i | i <;>
    simp [polH, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, Block.kv]

theorem polH_traces (h : Matrix (Fin n) (Fin n) ℝ) (σ : Idx n → ℝ) (s : ℝ)
    (hσ : ∀ i, σ (.inr i) = s) (hs : s ^ 2 = 1) :
    trace (diagonal σ * polH h * diagonal σ * polH h) = trace (h * h) ∧
      trace (diagonal σ * polH h) = s * trace h := by
  have hd : diagonal σ = fromBlocks (diagonal (σ ∘ Sum.inl)) 0 0 (s • 1) := by
    rw [Block.diag_split]; congr 1; ext i j; simp [diagonal, hσ, Matrix.one_apply]
  rw [hd]
  simp only [polH, fromBlocks_multiply, trace_fromBlocks]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_zero, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, smul_smul]
  refine ⟨?_, by simp⟩
  rw [← sq, hs]; simp

/-- In a sign frame, `G⁻¹ = F diag(σ) Fᵀ`. -/
theorem frame_inv (G F Finv : Matrix (Idx n) (Idx n) ℝ) (hFi : Finv * F = 1) (σ : Idx n → ℝ)
    (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1) (hfr : Fᵀ * G * F = diagonal σ) :
    G⁻¹ = F * diagonal σ * Fᵀ := by
  have hFi' : F * Finv = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hFi
  have hσσ : diagonal σ * diagonal σ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext μ
    rcases hσ μ with h | h <;> rw [h] <;> norm_num
  have hGF : G = Finvᵀ * diagonal σ * Finv := by
    rw [← hfr]
    calc G = (F * Finv)ᵀ * G * (F * Finv) := by rw [hFi']; simp
      _ = Finvᵀ * (Fᵀ * G * F) * Finv := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
  refine Matrix.inv_eq_left_inv ?_
  rw [hGF]
  calc F * diagonal σ * Fᵀ * (Finvᵀ * diagonal σ * Finv)
      = F * diagonal σ * (Finv * F)ᵀ * diagonal σ * Finv := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hFi, transpose_one, Matrix.mul_one, Matrix.mul_assoc F, hσσ, Matrix.mul_one, hFi']

/-- In a sign frame, the comparison of frame covectors is diagonal: `G⁻¹(F⁻ᵀx, F⁻ᵀy) = xᵀσy`. -/
theorem frame_dot (G F Finv : Matrix (Idx n) (Idx n) ℝ) (hFi : Finv * F = 1) (σ : Idx n → ℝ)
    (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1) (hfr : Fᵀ * G * F = diagonal σ) (x y : Idx n → ℝ) :
    (Finvᵀ *ᵥ x) ⬝ᵥ (G⁻¹ *ᵥ (Finvᵀ *ᵥ y)) = x ⬝ᵥ (diagonal σ *ᵥ y) := by
  have hFT : Fᵀ * Finvᵀ = 1 := by rw [← transpose_mul, hFi, transpose_one]
  rw [frame_inv G F Finv hFi σ hσ hfr, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec]
  congr 2
  calc Finv * (F * diagonal σ * Fᵀ) * Finvᵀ = (Finv * F) * diagonal σ * (Fᵀ * Finvᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal σ := by rw [hFi, hFT, Matrix.one_mul, Matrix.mul_one]

end QEG.PaperI.Hist

namespace QEG.PaperI

open Block Density Hist

variable {n : ℕ}

namespace PrimitiveRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : PrimitiveRealization hODE M n)

/-- The vectorized helicity-plane polarization, carried by a frame. -/
noncomputable def polVec (Finv : Matrix (Idx n) (Idx n) ℝ) (A B : Fin n) (p q : ℝ) :
    Fin (Fintype.card (Idx n × Idx n)) → ℂ :=
  Pt Finv *ᵥ fun r => ((polM A B p q (eP.symm r).1 (eP.symm r).2 : ℝ) : ℂ)

/-- **The block form of a transverse traceless polarization in a frame**, from Master theorem 4:
for a symmetric polarization `P` of the frame, transverse to the frame plane and traceless, the
Hessian form at the frame covector `a e⁰ + b e¹` is `−U(0) q_G tr(σPσP)`. -/
theorem tt_block_form_gen
    (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ)
    (hcd : densitySym cd = R.K) (u : ℝ)
    (hu : ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H)
    (F Finv : Matrix (Idx n) (Idx n) ℝ) (hFi : Finv * F = 1) (σ : Idx n → ℝ)
    (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1) (hfr : Fᵀ * R.G * F = diagonal σ)
    (P : Matrix (Idx n) (Idx n) ℝ) (hPs : Pᵀ = P)
    (hPk : ∀ a b, P *ᵥ (diagonal σ *ᵥ kv a b) = 0) (hPt : trace (diagonal σ * P) = 0) (a b : ℝ) :
    pair (Pt Finv *ᵥ fun r => ((P (eP.symm r).1 (eP.symm r).2 : ℝ) : ℂ))
      (R.K (lin Finvᵀ (ky a b)) *ᵥ (Pt Finv *ᵥ fun r => ((P (eP.symm r).1 (eP.symm r).2 : ℝ) : ℂ))) =
      ((-(u * (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2) *
        trace (diagonal σ * P * diagonal σ * P))) : ℝ) := by
  have hFT : Fᵀ * Finvᵀ = 1 := by rw [← transpose_mul, hFi, transpose_one]
  obtain ⟨H, hH⟩ : ∃ H, H = Finvᵀ * P * Finv := ⟨_, rfl⟩
  have hHs : Hᵀ = H := by
    rw [hH, transpose_mul, transpose_mul, hPs, transpose_transpose, Matrix.mul_assoc]
  have hv : (Pt Finv *ᵥ fun r => ((P (eP.symm r).1 (eP.symm r).2 : ℝ) : ℂ)) =
      fun r => ((H (eP.symm r).1 (eP.symm r).2 : ℝ) : ℂ) := by
    rw [hH]; exact Pt_vec Finv P
  have hGi := frame_inv R.G F Finv hFi σ hσ hfr
  obtain ⟨k, hk⟩ : ∃ k : Idx n → ℝ, k = Finvᵀ *ᵥ kv a b := ⟨_, rfl⟩
  have hkk : (fun i => (lin Finvᵀ (ky a b : EuclideanSpace ℝ (Idx n))) i) = k := by
    rw [hk]; exact lin_toLp Finvᵀ (kv a b)
  have hGH : R.G⁻¹ * H = F * (diagonal σ * P) * Finv := by
    rw [hGi, hH]
    calc F * diagonal σ * Fᵀ * (Finvᵀ * P * Finv) = F * diagonal σ * (Fᵀ * Finvᵀ) * P * Finv := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hFT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hT : H *ᵥ (R.G⁻¹ *ᵥ k) = 0 := by
    rw [hH, hGi, hk, mulVec_mulVec, mulVec_mulVec]
    have e : Finvᵀ * P * Finv * (F * diagonal σ * Fᵀ) * Finvᵀ = Finvᵀ * P * diagonal σ := by
      calc Finvᵀ * P * Finv * (F * diagonal σ * Fᵀ) * Finvᵀ
          = Finvᵀ * P * (Finv * F) * diagonal σ * (Fᵀ * Finvᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hFi, hFT, Matrix.mul_one, Matrix.mul_one]
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, hPk, mulVec_zero]
  have htr : trace (R.G⁻¹ * H) = 0 := by
    rw [hGH, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hFi, Matrix.mul_one, hPt]
  have htt : trace (R.G⁻¹ * H * R.G⁻¹ * H) = trace (diagonal σ * P * diagonal σ * P) := by
    have e : R.G⁻¹ * H * R.G⁻¹ * H = F * (diagonal σ * P * diagonal σ * P) * Finv := by
      rw [Matrix.mul_assoc (R.G⁻¹ * H), hGH]
      calc F * (diagonal σ * P) * Finv * (F * (diagonal σ * P) * Finv)
          = F * (diagonal σ * P) * (Finv * F) * (diagonal σ * P) * Finv := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hFi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hFi, Matrix.mul_one]
  have hq : k2 R.G⁻¹ k = σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2 := by
    rw [hk]; exact frame_qG R.G F Finv hFi σ hσ hfr a b
  rw [hv, ← hcd, ← Kc_Kd, pair_vec, ← symbolQ_c6, hkk, hu k H hHs, fp_on_TT R.G⁻¹ k H hT htr, hq,
    htt]
  push_cast; ring

/-- **The block form on the helicity plane of a frame**: `−2 U(0) q_G (p² + q²)`. -/
theorem tt_block_form
    (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ)
    (hcd : densitySym cd = R.K) (u : ℝ)
    (hu : ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H)
    (F Finv : Matrix (Idx n) (Idx n) ℝ) (hFi : Finv * F = 1) (σ : Idx n → ℝ)
    (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1) (hfr : Fᵀ * R.G * F = diagonal σ) (A B : Fin n) (hAB : A ≠ B)
    (hσAB : σ (.inr A) = σ (.inr B)) (a b p q : ℝ) :
    pair (polVec Finv A B p q) (R.K (lin Finvᵀ (ky a b)) *ᵥ polVec Finv A B p q) =
      ((-(2 * u * (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2) * (p ^ 2 + q ^ 2)) : ℝ) : ℂ) := by
  have hsA : σ (.inr B) ^ 2 = 1 := by rcases hσ (.inr B) with h | h <;> rw [h] <;> norm_num
  obtain ⟨htr2, htr1⟩ := polM_traces A B hAB σ (σ (.inr B)) hσAB rfl hsA p q
  unfold polVec
  rw [R.tt_block_form_gen cd hcd u hu F Finv hFi σ hσ hfr (polM A B p q) (polM_symm A B p q)
    (fun a b => polM_kills A B σ p q a b) htr1 a b, htr2]
  push_cast; ring

/-- The block quadratic form of the helicity plane of a frame at the frame covector `a e⁰ + b e¹`. -/
noncomputable def blockQ (Finv : Matrix (Idx n) (Idx n) ℝ) (A B : Fin n) (a b : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (pair (polVec Finv A B (w 0) (w 1)) (R.K (lin Finvᵀ (ky a b)) *ᵥ polVec Finv A B (w 0) (w 1))).re

/-- Its polarization. -/
noncomputable def blockB (Finv : Matrix (Idx n) (Idx n) ℝ) (A B : Fin n) (a b : ℝ)
    (w w' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (R.blockQ Finv A B a b (w + w') - R.blockQ Finv A B a b w - R.blockQ Finv A B a b w') / 2

/-- **A history of the mode block**: a twice differentiable curve in the helicity plane solving
the equation whose symbol is the block symbol at `ω ds + ξ`, `ds = s₀e⁰`, `ξ = t₀e¹` (the
substitution `ω² ↦ −∂²_s`): `B_ξ(u, ·) − B_ds(ü, ·) = 0`. -/
def IsBlockHistory (Finv : Matrix (Idx n) (Idx n) ℝ) (A B : Fin n) (s0 t0 : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ f' f'' : ℝ → EuclideanSpace ℝ (Fin 2), (∀ s, HasDerivAt f (f' s) s) ∧
    (∀ s, HasDerivAt f' (f'' s) s) ∧
    ∀ s w', R.blockB Finv A B 0 t0 (f s) w' - R.blockB Finv A B s0 0 (f'' s) w' = 0

theorem blockB_eq
    (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ)
    (hcd : densitySym cd = R.K) (u : ℝ)
    (hu : ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H)
    (F Finv : Matrix (Idx n) (Idx n) ℝ) (hFi : Finv * F = 1) (σ : Idx n → ℝ)
    (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1) (hfr : Fᵀ * R.G * F = diagonal σ) (A B : Fin n) (hAB : A ≠ B)
    (hσAB : σ (.inr A) = σ (.inr B)) (a b : ℝ) (w w' : EuclideanSpace ℝ (Fin 2)) :
    R.blockB Finv A B a b w w' =
      -(2 * u * (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2)) * (w 0 * w' 0 + w 1 * w' 1) := by
  have hQ : ∀ v : EuclideanSpace ℝ (Fin 2), R.blockQ Finv A B a b v =
      -(2 * u * (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by
    intro v
    unfold blockQ
    rw [R.tt_block_form cd hcd u hu F Finv hFi σ hσ hfr A B hAB hσAB a b (v 0) (v 1)]
    exact Complex.ofReal_re _
  unfold blockB
  rw [hQ, hQ, hQ]
  simp only [PiLp.add_apply]
  ring

/-- The rotation by `θ` of the helicity plane: the action on `(p, q)` of the rotation by `θ/2` of
the two transverse directions `A, B` of equal sign, an isometry of the carrier, hence an unmarked
automorphism of the stage (`FlatRealization.iso`). -/
noncomputable def rotW (θ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ])

theorem rotW_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotW θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 ∧
      rotW θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := by
  simp [rotW, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf

/-- The rotations of the helicity plane leave no line invariant. -/
theorem rotW_irr (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
    (hU : ∀ θ ∈ (Set.univ : Set ℝ), ∀ w ∈ U, rotW θ w ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff U).1 h
  have hJv : rotW (Real.pi / 2) v ∈ U := hU _ (Set.mem_univ _) v hv
  have hJ := rotW_apply (Real.pi / 2) v
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, zero_add]
    at hJ
  have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h0
    apply hv0
    have h00 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h11 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i; fin_cases i <;> simp [h00, h11]
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = ((w 0 * v 0 + w 1 * v 1) / (v 0 ^ 2 + v 1 ^ 2)) • v +
      ((w 1 * v 0 - w 0 * v 1) / (v 0 ^ 2 + v 1 ^ 2)) • rotW (Real.pi / 2) v := by
    ext i; fin_cases i <;> simp [hJ.1, hJ.2] <;> field_simp <;> ring
  rw [hw]
  exact U.add_mem (U.smul_mem _ hv) (U.smul_mem _ hJv)

/-- The Euclidean form of the helicity plane. -/
noncomputable def eucl : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => v 0 * w 0 + v 1 * w 1)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- A Lorentz transformation of an indefinite plane with unit determinant is a boost:
`Λ₀₀ = Λ₁₁`, `Λ₀₁ = Λ₁₀`. -/
theorem boost_form (Λ : Matrix (Fin 2) (Fin 2) ℝ)
    (hΛ : Λᵀ * !![1, 0; 0, -1] * Λ = !![1, 0; 0, -1]) (hd : Λ.det = 1) :
    Λ 0 0 = Λ 1 1 ∧ Λ 0 1 = Λ 1 0 := by
  have e00 := congrFun (congrFun hΛ 0) 0
  have e01 := congrFun (congrFun hΛ 0) 1
  have e11 := congrFun (congrFun hΛ 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  rw [Matrix.det_fin_two] at hd
  exact ⟨by linear_combination (-Λ 0 0) * hd + Λ 1 1 * e00 - Λ 1 0 * e01,
    by linear_combination (-Λ 0 1) * hd + Λ 1 1 * e01 - Λ 1 0 * e11⟩

/-- **On an indefinite transverse plane the TT block is reducible**: the null line spanned by
`v vᵀ`, `v = (1, 1)`, is a nonzero proper subspace of the traceless symmetric tensors of
`η = s diag(1, −1)` invariant under every `Λ` with `Λᵀ η Λ = η`, `det Λ = 1`. -/
theorem indefinite_tt_reducible (s : ℝ) (hs : s ≠ 0) :
    let η : Matrix (Fin 2) (Fin 2) ℝ := !![s, 0; 0, -s]
    let U : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := ℝ ∙ !![1, 1; 1, 1]
    (∀ h ∈ U, hᵀ = h ∧ (η * h).trace = 0) ∧
    (∀ Λ : Matrix (Fin 2) (Fin 2) ℝ, Λᵀ * η * Λ = η → Λ.det = 1 → ∀ h ∈ U, Λ * h * Λᵀ ∈ U) ∧
    U ≠ ⊥ ∧ ∃ h : Matrix (Fin 2) (Fin 2) ℝ, hᵀ = h ∧ (η * h).trace = 0 ∧ h ∉ U := by
  intro η U
  refine ⟨fun h hh => ?_, fun Λ hΛ hd h hh => ?_, ?_, ⟨1, by simp, ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp [η, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  · have hΛ' : Λᵀ * !![1, 0; 0, -1] * Λ = !![1, 0; 0, -1] := by
      have e : η = s • !![(1 : ℝ), 0; 0, -1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [η]
      rw [e, Matrix.mul_smul, Matrix.smul_mul] at hΛ
      exact smul_right_injective _ hs hΛ
    obtain ⟨h1, h2⟩ := boost_form Λ hΛ' hd
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
    refine Submodule.mem_span_singleton.mpr ⟨c * (Λ 0 0 + Λ 0 1) ^ 2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2] <;> ring
  · intro h0
    have : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ U := Submodule.mem_span_singleton_self _
    rw [h0, Submodule.mem_bot] at this
    have := congrFun (congrFun this 0) 0
    simp at this
  · simp [η, Matrix.trace, Fin.sum_univ_two]
  · intro h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    have e01 := congrFun (congrFun hc 0) 1
    have e00 := congrFun (congrFun hc 0) 0
    simp at e01 e00
    rw [e01] at e00; simp at e00

/-- The traceless symmetric tensors of a plane with comparison `η`. -/
def ttSub (η : Matrix (Fin 2) (Fin 2) ℝ) : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {h | hᵀ = h ∧ (η * h).trace = 0}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨by rw [Matrix.transpose_add, ha1, hb1], by rw [Matrix.mul_add, Matrix.trace_add, ha2, hb2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨by rw [Matrix.transpose_smul, ha1], by rw [Matrix.mul_smul, Matrix.trace_smul, ha2, smul_zero]⟩

/-- A subspace invariant under the stabilizer `{Λ : Λᵀ η Λ = η, det Λ = 1}` acting by `h ↦ Λ h Λᵀ`. -/
def TTInvariant (η : Matrix (Fin 2) (Fin 2) ℝ) (U : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Prop :=
  ∀ Λ : Matrix (Fin 2) (Fin 2) ℝ, Λᵀ * η * Λ = η → Λ.det = 1 → ∀ h ∈ U, Λ * h * Λᵀ ∈ U

/-- **A complete reduction** of the traceless symmetric tensors of `η` into `N` irreducible
invariant summands (Definition «Pole content»: a completely reduced block). -/
def CompletelyReduced {N : ℕ} (η : Matrix (Fin 2) (Fin 2) ℝ)
    (E : Fin N → Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Prop :=
  (∀ i, E i ≠ ⊥) ∧ (∀ i, E i ≤ ttSub η) ∧ (∀ i, TTInvariant η (E i)) ∧
    (∀ i U, U ≤ E i → TTInvariant η U → U = ⊥ ∨ U = E i) ∧ iSupIndep E ∧ (⨆ i, E i) = ttSub η

/-- **The block is the primitive unmarked realization** (Definition «Φ-closed level», reading of
clauses (a) and (f) of the principle: the complete data of the physical block are the stage data and
the generated terms, with no supplied datum). Every complete reduction of the transverse tensors
into `N` irreducible summands carrying the normalized simple pole is a primitive unmarked candidate
of the pole-content grading: it is not a closed lower subresponse together with freely specifiable
history data (`freeOver`). Theorem «Minimal spectral closure» is then derived
(`PoleContent.block_minimal_closure`). -/
def UnmarkedBlock (hODE : Cited.ConstantCoefficientDimension) (η : Matrix (Fin 2) (Fin 2) ℝ) :
    Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (E : Fin N → Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
    CompletelyReduced η E →
      (PoleContent.blockGrading hODE).PrimitiveUnmarked ⟨(N, PoleContent.simplePole), hN⟩

/-- Relabellings act trivially on block candidates: a candidate is a count of summands and a
normalized symbol, both invariant structure. -/
instance blockCandAction (G : Type*) [Group G] : MulAction G PoleContent.BlockCand where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The block as the realization of the propagating operation on the stages of the carrier.** The
propagating operation of the block, read on the stages (`StagedOperation`) with the pole-content
grading, is realized at a stage `stg ≥ 1`, after the first change. Every complete reduction of the
transverse tensors into `N` irreducible summands carrying the normalized simple pole is a candidate
realized at that stage. -/
structure StagedBlock (hODE : Cited.ConstantCoefficientDimension) (C : Carrier)
    (η : Matrix (Fin 2) (Fin 2) ℝ) where
  stg : ℕ
  stg_pos : 1 ≤ stg
  op : StagedOperation C PoleContent.BlockCand
  op_gr : op.Gr = PoleContent.blockGrading hODE
  red : ∀ (N : ℕ) (hN : 0 < N) (E : Fin N → Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
    CompletelyReduced η E → op.realizedAt stg ⟨(N, PoleContent.simplePole), hN⟩

/-- **The staged propagating operation of a block exists** on every carrier: its realization is
the one-summand simple-pole candidate (nonvacuity of `StagedOperation` for the pole-content
grading). -/
noncomputable def blockStagedOperation (hODE : Cited.ConstantCoefficientDimension) (C : Carrier) :
    StagedOperation C PoleContent.BlockCand where
  Gr := PoleContent.blockGrading hODE
  gr_inv _ _ := rfl
  Real := {⟨(1, PoleContent.simplePole), one_pos⟩}
  closed_realized j hj _ := ⟨⟨(1, PoleContent.simplePole), one_pos⟩, rfl, by
    simp only [PoleContent.blockGrading, PoleContent.simplePole, Polynomial.natDegree_X]; omega,
    by simp [PoleContent.blockGrading, PoleContent.simplePole],
    (PoleContent.block_closed_iff hODE _).mpr (by
      simp [PoleContent.blockGrading, PoleContent.simplePole]),
    fun _ _ => rfl⟩
  congruent _ a b ha hb _ _ _ _ := ⟨1, one_mem _, by
    rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]; rfl⟩

/-- **The block is the primitive unmarked realization**, from the staged reading of the clauses. By Theorem «Minimal physical
closure», part (ii), on the stages (`StagedOperation.primitiveUnmarked_of_realized`): the first
closed grade of the pole-content grading is `1` (`PoleContent.block_closed_iff`), the block is
realized at a stage `≥ 1`, so each of its complete reductions is primitive unmarked. -/
theorem StagedBlock.unmarked {hODE : Cited.ConstantCoefficientDimension} {C : Carrier}
    {η : Matrix (Fin 2) (Fin 2) ℝ} (S : StagedBlock hODE C η) : UnmarkedBlock hODE η := by
  classical
  intro N hN E hE
  have hr := S.red N hN E hE
  have hne : ∃ j, 0 < j ∧ S.op.Gr.closed j := ⟨1, one_pos, by
    rw [S.op_gr]; exact (PoleContent.block_closed_iff hODE 1).mpr le_rfl⟩
  have h1 : Nat.find hne = 1 := by
    apply le_antisymm
    · exact Nat.find_min' hne ⟨one_pos, by rw [S.op_gr]; exact (PoleContent.block_closed_iff hODE 1).mpr le_rfl⟩
    · exact (Nat.find_spec hne).1
  have := S.op.primitiveUnmarked_of_realized hne (h1 ▸ S.stg_pos) hr
  rwa [S.op_gr] at this

/-- **What the staged reading assumes.** The staged data exist exactly when the block is primitive
unmarked: clauses (b) and (d), read on the block (`StagedOperation.congruent`, `StagedBlock.red`), carry
the same content as `UnmarkedBlock`. The staged form writes out the paper's argument; it does not
remove the reading of the clauses on the realization. -/
theorem stagedBlock_iff (hODE : Cited.ConstantCoefficientDimension) (C : Carrier)
    (η : Matrix (Fin 2) (Fin 2) ℝ) : Nonempty (StagedBlock hODE C η) ↔ UnmarkedBlock hODE η := by
  constructor
  · rintro ⟨S⟩; exact S.unmarked
  · intro h
    refine ⟨⟨1, le_rfl, blockStagedOperation hODE C, rfl, fun N hN E hE => ?_⟩⟩
    have h1 := (PoleContent.block_minimal_closure hODE (h N hN E hE)).1
    dsimp only at h1
    subst h1
    exact ⟨rfl, fun _ _ => rfl, by
      simp [blockStagedOperation, PoleContent.blockGrading, PoleContent.simplePole]⟩

/-- A line is irreducible: its subspaces are `⊥` and itself. -/
theorem line_irreducible (v : Matrix (Fin 2) (Fin 2) ℝ) (U : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    (hU : U ≤ ℝ ∙ v) : U = ⊥ ∨ U = ℝ ∙ v := by
  by_cases h : U = ⊥
  · exact Or.inl h
  · right
    obtain ⟨w, hwU, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hU hwU)
    have hc : c ≠ 0 := by rintro rfl; exact hw0 (zero_smul _ _)
    refine le_antisymm hU ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have := U.smul_mem c⁻¹ hwU
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- **On an indefinite transverse plane the TT block splits into its two null lines**, spanned by
`(1, ±1)(1, ±1)ᵀ`: a complete reduction into two irreducible summands. -/
theorem indefinite_complete_reduction (s : ℝ) (hs : s ≠ 0) :
    CompletelyReduced !![s, 0; 0, -s]
      ![ℝ ∙ !![(1 : ℝ), 1; 1, 1], ℝ ∙ !![(1 : ℝ), -1; -1, 1]] := by
  have hη : ∀ Λ : Matrix (Fin 2) (Fin 2) ℝ, Λᵀ * !![s, 0; 0, -s] * Λ = !![s, 0; 0, -s] →
      Λᵀ * !![1, 0; 0, -1] * Λ = !![1, 0; 0, -1] := by
    intro Λ hΛ
    have e : (!![s, 0; 0, -s] : Matrix (Fin 2) (Fin 2) ℝ) = s • !![(1 : ℝ), 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [e, Matrix.mul_smul, Matrix.smul_mul] at hΛ
    exact smul_right_injective _ hs hΛ
  have hinv : ∀ i : Fin 2, TTInvariant !![s, 0; 0, -s]
      (![ℝ ∙ !![(1 : ℝ), 1; 1, 1], ℝ ∙ !![(1 : ℝ), -1; -1, 1]] i) := by
    intro i Λ hΛ hd h hh
    obtain ⟨h1, h2⟩ := boost_form Λ (hη Λ hΛ) hd
    fin_cases i
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
      refine Submodule.mem_span_singleton.mpr ⟨c * (Λ 0 0 + Λ 0 1) ^ 2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2] <;> ring
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
      refine Submodule.mem_span_singleton.mpr ⟨c * (Λ 0 0 - Λ 0 1) ^ 2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2] <;> ring
  have hv1 : (!![(1 : ℝ), 1; 1, 1]) ∈ ttSub !![s, 0; 0, -s] :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]⟩
  have hv2 : (!![(1 : ℝ), -1; -1, 1]) ∈ ttSub !![s, 0; 0, -s] :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]⟩
  refine ⟨fun i => ?_, fun i => ?_, hinv, fun i U hU _ => ?_, ?_, ?_⟩
  · fin_cases i <;> simp [Submodule.span_singleton_eq_bot] <;>
      intro h <;> have := congrFun (congrFun h 0) 0 <;> simp at this
  · fin_cases i
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv1
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv2
  · fin_cases i
    · exact line_irreducible _ U hU
    · exact line_irreducible _ U hU
  · -- independence of the two lines
    rw [iSupIndep_pair (by decide : (0 : Fin 2) ≠ 1) (by intro i; fin_cases i <;> simp)]
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx2
    have e00 := congrFun (congrFun hb 0) 0
    have e01 := congrFun (congrFun hb 0) 1
    simp at e00 e01
    have : a = 0 := by linarith
    rw [this, zero_smul]
  · -- the two lines span the TT tensors
    apply le_antisymm
    · exact iSup_le fun i => by
        fin_cases i
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv1
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv2
    · rintro h ⟨hsym, htr⟩
      have h01 : h 1 0 = h 0 1 := by simpa using congrFun (congrFun hsym 0) 1
      have h11 : h 1 1 = h 0 0 := by
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct] at htr
        have := mul_left_cancel₀ hs (by linarith : s * h 1 1 = s * h 0 0)
        exact this
      have hdec : h = ((h 0 0 + h 0 1) / 2) • !![(1 : ℝ), 1; 1, 1] +
          ((h 0 0 - h 0 1) / 2) • !![(1 : ℝ), -1; -1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11] <;> ring
      rw [hdec]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.mem_iSup_of_mem (0 : Fin 2) (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_iSup_of_mem (1 : Fin 2) (Submodule.mem_span_singleton_self _)

/-- **Mode data: the history clause read on one mode block** (Proposition «Formal content of the
reflexive clause», history return, on the block `W_ξ` of Definition «pole content» marked by `ds`
and `ξ`): a sign frame adapted to `ds = s₀ e⁰` and `ξ = t₀ e¹` with two transverse directions of
equal sign (the helicity plane `W_ξ`); the return `R(s) = exp(sB)` of the block, natural under the
unmarked automorphisms of the stage that act on the block (the transverse rotations, acting by
`rotW`), returning the recorded inertia of the block (clause (e): the Hessian form at `ds`); and one
returned datum whose orbit is a history of the block. -/
structure ModeData (ds ξ : Idx n → ℝ) where
  F : Matrix (Idx n) (Idx n) ℝ
  Finv : Matrix (Idx n) (Idx n) ℝ
  F_inv : Finv * F = 1
  σ : Idx n → ℝ
  σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1
  frame : Fᵀ * R.G * F = diagonal σ
  A : Fin n
  B : Fin n
  hAB : A ≠ B
  /-- The mode block is the realization of its propagating operation on the stages of the carrier
  (Definition «Pole content», with the transverse comparison `η = diag(σ_A, σ_B)`): the reading of
  clauses (b) and (d) on the block, equivalent to its being primitive unmarked (`stagedBlock_iff`). -/
  staged : StagedBlock hODE M.toCarrier !![σ (.inr A), 0; 0, σ (.inr B)]
  s0 : ℝ
  t0 : ℝ
  hds : ds = Finvᵀ *ᵥ kv s0 0
  hξ : ξ = Finvᵀ *ᵥ kv 0 t0
  Bg : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  nat : ∀ θ : ℝ, rotW θ * Bg = Bg * rotW θ
  pres : ∀ (s : ℝ) v w, R.blockB Finv A B s0 0 (NormedSpace.exp (s • Bg) v)
    (NormedSpace.exp (s • Bg) w) = R.blockB Finv A B s0 0 v w
  u₀ : EuclideanSpace ℝ (Fin 2)
  u₀_ne : u₀ ≠ 0
  hist : R.IsBlockHistory Finv A B s0 t0 fun s => NormedSpace.exp (s • Bg) u₀


/-- The carrier comparison on covectors, `G⁻¹(x, y)`. -/
noncomputable def Gb : LinearMap.BilinForm ℝ (Idx n → ℝ) := Matrix.toBilin' R.G⁻¹

theorem Gb_apply (x y : Idx n → ℝ) : R.Gb x y = x ⬝ᵥ (R.G⁻¹ *ᵥ y) := Matrix.toBilin'_apply' _ _ _

namespace ModeData

variable {R} {ds ξ : Idx n → ℝ} (md : R.ModeData ds ξ)

/-- **The two transverse directions of the mode have equal sign**, from the minimal spectral
closure of its block: on an indefinite transverse plane the block splits into its two null lines,
whose pole content is two. -/
theorem σ_AB : md.σ (.inr md.A) = md.σ (.inr md.B) := by
  by_contra hne
  have hopp : md.σ (.inr md.B) = -md.σ (.inr md.A) := by
    rcases md.σ_sign (.inr md.A) with h1 | h1 <;> rcases md.σ_sign (.inr md.B) with h2 | h2 <;>
      rw [h1, h2] at hne ⊢ <;> first | exact absurd rfl hne | norm_num
  have hs : md.σ (.inr md.A) ≠ 0 := by
    rcases md.σ_sign (.inr md.A) with h1 | h1 <;> rw [h1] <;> norm_num
  have hred := indefinite_complete_reduction (md.σ (.inr md.A)) hs
  rw [← hopp] at hred
  have := PoleContent.block_minimal_closure hODE (md.staged.unmarked 2 two_pos _ hred)
  exact absurd this.1 (by decide)

theorem a_eq : R.Gb ds ds = md.σ (.inl 0) * md.s0 ^ 2 := by
  rw [Gb_apply]
  have e := frame_qG R.G md.F md.Finv md.F_inv md.σ md.σ_sign md.frame md.s0 0
  conv_lhs => rw [md.hds]
  rw [e]; ring

theorem c_eq : R.Gb ξ ξ = md.σ (.inl 1) * md.t0 ^ 2 := by
  rw [Gb_apply]
  have e := frame_qG R.G md.F md.Finv md.F_inv md.σ md.σ_sign md.frame 0 md.t0
  conv_lhs => rw [md.hξ]
  rw [e]; ring

/-- **The history equation of the mode block, derived from the symbol** (Proposition «The analytic
one-pole tangent is quadratic» and Lemma «History parity and the one-pole normal form»: normal form
`M = a`, `K = −c(ξ)`). -/
theorem history (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    IsHistory ((R.Gb ds ds) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      ((-(R.Gb ξ ξ)) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      fun s => NormedSpace.exp (s • md.Bg) md.u₀ := by
  obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
  obtain ⟨f', f'', h1, h2, h3⟩ := md.hist
  refine ⟨f', f'', h1, h2, fun s => ?_⟩
  rw [md.a_eq, md.c_eq]
  have key : ∀ w' : EuclideanSpace ℝ (Fin 2),
      (md.σ (.inl 0) * md.s0 ^ 2) * (f'' s 0 * w' 0 + f'' s 1 * w' 1) -
        (md.σ (.inl 1) * md.t0 ^ 2) *
          ((NormedSpace.exp (s • md.Bg) md.u₀) 0 * w' 0 + (NormedSpace.exp (s • md.Bg) md.u₀) 1 * w' 1)
        = 0 := by
    intro w'
    have e := h3 s w'
    rw [R.blockB_eq cd hcd u hu md.F md.Finv md.F_inv md.σ md.σ_sign md.frame md.A md.B md.hAB
      md.σ_AB, R.blockB_eq cd hcd u hu md.F md.Finv md.F_inv md.σ md.σ_sign md.frame md.A md.B md.hAB
      md.σ_AB] at e
    have h2u : -(2 * u) ≠ 0 := by simpa using hu0
    have : -(2 * u) * ((md.σ (.inl 1) * md.t0 ^ 2) *
          ((NormedSpace.exp (s • md.Bg) md.u₀) 0 * w' 0 + (NormedSpace.exp (s • md.Bg) md.u₀) 1 * w' 1) -
        (md.σ (.inl 0) * md.s0 ^ 2) * (f'' s 0 * w' 0 + f'' s 1 * w' 1)) = 0 := by
      linear_combination e
    have := (mul_eq_zero.1 this).resolve_left h2u
    linarith
  ext i
  have hsing : ∀ j k : Fin 2, (EuclideanSpace.single j (1:ℝ) : EuclideanSpace ℝ (Fin 2)) k =
      if k = j then 1 else 0 := fun j k => by simp [EuclideanSpace.single, Pi.single_apply]
  have e0 := key (EuclideanSpace.single i 1)
  simp only [hsing] at e0
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  fin_cases i <;> simp at e0 ⊢ <;> linarith

/-- **The return of a mode block is not the identity**: otherwise constant curves would be
histories and `c(ξ) = 0`. -/
theorem B_ne (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (hc : R.Gb ξ ξ ≠ 0) : md.Bg ≠ 0 := by
  intro h0
  obtain ⟨f', f'', h1, h2, h3⟩ := md.history hFFT hU
  have hf : (fun s : ℝ => NormedSpace.exp (s • md.Bg) md.u₀) = fun _ => md.u₀ := by
    funext s
    rw [h0]
    have hz : s • (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext x : 1; simp
    rw [hz, NormedSpace.exp_zero]; rfl
  rw [hf] at h1
  have hf' : ∀ s, f' s = 0 := fun s => (h1 s).unique (hasDerivAt_const _ _)
  have hf'' : ∀ s, f'' s = 0 := by
    intro s
    have : f' = fun _ => 0 := funext hf'
    rw [this] at h2
    exact (h2 s).unique (hasDerivAt_const _ _)
  have e := h3 0
  rw [hf'' 0, hf, ] at e
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_zero,
    zero_add, neg_smul] at e
  exact hc ((smul_eq_zero.1 (neg_eq_zero.1 e)).resolve_right md.u₀_ne)

/-- **The mode block is a retained block** (Theorem «Persistence is the recurrence of the
primitive return» applies to it). -/
noncomputable def retained (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (ha : R.Gb ds ds ≠ 0)
    (hc : R.Gb ξ ξ ≠ 0) : RetainedBlock (R.Gb ds ds) (R.Gb ξ ξ) where
  W := EuclideanSpace ℝ (Fin 2)
  X := ℝ
  ρ := rotW
  𝒢 := Set.univ
  irr := rotW_irr
  conn := isPreconnected_univ
  x₀ := 0
  hx₀ := Set.mem_univ _
  B := md.Bg
  χ := fun _ => 1
  χc := continuousOn_const
  χv := fun _ _ => Or.inl rfl
  χ1 := rfl
  nat := fun θ _ => by rw [one_smul]; exact md.nat θ
  Mf := eucl
  Mf_ne := by
    intro h
    have := congrArg (fun f => f (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) h
    simp [eucl, EuclideanSpace.single] at this
  pres := by
    obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
    intro s v w
    have e := md.pres s v w
    rw [R.blockB_eq cd hcd u hu md.F md.Finv md.F_inv md.σ md.σ_sign md.frame md.A md.B md.hAB
      md.σ_AB, R.blockB_eq cd hcd u hu md.F md.Finv md.F_inv md.σ md.σ_sign md.frame md.A md.B
      md.hAB md.σ_AB] at e
    have hk : -(2 * u * (md.σ (.inl 0) * md.s0 ^ 2 + md.σ (.inl 1) * 0 ^ 2)) ≠ 0 := by
      have := md.a_eq; rw [this] at ha
      simpa [hu0] using ha
    simp only [eucl, LinearMap.mk₂_apply]
    exact mul_left_cancel₀ hk e
  B_ne := md.B_ne hFFT hU hc
  u₀ := md.u₀
  u₀_ne := md.u₀_ne
  hist := md.history hFFT hU

end ModeData

end PrimitiveRealization

/-- **A primitive realization with its history clause**: a non-characteristic history covector
`ds`, and the history clause read on every mode block `ξ ⊥ ds`, `c(ξ) ≠ 0`. -/
structure HistoryRealization (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (n : ℕ) extends PrimitiveRealization hODE M n where
  ds : Idx n → ℝ
  ds_nc : toPrimitiveRealization.Gb ds ds ≠ 0
  mode : ∀ ξ, toPrimitiveRealization.Gb ds ξ = 0 → toPrimitiveRealization.Gb ξ ξ ≠ 0 →
    toPrimitiveRealization.ModeData ds ξ

namespace HistoryRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : HistoryRealization hODE M n)

/-- **Master theorem 5: «Lorentzian signature and timelike history direction from the regular
return»**, from the model: `G⁻¹/a` is negative definite on `ds^⊥` (signature `(1, D−1)` up to
overall sign, `ds` timelike), every covector splits along `ds` and `ds^⊥`, and the roots in `ω` of
`q_G(ω ds + ξ + β ds) = 0` are real, `ω = −β ± √(−c(ξ)/a)`. -/
theorem lorentzian (hSF : Cited.SchurFrobenius) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    let G := R.toPrimitiveRealization.Gb
    (∀ ξ, G R.ds ξ = 0 → ξ ≠ 0 → G ξ ξ / G R.ds R.ds < 0) ∧
    (∀ v, ∃ ξ, G R.ds ξ = 0 ∧ v = (G R.ds v / G R.ds R.ds) • R.ds + ξ) ∧
    ∀ ξ, G R.ds ξ = 0 → ∀ β ω : ℝ, G ((ω + β) • R.ds + ξ) ((ω + β) • R.ds + ξ) = 0 ↔
      ω = -β + Real.sqrt (-(G ξ ξ) / G R.ds R.ds) ∨
        ω = -β - Real.sqrt (-(G ξ ξ) / G R.ds R.ds) := by
  intro G
  have hGi : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [Matrix.transpose_nonsing_inv, R.G_symm]
  have hsymm : ∀ x y, G x y = G y x := by
    intro x y
    simp only [G, PrimitiveRealization.Gb_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGi, dotProduct_comm]
  have hnd : ∀ x, (∀ y, G x y = 0) → x = 0 := by
    intro x hx
    have h1 : x ᵥ* R.G⁻¹ = 0 := by
      funext i
      have := hx (Pi.single i 1)
      simp only [G, PrimitiveRealization.Gb_apply, Matrix.dotProduct_mulVec] at this
      simpa [dotProduct, Pi.single_apply] using this
    have hGG : R.G⁻¹ * R.G = 1 := Matrix.nonsing_inv_mul _ R.G_unit
    calc x = x ᵥ* (R.G⁻¹ * R.G) := by rw [hGG, Matrix.vecMul_one]
      _ = 0 := by rw [← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  exact lorentzian_signature hSF G hsymm hnd R.ds R.ds_nc fun ξ h0 hc =>
    (R.mode ξ h0 hc).retained hFFT hU R.ds_nc hc

/-- **History reversal exchanges the two sheets of the cone** (Theorem «Lorentzian signature …»,
last clause). At every nonzero transverse covector `ξ` the cone `q_G(ω ds + ξ) = 0` has one root
on each sheet, `ω = ±ω₀` with `ω₀ > 0`, and reversal of the history direction `ds ↦ −ds` sends
the root `ω` to `−ω`, so it exchanges the sheets. -/
theorem sheets_exchanged (hSF : Cited.SchurFrobenius) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (ξ : Idx n → ℝ)
    (hξ : R.toPrimitiveRealization.Gb R.ds ξ = 0) (hξ0 : ξ ≠ 0) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧
      (∀ ω : ℝ, R.toPrimitiveRealization.Gb (ω • R.ds + ξ) (ω • R.ds + ξ) = 0 ↔
        ω = ω₀ ∨ ω = -ω₀) ∧
      ∀ ω : ℝ, R.toPrimitiveRealization.Gb (ω • (-R.ds) + ξ) (ω • (-R.ds) + ξ) = 0 ↔
        R.toPrimitiveRealization.Gb ((-ω) • R.ds + ξ) ((-ω) • R.ds + ξ) = 0 := by
  obtain ⟨hneg, -, hroots⟩ := R.lorentzian hSF hFFT hU
  set G := R.toPrimitiveRealization.Gb
  have h1 := hneg ξ hξ hξ0
  refine ⟨Real.sqrt (-(G ξ ξ) / G R.ds R.ds), Real.sqrt_pos.2 (by rw [neg_div]; linarith), ?_, ?_⟩
  · intro ω
    have := hroots ξ hξ 0 ω
    simp only [add_zero, neg_zero, zero_add, zero_sub] at this
    exact this
  · intro ω
    rw [smul_neg, ← neg_smul]

/-- **Corollary «Derived local Lorentz and spatial frame groups», on the realization.** With the
comparison normalized by the history covector (`G' = G / G(ds, ds)`, so `G'(ds, ds) = 1` and `G'` is
negative definite on `ds^⊥` by `lorentzian`), every linear map preserving the comparison and fixing
the history covector preserves `ds^⊥` and the spatial form on it: the spatial stabilizer acts by the
orthogonal group of the negative definite spatial form. -/
theorem spatial_stabilizer_realization (hSF : Cited.SchurFrobenius)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (g : (Idx n → ℝ) ≃ₗ[ℝ] (Idx n → ℝ))
    (hg : ∀ x y, R.toPrimitiveRealization.Gb (g x) (g y) = R.toPrimitiveRealization.Gb x y)
    (hgu : g R.ds = R.ds) :
    let G' := (R.toPrimitiveRealization.Gb R.ds R.ds)⁻¹ • R.toPrimitiveRealization.Gb
    (∀ v, G' R.ds v = 0 → G' R.ds (g v) = 0) ∧
      ∀ v, G' R.ds v = 0 → v ≠ 0 → 0 < G' R.ds (g v) * G' R.ds (g v) - G' (g v) (g v) ∧
        G' R.ds (g v) * G' R.ds (g v) - G' (g v) (g v) = G' R.ds v * G' R.ds v - G' v v := by
  intro G'
  obtain ⟨hneg, -, -⟩ := R.lorentzian hSF hFFT hU
  set G := R.toPrimitiveRealization.Gb
  have ha : G R.ds R.ds ≠ 0 := R.ds_nc
  have hGi : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [Matrix.transpose_nonsing_inv, R.G_symm]
  have hGs : ∀ x y, G x y = G y x := by
    intro x y
    simp only [G, PrimitiveRealization.Gb_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGi, dotProduct_comm]
  have hsymm : ∀ x y, G' x y = G' y x := by
    intro x y
    simp only [G', LinearMap.smul_apply]
    exact congrArg _ (hGs x y)
  have hu : G' R.ds R.ds = 1 := by
    simp only [G', LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ ha
  have hng : ∀ v, G' R.ds v = 0 → v ≠ 0 → G' v v < 0 := by
    intro v hv hv0
    have hv' : G R.ds v = 0 := by
      simp only [G', LinearMap.smul_apply, smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero ha)
    have := hneg v hv' hv0
    simp only [G', LinearMap.smul_apply, smul_eq_mul]
    rwa [div_eq_inv_mul] at this
  have hg' : ∀ x y, G' (g x) (g y) = G' x y := by
    intro x y; simp only [G', LinearMap.smul_apply]; exact congrArg _ (hg x y)
  exact spatial_stabilizer G' hsymm R.ds hu hng g hg' hgu

/-- **Theorem «Carrier Newton–Hooke normal form», (i), on the realization.** On the mode block of
every transverse covector `ξ ⊥ ds` off the cone, the history equation is `m ü + k u = 0` with
`M = m 1`, `K = k 1`, `m = q_G(ds)`, `k = −q_G(ξ)`, and `k/m = ω² > 0` (from the Lorentzian sign
derived from the return). -/
theorem newton_hooke_mode (hSF : Cited.SchurFrobenius) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (ξ : Idx n → ℝ)
    (hξ : R.toPrimitiveRealization.Gb R.ds ξ = 0) (hc : R.toPrimitiveRealization.Gb ξ ξ ≠ 0) :
    let m := R.toPrimitiveRealization.Gb R.ds R.ds
    let k := -R.toPrimitiveRealization.Gb ξ ξ
    IsHistory (m • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (k • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (fun s => NormedSpace.exp (s • (R.mode ξ hξ hc).Bg) (R.mode ξ hξ hc).u₀) ∧ 0 < k / m := by
  intro m k
  refine ⟨(R.mode ξ hξ hc).history hFFT hU, ?_⟩
  have hξ0 : ξ ≠ 0 := by
    rintro rfl; exact hc (by simp)
  have := (R.lorentzian hSF hFFT hU).1 ξ hξ hξ0
  simp only [k, m, neg_div]
  linarith

end HistoryRealization


attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

namespace PrimitiveRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : PrimitiveRealization hODE M n)

/-- Transverse traceless polarizations of the frame. -/
def IsTT (h : Matrix (Fin n) (Fin n) ℝ) : Prop := hᵀ = h ∧ trace h = 0

/-- The block quadratic form of the transverse traceless block of a frame. -/
noncomputable def ttQ (Finv : Matrix (Idx n) (Idx n) ℝ) (a b : ℝ) (h : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (pair (Pt Finv *ᵥ fun r => ((polH h (eP.symm r).1 (eP.symm r).2 : ℝ) : ℂ))
    (R.K (lin Finvᵀ (ky a b)) *ᵥ (Pt Finv *ᵥ fun r => ((polH h (eP.symm r).1 (eP.symm r).2 : ℝ) : ℂ)))).re

noncomputable def ttB (Finv : Matrix (Idx n) (Idx n) ℝ) (a b : ℝ) (h h' : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (R.ttQ Finv a b (h + h') - R.ttQ Finv a b h - R.ttQ Finv a b h') / 2

/-- **A history of the transverse traceless block**: `B_ξ(u, ·) − B_ds(ü, ·) = 0` on the block. -/
def IsTTHistory (Finv : Matrix (Idx n) (Idx n) ℝ) (s0 t0 : ℝ) (f : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  ∃ f' f'' : ℝ → Matrix (Fin n) (Fin n) ℝ, (∀ s, HasDerivAt f (f' s) s) ∧
    (∀ s, HasDerivAt f' (f'' s) s) ∧
    ∀ s h', IsTT h' → R.ttB Finv 0 t0 (f s) h' - R.ttB Finv s0 0 (f'' s) h' = 0

theorem ttB_eq
    (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ)
    (hcd : densitySym cd = R.K) (u : ℝ)
    (hu : ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H)
    (F Finv : Matrix (Idx n) (Idx n) ℝ) (hFi : Finv * F = 1) (σ : Idx n → ℝ)
    (hσ : ∀ μ, σ μ = 1 ∨ σ μ = -1) (hfr : Fᵀ * R.G * F = diagonal σ) (sg : ℝ)
    (hσt : ∀ i, σ (.inr i) = sg) (a b : ℝ) (h h' : Matrix (Fin n) (Fin n) ℝ) (hh : IsTT h)
    (hh' : IsTT h') :
    R.ttB Finv a b h h' = -(u * (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2)) * trace (h * h') := by
  have hs2 : sg ^ 2 = 1 := by
    obtain ⟨i⟩ : Nonempty (Fin n) := ⟨R.A⟩
    rcases hσ (.inr i) with e | e <;> rw [hσt] at e <;> rw [e] <;> norm_num
  have hQ : ∀ v, IsTT v → R.ttQ Finv a b v =
      -(u * (σ (.inl 0) * a ^ 2 + σ (.inl 1) * b ^ 2) * trace (v * v)) := by
    intro v hv
    obtain ⟨t2, t1⟩ := polH_traces v σ sg hσt hs2
    unfold ttQ
    rw [R.tt_block_form_gen cd hcd u hu F Finv hFi σ hσ hfr (polH v) (polH_symm v hv.1)
      (fun a b => polH_kills v σ a b) (by rw [t1, hv.2, mul_zero]) a b, t2]
    exact Complex.ofReal_re _
  have hsum : IsTT (h + h') := ⟨by rw [transpose_add, hh.1, hh'.1], by rw [trace_add, hh.2, hh'.2,
    add_zero]⟩
  unfold ttB
  rw [hQ _ hsum, hQ _ hh, hQ _ hh']
  have hc : trace (h' * h) = trace (h * h') := trace_mul_comm _ _
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add]
  rw [hc]; ring

/-- **Mode data of the full transverse traceless block** (history clause on `W_ξ` of all
transverse traceless polarizations): an adapted sign frame whose transverse directions have one
sign, the return `R(s)` of the block with generator `A`, preserving the block, natural under the
rotations `SO(n)` of the transverse directions with a continuous `±1` character, whose orbits are
histories of the block. -/
structure TTModeData (ds ξ : Idx n → ℝ) where
  F : Matrix (Idx n) (Idx n) ℝ
  Finv : Matrix (Idx n) (Idx n) ℝ
  F_inv : Finv * F = 1
  σ : Idx n → ℝ
  σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1
  frame : Fᵀ * R.G * F = diagonal σ
  s0 : ℝ
  t0 : ℝ
  hds : ds = Finvᵀ *ᵥ kv s0 0
  hξ : ξ = Finvᵀ *ᵥ kv 0 t0
  Rr : ℝ → Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ
  Ag : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ
  hR0 : Rr 0 = ContinuousLinearMap.id ℝ _
  hgen : ∀ s w, HasDerivAt (fun s => Rr s w) (Rr s (Ag w)) s
  Rpres : ∀ s h, IsTT h → IsTT (Rr s h)
  Apres : ∀ h, IsTT h → IsTT (Ag h)
  hist : ∀ h, IsTT h → R.IsTTHistory Finv s0 t0 fun s => Rr s h
  χ : Matrix (Fin n) (Fin n) ℝ → ℝ
  hχc : ContinuousOn χ (Matrix.specialOrthogonalGroup (Fin n) ℝ)
  hχv : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, χ Q = 1 ∨ χ Q = -1
  hχ1 : χ 1 = 1
  hnat : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ h : Matrix (Fin n) (Fin n) ℝ,
    hᵀ = h → h.trace = 0 → Ag (Q * h * Qᵀ) = χ Q • (Q * Ag h * Qᵀ)

namespace TTModeData

variable {R} {ds ξ : Idx n → ℝ} (md : R.TTModeData ds ξ)

theorem a_eq : R.Gb ds ds = md.σ (.inl 0) * md.s0 ^ 2 := by
  rw [Gb_apply]
  have e := frame_qG R.G md.F md.Finv md.F_inv md.σ md.σ_sign md.frame md.s0 0
  conv_lhs => rw [md.hds]
  rw [e]; ring

theorem c_eq : R.Gb ξ ξ = md.σ (.inl 1) * md.t0 ^ 2 := by
  rw [Gb_apply]
  have e := frame_qG R.G md.F md.Finv md.F_inv md.σ md.σ_sign md.frame 0 md.t0
  conv_lhs => rw [md.hξ]
  rw [e]; ring

/-- **The square of the return generator on the block, derived from the symbol**:
`a A² = c(ξ)` on transverse traceless data. -/
theorem gen_sq (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (sg : ℝ) (hσt : ∀ i, md.σ (.inr i) = sg) (h : Matrix (Fin n) (Fin n) ℝ) (hh : IsTT h) :
    R.Gb ds ds • md.Ag (md.Ag h) = R.Gb ξ ξ • h := by
  obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
  obtain ⟨f', f'', h1, h2, h3⟩ := md.hist h hh
  have hf' : f' = fun s => md.Rr s (md.Ag h) := funext fun s => (h1 s).unique (md.hgen s h)
  rw [hf'] at h2
  have hf'' : ∀ s, f'' s = md.Rr s (md.Ag (md.Ag h)) := fun s => (h2 s).unique (md.hgen s _)
  obtain ⟨X, hX⟩ : ∃ X, X = R.Gb ds ds • md.Ag (md.Ag h) - R.Gb ξ ξ • h := ⟨_, rfl⟩
  have hXT : IsTT X := by
    obtain ⟨a1, a2⟩ := md.Apres _ (md.Apres h hh)
    rw [hX]
    exact ⟨by rw [transpose_sub, transpose_smul, transpose_smul, a1, hh.1],
      by rw [trace_sub, trace_smul, trace_smul, a2, hh.2, smul_zero, smul_zero, sub_zero]⟩
  have key : trace (X * X) = 0 := by
    have e := h3 0 X hXT
    beta_reduce at e
    rw [hf'' 0, md.hR0] at e
    simp only [ContinuousLinearMap.id_apply] at e
    rw [R.ttB_eq cd hcd u hu md.F md.Finv md.F_inv md.σ md.σ_sign md.frame sg hσt _ _ h X hh
      hXT, R.ttB_eq cd hcd u hu md.F md.Finv md.F_inv md.σ md.σ_sign md.frame sg hσt _ _ _ X
      (md.Apres _ (md.Apres h hh)) hXT] at e
    rw [md.a_eq, md.c_eq] at hX
    have e2 : u * trace (X * X) = 0 := by
      rw [show trace (X * X) = trace (X * ((md.σ (.inl 0) * md.s0 ^ 2) • md.Ag (md.Ag h) -
          (md.σ (.inl 1) * md.t0 ^ 2) • h)) by rw [← hX]]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_smul, trace_smul,
        trace_mul_comm X (md.Ag (md.Ag h)), trace_mul_comm X h]
      simp only [smul_eq_mul]
      linear_combination e
    exact (mul_eq_zero.1 e2).resolve_left hu0
  have hX0 : X = 0 := by
    have hsq : trace (X * X) = ∑ i, ∑ j, X i j ^ 2 := by
      simp only [trace, diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have : X j i = X i j := congrFun (congrFun hXT.1 i) j
      rw [this, _root_.sq]
    rw [hsq] at key
    ext i j
    have hnn : ∀ i j, 0 ≤ X i j ^ 2 := fun _ _ => sq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).1
      key i (Finset.mem_univ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 this j (Finset.mem_univ _)
    simpa using this
  rw [hX] at hX0
  exact sub_eq_zero.1 hX0

end TTModeData

end PrimitiveRealization

/-- **A realization with its history clause on a transverse traceless block**: a history
realization together with one transverse covector `ξ₀ ⊥ ds`, `c(ξ₀) ≠ 0`, whose full transverse
traceless block carries the history clause. -/
structure JointRealization (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (n : ℕ) extends HistoryRealization hODE M n where
  ξ₀ : Idx n → ℝ
  ξ₀_perp : toPrimitiveRealization.Gb ds ξ₀ = 0
  ξ₀_nc : toPrimitiveRealization.Gb ξ₀ ξ₀ ≠ 0
  tt : toPrimitiveRealization.TTModeData ds ξ₀

namespace JointRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : JointRealization hODE M n)

/-- **The return generator on the TT block squares to `−ω²`**, with `ω² = −c/a` read from the
symbol (the transverse signs derived from master theorem 5). -/
theorem tt_gen_sq (hSF : Cited.SchurFrobenius)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ ω : ℝ, ω ≠ 0 ∧ ω ^ 2 = -(R.toPrimitiveRealization.Gb R.ξ₀ R.ξ₀ /
        R.toPrimitiveRealization.Gb R.ds R.ds) ∧
      ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 → R.tt.Ag (R.tt.Ag h) = -(ω ^ 2) • h := by
  have hsig := (R.toHistoryRealization.lorentzian hSF hFFT hU).1
  have hξ0 : R.ξ₀ ≠ 0 := by
    intro h0; apply R.ξ₀_nc; rw [h0]; simp
  set a := R.toPrimitiveRealization.Gb R.ds R.ds
  set c := R.toPrimitiveRealization.Gb R.ξ₀ R.ξ₀
  have hca : c / a < 0 := hsig R.ξ₀ R.ξ₀_perp hξ0
  have ha : a ≠ 0 := R.ds_nc
  obtain ⟨ω, hω⟩ : ∃ ω, ω = Real.sqrt (-(c / a)) := ⟨_, rfl⟩
  have hω2 : ω ^ 2 = -(c / a) := by rw [hω, Real.sq_sqrt (by linarith)]
  have hω0 : ω ≠ 0 := by
    intro h0; rw [h0] at hω2; linarith
  have hnz : ∃ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h ∧ h.trace = 0 ∧ h ≠ 0 := by
    refine ⟨single R.A R.A 1 - single R.B R.B 1, by simp [transpose_sub], ?_, ?_⟩
    · simp [trace_sub]
    · intro h0
      have := congrFun (congrFun h0 R.A) R.A
      have hBA : R.B ≠ R.A := R.hAB.symm
      simp [single_apply, hBA] at this
  -- the transverse directions of the adapted frame all have the sign opposite to `a`
  have hσt : ∀ i, R.tt.σ (.inr i) = R.tt.σ (.inr R.A) := by
    have hneg : ∀ i, R.tt.σ (.inr i) / a < 0 := by
      intro i
      have hdot := fun x y => frame_dot R.G R.tt.F R.tt.Finv R.tt.F_inv R.tt.σ R.tt.σ_sign
        R.tt.frame x y
      have hperp : R.toPrimitiveRealization.Gb R.ds (R.tt.Finvᵀ *ᵥ Pi.single (.inr i) 1) = 0 := by
        rw [PrimitiveRealization.Gb_apply]
        have e : R.ds ⬝ᵥ (R.G⁻¹ *ᵥ (R.tt.Finvᵀ *ᵥ Pi.single (.inr i) 1)) =
            (R.tt.Finvᵀ *ᵥ kv R.tt.s0 0) ⬝ᵥ (R.G⁻¹ *ᵥ (R.tt.Finvᵀ *ᵥ Pi.single (.inr i) 1)) :=
          congrArg (fun x => x ⬝ᵥ (R.G⁻¹ *ᵥ (R.tt.Finvᵀ *ᵥ Pi.single (.inr i) 1))) R.tt.hds
        rw [e, hdot]
        simp [mulVec_diagonal, dotProduct, Pi.single_apply, kv, Fintype.sum_sum_type]
      have hq : R.toPrimitiveRealization.Gb (R.tt.Finvᵀ *ᵥ Pi.single (.inr i) 1)
          (R.tt.Finvᵀ *ᵥ Pi.single (.inr i) 1) = R.tt.σ (.inr i) := by
        rw [PrimitiveRealization.Gb_apply, hdot]
        simp [mulVec_diagonal, dotProduct, Pi.single_apply]
      have hne : R.tt.Finvᵀ *ᵥ Pi.single (.inr i) 1 ≠ 0 := by
        intro h0
        have := hq; rw [h0] at this; simp at this
        rcases R.tt.σ_sign (.inr i) with h1 | h1 <;> rw [h1] at this <;> norm_num at this
      have := hsig _ hperp hne
      rwa [hq] at this
    intro i
    have h1 := hneg i
    have h2 := hneg R.A
    have hp : 0 < R.tt.σ (.inr i) * R.tt.σ (.inr R.A) := by
      have h3 := mul_pos_of_neg_of_neg h1 h2
      rw [div_mul_div_comm] at h3
      have haa : 0 < a * a := mul_self_pos.2 ha
      exact (div_pos_iff_of_pos_right haa).1 h3
    rcases R.tt.σ_sign (.inr i) with e1 | e1 <;> rcases R.tt.σ_sign (.inr R.A) with e2 | e2 <;>
      simp only [e1, e2] at hp ⊢ <;> norm_num at hp
  refine ⟨ω, hω0, hω2, fun h hs ht => ?_⟩
  have e := R.tt.gen_sq hFFT hU (R.tt.σ (.inr R.A)) hσt h ⟨hs, ht⟩
  rw [hω2, neg_neg]
  have : R.tt.Ag (R.tt.Ag h) = a⁻¹ • (c • h) := by
    rw [← e, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [this, smul_smul, div_eq_inv_mul]

/-- **The return generator on the TT block commutes with the spatial rotations** (connectedness
of `SO(n)` makes the character trivial). -/
theorem tt_gen_comm (hSO : Cited.SOConnected) :
    ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ h : Matrix (Fin n) (Fin n) ℝ,
      hᵀ = h → h.trace = 0 → R.tt.Ag (Q * h * Qᵀ) = Q * R.tt.Ag h * Qᵀ :=
  commutes_with_rotations hSO (R.tt.Ag : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _) R.tt.χ
    R.tt.hχc R.tt.hχv R.tt.hχ1 (fun Q hQ h hs ht => R.tt.hnat Q hQ h hs ht)

include R in
/-- **Master theorem 6: «Joint selection of signature, history direction and dimension»**, from
the model: the carrier has `D = 4` (two transverse directions besides the history and propagation
directions). -/
theorem dimension_four (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    n = 2 ∧ n + 2 = 4 := by
  obtain ⟨ω, hω0, -, hsq⟩ := R.tt_gen_sq hSF hFFT hU
  have hnz : ∃ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h ∧ h.trace = 0 ∧ h ≠ 0 := by
    refine ⟨single R.A R.A 1 - single R.B R.B 1, by simp [transpose_sub], ?_, ?_⟩
    · simp [trace_sub]
    · intro h0
      have := congrFun (congrFun h0 R.A) R.A
      have hBA : R.B ≠ R.A := R.hAB.symm
      simp [single_apply, hBA] at this
  exact tt_return_dimension hnz _ (fun h hs ht => R.tt.Apres h ⟨hs, ht⟩) (R.tt_gen_comm hSO) ω hω0
    (fun h hs ht => hsq h hs ht)

end JointRealization

end QEG.PaperI
