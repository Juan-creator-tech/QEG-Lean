module

public import QEG.PaperI.PrimitiveBlock
public import QEG.PaperI.TensorPole
public import QEG.PaperI.Return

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

/-- **Mode data: the history clause read on one mode block** (Proposition «Formal content of the
reflexive clause», history return, on the block `W_ξ` of Definition «pole content» marked by `ds`
and `ξ`): a sign frame adapted to `ds = s₀ e⁰` and `ξ = t₀ e¹` with two transverse directions of
equal sign (the helicity plane `W_ξ`); the return `R(s) = exp(sB)` of the block, natural under the
unmarked automorphisms (a continuous character with values `±1`), preserving the recorded inertia
form (clause (e)), acting on an irreducible block; and one returned datum whose orbit is a history
of the block. -/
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
  σ_AB : σ (.inr A) = σ (.inr B)
  s0 : ℝ
  t0 : ℝ
  hds : ds = Finvᵀ *ᵥ kv s0 0
  hξ : ξ = Finvᵀ *ᵥ kv 0 t0
  X : Type
  [tX : TopologicalSpace X]
  ρ : X → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  𝒢 : Set X
  irr : ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ 𝒢, ∀ w ∈ U, ρ x w ∈ U) → U = ⊥ ∨ U = ⊤
  conn : IsPreconnected 𝒢
  x₀ : X
  hx₀ : x₀ ∈ 𝒢
  Bg : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  χ : X → ℝ
  χc : ContinuousOn χ 𝒢
  χv : ∀ x ∈ 𝒢, χ x = 1 ∨ χ x = -1
  χ1 : χ x₀ = 1
  nat : ∀ x ∈ 𝒢, ρ x * Bg = χ x • (Bg * ρ x)
  Mf : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ
  Mf_ne : Mf ≠ 0
  pres : ∀ (s : ℝ) v w, Mf (NormedSpace.exp (s • Bg) v) (NormedSpace.exp (s • Bg) w) = Mf v w
  u₀ : EuclideanSpace ℝ (Fin 2)
  u₀_ne : u₀ ≠ 0
  hist : R.IsBlockHistory Finv A B s0 t0 fun s => NormedSpace.exp (s • Bg) u₀

attribute [instance] ModeData.tX

/-- The carrier comparison on covectors, `G⁻¹(x, y)`. -/
noncomputable def Gb : LinearMap.BilinForm ℝ (Idx n → ℝ) := Matrix.toBilin' R.G⁻¹

theorem Gb_apply (x y : Idx n → ℝ) : R.Gb x y = x ⬝ᵥ (R.G⁻¹ *ᵥ y) := Matrix.toBilin'_apply' _ _ _

namespace ModeData

variable {R} {ds ξ : Idx n → ℝ} (md : R.ModeData ds ξ)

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
noncomputable def retained (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (hc : R.Gb ξ ξ ≠ 0) : RetainedBlock (R.Gb ds ds) (R.Gb ξ ξ) where
  W := EuclideanSpace ℝ (Fin 2)
  X := md.X
  ρ := md.ρ
  𝒢 := md.𝒢
  irr := md.irr
  conn := md.conn
  x₀ := md.x₀
  hx₀ := md.hx₀
  B := md.Bg
  χ := md.χ
  χc := md.χc
  χv := md.χv
  χ1 := md.χ1
  nat := md.nat
  Mf := md.Mf
  Mf_ne := md.Mf_ne
  pres := md.pres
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
    (R.mode ξ h0 hc).retained hFFT hU hc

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
  sg : ℝ
  σ_tr : ∀ i, σ (.inr i) = sg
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
    (h : Matrix (Fin n) (Fin n) ℝ) (hh : IsTT h) :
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
    rw [R.ttB_eq cd hcd u hu md.F md.Finv md.F_inv md.σ md.σ_sign md.frame md.sg md.σ_tr _ _ h X hh
      hXT, R.ttB_eq cd hcd u hu md.F md.Finv md.F_inv md.σ md.σ_sign md.frame md.sg md.σ_tr _ _ _ X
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

include R in
/-- **Master theorem 6: «Joint selection of signature, history direction and dimension»**, from
the model: the carrier has `D = 4` (two transverse directions besides the history and propagation
directions). -/
theorem dimension_four (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    n = 2 ∧ n + 2 = 4 := by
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
  have hcomm := commutes_with_rotations hSO (R.tt.Ag : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _) R.tt.χ
    R.tt.hχc R.tt.hχv R.tt.hχ1 (fun Q hQ h hs ht => R.tt.hnat Q hQ h hs ht)
  refine tt_return_dimension hnz _ (fun h hs ht => R.tt.Apres h ⟨hs, ht⟩) hcomm ω hω0 ?_
  intro h hs ht
  have e := R.tt.gen_sq hFFT hU h ⟨hs, ht⟩
  show R.tt.Ag (R.tt.Ag h) = -(ω ^ 2) • h
  rw [hω2, neg_neg]
  have : R.tt.Ag (R.tt.Ag h) = a⁻¹ • (c • h) := by
    rw [← e, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [this, smul_smul, div_eq_inv_mul]

end JointRealization

end QEG.PaperI
