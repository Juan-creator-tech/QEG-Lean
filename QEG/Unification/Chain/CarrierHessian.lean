module

public import QEG.PaperI.OnePostulate

/-!
# The Hessian of the carrier is read on symmetric tensor fields

**Starting point**: `tensor_pole_master` and `block_ne` of Paper I (`PrimitiveRealization`; on the chain `OneChain.toChain.pole.real`).
There is a symmetric tensor `H` and a compactly supported smooth function `φ` on which the second variation of the carrier response is not
zero: `D(φH, φH) ≠ 0` (`exists_hessian_ne`).
-/

@[expose] public section

open scoped FourierTransform

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Block

variable {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem D_add_left (R : FlatRealization M n) (h h' g) : R.D (h + h') g = R.D h g + R.D h' g := by
  unfold FlatRealization.D; rw [map_add, map_add]; rfl
theorem D_add_right (R : FlatRealization M n) (h g g') : R.D h (g + g') = R.D h g + R.D h g' := by
  unfold FlatRealization.D; rw [map_add, map_add]

/-- **The Hessian of the carrier does not vanish on the symmetric tensor fields.** -/
theorem exists_hessian_ne (R : PrimitiveRealization hODE M n) (hU : PaperI.Symbol.Cited.SymbolUnique (W n)) :
    ∃ H : Matrix (Idx n) (Idx n) ℝ, Hᵀ = H ∧ ∃ φ : (W n) → ℝ, ContDiff ℝ ∞' φ ∧ HasCompactSupport φ ∧
      R.D (vecF fun x => φ x • H) (vecF fun x => φ x • H) ≠ 0 := by
  obtain ⟨a0, b0, hne⟩ := R.block_ne
  have hE : (epsM R.A R.B)ᵀ = epsM R.A R.B := by
    ext μ ν; rcases μ with i | i <;> rcases ν with j | j <;> simp only [epsM, eps, Matrix.transpose_apply]
    split_ifs <;> simp_all
  obtain ⟨H, hH⟩ : ∃ H, H = R.Finvᵀ * epsM R.A R.B * R.Finv := ⟨_, rfl⟩
  have hHs : Hᵀ = H := by
    rw [hH, Matrix.transpose_mul, Matrix.transpose_mul, hE, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨H, hHs, ?_⟩
  by_contra hcon
  push Not at hcon
  -- polarization
  have hpol : ∀ φ ψ : (W n) → ℝ, ContDiff ℝ ∞' φ → HasCompactSupport φ → ContDiff ℝ ∞' ψ → HasCompactSupport ψ →
      R.D (vecF fun x => φ x • H) (vecF fun x => ψ x • H) = 0 := by
    intro φ ψ h1 h2 h3 h4
    have e : (vecF fun x => (φ x + ψ x) • H) = (vecF fun x => φ x • H) + vecF fun x => ψ x • H := by
      funext x i; simp [vecF, add_mul]
    have h5 := hcon (fun x => φ x + ψ x) (h1.add h3) (h2.add h4)
    rw [e, D_add_left, D_add_right, D_add_right, hcon φ h1 h2, hcon ψ h3 h4, R.toFlatRealization.D_symm (vecF fun x => ψ x • H)] at h5
    linarith
  let v : Fin (Fintype.card (Idx n × Idx n)) → ℂ := fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ)
  let P : Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin 1) ℂ := fun i _ => v i
  have hPt : ∀ f ∈ Test (W n) 1, (fun x => P *ᵥ f x) ∈ Test (W n) (Fintype.card (Idx n × Idx n)) := fun f hf => by
    have hc : ContDiff ℝ ∞' fun u : Fin 1 → ℂ => P *ᵥ u := by
      refine contDiff_pi.2 fun i => ?_
      show ContDiff ℝ ∞' fun u : Fin 1 → ℂ => ∑ j, P i j * u j
      fun_prop
    exact ⟨hc.comp hf.1, hf.2.comp_left (g := fun u : Fin 1 → ℂ => P *ᵥ u) (Matrix.mulVec_zero _)⟩
  have re_t : ∀ f ∈ Test (W n) 1, (ContDiff ℝ ∞' fun x => (f x 0).re) ∧ HasCompactSupport fun x => (f x 0).re := fun f hf =>
    ⟨Complex.reCLM.contDiff.comp (contDiff_pi.1 hf.1 0), hf.2.comp_left (g := fun u : Fin 1 → ℂ => (u 0).re) rfl⟩
  have im_t : ∀ f ∈ Test (W n) 1, (ContDiff ℝ ∞' fun x => (f x 0).im) ∧ HasCompactSupport fun x => (f x 0).im := fun f hf =>
    ⟨Complex.imCLM.contDiff.comp (contDiff_pi.1 hf.1 0), hf.2.comp_left (g := fun u : Fin 1 → ℂ => (u 0).im) rfl⟩
  have eR : ∀ f : (W n) → Fin 1 → ℂ, Rf (fun x => P *ᵥ f x) = vecF fun x => (f x 0).re • H := fun f => by
    funext x i; simp [Rf, vecF, P, v, Matrix.mulVec, dotProduct, mul_comm]
  have eI : ∀ f : (W n) → Fin 1 → ℂ, If (fun x => P *ᵥ f x) = vecF fun x => (f x 0).im • H := fun f => by
    funext x i; simp [If, vecF, P, v, Matrix.mulVec, dotProduct, mul_comm]
  have hzero : ∀ f ∈ Test (W n) 1, ∀ g ∈ Test (W n) 1, cplx R.D (fun x => P *ᵥ f x) (fun x => P *ᵥ g x) = 0 := by
    intro f hf g hg
    unfold cplx
    rw [eR, eR, eI, eI, hpol _ _ (re_t f hf).1 (re_t f hf).2 (re_t g hg).1 (re_t g hg).2,
      hpol _ _ (im_t f hf).1 (im_t f hf).2 (im_t g hg).1 (im_t g hg).2,
      hpol _ _ (re_t f hf).1 (re_t f hf).2 (im_t g hg).1 (im_t g hg).2,
      hpol _ _ (im_t f hf).1 (im_t f hf).2 (re_t g hg).1 (re_t g hg).2]
    simp
  have hF : ∀ f ∈ Test (W n) 1, ∀ k, 𝓕 (fun x => P *ᵥ f x) k = P *ᵥ 𝓕 f k := fun f hf k =>
    fourier_mulVec P f (hf.1.continuous.integrable_of_hasCompactSupport hf.2) k
  have hint : ∀ f g : (W n) → Fin 1 → ℂ, ∀ k, pair (P *ᵥ 𝓕 f k) (R.K k *ᵥ (P *ᵥ 𝓕 g k)) = pair (𝓕 f k) ((Pᴴ * R.K k * P) *ᵥ 𝓕 g k) := by
    intro f g k
    rw [pair_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hK0 : (fun k => Pᴴ * R.K k * P) = fun _ => (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine hU 1 1 _ _ ((continuous_const.matrix_mul R.K_cont).matrix_mul continuous_const) continuous_const ?_ (fun _ _ _ _ => by simp [pair]) ?_
    · intro f hf g hg
      have := R.toAnalyticRealization.K_tame _ (hPt f hf) _ (hPt g hg)
      refine this.congr (Filter.Eventually.of_forall fun k => ?_)
      show pair (𝓕 (fun x => P *ᵥ f x) k) _ = _
      rw [hF f hf, hF g hg, hint]
    · intro f hf g hg
      have h1 := R.toAnalyticRealization.K_symbol _ (hPt f hf) _ (hPt g hg)
      rw [hzero f hf g hg] at h1
      have h2 : formOf (fun k => Pᴴ * R.K k * P) f g = formOf R.K (fun x => P *ᵥ f x) (fun x => P *ᵥ g x) := by
        unfold formOf
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        show _ = pair (𝓕 (fun x => P *ᵥ f x) k) (R.K k *ᵥ 𝓕 (fun x => P *ᵥ g x) k)
        rw [hF f hf, hF g hg, hint]
      rw [h2, ← h1]
      simp [formOf, pair]
  apply hne
  have hv : Pt R.Finv *ᵥ epsv R.A R.B = v := by
    show _ = fun p => _
    rw [hH]; exact PaperI.Block.Pt_vec R.Finv (epsM R.A R.B)
  unfold blockSym frameK
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← pair_mulVec, hv]
  have h3 := congrFun (congrFun (congrFun hK0 (lin R.Finvᵀ (ky a0 b0))) 0) 0
  refine Eq.trans ?_ h3
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  show ∑ i, star (v i) * ∑ j, R.K (lin R.Finvᵀ (ky a0 b0)) i j * v j = ∑ j, (∑ i, star (v i) * R.K (lin R.Finvᵀ (ky a0 b0)) i j) * v j
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end QEG.Unification.Chain
