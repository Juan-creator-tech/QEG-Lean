module

public import QEG.Unification.Chain.CarrierHessian
public import QEG.Unification.Chain.Reindex
public import QEG.PaperI.EHChain

/-!
# The symbol of a form is read on the fields `φ H`

**Starting point**: `SymbolUnique` (cited in Paper I) and the density of `QEG.PaperI.EHAction`.

* `symbol_on_line`: two symmetric forms with symbols `K₁`, `K₂` that agree on the fields `φ H` (`H` fixed, `φ` a real test function) have `H·K₁(k)H = H·K₂(k)H` at every `k`.
* `act_symbol`: the second variation of `∫√|G| R` at a constant comparison has the symbol of the density `cdE`.
-/

@[expose] public section

open scoped FourierTransform

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Block QEG.PaperI.Density QEG.PaperI.EH QEG.PaperI.Witness

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- the tensor `H` as a constant value of a field -/
noncomputable def vecH (H : Matrix (Idx n) (Idx n) ℝ) : Fin (Fintype.card (Idx n × Idx n)) → ℂ := fun p => ((H (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ)

/-- **The symbol on a line of tensors.** -/
theorem symbol_on_line (hU : PaperI.Symbol.Cited.SymbolUnique (W n)) (H : Matrix (Idx n) (Idx n) ℝ)
    {D₁ D₂ : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℝ}
    (a1 : ∀ h h' g, D₁ (h + h') g = D₁ h g + D₁ h' g) (b1 : ∀ h g g', D₁ h (g + g') = D₁ h g + D₁ h g') (s1 : ∀ h g, D₁ h g = D₁ g h)
    (a2 : ∀ φ ψ θ : (W n) → ℝ, ContDiff ℝ ∞' φ → HasCompactSupport φ → ContDiff ℝ ∞' ψ → HasCompactSupport ψ → ContDiff ℝ ∞' θ → HasCompactSupport θ →
      D₂ ((vecF fun x => φ x • H) + vecF fun x => ψ x • H) (vecF fun x => θ x • H) = D₂ (vecF fun x => φ x • H) (vecF fun x => θ x • H) + D₂ (vecF fun x => ψ x • H) (vecF fun x => θ x • H))
    (s2 : ∀ h g, D₂ h g = D₂ g h)
    {K₁ K₂ : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ}
    (h1 : HasSymbol (cplx D₁) K₁) (h2 : HasSymbol (cplx D₂) K₂) (c1 : Continuous K₁) (c2 : Continuous K₂) (t1 : Symbol.Tame K₁) (t2 : Symbol.Tame K₂)
    (hd : ∀ φ : (W n) → ℝ, ContDiff ℝ ∞' φ → HasCompactSupport φ → D₁ (vecF fun x => φ x • H) (vecF fun x => φ x • H) = D₂ (vecF fun x => φ x • H) (vecF fun x => φ x • H)) (k : W n) :
    pair (vecH H) (K₁ k *ᵥ vecH H) = pair (vecH H) (K₂ k *ᵥ vecH H) := by
  -- polarization
  have hpol : ∀ φ ψ : (W n) → ℝ, ContDiff ℝ ∞' φ → HasCompactSupport φ → ContDiff ℝ ∞' ψ → HasCompactSupport ψ →
      D₁ (vecF fun x => φ x • H) (vecF fun x => ψ x • H) = D₂ (vecF fun x => φ x • H) (vecF fun x => ψ x • H) := by
    intro φ ψ h1 h2 h3 h4
    have e : (vecF fun x => (φ x + ψ x) • H) = (vecF fun x => φ x • H) + vecF fun x => ψ x • H := by
      funext x i; simp [vecF, add_mul]
    have h5 := hd (fun x => φ x + ψ x) (h1.add h3) (h2.add h4)
    have e2 : ∀ θ : (W n) → ℝ, ContDiff ℝ ∞' θ → HasCompactSupport θ → D₂ (vecF fun x => θ x • H) ((vecF fun x => φ x • H) + vecF fun x => ψ x • H) =
        D₂ (vecF fun x => θ x • H) (vecF fun x => φ x • H) + D₂ (vecF fun x => θ x • H) (vecF fun x => ψ x • H) := fun θ t1 t2 => by
      rw [s2, a2 _ _ _ h1 h2 h3 h4 t1 t2, s2 (vecF fun x => φ x • H), s2 (vecF fun x => ψ x • H)]
    have h6 : D₂ ((vecF fun x => φ x • H) + vecF fun x => ψ x • H) ((vecF fun x => φ x • H) + vecF fun x => ψ x • H) =
        D₂ (vecF fun x => φ x • H) (vecF fun x => φ x • H) + D₂ (vecF fun x => φ x • H) (vecF fun x => ψ x • H) +
          (D₂ (vecF fun x => φ x • H) (vecF fun x => ψ x • H) + D₂ (vecF fun x => ψ x • H) (vecF fun x => ψ x • H)) := by
      rw [← e, s2, e, ← e]
      have h7 := a2 φ ψ (fun x => φ x + ψ x) h1 h2 h3 h4 (h1.add h3) (h2.add h4)
      rw [← e] at h7
      rw [h7, e, e2 φ h1 h2, e2 ψ h3 h4, s2 (vecF fun x => ψ x • H) (vecF fun x => φ x • H)]
    rw [e, a1, b1, b1, h6, hd φ h1 h2, hd ψ h3 h4, s1 (vecF fun x => ψ x • H)] at h5
    linarith
  let v := vecH H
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
    funext x i; simp [Rf, vecF, P, v, vecH, Matrix.mulVec, dotProduct, mul_comm]
  have eI : ∀ f : (W n) → Fin 1 → ℂ, If (fun x => P *ᵥ f x) = vecF fun x => (f x 0).im • H := fun f => by
    funext x i; simp [If, vecF, P, v, vecH, Matrix.mulVec, dotProduct, mul_comm]
  have heq : ∀ f ∈ Test (W n) 1, ∀ g ∈ Test (W n) 1, cplx D₁ (fun x => P *ᵥ f x) (fun x => P *ᵥ g x) = cplx D₂ (fun x => P *ᵥ f x) (fun x => P *ᵥ g x) := by
    intro f hf g hg
    unfold cplx
    rw [eR, eR, eI, eI, hpol _ _ (re_t f hf).1 (re_t f hf).2 (re_t g hg).1 (re_t g hg).2,
      hpol _ _ (im_t f hf).1 (im_t f hf).2 (im_t g hg).1 (im_t g hg).2,
      hpol _ _ (re_t f hf).1 (re_t f hf).2 (im_t g hg).1 (im_t g hg).2,
      hpol _ _ (im_t f hf).1 (im_t f hf).2 (re_t g hg).1 (re_t g hg).2]
  have hF : ∀ f ∈ Test (W n) 1, ∀ k, 𝓕 (fun x => P *ᵥ f x) k = P *ᵥ 𝓕 f k := fun f hf k =>
    fourier_mulVec P f (hf.1.continuous.integrable_of_hasCompactSupport hf.2) k
  have hint : ∀ (K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ) (f g : (W n) → Fin 1 → ℂ), ∀ k,
      pair (P *ᵥ 𝓕 f k) (K k *ᵥ (P *ᵥ 𝓕 g k)) = pair (𝓕 f k) ((Pᴴ * K k * P) *ᵥ 𝓕 g k) := by
    intro K f g k
    rw [pair_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have tm : ∀ K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ, Symbol.Tame K → Symbol.Tame fun k => Pᴴ * K k * P := fun K hK f hf g hg => by
    refine (hK _ (hPt f hf) _ (hPt g hg)).congr (Filter.Eventually.of_forall fun k => ?_)
    show pair (𝓕 (fun x => P *ᵥ f x) k) _ = _
    rw [hF f hf, hF g hg, hint]
  have fo : ∀ K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ, ∀ f ∈ Test (W n) 1, ∀ g ∈ Test (W n) 1, formOf (fun k => Pᴴ * K k * P) f g = formOf K (fun x => P *ᵥ f x) (fun x => P *ᵥ g x) := fun K f hf g hg => by
    unfold formOf
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    show _ = pair (𝓕 (fun x => P *ᵥ f x) k) (K k *ᵥ 𝓕 (fun x => P *ᵥ g x) k)
    rw [hF f hf, hF g hg, hint]
  have hK : (fun k => Pᴴ * K₁ k * P) = fun k => Pᴴ * K₂ k * P := by
    refine hU 1 1 _ _ ((continuous_const.matrix_mul c1).matrix_mul continuous_const) ((continuous_const.matrix_mul c2).matrix_mul continuous_const) (tm _ t1) (tm _ t2) ?_
    intro f hf g hg
    rw [fo K₁ f hf g hg, fo K₂ f hf g hg, ← h1 _ (hPt f hf) _ (hPt g hg), ← h2 _ (hPt f hf) _ (hPt g hg), heq f hf g hg]
  have r : ∀ K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ, pair v (K k *ᵥ v) = (Pᴴ * K k * P) 0 0 := fun K => by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    show ∑ i, star (v i) * ∑ j, K k i j * v j = ∑ j, (∑ i, star (v i) * K k i j) * v j
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  show pair v (K₁ k *ᵥ v) = pair v (K₂ k *ᵥ v)
  rw [r K₁, r K₂]
  exact congrFun (congrFun (congrFun hK k) 0) 0

/-- the value of the symbol on a real symmetric tensor -/
theorem pair_density (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ) (k : W n) (H : Matrix (Idx n) (Idx n) ℝ) :
    pair (vecH H) (densitySym cd k *ᵥ vecH H) = ((symbolQ (c6 cd) (fun i => k i) H : ℝ) : ℂ) := by
  rw [symbolQ_c6, ← Kc_Kd]; exact PrimitiveRealization.pair_vec _ _ _

/-- the second variation of `r ∫√|G| R` at the constant comparison `v` -/
noncomputable def ehForm (r : ℝ) (v : Cf n) (h g : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) : ℝ :=
  r * fderiv ℝ (fderiv ℝ (act (n := n))) v (embC n h) (embC n g)

theorem ehForm_symm (r : ℝ) {v : Cf n} (hv : v ∈ RegS n) (h g) : ehForm r v h g = ehForm r v g h := by
  unfold ehForm
  have hc : ContDiffAt ℝ 2 (act (n := n)) v := (act_contDiffOn 2).contDiffAt (reg_open.mem_nhds hv)
  have hsy : IsSymmSndFDerivAt ℝ (act (n := n)) v := hc.isSymmSndFDerivAt (by simp)
  rw [hsy _ _]

theorem ehForm_add (r : ℝ) (v : Cf n) (h h' g) : ehForm r v (h + h') g = ehForm r v h g + ehForm r v h' g := by
  unfold ehForm; rw [map_add, map_add, _root_.add_apply]; ring

/-- **The second variation of the scalar action has the symbol of its density.** -/
theorem act_symbol (r : ℝ) {v : Cf n} (hv : v ∈ RegS n) (u : Comp n) (hu : v.fld = fun _ => u) :
    HasSymbol (cplx (ehForm r v)) (densitySym (cdE r u 1)) := by
  have dk : ∀ {k : Fld n}, k ∈ Test (W n) (Fintype.card (Idx n × Idx n)) → Differentiable ℝ k := fun hk => hk.1.differentiable (by simp)
  have im : ∀ {k : Fld n} (_ : k ∈ Test (W n) (Fintype.card (Idx n × Idx n))), (∀ x i, (k x i).im = 0) → ∀ x μ i, (dfield k μ x i).im = 0 :=
    fun {k} hk hr x μ i => by
      have h1 : HasFDerivAt (fun y => (k y i).im) (Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp (fderiv ℝ k x))) x :=
        Complex.imCLM.hasFDerivAt.comp x ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).hasFDerivAt.comp x (dk hk x).hasFDerivAt)
      have h2 := h1.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hr y i))
      exact congrArg (fun L : (W n) →L[ℝ] ℝ => L (EuclideanSpace.single μ 1)) h2
  have t1 : ∀ p : Idx n → Comp n, tau 1 p = p := fun p => by
    funext μ
    show ptL (Pt 1) (∑ ν, (1 : Matrix (Idx n) (Idx n) ℝ) ν μ • p ν) = _
    have : ∑ ν, (1 : Matrix (Idx n) (Idx n) ℝ) ν μ • p ν = p μ := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro b _ hb; rw [Matrix.one_apply_ne hb, zero_smul]
      · simp
    rw [this]
    show Pt 1 *ᵥ p μ = _
    rw [Block.Pt_one]
    exact Matrix.one_mulVec _
  have hdens : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)), ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      (∀ x i, (h x i).im = 0) → (∀ x i, (g x i).im = 0) → ehForm r v h g = realDens (cdE r u 1) h g := fun h hh g hg hr hs => by
    unfold ehForm
    rw [embC_mem (test_mem hh), embC_mem (test_mem hg), act_hess hv u hu, realDens, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show r * bet u (fun μ => dfield h μ x) (fun μ => dfield g μ x) = _
    rw [← t1 fun μ => dfield h μ x, ← t1 fun μ => dfield g μ x, bet_sum _ _ (im hh hr x) (im hg hs x)]
    simp only [dens, Complex.re_sum, Finset.mul_sum, cdE]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, im hh hr, im hg hs]
    ring
  have rr : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ, ∀ x i, (Rf f x i).im = 0 := fun f x i => by simp [Rf]
  have ri : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ, ∀ x i, (If f x i).im = 0 := fun f x i => by simp [If]
  intro h hh g hg
  have e : cplx (ehForm r v) h g = cplx (realDens (cdE r u 1)) h g := by
    unfold cplx
    rw [hdens _ (Rf_test hh) _ (Rf_test hg) (rr h) (rr g), hdens _ (If_test hh) _ (If_test hg) (ri h) (ri g),
      hdens _ (Rf_test hh) _ (If_test hg) (rr h) (ri g), hdens _ (If_test hh) _ (Rf_test hg) (ri h) (rr g)]
  rw [e, cplx_realDens _ hh hg]
  exact density_hasSymbol _ h hh g hg

end QEG.Unification.Chain
