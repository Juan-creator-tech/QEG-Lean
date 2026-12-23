module

public import QEG.PaperI.HomogAnalytic
public import QEG.PaperI.OrderOfChanges

/-!
# Paper I: the tensor pole from the analytic flat realization

`AnalyticRealization` adds `R_resp` at the flat carrier (the Hessian has a continuous, polynomially
bounded symbol with analytic entries at `k = 0`). Derived: the symbol is even (the reflection
`−1 ∈ O(G)`, `K_even`), real (`K_real`, from the reality of the form and the Fourier transform of a
conjugate) and a homogeneous polynomial (`K_poly`, from the refinement dilation and
`homog_analytic_poly`). `tensor_pole_analytic`: either the degree `N` is even and different from
two, or the quadratic symbol is the Fierz–Pauli symbol up to one constant. The selection `N = 2`
(the simple pole of minimal spectral closure on the irreducible tensor block) is the remaining step.
-/

@[expose] public section
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann
namespace QEG.PaperI
variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

theorem fourier_star_scalar (u : (W n) → ℂ) (w : W n) :
    𝓕 (fun x => star (u x)) w = star (𝓕 u (-w)) := by
  rw [Real.fourier_eq, Real.fourier_eq, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, smul_eq_mul, inner_neg_right, neg_neg, Complex.star_def, map_mul]
  congr 1
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- Componentwise conjugation, as a real-linear map. -/
noncomputable def conjC (m : ℕ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

/-- Componentwise conjugation of a field. -/
noncomputable def conjF {m : ℕ} (h : (W n) → Fin m → ℂ) : (W n) → Fin m → ℂ := fun x => conjC m (h x)

@[simp] theorem conjF_apply {m : ℕ} (h : (W n) → Fin m → ℂ) (x : W n) (i : Fin m) :
    conjF h x i = star (h x i) := rfl

theorem fourier_conjF {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (w : W n) (i : Fin m) :
    𝓕 (conjF h) w i = star (𝓕 h (-w) i) := by
  have hci : Integrable (conjF h) := test_integrable (test_comp_clm (conjC m) hh)
  rw [← Hann.fourier_component _ hci, ← Hann.fourier_component _ (test_integrable hh)]
  exact fourier_star_scalar (fun x => h x i) w

theorem conjF_test {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) : conjF h ∈ Test (W n) m :=
  test_comp_clm (conjC m) hh

theorem pair_conj_conj {m : ℕ} (a b : Fin m → ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    pair (conjC m a) (M *ᵥ conjC m b) = star (pair a (M.map star *ᵥ b)) := by
  unfold pair
  simp only [mulVec, dotProduct, star_sum, star_mul', star_star, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [conjC]

theorem formOf_conjF {m : ℕ} (K : (W n) → Matrix (Fin m) (Fin m) ℂ) {h g : (W n) → Fin m → ℂ}
    (hh : h ∈ Test (W n) m) (hg : g ∈ Test (W n) m) :
    formOf K (conjF h) (conjF g) = star (formOf (fun y => (K (-y)).map star) h g) := by
  obtain ⟨F, hF⟩ : ∃ F : (W n) → ℂ, F = fun y => pair (𝓕 h y) ((K (-y)).map star *ᵥ 𝓕 g y) :=
    ⟨_, rfl⟩
  have e : ∀ k, pair (𝓕 (conjF h) k) (K k *ᵥ 𝓕 (conjF g) k) = (starRingEnd ℂ) (F (-k)) := by
    intro k
    have e1 : 𝓕 (conjF h) k = conjC m (𝓕 h (-k)) := funext fun i => fourier_conjF hh k i
    have e2 : 𝓕 (conjF g) k = conjC m (𝓕 g (-k)) := funext fun i => fourier_conjF hg k i
    rw [e1, e2, pair_conj_conj, hF]; simp only [neg_neg]; rfl
  have e3 : formOf (fun y => (K (-y)).map star) h g = ∫ y, F y := by rw [hF]; rfl
  have e4 : formOf K (conjF h) (conjF g) = ∫ k, (starRingEnd ℂ) (F (-k)) :=
    integral_congr_ae (Filter.Eventually.of_forall e)
  rw [e4, e3, integral_conj, integral_neg_eq_self F]
  rfl

/-- **The symbol of a real form satisfies `𝕂(y) = conj 𝕂(−y)`.** -/
theorem symbol_conj (hU : Cited.SymbolUnique (W n)) {m : ℕ}
    (D : ((W n) → Fin m → ℂ) → ((W n) → Fin m → ℂ) → ℝ)
    (hnegL : ∀ a b, D (fun x => -a x) b = -D a b) (hnegR : ∀ a b, D a (fun x => -b x) = -D a b)
    (K : (W n) → Matrix (Fin m) (Fin m) ℂ) (hK : HasSymbol (cplx D) K) (hKc : Continuous K)
    (hKb : Tame K) (y : W n) : K y = (K (-y)).map star := by
  have hR : ∀ f : (W n) → Fin m → ℂ, Rf (conjF f) = Rf f := fun f => by
    funext x i; simp [Rf, conjF, conjC]
  have hI : ∀ f : (W n) → Fin m → ℂ, If (conjF f) = fun x => -If f x := fun f => by
    funext x i; simp [If, conjF, conjC]
  have hc : ∀ h g, cplx D (conjF h) (conjF g) = star (cplx D h g) := by
    intro h g
    unfold cplx
    rw [hR, hR, hI, hI, hnegL, hnegR, hnegR, hnegL]
    apply Complex.ext <;> simp <;> ring
  have e : K = fun y => (K (-y)).map star := by
    refine hU m m K _ hKc ?_ hKb ?_ fun h hh g hg => ?_
    · exact (hKc.comp continuous_neg).matrix_map Complex.continuous_conj
    · intro h hh g hg
      have e : ∀ k, pair (𝓕 (conjF h) k) (K k *ᵥ 𝓕 (conjF g) k) =
          (starRingEnd ℂ) ((fun y => pair (𝓕 h y) ((K (-y)).map star *ᵥ 𝓕 g y)) (-k)) := by
        intro k
        have e1 : 𝓕 (conjF h) k = conjC m (𝓕 h (-k)) := funext fun i => fourier_conjF hh k i
        have e2 : 𝓕 (conjF g) k = conjC m (𝓕 g (-k)) := funext fun i => fourier_conjF hg k i
        rw [e1, e2, pair_conj_conj]; simp only [neg_neg]; rfl
      have hI := (hKb _ (conjF_test hh) _ (conjF_test hg))
      simp_rw [e] at hI
      have hI2 := (integrable_starRing hI).comp_neg
      simpa using hI2
    · have h1 := hK _ (conjF_test hh) _ (conjF_test hg)
      rw [hc, formOf_conjF K hh hg, hK h hh g hg] at h1
      have := congrArg star h1
      simpa using this
  exact congrFun e y

theorem quad_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => W n) E) (y : W n) :
    Φ (fun _ => y) = ∑ μ, ∑ ν, (y μ * y ν) • Φ ![EuclideanSpace.single μ 1, EuclideanSpace.single ν 1] := by
  have hy : y = ∑ μ, y μ • EuclideanSpace.single μ (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Idx n) ℝ).sum_repr y
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at this
    exact this.symm
  conv_lhs => rw [hy]
  rw [Φ.map_sum]
  rw [← (piFinTwoEquiv fun _ => Idx n).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [Φ.map_smul_univ]
  simp only [Fin.prod_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  congr 1
  congr 1
  funext i; fin_cases i <;> rfl


open QEG.FPGeneral Density

/-- **The analytic flat realization.** `R_resp` at the flat carrier: the Hessian of the realization
has a continuous, polynomially bounded symbol whose entries are analytic germs at `k = 0` (the
regular analytic cotangent germ of the response). -/
structure AnalyticRealization (M : CarrierModel) (n : ℕ) extends ScaledRealization M n where
  K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ
  /-- `R_resp` on the response Hessian: a translation-invariant regular Hessian has a regular
  symbol (its translation invariance is derived, `FlatRealization.cplx_trans_invariant`). -/
  K_symbol_of_trans : (∀ c : W n, ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)), cplx toFlatRealization.D (fun x => h (x + c))
      (fun x => g (x + c)) = cplx toFlatRealization.D h g) → HasSymbol (cplx toFlatRealization.D) K ∧ Tame K
  K_cont : Continuous K
  /-- Clause (c), the order of changes: each entry of the symbol is determined by what it records at
  the finite orders (`OrderDetermined`; from the postulate on `orderWorld`, `order_determined`). -/
  K_order : ∀ p q, OrderDetermined (fun k => K k p q)

namespace AnalyticRealization

variable {M : CarrierModel} (R : AnalyticRealization M n)

/-- The symbol of the Hessian, with translation invariance derived. -/
theorem K_symbol : HasSymbol (cplx R.D) R.K :=
  (R.K_symbol_of_trans fun c h hh g hg => R.cplx_trans_invariant c h g hh hg).1

/-- The form of the symbol converges (part of the symbol's being the symbol of the Hessian). -/
theorem K_tame : Tame R.K :=
  (R.K_symbol_of_trans fun c h hh g hg => R.cplx_trans_invariant c h g hh hg).2

theorem Pt_neg_one : Pt (-1 : Matrix (Idx n) (Idx n) ℝ) = 1 := by
  have key : ∀ a b : Idx n × Idx n, ((if b.1 = a.1 then (1:ℝ) else 0) * (if b.2 = a.2 then 1 else 0))
      = if b = a then 1 else 0 := by
    intro a b
    by_cases h1 : b.1 = a.1 <;> by_cases h2 : b.2 = a.2 <;> simp [h1, h2, Prod.ext_iff]
  ext i j
  simp only [Pt, tmat, Matrix.neg_apply, Matrix.one_apply, neg_mul_neg]
  rw [key]
  by_cases h : i = j
  · subst h; simp
  · have : eP.symm j ≠ eP.symm i := fun e => h (eP.symm.injective e).symm
    simp [this, h]

theorem iso_neg_one : (-1 : Matrix (Idx n) (Idx n) ℝ)ᵀ * R.G * (-1) = R.G := by simp

/-- **The symbol is even** (the reflection `−1 ∈ O(G)`). -/
theorem K_even (hU : Cited.SymbolUnique (W n)) (y : W n) : R.K (-y) = R.K y := by
  have hinv := fun h (hh : h ∈ Test (W n) _) g (hg : g ∈ Test (W n) _) =>
    cplx_pull_invariant R.D (Pt (-1)) (Pt_real _) (-1)
      (fun h' hh' g' hg' => R.D_iso_invariant (-1) R.iso_neg_one h' g' hh' hg') hh hg
  have e := symbol_linear hU (cplx R.D) R.K R.K_symbol R.K_cont R.K_tame (Pt (-1)) (-1) (-1)
    (by simp) (by rw [Matrix.det_neg, Matrix.det_one, mul_one, abs_pow, abs_neg, abs_one, one_pow])
    hinv (-y)
  rw [Pt_neg_one] at e
  have hl : lin (-1 : Matrix (Idx n) (Idx n) ℝ)ᵀ (-y) = y := by
    apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
    simp [lin, Matrix.toEuclideanLin]
  rw [hl] at e
  simpa using e

theorem D_neg_left (a b : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    R.D (fun x => -a x) b = -R.D a b := by
  have : (fun x => -a x) = -a := rfl
  simp [FlatRealization.D, this, map_neg]

theorem D_neg_right (a b : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    R.D a (fun x => -b x) = -R.D a b := by
  have : (fun x => -b x) = -b := rfl
  simp [FlatRealization.D, this, map_neg]

/-- **The symbol is real.** -/
theorem K_real (hU : Cited.SymbolUnique (W n)) (y : W n) (p q) : (R.K y p q).im = 0 := by
  have e := symbol_conj hU R.D R.D_neg_left R.D_neg_right R.K R.K_symbol R.K_cont R.K_tame y
  rw [R.K_even hU] at e
  have := congrFun (congrFun e p) q
  simp only [Matrix.map_apply] at this
  have h2 := congrArg Complex.im this
  simp at h2; linarith

/-- **The symbol is a homogeneous polynomial** (Corollary «The scale-free primitive Hessian», from
the refinement dilation and `R_resp`). -/
theorem K_poly (hU : Cited.SymbolUnique (W n)) : (∀ y, R.K y = 0) ∨ ∃ N : ℕ, ∀ p q y,
    R.K y p q = ((N.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ N (fun k => R.K k p q) 0 (fun _ => y) := by
  obtain ⟨s, hs⟩ := R.toScaledRealization.symbol_homogeneous hU R.K R.K_symbol R.K_cont R.K_tame
  set e : ℝ := (Module.finrank ℝ (W n) : ℝ) - s
  have hhom : ∀ p q, ∀ t : ℝ, 0 < t → ∀ k, R.K (t • k) p q = t ^ e • R.K k p q := by
    intro p q t ht k
    have := congrFun (congrFun (hs t ht k) p) q
    rw [this, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  have hent := fun p q => poly_of_order (R.K_order p q) e (hhom p q)
  by_cases hall : ∀ p q, ∀ k, R.K k p q = 0
  · left; intro y; ext p q; exact hall p q y
  right
  push Not at hall
  obtain ⟨p0, q0, k0, hk0⟩ := hall
  obtain ⟨N, hN, -⟩ := (hent p0 q0).resolve_left fun h => hk0 (h k0)
  refine ⟨N, fun p q y => ?_⟩
  rcases hent p q with h0 | ⟨N', hN', hp⟩
  · have hz : (fun k => R.K k p q) = fun _ => 0 := funext h0
    rw [hz, h0 y]; simp
  · have : N' = N := by exact_mod_cast hN'.trans hN.symm
    rw [← this]; exact hp y

theorem poly_smul (N : ℕ) (f : (W n) → ℂ) (t : ℝ) (y : W n) :
    iteratedFDeriv ℝ N f 0 (fun _ => t • y) = t ^ N • iteratedFDeriv ℝ N f 0 (fun _ => y) := by
  rw [(iteratedFDeriv ℝ N f 0).map_smul_univ]
  simp

/-- **The symbol is analytic everywhere**: its entries are homogeneous polynomials (`K_poly`). -/
theorem K_analyticAt (hU : Cited.SymbolUnique (W n)) (p q) (k : W n) :
    AnalyticAt ℝ (fun k => R.K k p q) k := by
  rcases R.K_poly hU with hz | ⟨N, hN⟩
  · have e : (fun k => R.K k p q) = fun _ => 0 := by funext y; rw [hz y]; rfl
    rw [e]; exact analyticAt_const
  · set M := iteratedFDeriv ℝ N (fun k => R.K k p q) 0
    have e : (fun k => R.K k p q) = fun y => ((N.factorial : ℝ))⁻¹ • M (fun _ => y) := by
      funext y; exact hN p q y
    rw [e]
    set L : (W n) →L[ℝ] (Fin N → W n) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ (W n)
    have hL : (fun y => M (fun _ => y)) = M ∘ L := rfl
    rw [show (fun y => ((N.factorial : ℝ))⁻¹ • M (fun _ => y)) = fun y => ((N.factorial : ℝ))⁻¹ • (M ∘ L) y from rfl]
    exact (M.analyticAt.comp (L.analyticAt k)).const_smul (R := ℝ) (c := ((N.factorial : ℝ))⁻¹)

/-- **Theorem «Carrier-determined primitive tensor pole», from the analytic flat realization.**
The symbol of the Hessian is real, even and a homogeneous polynomial of some degree `N`. Either
`N` is even and different from two, or the quadratic symbol is the Fierz–Pauli symbol up to one
constant (the symbol is `densitySym cd` for real coefficients `cd`). -/
theorem tensor_pole_analytic (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n)) :
    (∃ N : ℕ, Even N ∧ N ≠ 2 ∧ (∃ y, R.K y ≠ 0) ∧ ∀ t : ℝ, ∀ y, R.K (t • y) = ((t ^ N : ℝ) : ℂ) • R.K y) ∨
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
        symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H := by
  -- the FP branch, for a symbol of the density form
  have fp : ∀ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
      Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K →
      ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
        symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H := by
    intro cd hcd
    have hK : HasSymbol (cplx R.D) (Kc (Kd cd)) := by rw [Kc_Kd, hcd]; exact R.K_symbol
    have hKc : Continuous (Kc (Kd cd)) := by rw [Kc_Kd]; exact densitySym_continuous cd
    have hKb : Tame (Kc (Kd cd)) := by rw [Kc_Kd]; exact densitySym_tame cd
    exact R.toFlatRealization.tensor_pole_model' hFFT hU (c6 cd) (Kd cd) (symbolQ_c6 cd) hK hKc hKb
  rcases R.K_poly hU with hz | ⟨N, hN⟩
  · -- vanishing symbol
    right
    refine ⟨fun _ _ _ _ => 0, ?_, fp _ ?_⟩ <;>
    · funext y; ext p q; rw [hz y]; simp [densitySym]
  have hhomt : ∀ t : ℝ, ∀ y, R.K (t • y) = ((t ^ N : ℝ) : ℂ) • R.K y := by
    intro t y; ext p q
    rw [hN p q (t • y), poly_smul, Matrix.smul_apply, hN p q y, smul_comm, Complex.real_smul]
    simp [smul_eq_mul]
  by_cases hz : ∀ y, R.K y = 0
  · right
    refine ⟨fun _ _ _ _ => 0, ?_, fp _ ?_⟩ <;>
    · funext y; ext p q; rw [hz y]; simp [densitySym]
  push Not at hz
  obtain ⟨y0, hy0⟩ := hz
  have hev : Even N := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    apply hy0
    have e := hhomt (-1) y0
    rw [neg_one_smul, R.K_even hU, hodd.neg_one_pow] at e
    have : (2 : ℂ) • R.K y0 = 0 := by
      rw [two_smul]; nth_rewrite 1 [e]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  by_cases h2 : N = 2
  · subst h2
    right
    set Φ : Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => W n) ℂ :=
      fun p q => iteratedFDeriv ℝ 2 (fun k => R.K k p q) 0
    refine ⟨fun μ ν p q => (Φ p q ![EuclideanSpace.single μ 1, EuclideanSpace.single ν 1]).re /
      (8 * Real.pi ^ 2), ?_, fp _ ?_⟩ <;>
    · funext y; ext p q
      have hr := R.K_real hU y p q
      rw [← Complex.re_add_im (R.K y p q), hr, hN p q y, quad_expand]
      simp only [densitySym, Complex.ofReal_zero, zero_mul, add_zero]
      congr 1
      simp only [Complex.smul_re, Complex.re_sum]
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [Φ, smul_eq_mul, Nat.factorial_two]
      field_simp
      ring
  · left
    exact ⟨N, hev, h2, ⟨y0, hy0⟩, hhomt⟩

end AnalyticRealization

end QEG.PaperI
