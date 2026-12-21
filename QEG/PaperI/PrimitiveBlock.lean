module

public import QEG.PaperI.AnalyticSymbol
public import QEG.PaperI.PoleContent

/-!
# Paper I: the degree of the tensor symbol is two (the primitive block)

On the null plane `k = a dx⁺ + b dx⁻` the scalar symbol of the transverse traceless polarization
`ε = e_A ⊗ e_A − e_B ⊗ e_B` is invariant under the null boosts (linear isometries of `G` fixing `ε`,
`block_boost`, from the derived isometry invariance) and homogeneous of degree `N`; on the positive
quadrant it is `c (ab)^{N/2}`, and by the identity theorem everywhere. The representing polynomial
`C c' X^{N/2}` in `q_G = 2ab` is primitive unmarked (`PrimitiveRealization`: the primitive block
propagates and carries no unrecorded response coordinate), so by `minimal_spectral_closure_general`
it has degree one: `N = 2`. `PrimitiveRealization.degree_two` closes the tensor pole: the quadratic
symbol is the Fierz–Pauli symbol up to one constant.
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

/-- The null boost `dx⁺ ↦ λ dx⁺`, `dx⁻ ↦ λ⁻¹ dx⁻`, identity on the transverse directions. -/
noncomputable def boost (lam : ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.diagonal fun μ => match μ with
    | .inl 0 => lam
    | .inl 1 => lam⁻¹
    | .inr _ => 1

theorem boost_iso {lam : ℝ} (hl : lam ≠ 0) : (boost lam)ᵀ * Gm n * boost lam = Gm n := by
  ext μ ν
  simp only [boost, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases μ with i | i <;> rcases ν with j | j <;>
    [fin_cases i <;> fin_cases j; fin_cases i; fin_cases j; skip] <;> simp [Gm, G, hl]

theorem boost_ky {lam : ℝ} (a b : ℝ) :
    lin (boost lam)ᵀ (ky a b : W n) = ky (lam * a) (lam⁻¹ * b) := by
  apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
  funext μ
  simp only [lin, Matrix.toEuclideanLin, boost, Matrix.diagonal_transpose]
  rcases μ with i | i <;> [fin_cases i; skip] <;>
    simp [ky, kv, Matrix.mulVec_diagonal]

/-- A transverse traceless polarization `ε = e_A ⊗ e_A − e_B ⊗ e_B`. -/
def eps (A B : Fin n) : Idx n × Idx n → ℝ
  | (.inr i, .inr j) => if i = j then (if i = A then 1 else if i = B then -1 else 0) else 0
  | _ => 0

noncomputable def epsv (A B : Fin n) : Fin (Fintype.card (Idx n × Idx n)) → ℂ :=
  fun p => ((eps A B (eP.symm p) : ℝ) : ℂ)

theorem Pt_boost_eps (A B : Fin n) (lam : ℝ) : Pt (boost lam) *ᵥ epsv A B = epsv A B := by
  funext i
  simp only [mulVec, dotProduct, Pt, epsv, tmat, boost]
  rw [← Equiv.sum_comp eP]
  obtain ⟨⟨a1, a2⟩, rfl⟩ := eP.surjective i
  rw [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp only [Matrix.diagonal_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single a1 (fun c _ hc => by simp [hc]) (by simp)]
  rw [Finset.sum_eq_single a2 (fun c _ hc => by simp [hc]) (by simp)]
  simp only [if_true]
  rcases a1 with i1 | i1 <;> rcases a2 with i2 | i2 <;>
    [fin_cases i1 <;> fin_cases i2; fin_cases i1; fin_cases i2; skip] <;> simp [eps]

/-- The scalar symbol of the transverse traceless block on the null plane. -/
noncomputable def blockSym (K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n)))
    (Fin (Fintype.card (Idx n × Idx n))) ℂ) (A B : Fin n) (a b : ℝ) : ℂ :=
  pair (epsv A B) (K (ky a b) *ᵥ epsv A B)

theorem ky_decomp (a b : ℝ) : (ky a b : W n) = a • ky 1 0 + b • ky 0 1 := by
  apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
  funext μ; rcases μ with i | i <;> [fin_cases i; skip] <;> simp [ky, kv]

theorem boost_inv {lam : ℝ} (hl : lam ≠ 0) : boost lam⁻¹ * boost lam = (1 : Matrix (Idx n) (Idx n) ℝ) := by
  ext μ ν
  simp only [boost, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
  rcases μ with i | i <;> [fin_cases i; skip] <;> split_ifs <;> simp_all

theorem boost_det {lam : ℝ} (hl : lam ≠ 0) : |(boost lam : Matrix (Idx n) (Idx n) ℝ).det| = 1 := by
  simp only [boost, Matrix.det_diagonal, Fintype.prod_sum_type, Fin.prod_univ_two,
    Finset.prod_const_one, mul_one]
  rw [mul_inv_cancel₀ hl, abs_one]

end QEG.PaperI.Block

namespace QEG.PaperI

open Block Density Polynomial

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- **The primitive block of an analytic flat realization** (`n ≥ 2` transverse directions). The
transverse traceless polarization `ε = e_A ⊗ e_A − e_B ⊗ e_B` spans part of the primitive
propagating block. Two readings of the text (Theorem «Minimal spectral closure», proof):
«the generated term closure of the unmarked propagating operation requires one nontrivial
homogeneous history, since a block whose symbol has no zero carries no history and does not
propagate» (`block_ne`, `block_hist`); and the definition of a primitive unmarked realization
(Definition «Φ-closed»: «its complete data are the stage data together with those of the generated
class, with no supplied datum»), read on the Cauchy data of the block: every history of the block
symbol is a history of a realization of the generated class at the first closed level
(`block_unmarked`). That the block has degree one is then derived by counting histories
(`PoleContent.history_dim`), as in Part (ii) of Theorem «Minimal physical closure». -/
structure PrimitiveRealization (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (n : ℕ) extends AnalyticRealization M n where
  A : Fin n
  B : Fin n
  hAB : A ≠ B
  block_ne : ∃ a b, blockSym K A B a b ≠ 0
  block_hist : ∀ Φ : PoleContent.Sym,
    (∀ a b, blockSym K A B a b = ((Φ.1.eval (2 * a * b) : ℝ) : ℂ)) →
      ∃ u : ℝ → ℝ, u ≠ 0 ∧ PoleContent.IsHist Φ.1 u
  block_unmarked : ∀ Φ : PoleContent.Sym,
    (∀ a b, blockSym K A B a b = ((Φ.1.eval (2 * a * b) : ℝ) : ℂ)) →
      ∃ Ψ : PoleContent.Sym, (∀ j, 0 < j → (PoleContent.genGrading hODE).closed j → Ψ.1.natDegree ≤ j) ∧
        ∀ u, PoleContent.IsHist Φ.1 u → PoleContent.IsHist Ψ.1 u

namespace AnalyticRealization

variable {M : CarrierModel} (R : AnalyticRealization M n)

theorem block_boost (hU : Cited.SymbolUnique (W n)) (A B : Fin n) {lam : ℝ} (hl : lam ≠ 0)
    (a b : ℝ) : blockSym R.K A B a b = blockSym R.K A B (lam * a) (lam⁻¹ * b) := by
  have hinv := fun h (hh : h ∈ Test (W n) _) g (hg : g ∈ Test (W n) _) =>
    cplx_pull_invariant R.D (Pt (boost lam)) (Pt_real _) (boost lam)
      (fun h' _ g' _ => R.D_iso_invariant (boost lam) (boost_iso hl) h' g') hh hg
  have e := symbol_linear hU (cplx R.D) R.K R.K_symbol R.K_cont R.K_bound (Pt (boost lam))
    (boost lam) (boost lam⁻¹) (boost_inv hl) (boost_det hl) hinv (ky a b)
  rw [boost_ky] at e
  unfold blockSym
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, ← pair_mulVec, Pt_boost_eps]

theorem block_real (hU : Cited.SymbolUnique (W n)) (A B : Fin n) (a b : ℝ) :
    (blockSym R.K A B a b).im = 0 := by
  unfold blockSym pair
  simp only [mulVec, dotProduct, Complex.im_sum, epsv, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hr := R.K_real hU (ky a b) p q
  rw [← Complex.re_add_im (R.K (ky a b) p q), hr]
  simp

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

/-- **The block symbol has degree one**, derived: positive because it carries a nontrivial history,
at most one because its histories are generated data realized at the first closed level, which is
level one (`gen_closed_iff`). -/
theorem block_degree_one (Φ : PoleContent.Sym)
    (hrep : ∀ a b, blockSym R.K R.A R.B a b = ((Φ.1.eval (2 * a * b) : ℝ) : ℂ)) :
    Φ.1.natDegree = 1 := by
  obtain ⟨u, hu, hh⟩ := R.block_hist Φ hrep
  have hpos : 1 ≤ Φ.1.natDegree :=
    (PoleContent.gen_closed_iff hODE _).1 ⟨Φ, rfl, u, hu, hh⟩
  obtain ⟨Ψ, hΨ, hsub⟩ := R.block_unmarked Φ hrep
  have hΨ1 : Ψ.1.natDegree ≤ 1 := hΨ 1 one_pos ((PoleContent.gen_closed_iff hODE 1).2 le_rfl)
  have := hist_degree_le hODE Φ Ψ hsub
  omega

/-- **The degree of the symbol is two** (Corollary «The scale-free primitive Hessian»: the
primitive block has a simple pole). -/
theorem degree_two (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n)) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
        symbolQ (c6 cd) k H = u * Lgen (M := Gm n) ![-1, 2, -2, 1] k H := by
  rcases R.toAnalyticRealization.tensor_pole_analytic hFFT hU with ⟨N, hev, h2, -, hhom⟩ | h
  · exfalso
    obtain ⟨j, rfl⟩ : ∃ j, N = 2 * j := by obtain ⟨j, hj⟩ := hev; exact ⟨j, by omega⟩
    set f := fun a b => blockSym R.K R.A R.B a b
    have hsc : ∀ t a b, f (t * a) (t * b) = ((t ^ (2 * j) : ℝ) : ℂ) * f a b := by
      intro t a b
      simp only [f, blockSym]
      rw [← ky_smul, hhom, Matrix.smul_mulVec, pair, pair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    set c := f 1 1
    -- on the positive quadrant `f a b = c (ab)^j`
    have hquad : ∀ a b, 0 < a → 0 < b → f a b = c * ((a * b) ^ j : ℝ) := by
      intro a b ha hb
      set t := Real.sqrt (a * b)
      have ht : 0 < t := Real.sqrt_pos.2 (mul_pos ha hb)
      have htt : t * t = a * b := Real.mul_self_sqrt (mul_pos ha hb).le
      have e1 := R.toAnalyticRealization.block_boost hU R.A R.B (lam := t / a) (by positivity) a b
      have h1 : t / a * a = t := by field_simp
      have h2' : (t / a)⁻¹ * b = t := by
        rw [inv_div]; field_simp; nlinarith [htt]
      rw [h1, h2'] at e1
      have e2 := hsc t 1 1
      simp only [mul_one] at e2
      show f a b = _
      simp only [f] at e2 ⊢
      rw [e1, e2, pow_mul, ← htt]
      push_cast; ring
    -- analyticity of the block function on the plane
    have hKan : ∀ p q k, AnalyticAt ℝ (fun k => R.K k p q) k := by
      intro p q k
      refine homog_analyticAt (fun k => R.K k p q) (R.K_analytic p q) (2 * j : ℕ) ?_ k
      intro t ht k'
      have := congrFun (congrFun (hhom t k') p) q
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      rw [this, Real.rpow_natCast, Complex.real_smul]
    have hky : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => (ky z.1 z.2 : W n)) Set.univ := by
      intro z _
      have e : (fun z : ℝ × ℝ => (ky z.1 z.2 : W n)) = fun z => z.1 • ky 1 0 + z.2 • ky 0 1 :=
        funext fun z => ky_decomp z.1 z.2
      rw [e]
      exact (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)
    have hfan : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => f z.1 z.2 - c * (((z.1 * z.2) ^ j : ℝ) : ℂ)) Set.univ := by
      intro z _
      refine AnalyticAt.sub ?_ (analyticAt_const.mul ?_)
      · simp only [f, blockSym, pair, mulVec, dotProduct]
        refine Finset.analyticAt_fun_sum _ fun p _ => analyticAt_const.mul ?_
        refine Finset.analyticAt_fun_sum _ fun q _ => AnalyticAt.mul ?_ analyticAt_const
        exact (hKan p q _).comp (hky z trivial)
      · have : AnalyticAt ℝ (fun z : ℝ × ℝ => (z.1 * z.2) ^ j) z :=
          (analyticAt_fst.mul analyticAt_snd).pow j
        exact Complex.ofRealCLM.analyticAt _ |>.comp this
    have hzero : ∀ a b, f a b = c * (((a * b) ^ j : ℝ) : ℂ) := by
      have hev : (fun z : ℝ × ℝ => f z.1 z.2 - c * (((z.1 * z.2) ^ j : ℝ) : ℂ)) =ᶠ[nhds (1, 1)] 0 := by
        have hopen : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
          (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_fst).inter
            (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_snd)
        filter_upwards [hopen.mem_nhds (show (0:ℝ) < 1 ∧ (0:ℝ) < 1 from ⟨one_pos, one_pos⟩)]
          with z hz
        simp only [Pi.zero_apply, sub_eq_zero]
        exact hquad z.1 z.2 hz.1 hz.2
      intro a b
      have := hfan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ _) hev (Set.mem_univ (a, b))
      simpa [sub_eq_zero] using this
    -- the representing polynomial
    have hcr : c = (c.re : ℂ) := by
      have := R.toAnalyticRealization.block_real hU R.A R.B 1 1
      conv_lhs => rw [← Complex.re_add_im c]
      simp only [c, f] at this ⊢; rw [this]; simp
    have hc0 : c.re ≠ 0 := by
      intro h0
      obtain ⟨a0, b0, hne⟩ := R.block_ne
      apply hne
      have := hzero a0 b0
      simp only [f] at this
      rw [this, hcr, h0]; simp
    set Φ : PoleContent.Sym := ⟨C (c.re / 2 ^ j) * X ^ j,
      mul_ne_zero (C_ne_zero.2 (div_ne_zero hc0 (pow_ne_zero _ two_ne_zero))) (pow_ne_zero _ X_ne_zero)⟩
    have hrep : ∀ a b, blockSym R.K R.A R.B a b = ((Φ.1.eval (2 * a * b) : ℝ) : ℂ) := by
      intro a b
      have := hzero a b
      simp only [f] at this
      rw [this, hcr]
      simp only [Φ, eval_mul, eval_C, eval_pow, eval_X]
      push_cast
      field_simp
      ring
    have hdeg := R.block_degree_one Φ hrep
    have : Φ.1.natDegree = j := by
      simp only [Φ]
      exact natDegree_C_mul_X_pow j _ (div_ne_zero hc0 (pow_ne_zero _ two_ne_zero))
    exact h2 (by omega)
  · exact h

end PrimitiveRealization

end QEG.PaperI
