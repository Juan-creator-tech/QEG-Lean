module

public import QEG.PaperI.ONaturality
public import QEG.PaperI.HessianNatural
public import QEG.PaperI.GenMetric
public import QEG.PaperI.ResponseLaw

/-!
# Paper I: the flat realization of the carrier model and the tensor pole from the model

The Hessian of the action on complex test fields is the sesquilinear extension (`cplx`) of the
real Hessian of the history action of the model at the flat carrier. In a flat realization
(`FlatRealization`: configurations contain the fields of the chart, relabellings act by pullback,
the unmarked carrier is stationary) the two inputs of `tensor_pole_natural` are derived from the
model: the isometry invariance (`D_iso_invariant`, from `CarrierModel.hessian_natural`) and the
annihilation of relabellings (`D_relab_annihilates`, from the naturality of the response along
the relabelling flow, stationarity and reciprocity). `tensor_pole_model` composes them.
-/

@[expose] public section
open scoped FourierTransform RealInnerProductSpace
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol
namespace QEG.PaperI.Hann
variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- The real part, componentwise, as a real-linear map on component vectors. -/
noncomputable def reC (m : ℕ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.proj i))

/-- The imaginary part, componentwise. -/
noncomputable def imC (m : ℕ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.proj i))

@[simp] theorem reC_apply (m : ℕ) (v : Fin m → ℂ) (i : Fin m) : reC m v i = ((v i).re : ℂ) := rfl
@[simp] theorem imC_apply (m : ℕ) (v : Fin m → ℂ) (i : Fin m) : imC m v i = ((v i).im : ℂ) := rfl

theorem test_comp_clm {m m' : ℕ} (A : (Fin m → ℂ) →L[ℝ] (Fin m' → ℂ)) {h : (W n) → Fin m → ℂ}
    (hh : h ∈ Test (W n) m) : (fun x => A (h x)) ∈ Test (W n) m' :=
  ⟨A.contDiff.comp hh.1, hh.2.comp_left (map_zero A)⟩

/-- The real part of a pulled-back field is the pullback of the real part, for a real mixing. -/
theorem reC_pull {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (hP : ∀ i j, (P i j).im = 0)
    (B : Matrix (Idx n) (Idx n) ℝ) (h : (W n) → Fin m → ℂ) (x : W n) :
    reC m (pull P B h x) = pull P B (fun y => reC m (h y)) x := by
  funext i
  simp only [reC_apply, pull, mulVec, dotProduct, Complex.re_sum, Complex.mul_re, hP, zero_mul,
    sub_zero]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.re_add_im (P i j), hP]; simp

theorem imC_pull {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (hP : ∀ i j, (P i j).im = 0)
    (B : Matrix (Idx n) (Idx n) ℝ) (h : (W n) → Fin m → ℂ) (x : W n) :
    imC m (pull P B h x) = pull P B (fun y => imC m (h y)) x := by
  funext i
  simp only [imC_apply, pull, mulVec, dotProduct, Complex.im_sum, Complex.mul_im, hP, zero_mul,
    add_zero]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.re_add_im (P i j), hP]; simp

theorem Pt_real (B : Matrix (Idx n) (Idx n) ℝ) (i j) : (Pt B i j).im = 0 := by
  simp [Pt]

theorem reC_relabOp (ζ : (W n) → Fin (Fintype.card (Idx n)) → ℂ)
    (hζ : ζ ∈ Test (W n) (Fintype.card (Idx n))) (x : W n) :
    reC _ (relabOp ζ x) = relabOp (fun y => reC _ (ζ y)) x := by
  have hd : DifferentiableAt ℝ ζ x := (hζ.1.differentiable (by simp)).differentiableAt
  have hf : fderiv ℝ (fun y => reC _ (ζ y)) x = (reC _).comp (fderiv ℝ ζ x) :=
    ((reC _).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  funext p
  simp only [relabOp, hf, ContinuousLinearMap.comp_apply, reC_apply, Complex.add_re]
  push_cast; ring

theorem imC_relabOp (ζ : (W n) → Fin (Fintype.card (Idx n)) → ℂ)
    (hζ : ζ ∈ Test (W n) (Fintype.card (Idx n))) (x : W n) :
    imC _ (relabOp ζ x) = relabOp (fun y => imC _ (ζ y)) x := by
  have hd : DifferentiableAt ℝ ζ x := (hζ.1.differentiable (by simp)).differentiableAt
  have hf : fderiv ℝ (fun y => imC _ (ζ y)) x = (imC _).comp (fderiv ℝ ζ x) :=
    ((imC _).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  funext p
  simp only [relabOp, hf, ContinuousLinearMap.comp_apply, imC_apply, Complex.add_im]
  push_cast; ring

/-- The real and imaginary parts of a component field. -/
noncomputable def Rf {m : ℕ} (h : (W n) → Fin m → ℂ) : (W n) → Fin m → ℂ := fun x => reC m (h x)
noncomputable def If {m : ℕ} (h : (W n) → Fin m → ℂ) : (W n) → Fin m → ℂ := fun x => imC m (h x)

theorem Rf_test {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) : Rf h ∈ Test (W n) m :=
  test_comp_clm (reC m) hh
theorem If_test {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) : If h ∈ Test (W n) m :=
  test_comp_clm (imC m) hh

/-- **The sesquilinear extension** of a real bilinear form on real fields to complex fields
(antilinear in the first slot, as the pairing `pair`). -/
noncomputable def cplx {m m' : ℕ} (D : ((W n) → Fin m → ℂ) → ((W n) → Fin m' → ℂ) → ℝ)
    (h : (W n) → Fin m → ℂ) (g : (W n) → Fin m' → ℂ) : ℂ :=
  ((D (Rf h) (Rf g) + D (If h) (If g) : ℝ) : ℂ) + Complex.I * ((D (Rf h) (If g) - D (If h) (Rf g) : ℝ) : ℂ)

theorem cplx_pull_invariant {m : ℕ} (D : ((W n) → Fin m → ℂ) → ((W n) → Fin m → ℂ) → ℝ)
    (P : Matrix (Fin m) (Fin m) ℂ) (hP : ∀ i j, (P i j).im = 0) (B : Matrix (Idx n) (Idx n) ℝ)
    (hinv : ∀ h ∈ Test (W n) m, ∀ g ∈ Test (W n) m, D (pull P B h) (pull P B g) = D h g)
    {h g : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (hg : g ∈ Test (W n) m) :
    cplx D (pull P B h) (pull P B g) = cplx D h g := by
  have eR : ∀ f : (W n) → Fin m → ℂ, Rf (pull P B f) = pull P B (Rf f) :=
    fun f => funext fun x => reC_pull P hP B f x
  have eI : ∀ f : (W n) → Fin m → ℂ, If (pull P B f) = pull P B (If f) :=
    fun f => funext fun x => imC_pull P hP B f x
  unfold cplx
  rw [eR, eR, eI, eI, hinv _ (Rf_test hh) _ (Rf_test hg), hinv _ (If_test hh) _ (If_test hg),
    hinv _ (Rf_test hh) _ (If_test hg), hinv _ (If_test hh) _ (Rf_test hg)]

theorem cplx_relab_annihilates
    (D : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℝ)
    (hann : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ ζ ∈ Test (W n) (Fintype.card (Idx n)), (∀ x i, (ζ x i).im = 0) → D h (relabOp ζ) = 0)
    {h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ} (hh : h ∈ Test (W n) _)
    {ζ : (W n) → Fin (Fintype.card (Idx n)) → ℂ} (hζ : ζ ∈ Test (W n) _) :
    cplx D h (relabOp ζ) = 0 := by
  have eR : Rf (relabOp ζ) = relabOp (Rf ζ) := funext fun x => reC_relabOp ζ hζ x
  have eI : If (relabOp ζ) = relabOp (If ζ) := funext fun x => imC_relabOp ζ hζ x
  unfold cplx
  have rR : ∀ x i, (Rf ζ x i).im = 0 := fun x i => by simp [Rf]
  have rI : ∀ x i, (If ζ x i).im = 0 := fun x i => by simp [If]
  rw [eR, eI, hann _ (Rf_test hh) _ (Rf_test hζ) rR, hann _ (If_test hh) _ (If_test hζ) rI,
    hann _ (Rf_test hh) _ (If_test hζ) rI, hann _ (If_test hh) _ (Rf_test hζ) rR]
  simp

end QEG.PaperI.Hann

namespace QEG.PaperI

open Hann QEG.FPGeneral

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- The constant symmetric-tensor field of value `G`, vectorized. -/
noncomputable def constField (G : Matrix (Idx n) (Idx n) ℝ) : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ :=
  fun _ i => ((G (eP.symm i).1 (eP.symm i).2 : ℝ) : ℂ)

/-- The pullback of a constant field by `B` is the constant field `BᵀGB`. -/
theorem pull_constField (B G : Matrix (Idx n) (Idx n) ℝ) :
    pull (Pt B) B (constField G) = constField (Bᵀ * G * B) := by
  funext x i
  have := pull_tensor B (fun _ => G) x (eP.symm i)
  simp only [Equiv.apply_symm_apply] at this
  exact this

theorem Pt_one' : Pt (1 : Matrix (Idx n) (Idx n) ℝ) = 1 := by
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

theorem pull_one (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    pull (Pt (1 : Matrix (Idx n) (Idx n) ℝ)) 1 h = h := by
  funext x; simp [pull, Pt_one', lin_one]

/-- **The flat realization of a carrier model on a chart.** The configurations of the carrier
contain the symmetric-tensor fields of the chart (`emb`, used on real-valued fields); the unmarked
carrier `Ḡ` is stationary; the relabellings act on configurations by pullback: a linear isometry
`B` of `G` is an automorphism fixing `Ḡ` and pulls fields back by `H ↦ Bᵀ H(B·) B`, and the flow of
a compactly supported vector field `ζ` acts differentiably, its first-order action on `Ḡ` being the
Lie derivative `∂ζ + ∂ζ`. -/
structure FlatRealization (M : CarrierModel) (n : ℕ) where
  emb : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →ₗ[ℝ] M.Cfg
  Gbar : M.Cfg
  /-- The retained response is differentiable at the carrier (`R_reg` at second order). -/
  E' : M.Cfg →L[ℝ] M.Cfg →L[ℝ] ℝ
  resp_diff : HasFDerivAt M.resp E' Gbar
  /-- No source is recorded: the law of the unforced regime holds at the carrier (Lemma «Configuration
  space», (iii)); that `Ḡ` is stationary is the theorem `stat`. -/
  law : ResponseLaw M Gbar
  /-- The unmarked carrier is a regular configuration (`R_resp` applies at it). -/
  Gbar_reg : Gbar ∈ M.Reg
  /-- The constant carrier comparison of `Ḡ` in flat carrier coordinates: any nondegenerate
  symmetric matrix (its signature is derived later). The chart of the realization is a flat chart of
  the unmarked stationary carrier, which exists by `Connection.flat_chart` (vanishing Riemann
  tensor, `stationary_flat_field'`, and the cited flat coordinates). -/
  G : Matrix (Idx n) (Idx n) ℝ
  G_symm : Gᵀ = G
  G_unit : IsUnit G.det
  /-- Flat carrier coordinates: `Ḡ` is the constant field `G` of the chart (Lemma «Configuration
  space», (i): a configuration is the section `x ↦ G_x`). -/
  Gbar_flat : Gbar = emb (constField G)
  /-- Lemma «Configuration space, relabelling action», (ii): an affine relabelling
  `φ(x) = Bx + c` of the chart is a primitive congruence (an automorphism of the complete data) and
  acts on the fields by pullback, `H ↦ Bᵀ H(φ ·) B`. -/
  pullAff : ∀ (B : Matrix (Idx n) (Idx n) ℝ) (c : W n), B.det ≠ 0 → ∃ g : M.G,
    ∀ h, M.relab g (emb h) = emb (pull (Pt B) B (fun x => h (x + c)))
  /-- The flow of a compactly supported real vector field acts differentiably; on `Ḡ` its
  first-order action is the Lie derivative. -/
  flow : ∀ ζ ∈ Test (W n) (Fintype.card (Idx n)), (∀ x i, (ζ x i).im = 0) →
    ∃ g : ℝ → M.G, M.relab (g 0) = ContinuousLinearMap.id ℝ M.Cfg ∧
      HasDerivAt (fun t => M.relab (g t) Gbar) (emb (relabOp ζ)) 0 ∧
      ∀ x, ∃ v, HasDerivAt (fun t => M.relab (g t) x) v 0

namespace FlatRealization

variable {M : CarrierModel} (R : FlatRealization M n)

/-- **The unmarked carrier is stationary**, from the unforced law. -/
theorem stat : M.resp R.Gbar = 0 := R.law.unforced

include R in
/-- **Lemma «Configuration space», (ii): every relabelling of the unmarked carrier is a primitive
congruence**, derived: at the unmarked stage every relabelling is an automorphism (`aut_zero`). -/
theorem mem_aut (g : M.G) : g ∈ M.Aut M.n := by
  rw [show M.n = 0 from rfl, M.toCarrier.aut_zero]; trivial

theorem pullAff_aut (B : Matrix (Idx n) (Idx n) ℝ) (c : W n) (hB : B.det ≠ 0) : ∃ g ∈ M.Aut M.n,
    ∀ h, M.relab g (R.emb h) = R.emb (pull (Pt B) B (fun x => h (x + c))) := by
  obtain ⟨g, hg⟩ := R.pullAff B c hB
  exact ⟨g, R.mem_aut g, hg⟩

theorem flow_aut (ζ : (W n) → Fin (Fintype.card (Idx n)) → ℂ) (hζ : ζ ∈ Test (W n) (Fintype.card (Idx n))) (hr : ∀ x i, (ζ x i).im = 0) :
    ∃ g : ℝ → M.G, (∀ t, g t ∈ M.Aut M.n) ∧ M.relab (g 0) = ContinuousLinearMap.id ℝ M.Cfg ∧
      HasDerivAt (fun t => M.relab (g t) R.Gbar) (R.emb (relabOp ζ)) 0 ∧
      ∀ x, ∃ v, HasDerivAt (fun t => M.relab (g t) x) v 0 := by
  obtain ⟨g, h0, hd, hv⟩ := R.flow ζ hζ hr
  exact ⟨g, fun t => R.mem_aut (g t), h0, hd, hv⟩

/-- The Hessian form of the realization on fields. -/
def D (h g : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) : ℝ := R.E' (R.emb h) (R.emb g)

/-- **Linear isometries of `G` are automorphisms fixing `Ḡ`, acting on fields by pullback**
(derived from the affine relabellings and the flatness of `Ḡ`). -/
theorem iso (B : Matrix (Idx n) (Idx n) ℝ) (hB : Bᵀ * R.G * B = R.G) : ∃ g ∈ M.Aut M.n,
    M.relab g R.Gbar = R.Gbar ∧ ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      M.relab g (R.emb h) = R.emb (pull (Pt B) B h) := by
  have hdet : B.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0] at this
    simp at this
    exact (isUnit_iff_ne_zero.mp R.G_unit) this.symm
  obtain ⟨g, hg, hpull⟩ := R.pullAff_aut B 0 hdet
  refine ⟨g, hg, ?_, fun h _ => ?_⟩
  · rw [R.Gbar_flat, hpull]
    simp only [add_zero]
    rw [show (fun x => constField R.G x) = constField R.G from rfl, pull_constField, hB]
  · rw [hpull]; simp only [add_zero]

/-- **Translations of flat coordinates are automorphisms fixing `Ḡ`, acting by shift.** -/
theorem trans (c : W n) : ∃ g ∈ M.Aut M.n, M.relab g R.Gbar = R.Gbar ∧
    ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)), M.relab g (R.emb h) = R.emb (fun x => h (x + c)) := by
  obtain ⟨g, hg, hpull⟩ := R.pullAff_aut 1 c (by simp)
  refine ⟨g, hg, ?_, fun h _ => ?_⟩
  · rw [R.Gbar_flat, hpull, pull_one]; rfl
  · rw [hpull, pull_one]

/-- **The Hessian is invariant under the tensor pullback along every isometry**, from the
naturality of the response (clause (a)) at the fixed carrier. -/
theorem D_iso_invariant (B : Matrix (Idx n) (Idx n) ℝ) (hB : Bᵀ * R.G * B = R.G)
    (h g : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ)
    (hh : h ∈ Test (W n) (Fintype.card (Idx n × Idx n)))
    (hg : g ∈ Test (W n) (Fintype.card (Idx n × Idx n))) :
    R.D (pull (Pt B) B h) (pull (Pt B) B g) = R.D h g := by
  obtain ⟨σ, hσ, hfix, hpull⟩ := R.iso B hB
  unfold D
  rw [← hpull h hh, ← hpull g hg]
  exact M.hessian_natural σ hσ hfix R.E' R.resp_diff _ _

/-- **The Hessian is translation invariant**, from the naturality of the response along the
translations of flat carrier coordinates. -/
theorem D_trans_invariant (c : W n) (h g : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ)
    (hh : h ∈ Test (W n) (Fintype.card (Idx n × Idx n)))
    (hg : g ∈ Test (W n) (Fintype.card (Idx n × Idx n))) :
    R.D (fun x => h (x + c)) (fun x => g (x + c)) = R.D h g := by
  obtain ⟨σ, hσ, hfix, hsh⟩ := R.trans c
  unfold D
  rw [← hsh h hh, ← hsh g hg]
  exact M.hessian_natural σ hσ hfix R.E' R.resp_diff _ _

/-- The sesquilinear extension is translation invariant. -/
theorem cplx_trans_invariant (c : W n) (h g : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ)
    (hh : h ∈ Test (W n) (Fintype.card (Idx n × Idx n)))
    (hg : g ∈ Test (W n) (Fintype.card (Idx n × Idx n))) :
    cplx R.D (fun x => h (x + c)) (fun x => g (x + c)) = cplx R.D h g := by
  unfold cplx
  have eR : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ,
      Rf (fun x => f (x + c)) = fun x => Rf f (x + c) := fun _ => rfl
  have eI : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ,
      If (fun x => f (x + c)) = fun x => If f (x + c) := fun _ => rfl
  rw [eR, eR, eI, eI, R.D_trans_invariant c _ _ (Rf_test hh) (Rf_test hg),
    R.D_trans_invariant c _ _ (If_test hh) (If_test hg), R.D_trans_invariant c _ _ (Rf_test hh)
    (If_test hg), R.D_trans_invariant c _ _ (If_test hh) (Rf_test hg)]

/-- **The Hessian annihilates the relabellings**, from the naturality of the response along the
relabelling flow, the stationarity of the carrier and the reciprocity of the response. -/
theorem D_relab_annihilates (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ)
    (ζ : (W n) → Fin (Fintype.card (Idx n)) → ℂ) (hζ : ζ ∈ Test (W n) _) (hr : ∀ x i, (ζ x i).im = 0) :
    R.D h (relabOp ζ) = 0 := by
  obtain ⟨g, hg, h0, hX, hY⟩ := R.flow_aut ζ hζ hr
  obtain ⟨v, hv⟩ := hY (R.emb h)
  set X := fun t => M.relab (g t) R.Gbar
  set Y := fun t => M.relab (g t) (R.emb h)
  have hRX : HasDerivAt (fun t => M.resp (X t)) (R.E' (R.emb (relabOp ζ))) 0 := by
    have hd : HasFDerivAt M.resp R.E' (X 0) := by
      simp only [X, h0, ContinuousLinearMap.id_apply]; exact R.resp_diff
    exact hd.comp_hasDerivAt 0 hX
  have hF : HasDerivAt (fun t => M.resp (X t) (Y t))
      (R.E' (R.emb (relabOp ζ)) (Y 0) + M.resp (X 0) v) 0 := hRX.clm_apply hv
  have hconst : (fun t => M.resp (X t) (Y t)) = fun _ => M.resp R.Gbar (R.emb h) := by
    funext t; exact M.resp_natural (g t) (hg t) _ _
  rw [hconst] at hF
  have e := hF.unique (hasDerivAt_const 0 _)
  have hX0 : X 0 = R.Gbar := by simp only [X, h0, ContinuousLinearMap.id_apply]
  have hY0 : Y 0 = R.emb h := by simp only [Y, h0, ContinuousLinearMap.id_apply]
  rw [hX0, hY0, R.stat, ContinuousLinearMap.zero_apply, add_zero] at e
  unfold D
  rw [M.reciprocal_response.2.2 R.Gbar R.Gbar_reg R.E' R.resp_diff]
  exact e

theorem Gm_det_ne : (Gm n).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (Gm_mul_self (n := n))
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- **Theorem «Carrier-determined primitive tensor pole», from the model.** For a carrier model
realized flat on a chart, if the Hessian form of the realization has a continuous, polynomially
bounded real symmetric symbol `𝕂` representing the quadratic symbol `symbolQ c`, then `symbolQ c`
is the Fierz–Pauli symbol up to one constant. The relabelling annihilation and the isometry
invariance are derived from the model (clause (a) through the naturality of the response). -/
theorem tensor_pole_model (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n))
    (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (hKs : ∀ k, (K k)ᵀ = K k)
    (hK : HasSymbol (cplx R.D) (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K)) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H :=
  GenMetric.tensor_pole_natural_gen hFFT hU R.G R.G_symm R.G_unit c K hQ hKs (cplx R.D) hK hKc hKb
    (fun h hh ζ hζ => cplx_relab_annihilates R.D
      (fun h' _ ζ' hζ' hr => R.D_relab_annihilates h' ζ' hζ' hr) hh hζ)
    (fun B hB h hh g hg => cplx_pull_invariant R.D (Pt B) (Pt_real B) B
      (fun h' hh' g' hg' => R.D_iso_invariant B hB h' g' hh' hg') hh hg)

end FlatRealization

end QEG.PaperI
