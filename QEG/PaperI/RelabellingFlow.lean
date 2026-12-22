module

public import QEG.PaperI.DiffeoPullback
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Paper I, Lemma «Configuration space, relabelling action and response type», (ii): the flow

For the flow `φ_t` of a vector field `ξ` supported in the region, the derivative of `φ_t^*G` at `t = 0` is
`(ℒ_ξ G)_{μν} = ξ^ρ ∂_ρ G_{μν} + G_{ρν} ∂_μ ξ^ρ + G_{μρ} ∂_ν ξ^ρ` (`lie_deriv`), at each point and, by the calculus
of the configuration space (`SmoothFamilies`), as a curve of configurations (`flow_deriv`). That a
compactly supported smooth field has a smooth global flow is cited (`Cited.CompactFlow`).
-/

@[expose] public section

open Matrix QEG.TT QEG.PaperI.Symbol

namespace QEG.PaperI

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- A smooth relabelling of the chart with smooth inverse. -/
def IsDiffeo (φ ψ : (W n) → (W n)) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
    (∀ x, φ (ψ x) = x) ∧ ∀ x, ψ (φ x) = x

namespace Hann

local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- **The flow of a compactly supported field** (cited: e.g. Lee, *Introduction to Smooth Manifolds*,
2nd ed., Thms. 9.12 and 9.16; the last clause by uniqueness, since the field vanishes there). -/
def Cited.CompactFlow : Prop :=
  ∀ (n : ℕ) (ξ : (W n) → (W n)), ContDiff ℝ ∞' ξ → HasCompactSupport ξ →
    ∃ Φ : ℝ × (W n) → (W n), ContDiff ℝ ∞' Φ ∧ (∀ x, Φ (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s => Φ (s, x)) (ξ (Φ (t, x))) t) ∧
      (∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x))) ∧ ∀ t, ∀ x ∉ tsupport ξ, Φ (t, x) = x

/-- The components of a real vector field, as used by `lieT`. -/
noncomputable def vecComp (ξ : (W n) → (W n)) : (W n) → Fin (Fintype.card (Idx n)) → ℂ :=
  fun x i => ((ξ x (eι.symm i) : ℝ) : ℂ)

theorem jacW_apply (φ : (W n) → (W n)) (x : W n) (a b : Idx n) :
    jacW φ x a b = (fderiv ℝ φ x (EuclideanSpace.single b 1)) a := by
  simp [jacW, LinearMap.toMatrix_apply]

/-- The derivative of one slice of a smooth family. -/
theorem family_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : ℝ × E → E) (hΦ : ContDiff ℝ ∞' Φ)
    (t : ℝ) (x v : E) : fderiv ℝ (fun y => Φ (t, y)) x v = fderiv ℝ Φ (t, x) ((0 : ℝ), v) := by
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ (t, x)) (t, x) := (hΦ.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right t x
  have h3 : HasFDerivAt (fun y => Φ (t, y)) ((fderiv ℝ Φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    h1.comp x h2
  rw [h3.fderiv]; rfl

/-- The mixed partial derivatives of a smooth family. -/
theorem family_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : ℝ × E → E) (hΦ : ContDiff ℝ ∞' Φ)
    (ξ : E → E) (h' : ∀ x, HasDerivAt (fun t => Φ (t, x)) (ξ x) 0) (x v : E) :
    HasDerivAt (fun t => fderiv ℝ (fun y => Φ (t, y)) x v) (fderiv ℝ ξ x v) 0 := by
  have hd1 : ContDiff ℝ ∞' (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  have hD : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) ((0:ℝ), x)) ((0:ℝ), x) :=
    (hd1.differentiable (by simp) _).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ Φ ((0:ℝ), x) := hΦ.contDiffAt.isSymmSndFDerivAt (by simp)
  have hline : ∀ y : E, HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : E)) 0 := fun y =>
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y)
  have hξ : ξ = fun y => fderiv ℝ Φ ((0:ℝ), y) ((1:ℝ), (0:E)) := by
    funext y
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ ((0:ℝ), y)) ((0:ℝ), y) := (hΦ.differentiable (by simp) _).hasFDerivAt
    exact (h' y).unique (h1.comp_hasDerivAt (0:ℝ) (hline y))
  have h2 : HasFDerivAt (fun y : E => ((0:ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right 0 x
  have h3 : HasFDerivAt (fun y => fderiv ℝ Φ ((0:ℝ), y))
      ((fderiv ℝ (fderiv ℝ Φ) ((0:ℝ), x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := hD.comp x h2
  have h4 := h3.clm_apply (hasFDerivAt_const ((1:ℝ), (0 : E)) x)
  have e1 : fderiv ℝ ξ x v = fderiv ℝ (fderiv ℝ Φ) ((0:ℝ), x) ((0:ℝ), v) ((1:ℝ), (0:E)) := by
    rw [hξ, h4.fderiv]; simp
  have h5 : HasDerivAt (fun t : ℝ => fderiv ℝ Φ (t, x))
      (fderiv ℝ (fderiv ℝ Φ) ((0:ℝ), x) ((1:ℝ), (0:E))) 0 := hD.comp_hasDerivAt (0:ℝ) (hline x)
  have h6 := h5.clm_apply (hasDerivAt_const (0:ℝ) ((0:ℝ), v))
  have e : (fun t => fderiv ℝ (fun y => Φ (t, y)) x v) = fun t => fderiv ℝ Φ (t, x) ((0:ℝ), v) :=
    funext fun t => family_slice Φ hΦ t x v
  rw [e, e1, hsymm ((0:ℝ), v) ((1:ℝ), (0:E))]
  simpa using h6

section fam
variable (Φ : ℝ × (W n) → (W n)) (hΦ : ContDiff ℝ ∞' Φ)
include hΦ

theorem jacW_family_deriv (ξ : (W n) → (W n)) (h' : ∀ x, HasDerivAt (fun t => Φ (t, x)) (ξ x) 0) (x : W n)
    (a b : Idx n) : HasDerivAt (fun t => jacW (fun y => Φ (t, y)) x a b) (jacW ξ x a b) 0 := by
  simp only [jacW_apply]
  exact (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt (0:ℝ) (family_mixed Φ hΦ ξ h' x _)

/-- **The derivative at `0` of the pullback along the flow is the Lie derivative** (l. 1694-1698). -/
theorem lie_deriv (h0 : ∀ x, Φ (0, x) = x) (ξ : (W n) → (W n)) (hξ : Differentiable ℝ ξ)
    (h' : ∀ x, HasDerivAt (fun t => Φ (t, x)) (ξ x) 0)
    (G : (W n) → Matrix (Idx n) (Idx n) ℝ) (hG : ∀ a b, ContDiff ℝ ∞' fun y => G y a b) (x : W n) :
    HasDerivAt (fun t => pullT (fun y => Φ (t, y)) (vecF G) x) (lieT (vecComp ξ) (vecF G) x) 0 := by
  rw [hasDerivAt_pi]
  intro p
  obtain ⟨⟨a, b⟩, rfl⟩ := eP.surjective p
  have hJ := fun c d => jacW_family_deriv Φ hΦ ξ h' x c d
  have hJ0 : ∀ c d, jacW (fun y => Φ (0, y)) x c d = (1 : Matrix (Idx n) (Idx n) ℝ) c d := by
    intro c d; rw [show (fun y => Φ (0, y)) = fun y => y from funext h0, jacW_id]
  have hid : ∀ c d, jacW (fun y : W n => y) x c d = (1 : Matrix (Idx n) (Idx n) ℝ) c d := by
    intro c d; rw [jacW_id]
  have hGd : ∀ c d, HasDerivAt (fun t => G (Φ (t, x)) c d) (fderiv ℝ (fun y => G y c d) x (ξ x)) 0 := by
    intro c d
    have h1 : HasFDerivAt (fun y => G y c d) (fderiv ℝ (fun y => G y c d) x) (Φ (0, x)) := by
      rw [h0]; exact ((hG c d).differentiable (by simp) x).hasFDerivAt
    exact h1.comp_hasDerivAt (0:ℝ) (h' x)
  have key : HasDerivAt (fun t => ∑ d, (∑ c, jacW (fun y => Φ (t, y)) x c a * G (Φ (t, x)) c d) *
      jacW (fun y => Φ (t, y)) x d b)
      (∑ d, ((∑ c, (jacW ξ x c a * G x c d + (1 : Matrix (Idx n) (Idx n) ℝ) c a *
        fderiv ℝ (fun y => G y c d) x (ξ x))) * (1 : Matrix (Idx n) (Idx n) ℝ) d b +
        (∑ c, (1 : Matrix (Idx n) (Idx n) ℝ) c a * G x c d) * jacW ξ x d b)) 0 := by
    refine HasDerivAt.fun_sum fun d _ => ?_
    have h1 : HasDerivAt (fun t => ∑ c, jacW (fun y => Φ (t, y)) x c a * G (Φ (t, x)) c d)
        (∑ c, (jacW ξ x c a * G x c d + (1 : Matrix (Idx n) (Idx n) ℝ) c a *
          fderiv ℝ (fun y => G y c d) x (ξ x))) 0 := by
      refine HasDerivAt.fun_sum fun c _ => ?_
      have := (hJ c a).mul (hGd c d)
      simp only [h0, hid] at this
      exact this
    have := h1.mul (hJ d b)
    simp only [h0, hid] at this
    exact this
  have hc := key.ofReal_comp
  have e : (fun t => pullT (fun y => Φ (t, y)) (vecF G) x (eP (a, b))) = fun t =>
      ((∑ d, (∑ c, jacW (fun y => Φ (t, y)) x c a * G (Φ (t, x)) c d) *
        jacW (fun y => Φ (t, y)) x d b : ℝ) : ℂ) := by
    funext t
    rw [pullT_vecF]
    simp [vecF, Matrix.mul_apply]
  rw [e]
  convert hc using 1
  have hpX : ∀ c i, pd (vecComp ξ) c x (eι i) = ((jacW ξ x i c : ℝ) : ℂ) := by
    intro c i
    have h1 : HasFDerivAt (vecComp ξ) (ContinuousLinearMap.pi fun j =>
        Complex.ofRealCLM.comp ((EuclideanSpace.proj (𝕜 := ℝ) (eι.symm j)).comp (fderiv ℝ ξ x))) x := by
      rw [hasFDerivAt_pi]
      intro j
      exact Complex.ofRealCLM.hasFDerivAt.comp x
        ((EuclideanSpace.proj (𝕜 := ℝ) (eι.symm j)).hasFDerivAt.comp x (hξ x).hasFDerivAt)
    rw [pd, h1.fderiv, jacW_apply]; simp
  have hpG : ∀ c, pd (vecF G) c x (eP (a, b)) =
      ((fderiv ℝ (fun y => G y a b) x (EuclideanSpace.single c 1) : ℝ) : ℂ) := by
    intro c
    have h1 : HasFDerivAt (vecF G) (ContinuousLinearMap.pi fun j =>
        Complex.ofRealCLM.comp (fderiv ℝ (fun y => G y (eP.symm j).1 (eP.symm j).2) x)) x := by
      rw [hasFDerivAt_pi]
      intro j
      exact Complex.ofRealCLM.hasFDerivAt.comp x ((hG _ _).differentiable (by simp) x).hasFDerivAt
    rw [pd, h1.fderiv]; simp
  have hξs : ξ x = ∑ c, (ξ x c) • EuclideanSpace.single c (1:ℝ) := by
    ext i
    have : (∑ c, (ξ x c) • EuclideanSpace.single c (1:ℝ) : W n) i = ∑ c, ((ξ x c) • EuclideanSpace.single c (1:ℝ) : W n) i := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [this, Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply, eq_comm]
  have hdir : fderiv ℝ (fun y => G y a b) x (ξ x) =
      ∑ c, ξ x c * fderiv ℝ (fun y => G y a b) x (EuclideanSpace.single c 1) := by
    conv_lhs => rw [hξs]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hR : (∑ d, ((∑ c, (jacW ξ x c a * G x c d + (1 : Matrix (Idx n) (Idx n) ℝ) c a *
        fderiv ℝ (fun y => G y c d) x (ξ x))) * (1 : Matrix (Idx n) (Idx n) ℝ) d b +
        (∑ c, (1 : Matrix (Idx n) (Idx n) ℝ) c a * G x c d) * jacW ξ x d b)) =
      ∑ c, ξ x c * fderiv ℝ (fun y => G y a b) x (EuclideanSpace.single c 1) +
        ∑ c, G x c b * jacW ξ x c a + ∑ c, G x a c * jacW ξ x c b := by
    rw [← hdir]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_comm (∑ c, jacW ξ x c a * G x c b)]
    simp only [mul_comm]
  rw [hR]
  simp only [lieT, hpX, hpG, vecF, Equiv.symm_apply_apply, vecComp]
  push_cast
  rfl

/-- The pulled-back family is jointly smooth. -/
theorem pull_smooth (G : (W n) → Matrix (Idx n) (Idx n) ℝ) (hG : ∀ a b, ContDiff ℝ ∞' fun y => G y a b) :
    ContDiff ℝ ∞' fun q : ℝ × (W n) => pullT (fun y => Φ (q.1, y)) (vecF G) q.2 := by
  have hJ : ∀ a b, ContDiff ℝ ∞' fun q : ℝ × (W n) => jacW (fun y => Φ (q.1, y)) q.2 a b := by
    intro a b
    have e : (fun q : ℝ × (W n) => jacW (fun y => Φ (q.1, y)) q.2 a b) =
        fun q => (fderiv ℝ Φ q (0, EuclideanSpace.single b 1)) a := by
      funext q; rw [jacW_apply, family_slice Φ hΦ]
    rw [e]
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp
      ((hΦ.fderiv_right (m := ∞') (by simp)).clm_apply contDiff_const)
  rw [contDiff_pi]
  intro p
  have e : (fun q : ℝ × (W n) => pullT (fun y => Φ (q.1, y)) (vecF G) q.2 p) = fun q =>
      ((∑ d, (∑ c, jacW (fun y => Φ (q.1, y)) q.2 c (eP.symm p).1 * G (Φ q) c d) *
        jacW (fun y => Φ (q.1, y)) q.2 d (eP.symm p).2 : ℝ) : ℂ) := by
    funext q
    have := congrFun (congrFun (pullT_vecF (fun y => Φ (q.1, y)) G) q.2) p
    rw [this]; simp [vecF, Matrix.mul_apply]
  rw [e]
  have hs : ContDiff ℝ ∞' fun q : ℝ × (W n) => ∑ d, (∑ c, jacW (fun y => Φ (q.1, y)) q.2 c (eP.symm p).1 *
      G (Φ q) c d) * jacW (fun y => Φ (q.1, y)) q.2 d (eP.symm p).2 := by
    refine ContDiff.sum fun d _ => ContDiff.mul ?_ (hJ _ _)
    exact ContDiff.sum fun c _ => (hJ _ _).mul ((hG c d).comp hΦ)
  exact Complex.ofRealCLM.contDiff.comp hs

/-- Off the region where the flow moves points, the pullback changes nothing. -/
theorem pull_off (K : Set (W n)) (hK : IsClosed K) (hoff : ∀ t, ∀ x ∉ K, Φ (t, x) = x)
    (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) (t : ℝ) (x : W n) (hx : x ∉ K) :
    pullT (fun y => Φ (t, y)) h x = h x := by
  have he : (fun y => Φ (t, y)) =ᶠ[nhds x] fun y => y :=
    Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy => hoff t y hy
  have hj : jacW (fun y => Φ (t, y)) x = 1 := by
    rw [← jacW_id x]; unfold jacW; rw [he.fderiv_eq]
  simp only [pullD, hj, Pt_one', Matrix.one_mulVec, hoff t x hx]
end fam

/-- **The calculus of the configuration space** (Lemma «Configuration space», (i)): a smooth family of
sections, fixed off a compact set, is a differentiable curve of configurations, and its derivative is the
section of the pointwise derivatives. It mentions neither relabellings nor the Lie derivative. -/
def SmoothFamilies {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (emb : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →ₗ[ℝ] C) : Prop :=
  ∀ (H : ℝ → (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) (h' : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ)
    (K : Set (W n)), IsCompact K → ContDiff ℝ ∞' (fun q : ℝ × (W n) => H q.1 q.2) →
    (∀ t, ∀ x ∉ K, H t x = H 0 x) → (∀ x, HasDerivAt (fun t => H t x) (h' x) 0) →
    HasDerivAt (fun t => emb (H t)) (emb h') 0

/-- **The first-order action of the flow on a section is its Lie derivative.** -/
theorem flow_deriv {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (emb : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →ₗ[ℝ] C) (hemb : SmoothFamilies emb)
    (Φ : ℝ × (W n) → (W n)) (hΦ : ContDiff ℝ ∞' Φ) (h0 : ∀ x, Φ (0, x) = x)
    (ξ : (W n) → (W n)) (hξ : Differentiable ℝ ξ) (h' : ∀ x, HasDerivAt (fun t => Φ (t, x)) (ξ x) 0)
    (K : Set (W n)) (hK : IsCompact K) (hoff : ∀ t, ∀ x ∉ K, Φ (t, x) = x)
    (G : (W n) → Matrix (Idx n) (Idx n) ℝ) (hG : ∀ a b, ContDiff ℝ ∞' fun y => G y a b) :
    HasDerivAt (fun t => emb (pullT (fun y => Φ (t, y)) (vecF G))) (emb (lieT (vecComp ξ) (vecF G))) 0 :=
  hemb _ _ K hK (pull_smooth Φ hΦ G hG)
    (fun t x hx => by rw [pull_off Φ hΦ K hK.isClosed hoff _ t x hx, pull_off Φ hΦ K hK.isClosed hoff _ 0 x hx])
    (lie_deriv Φ hΦ h0 ξ hξ h' G hG)

/-- Each time of a flow is a relabelling of the chart. -/
theorem flow_isDiffeo (Φ : ℝ × (W n) → (W n)) (hΦ : ContDiff ℝ ∞' Φ) (h0 : ∀ x, Φ (0, x) = x)
    (hadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x))) (t : ℝ) :
    IsDiffeo (fun y => Φ (t, y)) (fun y => Φ (-t, y)) :=
  ⟨hΦ.comp (contDiff_const.prodMk contDiff_id), hΦ.comp (contDiff_const.prodMk contDiff_id),
    fun x => by show Φ (t, Φ (-t, x)) = x; rw [← hadd, add_neg_cancel, h0],
    fun x => by show Φ (-t, Φ (t, x)) = x; rw [← hadd, neg_add_cancel, h0]⟩
/-- **The compactly supported variations are stable under relabellings.** -/
theorem test_pullT {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) {t : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ}
    (ht : t ∈ Test (W n) (Fintype.card (Idx n × Idx n))) : pullT φ t ∈ Test (W n) (Fintype.card (Idx n × Idx n)) := by
  obtain ⟨hφ, hψ, -, h2⟩ := hd
  refine ⟨?_, HasCompactSupport.intro ((ht.2 : IsCompact (tsupport t)).image hψ.continuous) fun x hx => ?_⟩
  · have hJ : ∀ a b, ContDiff ℝ ∞' fun q : W n => jacW φ q a b := by
      intro a b
      simp only [jacW_apply]
      exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp ((hφ.fderiv_right (m := ∞') (by simp)).clm_apply contDiff_const)
    rw [contDiff_pi]
    intro i
    simp only [pullD, Matrix.mulVec, dotProduct, Pt, tmat]
    refine ContDiff.sum fun j _ => ContDiff.mul ?_ (contDiff_pi.1 (ht.1.comp hφ) j)
    exact Complex.ofRealCLM.contDiff.comp ((hJ _ _).mul (hJ _ _))
  · have h0 : t (φ x) = 0 := image_eq_zero_of_notMem_tsupport fun hk => hx ⟨φ x, hk, h2 x⟩
    simp only [pullD, h0, Matrix.mulVec_zero]

/-- The calculus of the configuration space, read in another chart. -/
theorem smoothFamilies_chart {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (emb : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →ₗ[ℝ] C) (hemb : SmoothFamilies emb)
    {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) : SmoothFamilies (emb ∘ₗ pullTL φ) := by
  obtain ⟨hφ, hψ, h1, h2⟩ := hd
  intro H h' K hK hH hoff hder
  refine hemb (fun t => pullT φ (H t)) (pullT φ h') (ψ '' K) (hK.image hψ.continuous) ?_ ?_ ?_
  · have hJ : ∀ a b, ContDiff ℝ ∞' fun q : ℝ × (W n) => jacW φ q.2 a b := by
      intro a b
      simp only [jacW_apply]
      exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp
        (((hφ.fderiv_right (m := ∞') (by simp)).comp contDiff_snd).clm_apply contDiff_const)
    have hq : ContDiff ℝ ∞' fun q : ℝ × (W n) => H q.1 (φ q.2) :=
      hH.comp (contDiff_fst.prodMk (hφ.comp contDiff_snd))
    rw [contDiff_pi]
    intro i
    simp only [pullD, Matrix.mulVec, dotProduct, Pt, tmat]
    refine ContDiff.sum fun j _ => ContDiff.mul ?_ (contDiff_pi.1 hq j)
    exact Complex.ofRealCLM.contDiff.comp ((hJ _ _).mul (hJ _ _))
  · intro t x hx
    have : φ x ∉ K := fun hk => hx ⟨φ x, hk, h2 x⟩
    simp only [pullD, hoff t _ this]
  · intro x
    exact ((((Matrix.mulVecLin (Pt (jacW φ x))).restrictScalars ℝ).toContinuousLinearMap).hasFDerivAt).comp_hasDerivAt
      (0:ℝ) (hder (φ x))


end Hann

end QEG.PaperI
