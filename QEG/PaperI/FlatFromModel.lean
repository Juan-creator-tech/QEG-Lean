module

public import QEG.PaperI.SectionRealization
public import QEG.PaperI.FlatChart
public import QEG.PaperI.Geometry
public import QEG.PaperI.SignFrame

/-!
# Paper I, Corollary «The unmarked stationary carrier is flat», on the realization

`UnmarkedSection` is the realization on sections of the **unmarked** stationary carrier: by the
definition of markedness, a relabelling that carries a point to any other point, or a frame at a
point to any other frame of the same comparison, preserves all data of `Ḡ` (`unmarked_points`,
`unmarked_frames`); and the state selected by the record, which carries no scale (clause (f)), is
primitively congruent to its dilations (`selected`).

From these readings and the naturality of curvature (cited), the curvature of `Ḡ` is isotropic,
its scalar is carried by the relabellings, and its dilations are congruent to it; hence its Riemann
tensor vanishes (`Connection.stationary_flat_field'`). A flat metric on the chart whose isometries
act transitively on points and frames has a global flat chart (cited: Killing–Hopf), so the
realization on sections yields the flat realization (`toFlatRealization`), with `Ḡ = const` a
theorem.
-/

@[expose] public section

open Matrix QEG.TT QEG.Connection

namespace QEG.PaperI

open Hann

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-! ## Cited facts of differential geometry -/

/-- A smooth isometry with smooth inverse between two metric fields of `ℝ^ι`. -/
def IsoMap {ι : Type} [Fintype ι] [DecidableEq ι] (G₁ G₂ : (ι → ℝ) → Matrix ι ι ℝ)
    (φ : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
    (∃ ψ : (ι → ℝ) → (ι → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ y, φ (ψ y) = y) ∧
      ∀ y, ψ (φ y) = y) ∧
    ∀ y, (jac φ y)ᵀ * G₂ (φ y) * jac φ y = G₁ y

/-- A smooth nondegenerate symmetric metric field. -/
def MetricField {ι : Type} [Fintype ι] [DecidableEq ι] (G : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  (∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => G y a b) ∧ (∀ y, (G y)ᵀ = G y) ∧
    ∀ y, (G y).det ≠ 0

/-- **Naturality of curvature** (cited: the Riemann tensor and the scalar curvature are natural
under diffeomorphisms; e.g. Lee, *Introduction to Riemannian Manifolds*, Prop. 7.6, for any
signature). The lowered Riemann tensor pulls back as a tensor, and the scalar curvature as a
function. -/
def Cited.CurvatureNatural : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G₁ G₂ : (ι → ℝ) → Matrix ι ι ℝ)
    (φ : (ι → ℝ) → (ι → ℝ)), MetricField G₁ → MetricField G₂ → IsoMap G₁ G₂ φ → ∀ x,
      ((fun a b c d => ∑ α, G₁ x a α * riemann G₁ x α b c d) =
        act4 (jac φ x) (fun a b c d => ∑ α, G₂ (φ x) a α * riemann G₂ (φ x) α b c d)) ∧
      scalar G₂ (φ x) = scalar G₁ x

/-- **Global flat coordinates** (cited: a semi-Riemannian manifold whose isometries act
transitively on points and on orthonormal frames is geodesically complete, and a complete flat
simply connected one is isometric to a flat model space: Killing–Hopf in the semi-Riemannian form,
Wolf, *Spaces of Constant Curvature*, Thm. 2.4.9; O'Neill, *Semi-Riemannian Geometry*, Ch. 8).
On `ℝ^ι`, a flat frame-homogeneous metric field is constant in a global chart. -/
def Cited.GlobalFlatCoordinates : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : (ι → ℝ) → Matrix ι ι ℝ), MetricField G →
    (∀ x, riemann G x = 0) →
    (∀ x y, ∃ φ, IsoMap G G φ ∧ φ x = y) →
    (∀ x A, Aᵀ * G x * A = G x → ∃ φ, IsoMap G G φ ∧ φ x = x ∧ jac φ x = A) →
    ∃ κ κinv : (ι → ℝ) → (ι → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) κ ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) κinv ∧ (∀ y, κ (κinv y) = y) ∧ (∀ y, κinv (κ y) = y) ∧
      ∃ G₀ : Matrix ι ι ℝ, ∀ y, (jac κ y)ᵀ * G (κ y) * jac κ y = G₀

/-! ## Transfer between the chart `W n` and `Idx n → ℝ` -/

/-- The coordinates of the chart. -/
noncomputable abbrev eW (n : ℕ) : (W n) ≃L[ℝ] (Idx n → ℝ) := EuclideanSpace.equiv (Idx n) ℝ

noncomputable def toPi (Gf : (W n) → Matrix (Idx n) (Idx n) ℝ) : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ :=
  fun y => Gf ((eW n).symm y)

noncomputable def mapPi (φ : (W n) → (W n)) : (Idx n → ℝ) → (Idx n → ℝ) :=
  fun y => eW n (φ ((eW n).symm y))

noncomputable def mapW (φ : (Idx n → ℝ) → (Idx n → ℝ)) : (W n) → (W n) :=
  fun x => (eW n).symm (φ (eW n x))

theorem jac_mapPi {φ : (W n) → (W n)} {y : Idx n → ℝ} (hφ : DifferentiableAt ℝ φ ((eW n).symm y)) :
    jac (mapPi φ) y = jacW φ ((eW n).symm y) := by
  have h : HasFDerivAt (mapPi φ) (((eW n) : (W n) →L[ℝ] (Idx n → ℝ)).comp
      ((fderiv ℝ φ ((eW n).symm y)).comp ((eW n).symm : (Idx n → ℝ) →L[ℝ] (W n)))) y :=
    (eW n).hasFDerivAt.comp y (hφ.hasFDerivAt.comp y (eW n).symm.hasFDerivAt)
  ext i j
  rw [jac, h.fderiv, jacW, LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply]
  simp

theorem jacW_mapW {φ : (Idx n → ℝ) → (Idx n → ℝ)} {x : W n} (hφ : DifferentiableAt ℝ φ (eW n x)) :
    jacW (mapW φ) x = jac φ (eW n x) := by
  have h : HasFDerivAt (mapW φ) (((eW n).symm : (Idx n → ℝ) →L[ℝ] (W n)).comp
      ((fderiv ℝ φ (eW n x)).comp ((eW n) : (W n) →L[ℝ] (Idx n → ℝ)))) x :=
    (eW n).symm.hasFDerivAt.comp x (hφ.hasFDerivAt.comp x (eW n).hasFDerivAt)
  ext i j
  rw [jacW, h.fderiv, jac, LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply]
  simp
  congr 2

theorem vecF_inj {H H' : (W n) → Matrix (Idx n) (Idx n) ℝ} (h : vecF H = vecF H') : H = H' := by
  funext x; ext a b
  have := congrFun (congrFun h x) (eP (a, b))
  simpa [vecF] using this

theorem jacW_det_ne {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) (x : W n) : (jacW φ x).det ≠ 0 := by
  obtain ⟨hφ, hψ, -, hψφ⟩ := hd
  have h := jacW_comp (hψ.differentiable (by simp) (φ x)) (hφ.differentiable (by simp) x)
  have hid : ψ ∘ φ = fun y => y := funext hψφ
  rw [hid, jacW_id] at h
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
  exact one_ne_zero this

theorem jac_det_ne {φ ψ : (Idx n → ℝ) → (Idx n → ℝ)} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (hψφ : ∀ y, ψ (φ y) = y) (y : Idx n → ℝ) : (jac φ y).det ≠ 0 := by
  have h : jac (ψ ∘ φ) y = jac ψ (φ y) * jac φ y := by
    unfold jac; rw [fderiv_comp y (hψ (φ y)) (hφ y), ← LinearMap.toMatrix'_comp]; rfl
  have hid : ψ ∘ φ = id := funext hψφ
  rw [hid, jac, fderiv_id] at h
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, mul_zero] at this
  simp at this

/-- A diffeomorphism of the chart preserving a section is an isometry of its coordinate form. -/
theorem isoMap_of_pullT {Gf : (W n) → Matrix (Idx n) (Idx n) ℝ} {c : ℝ} {φ ψ : (W n) → (W n)}
    (hd : IsDiffeo φ ψ) (hp : pullT φ (vecF Gf) = vecF (c • Gf)) :
    IsoMap (fun y => c • toPi Gf y) (toPi Gf) (mapPi φ) := by
  obtain ⟨hφ, hψ, hφψ, hψφ⟩ := hd
  have hpt := vecF_inj ((pullT_vecF φ Gf).symm.trans hp)
  refine ⟨(eW n).contDiff.comp (hφ.comp (eW n).symm.contDiff),
    ⟨mapPi ψ, (eW n).contDiff.comp (hψ.comp (eW n).symm.contDiff), fun y => ?_, fun y => ?_⟩,
    fun y => ?_⟩
  · simp only [mapPi, ContinuousLinearEquiv.symm_apply_apply, hφψ, ContinuousLinearEquiv.apply_symm_apply]
  · simp only [mapPi, ContinuousLinearEquiv.symm_apply_apply, hψφ, ContinuousLinearEquiv.apply_symm_apply]
  · rw [jac_mapPi (hφ.differentiable (by simp) _)]
    have := congrFun hpt ((eW n).symm y)
    simp only [toPi, mapPi, ContinuousLinearEquiv.symm_apply_apply] at this ⊢
    rw [this]; rfl

/-! ## The unmarked realization on sections -/

/-- A frame of the chart: a point and an invertible frame there. -/
abbrev Frame (n : ℕ) : Type := {p : (W n) × Matrix (Idx n) (Idx n) ℝ // p.2.det ≠ 0}

/-- Two frames are presentations of one another: a relabelling that preserves the state carries
one to the other. -/
def FrameCongr (G : (W n) → Matrix (Idx n) (Idx n) ℝ) (p q : Frame n) : Prop :=
  ∃ φ ψ, IsDiffeo φ ψ ∧ pullT φ (vecF G) = vecF G ∧
    φ p.1.1 = q.1.1 ∧ jacW φ p.1.1 * p.1.2 = q.1.2

open Classical in
/-- The kind of the frames of a state, read by the quantity «congruent to the frame `r`». Before any
change points and directions carry no label (Prop. «Consequences», (a)): two frames with the same
comparison values record the same distinctions. -/
noncomputable def frameKind (G : (W n) → Matrix (Idx n) (Idx n) ℝ) (r : Frame n) : Kind where
  P := Frame n
  val p := if FrameCongr G r p then 1 else 0
  same p q := p.1.2ᵀ * G p.1.1 * p.1.2 = q.1.2ᵀ * G q.1.1 * q.1.2
  scaled _ _ _ := False

open Classical in
/-- The states `σ_λ Ḡ = λ² Ḡ`, `λ > 0`, read by «isometric to `σ_μ Ḡ`». They differ only in the comparison
length. -/
noncomputable def isometricNumber (G : (W n) → Matrix (Idx n) (Idx n) ℝ) (μ lam : {s : ℝ // 0 < s}) : ℝ :=
  if ∃ φ ψ, IsDiffeo φ ψ ∧ pullT φ (vecF (μ.1 ^ 2 • G)) = vecF (lam.1 ^ 2 • G) then 1 else 0

/-- **The realization of the unmarked stationary carrier on sections.** The postulate is assumed also for
the frames of the state, in two readings:

* `single_frames`: frames with the same comparison values are not distinguished (clause (a)); this is
  the homogeneity and isotropy of the unmarked state in the paper's definition of markedness;
* `single_scale`: a common dilation, which carries `σ_λ Ḡ` to `σ_{tλ} Ḡ`, changes nothing recorded
  (clause (f)): «realizing one of them requires a datum that fixes that length, a dimensional ruler that
  the principle does not supply».

They are the postulate for quantities of the state, besides `CarrierModel.single`. -/
structure UnmarkedSection (M : CarrierModel) (n : ℕ) extends SectionRealization M n where
  single_frames : (ratioWorld M.Bearer (frameKind Gf)).SingleSubstrate
  single_scale : (numberWorld M.Bearer (fun t (lam μ : {s : ℝ // 0 < s}) => μ.1 = t * lam.1)
    (isometricNumber Gf)).SingleSubstrate

/-- **A global flat chart in a sign frame.** Composing a global flat chart with a linear sign frame of its constant
comparison (Sylvester, `Block.exists_sign_frame`) gives a global flat chart in which the comparison is `diag σ`,
`σ = ±1`: the flat coordinates adapted to the comparison. -/
@[irreducible] noncomputable def GlobalFlatChart.diag {Gf : (W n) → Matrix (Idx n) (Idx n) ℝ} (C : GlobalFlatChart Gf) :
    GlobalFlatChart Gf :=
  let F := Classical.choose (Block.exists_sign_frame C.G₀ C.G₀_symm C.G₀_unit.ne_zero)
  let hF := Classical.choose_spec (Block.exists_sign_frame C.G₀ C.G₀_symm C.G₀_unit.ne_zero)
  let Finv := Classical.choose hF
  let hFi := Classical.choose_spec hF
  let σ := Classical.choose hFi
  let hσ := Classical.choose_spec hFi
  { φ := fun x => lin Finv (C.φ x)
    ψ := fun x => C.ψ (lin F x)
    diffeo := by
      have hFF : F * Finv = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hσ.1
      refine ⟨(lin Finv).toContinuousLinearMap.contDiff.comp C.diffeo.1,
        C.diffeo.2.1.comp (lin F).toContinuousLinearMap.contDiff, fun x => ?_, fun x => ?_⟩
      · show lin Finv (C.φ (C.ψ (lin F x))) = x
        rw [C.diffeo.2.2.1, lin_comp, hσ.1, lin_one]
      · show C.ψ (lin F (lin Finv (C.φ x))) = x
        rw [lin_comp, hFF, lin_one, C.diffeo.2.2.2]
    G₀ := Matrix.diagonal σ
    G₀_symm := Matrix.diagonal_transpose σ
    G₀_unit := by
      rw [Matrix.det_diagonal]
      refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      have h := hσ.2.1 i
      change Classical.choose hFi i ≠ 0
      rcases h with h | h <;> rw [h] <;> norm_num
    flat := by
      have h1 : (fun x => C.ψ (lin F x)) = C.ψ ∘ fun x => lin F x := rfl
      have hlin : Differentiable ℝ (fun x : W n => lin F x) := (lin F).toContinuousLinearMap.differentiable
      rw [h1, pullT_comp (C.diffeo.2.1.differentiable (by simp)) hlin, C.flat,
        constField_eq_vecF, pullT_vecF, constField_eq_vecF]
      congr 1; funext x
      rw [jacW_lin, hσ.2.2] }

theorem GlobalFlatChart.diag_G₀ {Gf : (W n) → Matrix (Idx n) (Idx n) ℝ} (C : GlobalFlatChart Gf) :
    ∃ σ : Idx n → ℝ, (∀ μ, σ μ = 1 ∨ σ μ = -1) ∧ C.diag.G₀ = Matrix.diagonal σ := by
  unfold GlobalFlatChart.diag
  exact ⟨_, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Block.exists_sign_frame C.G₀ C.G₀_symm C.G₀_unit.ne_zero)))).2.1, rfl⟩


namespace UnmarkedSection

variable {M : CarrierModel} (S : UnmarkedSection M n)

theorem frameCongr_refl (G : (W n) → Matrix (Idx n) (Idx n) ℝ) (p : Frame n) : FrameCongr G p p := by
  refine ⟨fun x => x, fun x => x, ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, ?_, rfl, ?_⟩
  · rw [pullT_vecF]; congr 1; funext x; rw [jacW_id]; simp
  · rw [jacW_id, one_mul]

/-- **Frames with the same comparison values are congruent**, from the postulate. -/
theorem congr_of_same (p q : Frame n)
    (h : p.1.2ᵀ * S.Gf p.1.1 * p.1.2 = q.1.2ᵀ * S.Gf q.1.1 * q.1.2) : FrameCongr S.Gf p q := by
  classical
  have h1 := val_same S.single_frames p (a := (p : Frame n)) (b := (q : Frame n)) h
  by_contra hne
  simp only [frameKind, if_neg hne, if_pos (frameCongr_refl S.Gf p)] at h1
  exact zero_ne_one h1

/-- **No frame is distinguished from another of equal comparison**, from the postulate. -/
theorem unmarked_frames (x : W n) (A : Matrix (Idx n) (Idx n) ℝ) (hA : Aᵀ * S.Gf x * A = S.Gf x) :
    ∃ φ ψ, IsDiffeo φ ψ ∧ φ x = x ∧ jacW φ x = A ∧ pullT φ (vecF S.Gf) = vecF S.Gf := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have := congrArg det hA
    rw [det_mul, h0, mul_zero] at this
    exact S.Gf_det x this.symm
  obtain ⟨φ, ψ, hd, hp, hx, hj⟩ := S.congr_of_same ⟨(x, 1), by simp⟩ ⟨(x, A), hdet⟩
    (by simpa using hA.symm)
  simp only [mul_one] at hx hj
  exact ⟨φ, ψ, hd, hx, hj, hp⟩

/-- All the values of the state are congruent (Sylvester, on the connected chart). -/
theorem values_congr (hI : Cited.InertiaOpen) (x y : W n) :
    ∃ A : Matrix (Idx n) (Idx n) ℝ, A.det ≠ 0 ∧ S.Gf x = Aᵀ * S.Gf y * A := by
  let e := Fintype.equivFin (Idx n)
  obtain ⟨A, hA, h⟩ := signature_constant hI (fun z => reindex e e (S.Gf z))
    (continuous_matrix fun i j => (S.Gf_smooth _ _).continuous)
    (fun z => by rw [transpose_reindex, S.Gf_symm]) (fun z => by rw [det_reindex_self]; exact S.Gf_det z)
    y x
  refine ⟨reindex e.symm e.symm A, by rwa [det_reindex_self], ?_⟩
  have h2 := congrArg (reindex e.symm e.symm) h
  have h3 : reindex e.symm e.symm (reindex e e (S.Gf x)) = S.Gf x := by ext; simp
  rw [h3] at h2
  rw [h2]
  simp only [reindex_apply, Equiv.symm_symm, ← transpose_submatrix]
  rw [← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e, submatrix_submatrix]
  simp

/-- **No point is distinguished from another**, from the postulate. -/
theorem unmarked_points (hI : Cited.InertiaOpen) (x y : W n) :
    ∃ φ ψ, IsDiffeo φ ψ ∧ φ x = y ∧ pullT φ (vecF S.Gf) = vecF S.Gf := by
  obtain ⟨A, hA, h⟩ := S.values_congr hI x y
  obtain ⟨φ, ψ, hd, hp, hx, hj⟩ := S.congr_of_same ⟨(x, 1), by simp⟩ ⟨(y, A), hA⟩
    (by simpa using h)
  simp only [mul_one] at hx hj
  exact ⟨φ, ψ, hd, hx, hp⟩

theorem metricField : MetricField (toPi S.Gf) :=
  ⟨fun a b => (S.Gf_smooth a b).comp (eW n).symm.contDiff, fun y => S.Gf_symm _,
    fun y => S.Gf_det _⟩

theorem one_smul_toPi : (fun y => (1 : ℝ) • toPi S.Gf y) = toPi S.Gf := by
  funext y; rw [one_smul]

theorem isoMap_self {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) (hp : pullT φ (vecF S.Gf) = vecF S.Gf) :
    IsoMap (toPi S.Gf) (toPi S.Gf) (mapPi φ) := by
  have := isoMap_of_pullT (c := 1) hd (by rw [one_smul]; exact hp)
  rwa [one_smul_toPi] at this

/-- **No dimensional ruler selects one of the states `c Ḡ`**: they are isometric to `Ḡ`, from the
postulate. -/
theorem selected (c : ℝ) (hc : 0 < c) :
    ∃ φ ψ, IsDiffeo φ ψ ∧ pullT φ (vecF S.Gf) = vecF (c • S.Gf) := by
  classical
  have h := number_dilated S.single_scale ⟨1, one_pos⟩ (s := √c) (Real.sqrt_pos.mpr hc)
    (a := (⟨1, one_pos⟩ : {s : ℝ // 0 < s})) (b := ⟨√c, Real.sqrt_pos.mpr hc⟩) (by simp)
  have h1 : ∃ φ ψ, IsDiffeo φ ψ ∧ pullT φ (vecF ((1 : ℝ) ^ 2 • S.Gf)) = vecF ((1 : ℝ) ^ 2 • S.Gf) := by
    refine ⟨fun x => x, fun x => x, ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    rw [pullT_vecF]; congr 1; funext x; rw [jacW_id]; simp
  by_contra hno
  have h2 : ¬ ∃ φ ψ, IsDiffeo φ ψ ∧ pullT φ (vecF ((1 : ℝ) ^ 2 • S.Gf)) = vecF ((√c) ^ 2 • S.Gf) := by
    rwa [Real.sq_sqrt hc.le, one_pow, one_smul]
  simp only [isometricNumber, if_pos h1, if_neg h2] at h
  exact one_ne_zero h

/-- **The unmarked stationary carrier is flat** (Corollary). The curvature is invariant under the isometries
of each point and its scalar is constant, so it has constant sectional curvature; `σ_λ Ḡ` has scalar
curvature `λ⁻² R̄` and is isometric to `Ḡ` (`selected`); hence `R̄ = 0`. -/
theorem riemann_zero (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural) (x : Idx n → ℝ) : riemann (toPi S.Gf) x = 0 := by
  have hM := S.metricField
  refine stationary_flat_field' (toPi S.Gf)
    (fun a b => (hM.1 a b).of_le (by norm_cast)) hM.2.1 hM.2.2 ?_
    (fun G₁ G₂ φ => MetricField G₁ ∧ MetricField G₂ ∧ IsoMap G₁ G₂ φ)
    (fun G₁ G₂ φ h y => (hCN _ G₁ G₂ φ h.1 h.2.1 h.2.2 y).2) ?_ ?_ (by simp [Idx]) x
  · -- isotropy of the curvature
    intro y A hA
    obtain ⟨φ, ψ, hd, hfix, hjac, hp⟩ := S.unmarked_frames ((eW n).symm y) A (by simpa [toPi] using hA)
    have hiso := S.isoMap_self hd hp
    have hfix' : mapPi φ y = y := by simp only [mapPi, hfix, ContinuousLinearEquiv.apply_symm_apply]
    have hj : jac (mapPi φ) y = A := by
      rw [jac_mapPi (hd.1.differentiable (by simp) _), hjac]
    have := (hCN _ _ _ _ hM hM hiso y).1
    rw [hfix', hj] at this
    intro a b c d
    exact (congrFun (congrFun (congrFun (congrFun this a) b) c) d).symm
  · -- unmarked points
    intro y z
    obtain ⟨φ, ψ, hd, hxy, hp⟩ := S.unmarked_points hI ((eW n).symm y) ((eW n).symm z)
    exact ⟨mapPi φ, ⟨hM, hM, S.isoMap_self hd hp⟩, by simp only [mapPi, hxy, ContinuousLinearEquiv.apply_symm_apply]⟩
  · -- no ruler
    intro c hc
    obtain ⟨φ, ψ, hd, hp⟩ := S.selected c⁻¹ (inv_pos.mpr hc)
    have h := isoMap_of_pullT hd hp
    refine ⟨mapPi φ, ⟨hM, ⟨fun a b => ?_, fun y => ?_, fun y => ?_⟩, ?_⟩⟩
    · exact contDiff_const.mul (hM.1 a b)
    · rw [transpose_smul, hM.2.1]
    · rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hc.ne') (hM.2.2 y)
    · refine ⟨h.1, h.2.1, fun y => ?_⟩
      have := h.2.2 y
      rw [Matrix.mul_smul, Matrix.smul_mul, this, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- **The unmarked stationary carrier has a global flat chart.** -/

noncomputable def globalFlatChart (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural)
    (hGF : Cited.GlobalFlatCoordinates) : GlobalFlatChart S.Gf := by
  have hM := S.metricField
  have hpts : ∀ x y, ∃ φ, IsoMap (toPi S.Gf) (toPi S.Gf) φ ∧ φ x = y := by
    intro y z
    obtain ⟨φ, ψ, hd, hxy, hp⟩ := S.unmarked_points hI ((eW n).symm y) ((eW n).symm z)
    exact ⟨mapPi φ, S.isoMap_self hd hp, by simp only [mapPi, hxy, ContinuousLinearEquiv.apply_symm_apply]⟩
  have hfr : ∀ x A, Aᵀ * toPi S.Gf x * A = toPi S.Gf x →
      ∃ φ, IsoMap (toPi S.Gf) (toPi S.Gf) φ ∧ φ x = x ∧ jac φ x = A := by
    intro y A hA
    obtain ⟨φ, ψ, hd, hfix, hjac, hp⟩ := S.unmarked_frames ((eW n).symm y) A (by simpa [toPi] using hA)
    refine ⟨mapPi φ, S.isoMap_self hd hp, by simp only [mapPi, hfix, ContinuousLinearEquiv.apply_symm_apply], ?_⟩
    rw [jac_mapPi (hd.1.differentiable (by simp) _), hjac]
  have hex := hGF _ (toPi S.Gf) hM (S.riemann_zero hI hCN) hpts hfr
  choose κ κinv hκ hκinv hκκ hκκ' G₀ hG₀ using hex
  have hdκ : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hdκi : Differentiable ℝ κinv := hκinv.differentiable (by simp)
  have hjd : ∀ y, (jac κ y).det ≠ 0 := jac_det_ne hdκ hdκi hκκ'
  exact GlobalFlatChart.diag
    { φ := mapW κinv
      ψ := mapW κ
      diffeo := ⟨(eW n).symm.contDiff.comp (hκinv.comp (eW n).contDiff),
        (eW n).symm.contDiff.comp (hκ.comp (eW n).contDiff), fun x => by simp only [mapW, ContinuousLinearEquiv.apply_symm_apply, hκκ, hκκ', ContinuousLinearEquiv.symm_apply_apply],
        fun x => by simp only [mapW, ContinuousLinearEquiv.apply_symm_apply, hκκ, hκκ', ContinuousLinearEquiv.symm_apply_apply]⟩
      G₀ := G₀
      G₀_symm := by
        rw [← hG₀ 0, transpose_mul, transpose_mul, transpose_transpose, hM.2.1, Matrix.mul_assoc]
      G₀_unit := by
        rw [← hG₀ 0, det_mul, det_mul, det_transpose]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hjd 0) (hM.2.2 _)) (hjd 0))
      flat := by
        rw [pullT_vecF]
        congr 1
        funext x
        rw [jacW_mapW (hdκ _), ← hG₀ (eW n x)]
        simp [toPi, mapW] }

/-- **The global flat chart is adapted to the comparison**: in it the constant comparison is `diag σ`, `σ = ±1`. -/
theorem globalFlatChart_diag (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural)
    (hGF : Cited.GlobalFlatCoordinates) :
    ∃ σ : Idx n → ℝ, (∀ μ, σ μ = 1 ∨ σ μ = -1) ∧ (S.globalFlatChart hI hCN hGF).G₀ = Matrix.diagonal σ := by
  unfold globalFlatChart
  exact GlobalFlatChart.diag_G₀ _

/-- **The flat realization of the unmarked stationary carrier, derived.** Its constant comparison,
affine relabellings and Lie derivative are theorems of the realization on sections. -/
noncomputable def toFlatRealization (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural)
    (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow) : FlatRealization M n :=
  S.toSectionRealization.toFlat (S.globalFlatChart hI hCN hGF) hCF

end UnmarkedSection

end QEG.PaperI
