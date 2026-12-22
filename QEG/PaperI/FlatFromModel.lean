module

public import QEG.PaperI.SectionRealization
public import QEG.PaperI.FlatChart
public import QEG.PaperI.Geometry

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

/-- The curvature numbers of a state in a frame: the coefficients, in the frame itself, of the change of
its increments around an infinitesimal parallelogram of the frame. -/
noncomputable def curvatureNumber (G : (W n) → Matrix (Idx n) (Idx n) ℝ)
    (i : Idx n × Idx n × Idx n × Idx n) (p : Frame n) : ℝ :=
  ∑ α, ∑ β, ∑ γ, ∑ δ, p.1.2⁻¹ i.1 α * riemann (toPi G) (eW n p.1.1) α β γ δ *
    p.1.2 β i.2.1 * p.1.2 γ i.2.2.1 * p.1.2 δ i.2.2.2

/-- The common dilation of the increments of a frame. -/
def frameDil (s : ℝ) (p q : Frame n) : Prop := q.1.1 = p.1.1 ∧ q.1.2 = s • p.1.2

/-- **The realization of the unmarked stationary carrier on sections.** The postulate is assumed also for
the frames of the state, in two readings:

* `single_frames`: frames with the same comparison values are not distinguished (clause (a)); this is
  the homogeneity and isotropy of the unmarked state in the paper's definition of markedness;
* `single_curvature`: the curvature numbers of a frame do not change under a common dilation of its
  increments (clause (f), no dimensional ruler).

They are conditions on the state besides `CarrierModel.single`. -/
structure UnmarkedSection (M : CarrierModel) (n : ℕ) extends SectionRealization M n where
  single_frames : (ratioWorld M.Bearer (frameKind Gf)).SingleSubstrate
  single_curvature : (numberWorld M.Bearer frameDil (curvatureNumber Gf)).SingleSubstrate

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

/-- **The Riemann tensor of the unmarked carrier vanishes** (Corollary «The unmarked stationary carrier is
flat»): a nonzero curvature number would be multiplied by `s²` by a dilation of the frame, a
dimensional ruler. -/
theorem riemann_zero (x : Idx n → ℝ) : riemann (toPi S.Gf) x = 0 := by
  have hdet : ((2 : ℝ) • (1 : Matrix (Idx n) (Idx n) ℝ)).det ≠ 0 := by
    rw [det_smul, det_one, mul_one]; positivity
  have hinv : ((2 : ℝ) • (1 : Matrix (Idx n) (Idx n) ℝ))⁻¹ = (2⁻¹ : ℝ) • 1 := by
    apply Matrix.inv_eq_left_inv; simp [smul_smul]
  funext a b c d
  have h := number_dilated S.single_curvature (a, b, c, d) (s := 2) two_pos
    (a := ⟨((eW n).symm x, 1), by simp⟩) (b := ⟨((eW n).symm x, (2 : ℝ) • 1), hdet⟩) ⟨rfl, rfl⟩
  simp only [curvatureNumber, hinv, inv_one, ContinuousLinearEquiv.apply_symm_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have h2 : riemann (toPi S.Gf) x a b c d = 0 := by linarith
  simpa using h2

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
  have hex := hGF _ (toPi S.Gf) hM (S.riemann_zero) hpts hfr
  choose κ κinv hκ hκinv hκκ hκκ' G₀ hG₀ using hex
  have hdκ : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hdκi : Differentiable ℝ κinv := hκinv.differentiable (by simp)
  have hjd : ∀ y, (jac κ y).det ≠ 0 := jac_det_ne hdκ hdκi hκκ'
  exact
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

/-- **The flat realization of the unmarked stationary carrier, derived.** Its constant comparison,
affine relabellings and Lie derivative are theorems of the realization on sections. -/
noncomputable def toFlatRealization (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural)
    (hGF : Cited.GlobalFlatCoordinates) : FlatRealization M n :=
  S.toSectionRealization.toFlat (S.globalFlatChart hI hCN hGF)

end UnmarkedSection

end QEG.PaperI
