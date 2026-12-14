module

public import QEG.FlatField
public import QEG.Readings

@[expose] public section

/-!
# QEG, Paper I: the unmarked primitive state, one theorem for its four conditions

The primitive stationary state records no orientation, no unit of length, no origin and
no direction: each of these marks would be a datum, and no change has produced it
("nothing supplied"). A transformation that changes only such a mark is then a change
of presentation that fixes the data, and by the formal principle (`Readings`) every
generated object is fixed by it:

* `fixed_of_unmarked`: if the data are fixed by a group `K` of mark changes, every
  object generated from them is fixed by `K`.
* `even_of_unoriented`: no orientation ⇒ the comparison is even (the hypothesis `hrev`).
* `scalar_zero_of_unitfree`: no unit ⇒ the scalar curvature field vanishes, since a
  change of unit multiplies it by `c⁻¹` (`scalar_smul`).
* `isotropic_of_undirected`: no direction ⇒ the curvature at a point is isotropic for
  the comparison there (the hypothesis `hisotropic`).
* `stationary_flat_generated`: the flatness of the primitive stationary substrate from
  these two instances alone. Homogeneity and the scalar character of the scalar
  curvature under relabellings (`hiso`) are no longer needed: the weight of the scalar
  curvature acts at each point.
-/

namespace QEG.Readings

open Matrix QEG.Connection

/-! ## The general theorem -/

/-- **Unmarked data fix every generated object.** -/
theorem fixed_of_unmarked {G : Type*} [Group G] {R X : Type*} [MulAction G R] [MulAction G X]
    (K : Subgroup G) {r : R} (hr : ∀ k ∈ K, k • r = r) {x : X} (hx : Generated G r x) :
    ∀ k ∈ K, k • x = x :=
  physical_of_generated (S := ⟨K⟩) hr hx

/-! ## No orientation -/

/-- **No orientation ⇒ even comparison.** If the comparison is generated from data that
the reversal of increments fixes, it is even. -/
theorem even_of_unoriented {V : Type*} [AddCommGroup V] [Module ℝ V] {R : Type*}
    [MulAction (V ≃ₗ[ℝ] V) R] {r : R}
    (hr : ∀ k ∈ Subgroup.zpowers (QEG.reversal : V ≃ₗ[ℝ] V), k • r = r)
    (F : V → ℝ) (hF : Generated (V ≃ₗ[ℝ] V) r F) (v : V) : F (-v) = F v :=
  QEG.physical_even ⟨Subgroup.zpowers QEG.reversal⟩ (Subgroup.mem_zpowers _) F
    (physical_of_generated hr hF) v

/-! ## No unit of length -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A scalar field of weight `-1` (a curvature): a change of unit `c` multiplies it by
`c⁻¹`. -/
@[ext] structure CurvField (ι : Type*) where
  f : (ι → ℝ) → ℝ

noncomputable instance : MulAction ℝˣ (CurvField ι) where
  smul c s := ⟨fun x => ((c : ℝ))⁻¹ * s.f x⟩
  one_smul s := by ext1; funext x; show ((1 : ℝˣ) : ℝ)⁻¹ * s.f x = s.f x; simp
  mul_smul c d s := by
    ext1; funext x
    show (((c * d : ℝˣ) : ℝ))⁻¹ * s.f x = (c : ℝ)⁻¹ * ((d : ℝ)⁻¹ * s.f x)
    rw [Units.val_mul, mul_inv, mul_assoc]

/-- **The action on curvature fields is the one induced by the change of unit.** -/
theorem scalar_unit_change (c : ℝˣ) (G : (ι → ℝ) → Matrix ι ι ℝ) (hdet : ∀ x, (G x).det ≠ 0) :
    (⟨scalar (fun y => (c : ℝ) • G y)⟩ : CurvField ι) = c • (⟨scalar G⟩ : CurvField ι) := by
  ext1; funext x
  exact scalar_smul (c : ℝ) c.ne_zero G hdet x

/-- **No unit ⇒ the scalar curvature vanishes.** If the scalar curvature field is
generated from data that every change of unit fixes, it is zero everywhere. -/
theorem scalar_zero_of_unitfree {R : Type*} [MulAction ℝˣ R] {r : R}
    (hr : ∀ k ∈ Units.posSubgroup ℝ, k • r = r) (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hs : Generated ℝˣ r (⟨scalar G⟩ : CurvField ι)) (x : ι → ℝ) : scalar G x = 0 := by
  have h := fixed_of_unmarked (Units.posSubgroup ℝ) hr hs (Units.mk0 2 two_ne_zero)
    (show (0 : ℝ) < 2 by norm_num)
  have := congrArg (fun s : CurvField ι => s.f x) h
  simp only at this
  change ((2 : ℝ))⁻¹ * scalar G x = scalar G x at this
  linarith

/-! ## No direction -/

/-- A comparison at a point, acted on by changes of increment frame. -/
@[ext] structure Cmp (ι : Type*) where
  g : Matrix ι ι ℝ

/-- A `(0,4)` tensor at a point. -/
@[ext] structure T4 (ι : Type*) where
  R : ι → ι → ι → ι → ℝ

instance : MulAction (Matrix ι ι ℝ)ˣ (Cmp ι) where
  smul A c := ⟨(((A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ * c.g * ((A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)⟩
  one_smul c := by ext1; show ((((1 : (Matrix ι ι ℝ)ˣ)⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ * c.g * _ = c.g; simp
  mul_smul A B c := by
    ext1
    show ((((A * B)⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ * c.g * (((A * B)⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) =
      (((A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ *
        ((((B⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ * c.g * ((B⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)) *
          ((A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)
    simp [_root_.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_assoc]

instance : MulAction (Matrix ι ι ℝ)ˣ (T4 ι) where
  smul A t := ⟨act4 ((A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) t.R⟩
  one_smul t := by ext1; show act4 (((1 : (Matrix ι ι ℝ)ˣ)⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) t.R = t.R; simp [act4_one]
  mul_smul A B t := by
    ext1
    show act4 (((A * B)⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) t.R =
      act4 ((A⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) (act4 ((B⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) t.R)
    rw [act4_comp, _root_.mul_inv_rev, Units.val_mul]

/-- **No direction ⇒ isotropy.** If the curvature at a point is generated from the
comparison there alone (no direction recorded), it is isotropic for that comparison. -/
theorem isotropic_of_undirected (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) (R : ι → ι → ι → ι → ℝ)
    (hR : Generated (Matrix ι ι ℝ)ˣ (⟨g⟩ : Cmp ι) (⟨R⟩ : T4 ι)) : Isotropic g R := by
  have hphys := (physical_iff_generated (G := (Matrix ι ι ℝ)ˣ) (⟨g⟩ : Cmp ι) (⟨R⟩ : T4 ι)).mpr hR
  intro A hA a b c d
  have hdetA : A.det ≠ 0 := by
    intro h
    apply hg
    have := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h] at this
    rw [← this]; ring
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdetA)
  set U : (Matrix ι ι ℝ)ˣ := hAu.unit⁻¹ with hU
  have hUinv : ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = A := by
    rw [hU, inv_inv, IsUnit.unit_spec]
  have hstab : U ∈ MulAction.stabilizer (Matrix ι ι ℝ)ˣ (⟨g⟩ : Cmp ι) := by
    rw [MulAction.mem_stabilizer_iff]
    ext1
    show (((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ * g * ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = g
    rw [hUinv, hA]
  have h := congrArg T4.R (hphys U hstab)
  change act4 ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) R = R at h
  rw [hUinv] at h
  exact congrFun (congrFun (congrFun (congrFun h a) b) c) d

/-! ## Flatness from the unmarked state -/

/-- **The primitive stationary substrate is flat (unmarked form).** For a `C²` field of
nondegenerate symmetric comparisons:
* at each point the lowered curvature is generated from the comparison there alone (no
  direction recorded);
* the scalar curvature field is generated from data that every change of unit fixes (no
  length recorded).
Then the curvature vanishes. No homogeneity and no invariance of the scalar curvature
under relabellings is used. -/
theorem stationary_flat_generated (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ a b, ContDiff ℝ 2 (fun y => G y a b)) (hsym : ∀ y, (G y)ᵀ = G y)
    (hdet : ∀ y, (G y).det ≠ 0)
    (hdir : ∀ x, Generated (Matrix ι ι ℝ)ˣ (⟨G x⟩ : Cmp ι)
      (⟨fun a b c d => ∑ α, G x a α * riemann G x α b c d⟩ : T4 ι))
    {Rd : Type*} [MulAction ℝˣ Rd] {r : Rd} (hr : ∀ k ∈ Units.posSubgroup ℝ, k • r = r)
    (hunit : Generated ℝˣ r (⟨scalar G⟩ : CurvField ι))
    (hn : 2 ≤ Fintype.card ι) (x : ι → ℝ) : riemann G x = 0 := by
  obtain ⟨P, ε, hε, hGP⟩ := sylvester_frame (G x) (hsym x)
  have hPdet : P.det ≠ 0 := by
    intro h; apply hdet x
    rw [hGP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h]; ring
  set Rl : ι → ι → ι → ι → ℝ := fun a b c d => ∑ α, G x a α * riemann G x α b c d
  have hI : Isotropic (Pᵀ * diagonal ε * P) Rl := by
    rw [← hGP]; exact isotropic_of_undirected (G x) (hdet x) Rl (hdir x)
  obtain ⟨K, hK⟩ := isotropic_const_curv_general ε hε P hPdet Rl
    (pairAntisymm_lowered G hG hsym hdet x) hI
  rw [← hGP] at hK
  have hcc := constCurv_of_lowered (G x) (hdet x) K Rl hK
  have hraise : (fun ρ σ μ ν => ∑ α, (G x)⁻¹ ρ α * Rl α σ μ ν) = riemann G x := by
    have hinv : (G x)⁻¹ * G x = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (hdet x))
    funext ρ σ μ ν
    simp only [Rl, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ β, ∑ α, (G x)⁻¹ ρ α * (G x α β * riemann G x β σ μ ν) =
        ((G x)⁻¹ * G x) ρ β * riemann G x β σ μ ν := by
      intro β; rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro α _; ring
    simp only [this, hinv, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [hraise] at hcc
  -- the scalar curvature vanishes
  have hs : scalar G x = 0 := scalar_zero_of_unitfree hr G hunit x
  have hsK := scalar_constCurv (G x) (hdet x) (hsym x) K (riemann G x) hcc
  have hsK' : scalar G x = K * ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) := by
    rw [← hsK]; rfl
  have hn' : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hK0 : K = 0 := by
    rw [hs] at hsK'
    have h1 : ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ) ≠ 0 := by
      apply mul_ne_zero <;> linarith
    have : K * (((Fintype.card ι : ℝ) - 1) * (Fintype.card ι : ℝ)) = 0 := by
      rw [← mul_assoc]; exact hsK'.symm
    exact (mul_eq_zero.mp this).resolve_right h1
  funext ρ σ μ ν
  rw [hcc ρ σ μ ν, hK0, zero_mul]
  rfl

end QEG.Readings
