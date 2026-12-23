module

public import QEG.Unification.Chain.Curvature
public import QEG.Unification.Chain.CarrierHessian
public import QEG.Unification.Chain.Order

/-!
# The joint action is selected by the carrier

**Starting points**: `joint_form` (`JointForm`), `action_refine` (`JointAction`), `exists_hessian_ne` (`CarrierHessian`) and
`tensor_pole_master` of Paper I.

`JointCarrier W R e` is the one carrier with its two readings: the response density of the configuration `(G, a)`, read in the world `W`, whose
metric sector is the response of the carrier (its second variation at the flat state is the Hessian `R.D` of Paper I). The density is assigned to
the bearers of `W`; there is one (`bearer_unique`), so that of the comparison and that of the phase are one functional.

* `refine_sq`: the refinement character of the joint response is `t²`. It is that of the metric sector, whose exponent `p = D − 2` Paper I derives,
  and the postulate allows one character only. Hence no cosmological term, no term in `R²` or `R f f`, and the phase enters with two derivatives.
* `joint_action_selected`: on every metric field of the carrier's signature the density is `c R + z f_{μν}f^{μν} + θ f_{μν}f̃^{μν}`, with `c ≠ 0`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral

variable {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "X" => (Fin 4 → ℝ)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The numbered chart. -/
noncomputable def chart (e : Idx n ≃ Fin 4) : X ≃L[ℝ] (W n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun i => x (e i)
      invFun := fun y i => y (e.symm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by funext i; simp
      right_inv := fun y => by ext i; simp }

theorem chart_symm (e : Idx n ≃ Fin 4) (y : W n) : (chart e).symm y = fun i => y (e.symm i) := rfl
theorem chart_eq (e : Idx n ≃ Fin 4) (y : W n) : chart e (fun i => y (e.symm i)) = y := (chart e).apply_symm_apply y

/-- A tensor field of the chart `Fin 4 → ℝ`, as a field of the carrier's chart, for a numbering `e` of the four coordinates. -/
noncomputable def chF (e : Idx n ≃ Fin 4) (H : X → M4) : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ :=
  vecF fun y => (H fun i => y (e.symm i)).submatrix e e

/-- The flat comparison of the carrier in the numbered chart. -/
def flatG (R : FlatRealization M n) (e : Idx n ≃ Fin 4) : M4 := R.G.submatrix e.symm e.symm

/-- the second variation along a line -/
noncomputable def secVar (f : ℝ → ℝ) : ℝ := deriv (deriv f) 0

/-- **The one carrier with its two readings**, in the world `𝒲`: the response density of the joint configuration `(G, a)`. -/
structure JointCarrier (𝒲 : World) (R : FlatRealization M n) (e : Idx n ≃ Fin 4) where
  /-- The order of the jets that are read. -/
  N : ℕ
  /-- The response density delivered by a bearer. -/
  dens : 𝒲.B → JPt N → ℝ
  /-- It is read in the world. -/
  read : ∀ b, (jointWorld 𝒲.B (dens b)).Part 𝒲
  /-- Its contribution beyond the first order, at the flat source-free vacuum, is read by its finite orders (clause (c)). -/
  order : ∀ b g, g.det ≠ 0 → (orderWorld 𝒲.B (remainder fun j => dens b ⟨g, 0, 0, j⟩)).Part 𝒲
  /-- The bearer of the comparison. -/
  bG : 𝒲.B
  /-- The bearer of the phase. -/
  bA : 𝒲.B
  /-- The response of the bearer of the comparison to the metric is the response of the carrier: its second variation at the flat state is `R.D`. -/
  metric : ∀ H : X → M4, (∀ i j, ContDiff ℝ ∞' fun x => H x i j) → HasCompactSupport H → (∀ x, (H x)ᵀ = H x) →
    secVar (fun t => jointAction (dens bG) (fun x => flatG R e + t • H x) 0) = R.D (chF e H) (chF e H)

namespace JointCarrier

variable {𝒲 : World} {R : PrimitiveRealization hODE M n} {e : Idx n ≃ Fin 4}

/-- the joint response of the carrier -/
def 𝓛 {R : FlatRealization M n} (J : JointCarrier 𝒲 R e) : JPt J.N → ℝ := J.dens J.bA

/-- **One carrier, one functional**: the metric and the phase are read in the same response. -/
theorem one_functional {R : FlatRealization M n} (h𝒲 : 𝒲.SingleSubstrate) (J : JointCarrier 𝒲 R e) : J.dens J.bG = J.𝓛 :=
  congrArg J.dens (World.bearer_unique h𝒲 _ _)

theorem single {R : FlatRealization M n} (h𝒲 : 𝒲.SingleSubstrate) (J : JointCarrier 𝒲 R e) : (jointWorld 𝒲.B J.𝓛).SingleSubstrate :=
  (J.read _).single h𝒲

/-- A field on which the Hessian of the carrier does not vanish. -/
theorem exists_field (J : JointCarrier 𝒲 R.toFlatRealization e) (h𝒲 : 𝒲.SingleSubstrate) (hU : PaperI.Symbol.Cited.SymbolUnique (W n)) :
    ∃ H : X → M4, (∀ i j, ContDiff ℝ ∞' fun x => H x i j) ∧ HasCompactSupport H ∧ (∀ x, (H x)ᵀ = H x) ∧
      secVar (fun t => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + t • H x) 0) ≠ 0 := by
  obtain ⟨H₀, hs, φ, h1, h2, h3⟩ := exists_hessian_ne R hU
  let ch := chart e
  have hch : ∀ y : W n, ch (fun i => y (e.symm i)) = y := chart_eq e
  let H : X → M4 := fun x => φ (ch x) • H₀.submatrix e.symm e.symm
  have hH1 : ∀ i j, ContDiff ℝ ∞' fun x => H x i j := fun i j => (h1.comp ch.contDiff).mul contDiff_const
  have hH2 : HasCompactSupport H := (h2.comp_homeomorph ch.toHomeomorph).smul_right
  have hH3 : ∀ x, (H x)ᵀ = H x := fun x => by
    show (_ • _)ᵀ = _
    rw [transpose_smul, transpose_submatrix, hs]
  refine ⟨H, hH1, hH2, hH3, ?_⟩
  rw [← J.one_functional h𝒲, J.metric H hH1 hH2 hH3]
  have : chF e H = vecF fun x => φ x • H₀ := by
    funext y i
    simp only [chF, vecF, H, hch]
    simp
  rw [this]; exact h3

/-- the joint response is not zero -/
theorem ne_zero (J : JointCarrier 𝒲 R.toFlatRealization e) (h𝒲 : 𝒲.SingleSubstrate) (hU : PaperI.Symbol.Cited.SymbolUnique (W n)) : ∃ p, J.𝓛 p ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨H, -, -, -, h4⟩ := J.exists_field h𝒲 hU
  apply h4
  have : (fun t : ℝ => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + t • H x) 0) = fun _ => 0 := by
    funext t; simp [jointAction, h]
  rw [this]; simp [secVar]

/-- **The refinement character of the joint response is `t²`.** The exponent is that of the metric sector, derived in Paper I
(`tensor_pole_master`, `p = D − 2`); the postulate gives one character for the metric and the phase. -/
theorem refine_sq (J : JointCarrier 𝒲 R.toFlatRealization e) (h𝒲 : 𝒲.SingleSubstrate) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (W n)) : ∀ t, 0 < t → ∀ p, J.𝓛 (p.refine t) = t ^ 2 * J.𝓛 p := by
  obtain ⟨χ, hχ⟩ := dens_character (J.single h𝒲) (J.ne_zero h𝒲 hU)
  obtain ⟨H, h1, h2, h3, h4⟩ := J.exists_field h𝒲 hU
  obtain ⟨-, -, -, -, -, p, hp, hpD⟩ := R.tensor_pole_master hFFT hU
  have hcard : (Module.finrank ℝ (W n) : ℝ) = 4 := by
    rw [finrank_euclideanSpace, Fintype.card_congr e]; norm_num
  have hp2 : p = 2 := by rw [hpD, hcard]; norm_num
  intro t ht q
  suffices h : χ t = t ^ 2 by rw [hχ t ht, h]
  -- the refined field
  have r1 : ∀ i j, ContDiff ℝ ∞' fun x => H (t • x) i j := fun i j => (h1 i j).comp (contDiff_const_smul t)
  have r2 : HasCompactSupport fun x => H (t • x) := h2.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')
  have e1 : (fun s : ℝ => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + s • H (t • x)) 0) =
      fun s : ℝ => (χ t * (t ^ 4)⁻¹) * jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + s • H x) 0 := by
    funext s
    exact action_refine hχ ht (fun x => flatG R.toFlatRealization e + s • H x) 0
  have e2 : secVar (fun s : ℝ => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + s • H (t • x)) 0) =
      (χ t * (t ^ 4)⁻¹) * secVar fun s : ℝ => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + s • H x) 0 := by
    rw [e1]
    unfold secVar
    have : deriv (fun s : ℝ => (χ t * (t ^ 4)⁻¹) * jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + s • H x) 0) =
        fun s : ℝ => (χ t * (t ^ 4)⁻¹) * deriv (fun s : ℝ => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + s • H x) 0) s :=
      funext fun s => deriv_const_mul_field _
    rw [this, deriv_const_mul_field]
  have hT : chF e H ∈ Test (W n) (Fintype.card (Idx n × Idx n)) := by
    refine ⟨contDiff_pi.2 fun i => Complex.ofRealCLM.contDiff.comp ((h1 _ _).comp (chart e).symm.contDiff), ?_⟩
    have := (h2.comp_homeomorph (chart e).symm.toHomeomorph).comp_left (g := fun K : M4 => fun i : Fin (Fintype.card (Idx n × Idx n)) =>
      ((K.submatrix e e (eP.symm i).1 (eP.symm i).2 : ℝ) : ℂ)) (by funext i; simp)
    exact this
  have e3 := hp t ht (chF e H) hT (chF e H) hT
  have m1 := J.metric H h1 h2 h3
  have m2 := J.metric (fun x => H (t • x)) r1 r2 fun x => h3 _
  rw [J.one_functional h𝒲] at m1 m2
  have e4 : chF e (fun x => H (t • x)) = fun y => chF e H (t • y) := rfl
  rw [e2, e4] at m2
  rw [← m1, ← m2, hp2, Real.rpow_two] at e3
  have h5 : (1 : ℝ) = t ^ 2 * (χ t * (t ^ 4)⁻¹) := mul_right_cancel₀ h4 (by rw [one_mul]; linarith)
  field_simp at h5
  linarith

/-- **The joint response is regular at the flat source-free vacuum** (`order_regular`): the regularity is a conclusion. -/
theorem regular (J : JointCarrier 𝒲 R.toFlatRealization e) (h𝒲 : 𝒲.SingleSubstrate) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (W n)) {g : M4} (hg : g.det ≠ 0) : ContDiffAt ℝ 2 (fun j => J.𝓛 ⟨g, 0, 0, j⟩) 0 :=
  order_regular (order_determined ((J.order J.bA g hg).single h𝒲)) fun t ht j => by
    have := J.refine_sq h𝒲 hFFT hU t ht ⟨g, 0, 0, j⟩
    simpa [JPt.refine] using this

end JointCarrier

end QEG.Unification.Chain
