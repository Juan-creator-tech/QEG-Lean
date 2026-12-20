module

public import Mathlib
public import QEG.PaperIV.Generations
public import QEG.PaperIV.Isotropy
public import QEG.PaperIV.MarkedReading
public import QEG.Principle.SelectedInstances

/-!
# Paper IV, Section 14: the reading rules and the selected return factors of the charged leptons

Main text, Proposition «Reading rules» (P1)–(P5) and Proposition «Selected return factors»
(C1)–(C5). The return ratios `m_μ/m_e` and `m_τ/m_e` are assembled factor by factor, each factor
selected by a reading rule and each rejected alternative excluded.

Reading rules.
* (P1) `invariant_weight_const`, `unit_weight_forced`, `unit_incidence_forced`: a weight invariant
  under a group transitive on the unit incidences is constant; with the self-calibration
  `w(e₃) = 1` the unit weight is a `Forced` identification at every stage of the rotation
  substrate (`QEG.Principle.transverseSubstrate 3`); the transitivity of `SO(3)` on unit directions
  is proved (`sphere_transitive`, by two Householder reflections). `self_return_weight`: the stationary-energy weight
  `‖Py‖²/‖y‖²` of a self-return is `1` exactly when the block lies in the retained range.
* (P2) `no_transported_factor`: a factor that separates configurations the data of another sector
  do not distinguish is not a function of those data.
* (P4) `legendre_quadratic`: the Legendre dual of the storage `g x²/2` is `s²/(2g)`, the reciprocal
  gate of the localized closure.

Return factors.
* (C1) `localization_weight`: `α⁻¹` times the isotropic trace ratio `3/2`; the alternatives `α` and
  `(3/2)^{1/2}` differ from it.
* (C4) `closed_return`: two gate traversals and a unit self-return weight give `1 + α²`.
* (C5) `terminal_return`: two channels (trace of the transverse projector) of `4π` each give `8π`;
  the retention `2/3` per channel gives `e^{(4/3)α}`; one or three channels and the unaveraged
  `e^{2α}` are excluded.
* `muon_from_factors`, `tau_from_factors`: the selected factors multiply to the expressions certified
  in `QEG.PaperIV.muon_closed_value` and `QEG.PaperIV.tau_ratio_value`.
-/

@[expose] public section

namespace QEG.PaperIV.ChargedFactors

open Matrix QEG.Principle QEG.Readings

/-! ### Reading rules (P1), (P2), (P4) -/

/-- **(P1) Unit weights, homogeneity**: a weight invariant under a group acting transitively on
the unit incidences of a constructed projector is constant on them. -/
theorem invariant_weight_const {G X : Type*} [Group G] [MulAction G X]
    (htrans : ∀ x y : X, ∃ g : G, g • x = y) (w : X → ℝ) (hw : ∀ (g : G) x, w (g • x) = w x)
    (x y : X) : w x = w y := by
  obtain ⟨g, rfl⟩ := htrans x y; exact (hw g x).symm

/-- **(P1) Unit weights, self-return**: for the orthogonal projector `P` onto a retained range
`K`, the stationary-energy weight `w = ‖Py‖²/‖y‖²` of a self-return is `1` exactly when the
block lies in its range, `y ∈ K` (Pythagoras for the projection). -/
theorem self_return_weight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (y : E) (hy : y ≠ 0) :
    ‖K.starProjection y‖ ^ 2 / ‖y‖ ^ 2 = 1 ↔ y ∈ K := by
  have hy2 : ‖y‖ ^ 2 ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hy2, K.mem_iff_norm_starProjection y]
  constructor
  · intro h; exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · intro h; rw [h]

/-- **(P2) No transported factor**: a factor that is a function of the data of one sector and
takes different values on two configurations the data of another sector do not distinguish is
not a function of the data of the other sector. -/
theorem no_transported_factor {C D : Type*} (dataB : C → D) (f : C → ℝ) (c₁ c₂ : C)
    (hB : dataB c₁ = dataB c₂) (hf : f c₁ ≠ f c₂) : ¬ ∃ g : D → ℝ, f = g ∘ dataB := by
  rintro ⟨g, rfl⟩; exact hf (by simp [hB])

/-- **(P4) Polarity of the localized closure**: the Legendre dual of the storage `g x²/2` is
`s²/(2g)`, so the stationary localized energy read through the dual source functional carries
the reciprocal gate `g⁻¹`. -/
theorem legendre_quadratic {g : ℝ} (hg : 0 < g) (s : ℝ) :
    IsGreatest (Set.range fun x : ℝ => s * x - g * x ^ 2 / 2) (s ^ 2 / (2 * g)) := by
  refine ⟨⟨s / g, by field_simp; ring⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have : s ^ 2 / (2 * g) - (s * x - g * x ^ 2 / 2) = (s - g * x) ^ 2 / (2 * g) := by
    field_simp; ring
  have h := div_nonneg (sq_nonneg (s - g * x)) (by positivity : (0 : ℝ) ≤ 2 * g)
  linarith

/-! ### Return factors (C1), (C4), (C5) -/

/-- **(C1) Localization weight**: the reciprocal homogeneous weight `α⁻¹` times the isotropic
incidence-trace ratio `W(1)/W(P_⊥) = 3/2`; the alternatives `α` (against the Legendre-dual
conversion) and the amplitude ratio `(3/2)^{1/2}` (against the unit amplitude on each incidence of
a quadratic value) differ from it. -/
theorem localization_weight (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≠ 1) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).trace / (1 - vecMulVec n n).trace / α = 3 / (2 * α) ∧
      3 / 2 * α ≠ 3 / (2 * α) ∧ Real.sqrt (3 / 2) ≠ 3 / 2 := by
  obtain ⟨-, h⟩ := transverse_trace n hn
  refine ⟨by rw [h]; field_simp, ?_, ?_⟩
  · intro h'
    have : α ^ 2 = 1 := by field_simp at h'; nlinarith
    have : α = 1 := by nlinarith
    exact hα1 this
  · intro h'
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    rw [h'] at this; norm_num at this

/-- **(C4) Closed return**: two gate traversals give order `α²`, and the self-return of the bound
block, which lies in the retained range, has unit weight; the factor is `1 + α²` at second order. -/
theorem closed_return {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (y : E) (hy : y ≠ 0) (hyK : y ∈ K)
    (α : ℝ) :
    1 + ‖K.starProjection y‖ ^ 2 / ‖y‖ ^ 2 * (α * α) = 1 + α ^ 2 := by
  rw [(self_return_weight K y hy).2 hyK]; ring

/-- **(C5) Terminal return**: the transverse projector of the charged plane has trace two, so
there are two channels; each traverses the full `4π` of the spin double cover, giving the weight
`8π`; the averaged propagation orientations retain `2/3` (`transverse_retention`), so each channel
carries `e^{(2/3)α}` and the two synchronized channels `e^{(4/3)α}`. One or three channels, or the
unaveraged dressing `e^{2α}` per channel, give different factors. -/
theorem terminal_return (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) {α : ℝ} (hα : α ≠ 0) :
    (1 - vecMulVec n n : Matrix (Fin 3) (Fin 3) ℝ).trace * (4 * Real.pi) = 8 * Real.pi ∧
      Real.exp (2 / 3 * α) * Real.exp (2 / 3 * α) = Real.exp (4 / 3 * α) ∧
      (1 : ℝ) * (4 * Real.pi) ≠ 8 * Real.pi ∧ (3 : ℝ) * (4 * Real.pi) ≠ 8 * Real.pi ∧
      Real.exp (2 * α) * Real.exp (2 * α) ≠ Real.exp (4 / 3 * α) := by
  obtain ⟨h2, -⟩ := transverse_trace n hn
  have hπ := Real.pi_pos
  refine ⟨by rw [h2]; ring, by rw [← Real.exp_add]; ring_nf, by intro h; linarith,
    by intro h; linarith, ?_⟩
  rw [← Real.exp_add]; intro h
  have := Real.exp_injective h
  apply hα; linarith

/-! ### Assembly of the return ratios -/

/-- **The muon return ratio from its selected factors**: (C1) `3/(2α)`, (C2) `f(α/5)^{1/2}`,
(C3) `e^α` and (C4) `1 + α²/(1+3α)` (the closed return, `1 + α² + O(α³)`) multiply to the
expression certified in `QEG.PaperIV.muon_closed_value`. -/
theorem muon_from_factors (α : ℝ) :
    (3 / (2 * α)) * Real.sqrt (MarkedReading.cayley (α / 5)) * Real.exp α *
        (1 + α ^ 2 / (1 + 3 * α)) =
      3 / (2 * α) * Real.exp α * √((1 - α / 5) / (1 + α / 5)) * (1 + α ^ 2 / (1 + 3 * α)) := by
  simp only [MarkedReading.cayley]; ring

/-- **The tau return ratio from its selected factors**: (C1) the reciprocal weight `α⁻¹`, (C5) the
weight `8π` and the character `e^{(4/3)α}`, divided by the projective self-return `D_e(α)` of the
ground closure, which the terminal construction does not carry; this is the expression certified
in `QEG.PaperIV.tau_ratio_value`. -/
theorem tau_from_factors (α De : ℝ) :
    (8 * Real.pi) * α⁻¹ * (Real.exp (2 / 3 * α) * Real.exp (2 / 3 * α)) / De =
      8 * Real.pi / α * Real.exp (4 / 3 * α) / De := by
  rw [← Real.exp_add]; ring_nf


/-! ### (P1) as a forced identification -/

/-- Weights on a set `X` of unit incidences. -/
@[ext] structure IncWeight (X : Type*) where
  /-- The weight of each incidence. -/
  w : X → ℝ

section Generic
variable {G X : Type*} [Group G] [MulAction G X]

instance : SMul G (IncWeight X) := ⟨fun g W => ⟨fun x => W.w (g⁻¹ • x)⟩⟩

instance : MulAction G (IncWeight X) where
  one_smul W := by ext x; show W.w ((1 : G)⁻¹ • x) = W.w x; rw [inv_one, one_smul]
  mul_smul g h W := by
    ext x; show W.w ((g * h)⁻¹ • x) = W.w (h⁻¹ • g⁻¹ • x); rw [_root_.mul_inv_rev, mul_smul]

/-- Self-calibration of the weights: the reference incidence `x₀` has unit weight. -/
def UnitCalibrated (x₀ : X) (W : IncWeight X) : Prop := W.w x₀ = 1

/-- **(P1) Unit weights, forced.** At a stage whose automorphisms act transitively on the unit
incidences, the only physical weight with the self-calibration `w(x₀) = 1` is the unit weight. -/
theorem unit_weight_forced (S : QEG.Stage G) (htrans : ∀ x y : X, ∃ g ∈ S.Aut, g • x = y)
    (x₀ : X) : Forced S (UnitCalibrated x₀) (⟨fun _ => 1⟩ : IncWeight X) := by
  refine forced_of_contradiction (fun _ _ => rfl) rfl ?_
  intro W hW hc hne
  apply hne; ext y
  obtain ⟨g, hg, rfl⟩ := htrans x₀ y
  have e := congrArg (fun V : IncWeight X => V.w (g • x₀)) (hW g hg)
  change W.w (g⁻¹ • g • x₀) = W.w (g • x₀) at e
  rw [inv_smul_smul] at e
  show W.w (g • x₀) = 1
  rw [← e]; exact hc
end Generic

/-- Unit incidences of the spatial carrier: unit vectors of `ℝ³`. -/
abbrev UnitInc := {u : Fin 3 → ℝ // u ⬝ᵥ u = 1}

theorem SO_preserves (R : SO 3) (u : Fin 3 → ℝ) :
    ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ⬝ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) = u ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, SO_transpose_mul, one_mulVec]

noncomputable instance : MulAction (SO 3) UnitInc where
  smul R u := ⟨(R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1, by rw [SO_preserves]; exact u.2⟩
  one_smul u := Subtype.ext (by show (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1 = u.1; simp)
  mul_smul R S u := Subtype.ext (by
    show ((R * S : SO 3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1 = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((S : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1)
    rw [mulVec_mulVec]; rfl)

/-- `SO(3)` acts transitively on the unit sphere of `ℝ³` (standard). -/
def SphereTransitive : Prop := ∀ u v : UnitInc, ∃ R : SO 3, R • u = v

/-- Householder reflection along `w`. -/
noncomputable def hh (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

theorem hh_transpose (w : Fin 3 → ℝ) : (hh w)ᵀ = hh w := by
  ext i j; simp [hh, vecMulVec, Matrix.one_apply, eq_comm, mul_comm]

theorem hh_mul_self (w : Fin 3 → ℝ) (hw : w ⬝ᵥ w ≠ 0) : hh w * hh w = 1 := by
  set c := 2 / (w ⬝ᵥ w)
  have hP : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hc : c * c * (w ⬝ᵥ w) = 2 * c := by simp only [c]; field_simp
  calc hh w * hh w = 1 - (2 * c) • vecMulVec w w + (c * c) • (vecMulVec w w * vecMulVec w w) := by
        simp only [hh, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
          smul_smul]
        module
    _ = 1 := by rw [hP, smul_smul, hc]; abel

theorem hh_det (w : Fin 3 → ℝ) (hw : w ⬝ᵥ w ≠ 0) : (hh w).det = -1 := by
  have he : hh w = 1 + replicateCol Unit (-(2 / (w ⬝ᵥ w)) • w) * replicateRow Unit w := by
    ext i j
    simp [hh, vecMulVec, replicateCol, replicateRow, Matrix.mul_apply, sub_eq_add_neg]; ring
  rw [he, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  field_simp; ring

theorem hh_apply (w x : Fin 3 → ℝ) :
    hh w *ᵥ x = x - (2 * (w ⬝ᵥ x) / (w ⬝ᵥ w)) • w := by
  ext i
  fin_cases i <;> simp [hh, Matrix.mulVec, dotProduct, vecMulVec, Fin.sum_univ_three,
    Matrix.one_apply] <;> ring

theorem hh_orth (w : Fin 3 → ℝ) (hw : w ⬝ᵥ w ≠ 0) :
    hh w ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, hh_transpose, hh_mul_self w hw]

/-- **`SO(3)` acts transitively on unit directions** (proved, replacing the hypothesis
`SphereTransitive`): the product of the Householder reflection along `u − v` and a reflection
along a vector orthogonal to `v` is a rotation taking `u` to `v`. -/
theorem sphere_transitive : SphereTransitive := by
  intro u v
  -- a nonzero vector orthogonal to v
  obtain ⟨p, hpv, hpp⟩ : ∃ p : Fin 3 → ℝ, p ⬝ᵥ v.1 = 0 ∧ p ⬝ᵥ p ≠ 0 := by
    by_cases h : v.1 0 = 0 ∧ v.1 1 = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three, h.1]
      · simp [dotProduct, Fin.sum_univ_three]
    · refine ⟨![-v.1 1, v.1 0, 0], ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three]; ring
      · simp only [dotProduct, Fin.sum_univ_three]
        simp
        intro h0
        apply h
        constructor <;> nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  have hu := u.2; have hv := v.2
  by_cases huv : u.1 = v.1
  · exact ⟨1, Subtype.ext (by show (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1 = v.1; simp [huv])⟩
  set w := u.1 - v.1 with hwdef
  have hww : w ⬝ᵥ w ≠ 0 := by
    intro h0
    apply huv
    have : w = 0 := by
      have h' : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using h0
      ext i; fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1),
        mul_self_nonneg (w 2)]
    exact sub_eq_zero.mp this
  have hwu : 2 * (w ⬝ᵥ u.1) / (w ⬝ᵥ w) = 1 := by
    rw [div_eq_one_iff_eq hww]
    simp only [hwdef, sub_dotProduct, dotProduct_sub, hu, hv, dotProduct_comm v.1 u.1]
    ring
  have hR : hh p * hh w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨Submonoid.mul_mem _ (hh_orth p hpp) (hh_orth w hww),
      by rw [Matrix.det_mul, hh_det p hpp, hh_det w hww]; norm_num⟩
  refine ⟨⟨_, hR⟩, Subtype.ext ?_⟩
  show (hh p * hh w) *ᵥ u.1 = v.1
  rw [← Matrix.mulVec_mulVec, hh_apply w u.1, hwu, one_smul, hwdef, sub_sub_cancel, hh_apply, hpv]
  simp

/-- The reference incidence `e₃`. -/
def e3 : UnitInc := ⟨![0, 0, 1], by simp [dotProduct, Fin.sum_univ_three]⟩

/-- **(P1) at every stage of the rotation substrate**: rotations act transitively on unit
directions (`sphere_transitive`), so the unit weight is the forced weight of the unit incidences of
the spatial carrier. -/
theorem unit_incidence_forced (k : ℕ) :
    Forced ((transverseSubstrate 3).stage k) (UnitCalibrated e3) (⟨fun _ => 1⟩ : IncWeight UnitInc) :=
  unit_weight_forced _ (fun u v => by
    obtain ⟨R, hR⟩ := sphere_transitive u v
    exact ⟨R, by rw [transverse_stage_top]; trivial, hR⟩) e3
end QEG.PaperIV.ChargedFactors
