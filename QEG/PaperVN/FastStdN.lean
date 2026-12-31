module

public import QEG.PaperVN.FastComplexUN

/-!
# A mass-independent representation of the fast block (Paper V, Supplement, Lemma S1.44, step «Dependence on the
block parameters», second part)

The free vacuum of the step at masses `μ` is the image of the standard Gaussian of `ℝ⁴²` under the rescaling
`g ↦ (σ_j(μ) g_j)`, `σ_j = √𝔳_j`. Composition with the rescaling identifies `L²(vac μ)` with the fixed space
`L²(std)`, and carries the product Hermite basis of every mass to one and the same basis, the one fixed by the
three-term recurrence with unit variances:

* `stdVac`, `sig`, `sc`, `scInv`, `vac_eq_map`, `mpSc`, `mpScInv`: the rescaling and its inverse;
* `Ustd`: the unitary `L²(vac μ) ≅ L²(std)`, `f ↦ f ∘ sc`;
* `RecG`: the three-term recurrence on any probability space; `rec_transport`: the Hermite basis of `vac μ` is carried
  to a basis with the unit recurrence; `rec_unique`: a Hilbert basis with `b₀ = 1` and the recurrence is unique.
-/

@[expose] public section

namespace QEG.PaperVN.FastStd

open MeasureTheory ProbabilityTheory QEG.PaperVN.FastCell QEG.PaperVN.FastHermite QEG.PaperVN.FastMult
  QEG.PaperVN.FastLadder
open scoped NNReal

/-- the standard Gaussian of `ℝ⁴²` -/
noncomputable def stdVac : Measure (Fin 42 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure stdVac := by unfold stdVac; infer_instance

/-- the mode amplitudes `σ_j = √𝔳_j` -/
noncomputable def sig (μτ μS : ℝ) (j : Fin 42) : ℝ := Real.sqrt (modeVar μτ μS j)

/-- the rescaling from the standard Gaussian to the free vacuum -/
noncomputable def sc (μτ μS : ℝ) (g : Fin 42 → ℝ) : Fin 42 → ℝ := fun j => sig μτ μS j * g j

/-- its inverse -/
noncomputable def scInv (μτ μS : ℝ) (z : Fin 42 → ℝ) : Fin 42 → ℝ := fun j => z j / sig μτ μS j

theorem sc_measurable (μτ μS : ℝ) : Measurable (sc μτ μS) := by unfold sc; fun_prop

theorem scInv_measurable (μτ μS : ℝ) : Measurable (scInv μτ μS) := by unfold scInv; fun_prop

/-- **The free vacuum is a rescaled standard Gaussian.** -/
theorem vac_eq_map (μτ μS : ℝ) : vac μτ μS = stdVac.map (sc μτ μS) := by
  unfold vac stdVac sc sig
  rw [Measure.pi_map_pi (fun i => (measurable_const_mul _).aemeasurable)]
  congr 1; funext i
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp only [NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rfl

theorem mpSc (μτ μS : ℝ) : MeasurePreserving (sc μτ μS) stdVac (vac μτ μS) :=
  ⟨sc_measurable μτ μS, (vac_eq_map μτ μS).symm⟩

theorem sig_pos {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j) (j : Fin 42) : 0 < sig μτ μS j :=
  Real.sqrt_pos.mpr (by exact_mod_cast hσ j)

theorem scInv_sc {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j) (g : Fin 42 → ℝ) :
    scInv μτ μS (sc μτ μS g) = g := by
  funext j; unfold scInv sc; field_simp [(sig_pos hσ j).ne']

theorem sc_scInv {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j) (z : Fin 42 → ℝ) :
    sc μτ μS (scInv μτ μS z) = z := by
  funext j; unfold scInv sc; field_simp [(sig_pos hσ j).ne']

theorem mpScInv {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j) :
    MeasurePreserving (scInv μτ μS) (vac μτ μS) stdVac := by
  refine ⟨scInv_measurable μτ μS, ?_⟩
  rw [vac_eq_map, Measure.map_map (scInv_measurable μτ μS) (sc_measurable μτ μS)]
  conv_rhs => rw [← Measure.map_id (μ := stdVac)]
  congr 1
  funext g; exact scInv_sc hσ g

/-- the fixed space `L²(std)` -/
abbrev L2std : Type := Lp ℂ 2 stdVac

/-- **The unitary `L²(vac μ) ≅ L²(std)`**, `f ↦ f ∘ sc`. -/
noncomputable def Ustd {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j) : L2vac μτ μS ≃ₗᵢ[ℂ] L2std :=
  { Lp.compMeasurePreservingₗᵢ ℂ (sc μτ μS) (mpSc μτ μS) with
    invFun := Lp.compMeasurePreservingₗᵢ ℂ (scInv μτ μS) (mpScInv hσ)
    left_inv := fun f => by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (sc μτ μS) (mpSc μτ μS) f) (mpScInv hσ),
        (mpScInv hσ).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (mpSc μτ μS))] with z h1 h2
      change (Lp.compMeasurePreserving (scInv μτ μS) (mpScInv hσ)
        (Lp.compMeasurePreserving (sc μτ μS) (mpSc μτ μS) f) : (Fin 42 → ℝ) → ℂ) z = f z
      rw [h1]
      simp only [Function.comp_apply] at h2 ⊢
      rw [h2, sc_scInv hσ]
    right_inv := fun f => by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (scInv μτ μS) (mpScInv hσ) f) (mpSc μτ μS),
        (mpSc μτ μS).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (mpScInv hσ))] with z h1 h2
      change (Lp.compMeasurePreserving (sc μτ μS) (mpSc μτ μS)
        (Lp.compMeasurePreserving (scInv μτ μS) (mpScInv hσ) f) : (Fin 42 → ℝ) → ℂ) z = f z
      rw [h1]
      simp only [Function.comp_apply] at h2 ⊢
      rw [h2, scInv_sc hσ] }

theorem Ustd_ae {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j) (f : L2vac μτ μS) :
    (Ustd hσ f : (Fin 42 → ℝ) → ℂ) =ᵐ[stdVac] fun g => (f : (Fin 42 → ℝ) → ℂ) (sc μτ μS g) :=
  Lp.coeFn_compMeasurePreserving f (mpSc μτ μS)

/-! ## The recurrence and its uniqueness -/

section Rec

variable {P : Measure (Fin 42 → ℝ)} [IsProbabilityMeasure P]

/-- **The three-term recurrence** with amplitudes `σ` on a probability space of mode coordinates. -/
def RecG (P : Measure (Fin 42 → ℝ)) (σ : Fin 42 → ℝ) (b : HilbertBasis (Fin 42 → ℕ) ℂ (Lp ℂ 2 P)) : Prop :=
  ∀ (j : Fin 42) (k : Fin 42 → ℕ), ∀ᵐ z ∂P,
    (z j : ℂ) * (b k : (Fin 42 → ℝ) → ℂ) z =
      (σ j : ℂ) * ((Real.sqrt (k j) : ℂ) * (b (k - Pi.single j 1) : (Fin 42 → ℝ) → ℂ) z +
        (Real.sqrt (k j + 1) : ℂ) * (b (k + Pi.single j 1) : (Fin 42 → ℝ) → ℂ) z)

theorem quanta_sub_e1 {k : Fin 42 → ℕ} {j : Fin 42} (hk : k j ≠ 0) : quanta (k - e1 j) + 1 = quanta k := by
  conv_rhs => rw [← eq_add_e1 hk]
  rw [quanta_add_e1]

/-- **The Hermite basis is fixed by the recurrence**: two Hilbert bases with the same first vector and the same
recurrence, with positive amplitudes, coincide. -/
theorem rec_unique {σ : Fin 42 → ℝ} (hσ : ∀ j, 0 < σ j) {b b' : HilbertBasis (Fin 42 → ℕ) ℂ (Lp ℂ 2 P)}
    (hb : RecG P σ b) (hb' : RecG P σ b') (h0 : b 0 = b' 0) : b = b' := by
  have key : ∀ n, ∀ k, quanta k = n → b k = b' k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      by_cases hz : k = 0
      · rw [hz]; exact h0
      obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
        by_contra h; push_neg at h; exact hz (funext h)
      set k' := k - e1 j with hkd
      have hq : quanta k' < n := by have := quanta_sub_e1 hj; rw [← hkd] at this; omega
      have e1' : b k' = b' k' := ih _ hq k' rfl
      have e2 : b (k' - Pi.single j 1) = b' (k' - Pi.single j 1) := by
        by_cases h1 : k' j = 0
        · -- then `k' - e_j = k'`
          have : k' - Pi.single j 1 = k' := by
            funext i; by_cases hi : i = j
            · subst hi; simp [Pi.single_apply, h1]
            · simp [Pi.single_apply, hi]
          rw [this]; exact e1'
        · exact ih _ (by have := quanta_sub_e1 (k := k') (j := j) h1; unfold e1 at this; omega) _ rfl
      have hk' : k' + Pi.single j 1 = k := eq_add_e1 hj
      have ra := hb j k'
      have rb := hb' j k'
      have hs : (0 : ℂ) ≠ (σ j : ℂ) * (Real.sqrt (k' j + 1) : ℂ) := by
        have : 0 < σ j * Real.sqrt (k' j + 1) := mul_pos (hσ j) (Real.sqrt_pos.mpr (by positivity))
        exact_mod_cast this.ne
      rw [← hk']
      refine Lp.ext ?_
      filter_upwards [ra, rb] with z ha hb2
      rw [e1', e2] at ha
      have : (σ j : ℂ) * (Real.sqrt (k' j + 1) : ℂ) *
          ((b (k' + Pi.single j 1) : (Fin 42 → ℝ) → ℂ) z - (b' (k' + Pi.single j 1) : (Fin 42 → ℝ) → ℂ) z) = 0 := by
        linear_combination hb2 - ha
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h.symm hs
      · exact sub_eq_zero.mp h
  ext1 k
  exact key _ k rfl

end Rec

/-- the Hermite basis of the vacuum at masses `μ` carried to `L²(std)` -/
noncomputable def bStd {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j)
    (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) : HilbertBasis (Fin 42 → ℕ) ℂ L2std :=
  HilbertBasis.ofRepr ((Ustd hσ).symm.trans b.repr)

theorem bStd_apply {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j)
    (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (k : Fin 42 → ℕ) : bStd hσ b k = Ustd hσ (b k) := by
  rw [← HilbertBasis.repr_symm_single, ← HilbertBasis.repr_symm_single b]
  rfl

theorem bStd_repr {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j)
    (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (f : L2vac μτ μS) :
    (bStd hσ b).repr (Ustd hσ f) = b.repr f := by
  show b.repr ((Ustd hσ).symm (Ustd hσ f)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- **The transported Hermite basis has the unit recurrence.** -/
theorem rec_transport {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j)
    {b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)} (hr : Rec b) : RecG stdVac 1 (bStd hσ b) := by
  intro j k
  have hpull : ∀ k', (bStd hσ b k' : (Fin 42 → ℝ) → ℂ) =ᵐ[stdVac]
      fun g => (b k' : (Fin 42 → ℝ) → ℂ) (sc μτ μS g) := fun k' => by
    rw [bStd_apply]; exact Ustd_ae hσ _
  have hrec := (mpSc μτ μS).quasiMeasurePreserving.ae (hr j k)
  filter_upwards [hpull k, hpull (k - Pi.single j 1), hpull (k + Pi.single j 1), hrec] with g h1 h2 h3 h4
  rw [h1, h2, h3]
  have hs : (sig μτ μS j : ℂ) ≠ 0 := by exact_mod_cast (sig_pos hσ j).ne'
  have e : ((sc μτ μS g j : ℝ) : ℂ) = (sig μτ μS j : ℂ) * (g j : ℂ) := by simp [sc]
  rw [e] at h4
  simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
  apply mul_left_cancel₀ hs
  unfold sig at h4 ⊢
  linear_combination h4

theorem bStd_zero {μτ μS : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j)
    {b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)} (hb0 : b 0 = vacOne μτ μS) :
    bStd hσ b 0 = (memLp_const (1 : ℂ)).toLp _ := by
  rw [bStd_apply, hb0]
  refine Lp.ext ?_
  filter_upwards [Ustd_ae hσ (vacOne μτ μS), (memLp_const (1 : ℂ)).coeFn_toLp (μ := stdVac) (p := 2),
    (mpSc μτ μS).quasiMeasurePreserving.ae ((memLp_const (1 : ℂ)).coeFn_toLp (μ := vac μτ μS) (p := 2))]
    with g h1 h2 h3
  rw [h1, h2]; exact h3

/-- **One basis for all masses**: the Hermite bases of the vacua at any two masses are carried to the same basis of
`L²(std)`. Hence the occupation-number coordinates of a function of the mode coordinates at masses `μ` are those of
its pull-back `f ∘ sc_μ` in one fixed basis. -/
theorem bStd_eq {μτ μS μτ' μS' : ℝ} (hσ : ∀ j, 0 < modeVar μτ μS j) (hσ' : ∀ j, 0 < modeVar μτ' μS' j)
    {b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)} (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
    {b' : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ' μS')} (hb0' : b' 0 = vacOne μτ' μS') (hr' : Rec b') :
    bStd hσ b = bStd hσ' b' :=
  rec_unique (fun _ => one_pos) (rec_transport hσ hr) (rec_transport hσ' hr')
    (by rw [bStd_zero hσ hb0, bStd_zero hσ' hb0'])

end QEG.PaperVN.FastStd
