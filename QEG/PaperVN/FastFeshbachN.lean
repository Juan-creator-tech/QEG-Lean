module

public import QEG.PaperVN.FastComplexBoundN
public import QEG.PaperVN.FastVariationalN

/-!
# The rank-one Feshbach map of the fast block at complex retained field (Paper V, Supplement, Lemma S1.44, step
«Rank-one Feshbach map»)

Part 1: the vacuum vectors at a complex retained field `u` (`|u| ≤ 1`, collective field `w = u/√8`).

* `wz`, `nc_wz`: the field of the vertex, of norm `|u|/√8`;
* `Vl`, `v0`, `psi`, `phi`: `V(u)|0⟩` in `L²(vac)`, `⟨0|V(u)|0⟩`, and in the Fock space `ψ = V(u)†|0⟩`,
  `φ = QV(u)|0⟩`;
* `vac_bounds`: `‖ψ‖, ‖φ‖, |v₀| ≤ a := (18g)·8·√M` at every `|u| ≤ 1` (`vac_vectorC`).
-/

@[expose] public section

namespace QEG.PaperVN.FastFeshbach

open MeasureTheory QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite QEG.PaperVN.FastCell
  QEG.PaperVN.FastMult QEG.PaperVN.FastComplex QEG.PaperVN.FastComplexBound QEG.PaperVN.FastVertex
  QEG.N.Gravity.QuarticBeta QEG.PaperVN.EtaRemainder

/-- the field of the vertex at retained field `u`: `w = u/√8` -/
noncomputable def wz (z : Fin 6 → ℂ) : Fin 6 → ℂ := ((1 / Real.sqrt 8 : ℝ) : ℂ) • z

theorem nc_smul (c : ℝ) (hc : 0 ≤ c) (z : Fin 6 → ℂ) : nc ((c : ℂ) • z) = c * nc z := by
  unfold nc absv nrm
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  congr 1
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Finset.mul_sum, abs_of_nonneg hc]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem nc_wz {z : Fin 6 → ℂ} (hz : nc z ≤ 1) : nc (wz z) ≤ 1 / Real.sqrt 8 := by
  unfold wz
  rw [nc_smul _ (by positivity)]
  have : 0 < 1 / Real.sqrt 8 := by positivity
  nlinarith [nc_nonneg z]

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
  (u0 u1 u2 : ℝ)

/-- `V(u)|0⟩` in `L²` of the free vacuum -/
noncomputable def Vl (z : Fin 6 → ℂ) : L2vac μτ μS :=
  (memLp_vertC b hb0 hr (Lam u0 u1 u2) (wz z)).toLp _

/-- `⟨0|V(u)|0⟩` -/
noncomputable def v0 (z : Fin 6 → ℂ) : ℂ := inner ℂ (vacOne μτ μS) (Vl b hb0 hr u0 u1 u2 z)

/-- `ψ = V(u)†|0⟩` in the Fock space -/
noncomputable def psi (z : Fin 6 → ℂ) : Fock :=
  b.repr ((memLp_conj (memLp_vertC b hb0 hr (Lam u0 u1 u2) (wz z))).toLp _)

/-- `φ = QV(u)|0⟩` in the Fock space -/
noncomputable def phi (z : Fin 6 → ℂ) : Fock :=
  b.repr (Vl b hb0 hr u0 u1 u2 z - v0 b hb0 hr u0 u1 u2 z • vacOne μτ μS)

/-- the vacuum constant `a` of the lemma -/
noncomputable def aconst (μτ μS g : ℝ) : ℝ :=
  Real.sqrt ((18 * g) ^ 2 * 64 * (5760 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 4 +
    24 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 2 + 1 / 16))

/-- **The vacuum vectors at every complex retained field `|u| ≤ 1`**: `‖ψ‖, ‖φ‖, |v₀| ≤ a`, and `φ ⟂ |0⟩`. -/
theorem vac_bounds (hμ : -(1 / 4) ≤ min μτ μS) (hχ : ChiSq6) {g : ℝ} (hg : 0 ≤ g) (h0 : |u0| ≤ 9 * g)
    (h1 : |u1| ≤ 6 * g) (h2 : |u2| ≤ g) {z : Fin 6 → ℂ} (hz : nc z ≤ 1) :
    ‖psi b hb0 hr u0 u1 u2 z‖ ≤ aconst μτ μS g ∧ ‖phi b hb0 hr u0 u1 u2 z‖ ≤ aconst μτ μS g ∧
      ‖v0 b hb0 hr u0 u1 u2 z‖ ≤ aconst μτ μS g ∧ phi b hb0 hr u0 u1 u2 z 0 = 0 := by
  have hm := memLp_vertC b hb0 hr (Lam u0 u1 u2) (wz z)
  have hI := (vac_vectorC hμ hχ hg h0 h1 h2 (nc_wz hz)).2
  have hVA : ‖Vl b hb0 hr u0 u1 u2 z‖ ≤ aconst μτ μS g := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold Vl
    rw [norm_sq_toLp]; exact hI
  have hone : ‖vacOne μτ μS‖ = 1 := by rw [← hb0]; exact b.orthonormal.1 0
  obtain ⟨hp, hpo⟩ := proj_unit hone (Vl b hb0 hr u0 u1 u2 z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold psi
    rw [LinearIsometryEquiv.norm_map]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_toLp]; simpa using hI
  · unfold phi; rw [LinearIsometryEquiv.norm_map]; exact hp.trans hVA
  · calc ‖v0 b hb0 hr u0 u1 u2 z‖ ≤ ‖vacOne μτ μS‖ * ‖Vl b hb0 hr u0 u1 u2 z‖ := norm_inner_le_norm _ _
      _ ≤ aconst μτ μS g := by rw [hone, one_mul]; exact hVA
  · unfold phi; rw [b.repr_apply_apply, hb0]; exact hpo

/-! ## The Feshbach fixed point -/

/-- **The rank-one Feshbach map has a unique fixed point in the disc** (contraction mapping principle). With
`‖ψ‖, ‖φ‖, |v₀| ≤ a ≤ 3·10³γ`, a family `G(E)` with `‖G(E)‖ ≤ 1.67` on `|E| ≤ 1/4` and the first resolvent identity
`G(E) − G(E') = (E − E')G(E)G(E')`, the map `E ↦ v₀ − ⟨ψ, G(E)φ⟩` has exactly one fixed point with `|E| ≤ 1/4`. -/
theorem feshbach_fixed' {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a ≤ 1e-80) (ψ φ : Hs) (v : ℂ) (hψ : ‖ψ‖ ≤ a) (hφ : ‖φ‖ ≤ a)
    (hv : ‖v‖ ≤ a) (G : ℂ → Hs →L[ℂ] Hs) (hG : ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ‖G E‖ ≤ 1.67)
    (hres : ∀ E E' : ℂ, ‖E‖ ≤ 1 / 4 → ‖E'‖ ≤ 1 / 4 → G E - G E' = (E - E') • (G E).comp (G E')) :
    ∃! E : ℂ, ‖E‖ ≤ 1 / 4 ∧ E = v - inner ℂ ψ (G E φ) := by
  obtain ⟨hself, hlip⟩ := feshbach_contraction' a ha0 ha
  set B := Metric.closedBall (0 : ℂ) (1 / 4)
  have hB : ∀ E : B, ‖(E : ℂ)‖ ≤ 1 / 4 := fun E => by simpa [B] using E.2
  have hbd : ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ‖inner ℂ ψ (G E φ)‖ ≤ 1.67 * a ^ 2 := by
    intro E hE
    calc ‖inner ℂ ψ (G E φ)‖ ≤ ‖ψ‖ * ‖G E φ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖G E‖ * ‖φ‖) := by gcongr; exact (G E).le_opNorm _
      _ ≤ a * (1.67 * a) := by gcongr; exact hG E hE
      _ = 1.67 * a ^ 2 := by ring
  have hmaps : ∀ E : B, v - inner ℂ ψ (G E φ) ∈ B := by
    intro E
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    have := hbd E (hB E)
    calc ‖v - inner ℂ ψ (G E φ)‖ ≤ ‖v‖ + ‖inner ℂ ψ (G E φ)‖ := norm_sub_le _ _
      _ ≤ a + 1.67 * a ^ 2 := add_le_add hv this
      _ ≤ 1 / 4 := hself.le
  set F : B → B := fun E => ⟨v - inner ℂ ψ (G E φ), hmaps E⟩
  set K : NNReal := ⟨1.67 ^ 2 * a ^ 2, by positivity⟩
  have hKv : (K : ℝ) = 1.67 ^ 2 * a ^ 2 := rfl
  have hK : K < 1 := NNReal.coe_lt_coe.mp (by rw [hKv, NNReal.coe_one]; exact hlip)
  have hcon : ContractingWith K F := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun E E' => ?_⟩
    show dist (v - inner ℂ ψ (G E φ)) (v - inner ℂ ψ (G E' φ)) ≤ K * dist E E'
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← inner_sub_right,
      ← ContinuousLinearMap.sub_apply, hres E' E (hB E') (hB E)]
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, ContinuousLinearMap.comp_apply]
    have h1 : ‖inner ℂ ψ (G E' (G E φ))‖ ≤ 1.67 ^ 2 * a ^ 2 := by
      calc ‖inner ℂ ψ (G E' (G E φ))‖ ≤ ‖ψ‖ * ‖G E' (G E φ)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖G E'‖ * (‖G E‖ * ‖φ‖)) := by
            gcongr
            exact ((G E').le_opNorm _).trans (by gcongr; exact (G E).le_opNorm _)
        _ ≤ a * (1.67 * (1.67 * a)) := by
            gcongr
            · exact hG E' (hB E')
            · exact hG E (hB E)
        _ = 1.67 ^ 2 * a ^ 2 := by ring
    rw [show ‖(E' : ℂ) - E‖ = ‖(E : ℂ) - E'‖ by rw [norm_sub_rev]]
    calc ‖(E : ℂ) - E'‖ * ‖inner ℂ ψ (G E' (G E φ))‖ ≤ ‖(E : ℂ) - E'‖ * (1.67 ^ 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by rw [hKv]; ring
  haveI : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  haveI : CompleteSpace B := (Metric.isClosed_closedBall.completeSpace_coe)
  obtain ⟨E, hE, huniq⟩ := feshbach_fixed_unique hcon
  refine ⟨E, ⟨hB E, ?_⟩, ?_⟩
  · have := congrArg Subtype.val hE; exact this.symm
  · rintro E' ⟨hE', hfix⟩
    have h := huniq ⟨E', by simpa [B] using hE'⟩ (Subtype.ext hfix.symm)
    exact congrArg Subtype.val h


/-- the fixed point for vacuum vectors bounded by `3·10³γ` -/
theorem feshbach_fixed {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] (γ a : ℝ) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 5.228e-96) (ha0 : 0 ≤ a) (ha : a ≤ 3e3 * γ) (ψ φ : Hs) (v : ℂ) (hψ : ‖ψ‖ ≤ a) (hφ : ‖φ‖ ≤ a)
    (hv : ‖v‖ ≤ a) (G : ℂ → Hs →L[ℂ] Hs) (hG : ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ‖G E‖ ≤ 1.67)
    (hres : ∀ E E' : ℂ, ‖E‖ ≤ 1 / 4 → ‖E'‖ ≤ 1 / 4 → G E - G E' = (E - E') • (G E).comp (G E')) :
    ∃! E : ℂ, ‖E‖ ≤ 1 / 4 ∧ E = v - inner ℂ ψ (G E φ) :=
  feshbach_fixed' a ha0 (by nlinarith) ψ φ v hψ hφ hv G hG hres

end QEG.PaperVN.FastFeshbach
