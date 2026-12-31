module

public import QEG.PaperVN.FastResolventN

/-!
# The Feshbach term of the fast block in the chart (Paper V, Supplement, Lemma S1.44, step «Block step»)

* `v0_eq`: `⟨0|V(u)|0⟩` is the vacuum expectation `Vexp` of the vertex;
* `Vexp_rot`: the vacuum expectation is invariant under the rotations of the shear at real retained field
  (`vertC_rot_real`, `vac_rot`);
* `T_rot`: along a fixed point of the Feshbach map, the Feshbach term `T(u) = ⟨ψ(u), G(u,E(u))φ(u)⟩` is invariant
  at real retained fields, since there `T = v₀ − E` with `E` the variational ground energy (`Egs_rot`);
* `T_chart`: its quartic coefficients along real lines lie in the chart, `8c₄(T(s·X)) = (1/24) Q(Λ(ρ))(X)`
  (holomorphy at `0`, `c4_eq_of_real`, `quartic_in_chart_c4`).
-/

@[expose] public section

namespace QEG.PaperVN.FastTerm

open MeasureTheory Matrix QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite
  QEG.PaperVN.FastCell QEG.PaperVN.FastMult QEG.PaperVN.FastComplex QEG.PaperVN.FastComplexBound
  QEG.PaperVN.FastVertex QEG.N.Gravity.QuarticBeta QEG.PaperVN.EtaRemainder QEG.PaperVN.FastFeshbach
  QEG.PaperVN.FastVariational QEG.PaperVN.FastResolvent QEG.PaperVN.FastWick QEG.PaperVN.FastRot

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
  (u0 u1 u2 : ℝ)

/-- **`⟨0|V(u)|0⟩` is the vacuum expectation of the vertex.** -/
theorem v0_eq (z : Fin 6 → ℂ) : v0 b hb0 hr u0 u1 u2 z = Vexp u0 u1 u2 μτ μS z := by
  unfold v0 Vl Vexp vacOne
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp (μ := vac μτ μS) (p := 2),
    (memLp_vertC b hb0 hr (Lam u0 u1 u2) (wz z)).coeFn_toLp] with y h1 h2
  rw [h1, h2]
  simp

theorem wz_cpx (X : Fin 6 → ℝ) : wz (cpx X) = cpx ((1 / Real.sqrt 8) • X) := by
  simpa using wz_line X 1

include hb0 hr in
/-- **The vacuum expectation is invariant at real retained fields.** -/
theorem Vexp_rot {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : IsShearRot Q) (X : Fin 6 → ℝ) :
    Vexp u0 u1 u2 μτ μS (cpx (Q *ᵥ X)) = Vexp u0 u1 u2 μτ μS (cpx X) := by
  unfold Vexp
  rw [wz_cpx, wz_cpx]
  have hm : Measurable (Rmode Qᵀ) := (mp_rot hQ.transpose μτ μS).measurable
  have hf : AEStronglyMeasurable (vertC (Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • X)))
      ((vac μτ μS).map (Rmode Qᵀ)) := by
    rw [vac_rot hQ.transpose μτ μS]
    exact (memLp_vertC b hb0 hr (Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • X))).aestronglyMeasurable
  calc ∫ y, vertC (Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • (Q *ᵥ X))) y ∂vac μτ μS
      = ∫ y, vertC (Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • X)) (Rmode Qᵀ y) ∂vac μτ μS :=
        integral_congr_ae (ae_of_all _ fun y => vertC_rot_real hQ u0 u1 u2 X y)
    _ = ∫ y, vertC (Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • X)) y ∂((vac μτ μS).map (Rmode Qᵀ)) :=
        (integral_map hm.aemeasurable hf).symm
    _ = _ := by rw [vac_rot hQ.transpose μτ μS]

theorem nc_rot {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : IsShearRot Q) (X : Fin 6 → ℝ) :
    nc (cpx (Q *ᵥ X)) = nc (cpx X) := by
  rw [nc_cpx, nc_cpx]; unfold nrm; rw [rot_dot hQ]

theorem nc_smul_c (s : ℂ) (z : Fin 6 → ℂ) : nc (s • z) = ‖s‖ * nc z := by
  unfold nc absv nrm
  rw [← Real.sqrt_sq (norm_nonneg s), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem real_smul (t : ℝ) (X : Fin 6 → ℝ) : (t : ℂ) • cpx X = cpx (t • X) := by
  funext a; simp [cpx]

theorem rot_smul {Q : Matrix (Fin 6) (Fin 6) ℝ} (t : ℝ) (X : Fin 6 → ℝ) : t • (Q *ᵥ X) = Q *ᵥ (t • X) := by
  rw [mulVec_smul]

variable {G : (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock} {Ef : (Fin 6 → ℂ) → ℂ}

/-- **The Feshbach term is invariant at real retained fields.** -/
theorem T_rot (hSQ : SecondQuant b) (hμ : -(1 / 4) ≤ min μτ μS) (hfix : IsFix b hb0 hr u0 u1 u2 G Ef)
    (hvar : ∀ X : Fin 6 → ℝ, nc (cpx X) ≤ 1 → Ef (cpx X) = (Egs b u0 u1 u2 X : ℂ))
    {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : IsShearRot Q) (X : Fin 6 → ℝ) (hX : nc (cpx X) ≤ 1) :
    Tof b hb0 hr u0 u1 u2 G Ef (cpx (Q *ᵥ X)) = Tof b hb0 hr u0 u1 u2 G Ef (cpx X) := by
  have hQX : nc (cpx (Q *ᵥ X)) ≤ 1 := by rw [nc_rot hQ]; exact hX
  have e : ∀ Y : Fin 6 → ℝ, nc (cpx Y) ≤ 1 →
      Tof b hb0 hr u0 u1 u2 G Ef (cpx Y) = Vexp u0 u1 u2 μτ μS (cpx Y) - (Egs b u0 u1 u2 Y : ℂ) := by
    intro Y hY
    have h := (hfix _ hY).2
    rw [hvar Y hY, v0_eq] at h
    linear_combination h
  rw [e _ hQX, e _ hX, Vexp_rot b hb0 hr u0 u1 u2 hQ X, Egs_rot b hSQ hQ hμ u0 u1 u2 X]

/-- **The quartic part of the Feshbach term lies in the chart.** -/
theorem T_chart (hSQ : SecondQuant b) (hμ : -(1 / 4) ≤ min μτ μS) (hfix : IsFix b hb0 hr u0 u1 u2 G Ef)
    (hvar : ∀ X : Fin 6 → ℝ, nc (cpx X) ≤ 1 → Ef (cpx X) = (Egs b u0 u1 u2 X : ℂ))
    (han : AnalyticAt ℂ (Tof b hb0 hr u0 u1 u2 G Ef) 0) :
    ∃ ρ : Fin 3 → ℝ, ∀ X, 8 * c4 (fun s => Tof b hb0 hr u0 u1 u2 G Ef (s • cpx X)) =
      1 / 24 * QEG.PaperVN.QuarticStep.Qf (Lam (ρ 0) (ρ 1) (ρ 2)) X := by
  refine quartic_in_chart_c4 han fun Q hQ X => ?_
  set ε : ℝ := 1 / (nc (cpx X) + 1)
  have hn := nc_nonneg (cpx X)
  have hε : 0 < ε := by positivity
  refine c4_eq_of_real han X (Q *ᵥ X) hε fun t ht => ?_
  rw [real_smul, real_smul, rot_smul]
  refine T_rot b hb0 hr u0 u1 u2 hSQ hμ hfix hvar hQ (t • X) ?_
  rw [← real_smul, nc_smul_c]
  · calc ‖(t : ℂ)‖ * nc (cpx X) ≤ ε * (nc (cpx X) + 1) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul ht.le (by linarith) hn hε.le
      _ = 1 := by simp only [ε]; field_simp

end QEG.PaperVN.FastTerm
