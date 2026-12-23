module

public import QEG.PaperI.StaticSource
public import QEG.Tail2

/-!
# Paper I, Proposition «Universal infrared static Green tail», (i), the mixed components

The mixed part `J^{ui}` of the source `J = 𝕂h` of the realization, for a static field whose source is spatially
compactly supported, is a static conserved current (`realization_static_current`): `∂_i J^{iu} = 0`, the component
`ν = u` of (i), from the Noether–Bianchi identity of the realization (`realization_source_conserved`). With
`realization_static_stress` (`ν` spatial) this is (i) for every component.
-/

@[expose] public section

namespace QEG.PaperI

open Symplectic Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Density

local notation "W" n => EuclideanSpace ℝ (Idx n)

namespace AnalyticRealization

variable {M : CarrierModel}

/-- The symmetrized mixed component `J^{ui}` of the realization's source at the slice `t = 0`. -/
noncomputable def staticP
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (e : Idx 2 ≃ Fin 4) (h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (srcJ cd e h (0, WithLp.toLp 2 x) (eP (e.symm i.succ, e.symm 0)) +
    srcJ cd e h (0, WithLp.toLp 2 x) (eP (e.symm 0, e.symm i.succ))) / 2

/-- **(i), `ν = u`: the mixed part of a static source is a conserved current.** -/
theorem realization_static_current (R : AnalyticRealization M 2) (hU : Cited.SymbolUnique (W 2))
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (hcd : densitySym cd = R.K) (e : Idx 2 ≃ Fin 4)
    {h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hstat : ∀ p (s : ℝ), h (p + (s, 0)) = h p)
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hJK : ∀ x : Fin 3 → ℝ, x ∉ K → ∀ i j, srcJ cd e h (0, WithLp.toLp 2 x) (eP (i, j)) + srcJ cd e h (0, WithLp.toLp 2 x) (eP (j, i)) = 0) :
    QEG.Tail.StaticCurrent K (staticP cd e h) := by
  have hJs := srcJ_smooth cd e hh
  -- the source is time invariant
  have hd2inv : ∀ μ ν, ∀ p (s : ℝ), d2 h μ ν (p + (s, 0)) = d2 h μ ν p := by
    intro μ ν p s
    unfold d2
    have h1 : ∀ p (s : ℝ), (fun q => fderiv ℝ h q (dirv ν)) (p + (s, 0)) =
        (fun q => fderiv ℝ h q (dirv ν)) p := apply_time_invariant hstat (dirv ν)
    rw [fderiv_time_invariant h1 s p]
  have hJinv : ∀ q, ∀ p (s : ℝ), srcJ cd e h (p + (s, 0)) q = srcJ cd e h p q := by
    intro q p s; simp only [srcJ, hd2inv]
  have hJt : ∀ q p, fderiv ℝ (fun p => srcJ cd e h p q) p (dirv 0) = 0 := fun q p =>
    time_deriv_zero ((hJs q).differentiable (by simp)) (hJinv q) p
  -- the spatial chain rule
  have hchain : ∀ q (x : Fin 3 → ℝ) (l : Fin 3),
      fderiv ℝ (fun y => srcJ cd e h ((0 : ℝ), WithLp.toLp 2 y) q) x (QEG.Moments.e l) =
        fderiv ℝ (fun p => srcJ cd e h p q) ((0 : ℝ), WithLp.toLp 2 x) (dirv l.succ) := by
    intro q x l
    have := (((hJs q).differentiable (by simp)) _).hasFDerivAt.comp x (slice_hasFDerivAt x)
    simp only [Function.comp_def] at this
    rw [this.fderiv, ContinuousLinearMap.comp_apply, slice_dir]
  refine ⟨hK, fun j => ?_, fun x j hx => ?_, fun x => ?_⟩
  · unfold staticP
    have hsl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y : Fin 3 → ℝ => ((0 : ℝ), WithLp.toLp 2 y) :=
      contDiff_const.prodMk (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff
    exact ((((hJs _).comp hsl).add ((hJs _).comp hsl)).div_const 2).of_le (by simp)
  · simp only [staticP, hJK x hx]; norm_num
  · -- conservation
    have hcons := realization_source_conserved R hU cd hcd e hh ((0 : ℝ), WithLp.toLp 2 x)
      (eι (e.symm 0))
    have hfd : ∀ ρ, ∑ q, relabCoeff (e.symm ρ) q (eι (e.symm 0)) *
        fderiv ℝ (fun p => euler (fun μ ν => symCoeff cd (e.symm μ) (e.symm ν))
          (fun μ ν => d2 h μ ν p) q) ((0 : ℝ), WithLp.toLp 2 x) (dirv ρ) =
        fderiv ℝ (fun p => srcJ cd e h p (eP (e.symm ρ, e.symm 0))) ((0 : ℝ), WithLp.toLp 2 x) (dirv ρ) +
        fderiv ℝ (fun p => srcJ cd e h p (eP (e.symm 0, e.symm ρ))) ((0 : ℝ), WithLp.toLp 2 x) (dirv ρ) := by
      intro ρ
      rw [relab_sum]
      simp only [Equiv.symm_apply_apply]
      rfl
    simp only [hfd] at hcons
    rw [Fin.sum_univ_succ] at hcons
    simp only [hJt, add_zero, zero_add] at hcons
    have hS : ∀ l, fderiv ℝ (fun y => staticP cd e h y l) x (QEG.Moments.e l) =
        (fderiv ℝ (fun p => srcJ cd e h p (eP (e.symm l.succ, e.symm 0))) ((0 : ℝ), WithLp.toLp 2 x) (dirv l.succ) +
          fderiv ℝ (fun p => srcJ cd e h p (eP (e.symm 0, e.symm l.succ))) ((0 : ℝ), WithLp.toLp 2 x) (dirv l.succ)) / 2 := by
      intro l
      have hsl : Differentiable ℝ fun y : Fin 3 → ℝ => ((0 : ℝ), WithLp.toLp 2 y) :=
        fun y => (slice_hasFDerivAt y).differentiableAt
      have d1 : ∀ q, DifferentiableAt ℝ (fun y => srcJ cd e h ((0 : ℝ), WithLp.toLp 2 y) q) x :=
        fun q => (((hJs q).differentiable (by simp)).comp hsl) x
      have hd := HasFDerivAt.const_mul (HasFDerivAt.add
        (d1 (eP (e.symm l.succ, e.symm 0))).hasFDerivAt
        (d1 (eP (e.symm 0, e.symm l.succ))).hasFDerivAt) (1 / 2 : ℝ)
      have hfun : (fun y => staticP cd e h y l) = fun y => (1 / 2 : ℝ) *
          ((fun y => srcJ cd e h ((0 : ℝ), WithLp.toLp 2 y) (eP (e.symm l.succ, e.symm 0))) +
            (fun y => srcJ cd e h ((0 : ℝ), WithLp.toLp 2 y) (eP (e.symm 0, e.symm l.succ)))) y := by
        funext y; simp only [staticP, Pi.add_apply]; ring
      rw [hfun, hd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
      rw [hchain, hchain]; ring
    rw [Finset.sum_congr rfl (fun l _ => hS l), ← Finset.sum_div, div_eq_zero_iff]
    left
    exact hcons


/-- **Proposition «Universal infrared static Green tail» on the realization** (l. 3229). For a static field `h` whose
source `J = 𝕂h` vanishes outside the ball of radius `r`:
(i) the source is conserved in every component, so `∫ J^{ij} = 0`, `∫ x^m J^{ij} = 0` and `∫ J^{ui} = 0`;
(iii) the response, which (ii) defines by its Fourier symbol `(J̃^{uu} + γ_{ij}J̃^{ij}) / (2z|k|²)` (`Tail.static_response`)
and which is therefore the Newtonian convolution `φ = (8πz)⁻¹ ∫ (J^{uu} + J^{ii}) / |x − y|` (inverse Fourier transform
of `|k|⁻²` in three dimensions, cited), has the tail `Q₀ / (8πz r)` with an `O(r⁻²)` remainder;
(iv) the vector and TT responses have no `1/r` tail. No decay of the response is supposed: it is that of the Newtonian
convolution of a compactly supported source. -/
theorem static_green_tail (R : AnalyticRealization M 2) (hU : Cited.SymbolUnique (W 2))
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (hcd : densitySym cd = R.K) (e : Idx 2 ≃ Fin 4)
    {h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hstat : ∀ p (s : ℝ), h (p + (s, 0)) = h p)
    {r : ℝ} (hr : 0 < r) (hball : ∀ x : Fin 3 → ℝ, r < ‖WithLp.toLp 2 x‖ → ∀ q, srcJ cd e h (0, WithLp.toLp 2 x) q = 0)
    {z : ℝ} (hz : 0 < z) :
    (∀ i j, ∫ x, staticS cd e h x i j = 0) ∧ (∀ m i j, ∫ x, x m * staticS cd e h x i j = 0) ∧
    (∀ i, ∫ x, staticP cd e h x i = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), 2 * r ≤ ‖x‖ →
      |(1 / (8 * Real.pi * z)) * (∫ y : EuclideanSpace ℝ (Fin 3), (staticRho cd e h (WithLp.ofLp y) + ∑ i, staticS cd e h (WithLp.ofLp y) i i) / ‖x - y‖) -
        (∫ y, staticRho cd e h y) / (8 * Real.pi * z * ‖x‖)| ≤
      2 * r * (∫ y : EuclideanSpace ℝ (Fin 3), |staticRho cd e h (WithLp.ofLp y) + ∑ i, staticS cd e h (WithLp.ofLp y) i i|) / (8 * Real.pi * z * ‖x‖ ^ 2)) ∧
    (∀ i (x : EuclideanSpace ℝ (Fin 3)), 2 * r ≤ ‖x‖ →
      |∫ y : EuclideanSpace ℝ (Fin 3), staticP cd e h (WithLp.ofLp y) i / ‖x - y‖| ≤
        2 * r * (∫ y : EuclideanSpace ℝ (Fin 3), |staticP cd e h (WithLp.ofLp y) i|) / ‖x‖ ^ 2) ∧
    (∀ i j (x : EuclideanSpace ℝ (Fin 3)), 2 * r ≤ ‖x‖ →
      |∫ y : EuclideanSpace ℝ (Fin 3), staticS cd e h (WithLp.ofLp y) i j / ‖x - y‖| ≤
        6 * r ^ 2 * (∫ y : EuclideanSpace ℝ (Fin 3), |staticS cd e h (WithLp.ofLp y) i j|) / ‖x‖ ^ 3) := by
  set K : Set (Fin 3 → ℝ) := (WithLp.toLp 2) ⁻¹' Metric.closedBall 0 r
  have hK : IsCompact K := by
    have : K = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) '' Metric.closedBall 0 r := by
      ext x; simp only [K, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_image]
      exact ⟨fun hx => ⟨WithLp.toLp 2 x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rw [← hyx]; simpa using hy⟩
    rw [this]; exact (isCompact_closedBall 0 r).image (PiLp.continuous_ofLp 2 _)
  have hout : ∀ x, x ∉ K → r < ‖WithLp.toLp 2 x‖ := fun x hx => by
    simpa [K] using hx
  have hJK : ∀ x : Fin 3 → ℝ, x ∉ K → ∀ i j, srcJ cd e h (0, WithLp.toLp 2 x) (eP (i, j)) +
      srcJ cd e h (0, WithLp.toLp 2 x) (eP (j, i)) = 0 := fun x hx i j => by
    rw [hball x (hout x hx), hball x (hout x hx), add_zero]
  have hS := realization_static_stress R hU cd hcd e hh hstat K hK hJK
  have hP := realization_static_current R hU cd hcd e hh hstat K hK hJK
  have hρc := staticRho_continuous cd e hh
  have hsupp : ∀ x : Fin 3 → ℝ, r < ‖WithLp.toLp 2 x‖ → staticRho cd e h x = 0 ∧ ∀ i, staticS cd e h x i i = 0 :=
    fun x hx => ⟨by simp [staticRho, hball x hx], fun i => by simp [staticS, hball x hx]⟩
  refine ⟨QEG.Tail.virial_zero hS, QEG.Tail.virial_first hS, QEG.Tail.current_zero hP,
    fun x hx => QEG.Tail.static_tail hS hρc hr hsupp z hz x hx,
    fun i x hx => QEG.Tail.vector_tail hP hr (fun y hy j => by simp [staticP, hball y hy]) i x hx,
    fun i j x hx => QEG.Tail.tt_tail hS hr (fun y hy i j => by simp [staticS, hball y hy]) i j x hx⟩

/-- **(ii): the static scalar `φ = h(u,u)` is relabelling invariant**: at a static covector (`k_u = 0`) the
relabelling `h ↦ h + k ⊙ ξ` changes `h(u,u)` by `2 k_u ξ_u = 0`. -/
theorem static_scalar_invariant {ι : Type*} (k ξ : ι → ℝ) (u : ι) (hk : k u = 0) :
    QEG.FPGeneral.gaugeM k ξ u u = 0 := by
  simp [QEG.FPGeneral.gaugeM, Matrix.vecMulVec_apply, hk]

end AnalyticRealization

end QEG.PaperI
