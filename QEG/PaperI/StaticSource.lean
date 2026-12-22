module

public import QEG.PaperI.RealizationNoether
public import QEG.Tail
public import QEG.PaperI.GreenTailComposed

/-!
# Paper I, Proposition «Universal infrared static Green tail»: the static stress of the realization

For a static smooth field `h` of the realization, spatially compactly supported, the spatial part of
the source `J = 𝕂h` of the realization's Euler operator, symmetrized, is a static stress in the sense
of `Tail.StaticStress`: `C¹`, compactly supported, symmetric, and conserved, `∂_l S^{lj} = 0`. The
conservation is the Noether–Bianchi identity of the realization (`realization_source_conserved`)
with the time derivative dropped.
-/

@[expose] public section

namespace QEG.PaperI

open Symplectic Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Density

local notation "W" n => EuclideanSpace ℝ (Idx n)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The time translation `p ↦ p + (s, 0)`. -/
theorem fderiv_time_invariant {f : ST → X} (hf : ∀ p (s : ℝ), f (p + (s, 0)) = f p) (s : ℝ)
    (p : ST) : fderiv ℝ f (p + (s, 0)) = fderiv ℝ f p := by
  have e : f = fun q => f (q + (s, 0)) := funext fun q => (hf q s).symm
  conv_rhs => rw [e]
  rw [fderiv_comp_add_right]

theorem apply_time_invariant {f : ST → X} (hf : ∀ p (s : ℝ), f (p + (s, 0)) = f p) (v : ST) :
    ∀ p (s : ℝ), (fun q => fderiv ℝ f q v) (p + (s, 0)) = (fun q => fderiv ℝ f q v) p :=
  fun p s => by simp only [fderiv_time_invariant hf s p]

/-- A differentiable time-invariant function has zero time derivative. -/
theorem time_deriv_zero {g : ST → ℝ} (hg : Differentiable ℝ g)
    (hinv : ∀ p (s : ℝ), g (p + (s, 0)) = g p) (p : ST) : fderiv ℝ g p (dirv 0) = 0 := by
  have hl : HasDerivAt (fun s : ℝ => p + s • dirv 0) (dirv 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dirv 0)).const_add p
  have h1 : HasDerivAt (fun s : ℝ => g (p + s • dirv 0)) (fderiv ℝ g p (dirv 0)) 0 := by
    have := (hg (p + (0 : ℝ) • dirv 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [zero_smul, add_zero] at this
    exact this
  have hc : (fun s : ℝ => g (p + s • dirv 0)) = fun _ => g p := by
    funext s
    have : s • dirv 0 = ((s, 0) : ST) := by simp [dirv]
    rw [this, hinv]
  rw [hc] at h1
  exact h1.unique (hasDerivAt_const 0 _)

/-- Derivatives of a function vanishing on an open set vanish there. -/
theorem d2_eq_zero_of_open {m : ℕ} {h : ST → Fin m → ℝ} {U : Set ST} (hU : IsOpen U)
    (h0 : ∀ q ∈ U, h q = 0) {p : ST} (hp : p ∈ U) (μ ν : Fin 4) : d2 h μ ν p = 0 := by
  have hev : ∀ q ∈ U, h =ᶠ[nhds q] fun _ => 0 := fun q hq => by
    filter_upwards [hU.mem_nhds hq] with r hr using h0 r hr
  have hin : (fun q => fderiv ℝ h q (dirv ν)) =ᶠ[nhds p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    rw [(hev q hq).fderiv_eq]; simp
  unfold d2
  rw [hin.fderiv_eq]; simp

namespace AnalyticRealization

variable {M : CarrierModel}

/-- The source `J = 𝕂h` of the realization. -/
noncomputable def srcJ
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (e : Idx 2 ≃ Fin 4) (h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ) (p : ST)
    (q : Fin (Fintype.card (Idx 2 × Idx 2))) : ℝ :=
  euler (fun μ ν => symCoeff cd (e.symm μ) (e.symm ν)) (fun μ ν => d2 h μ ν p) q

theorem srcJ_smooth
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (e : Idx 2 ≃ Fin 4) {h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p => srcJ cd e h p q := by
  unfold srcJ euler
  refine (ContDiff.sum fun μ _ => ContDiff.sum fun ν _ => ContDiff.sum fun b _ =>
    contDiff_const.mul ((contDiff_pi.1 (d2_smooth hh μ ν)) b)).neg

/-- `Σ_q 𝒟^ρ_{qc} f_q = f_{(ρ,c)} + f_{(c,ρ)}`. -/
theorem relab_sum (ρ : Idx 2) (c : Fin (Fintype.card (Idx 2))) (f : Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ) :
    ∑ q, relabCoeff ρ q c * f q = f (eP (ρ, eι.symm c)) + f (eP (eι.symm c, ρ)) := by
  classical
  rw [← Equiv.sum_comp eP]
  simp only [relabCoeff, Equiv.symm_apply_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul]
  congr 1
  · rw [Finset.sum_eq_single (ρ, eι.symm c)]
    · simp
    · rintro ⟨a, b⟩ _ hne
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hne (by simp [h1, h2])
    · simp
  · rw [Finset.sum_eq_single (eι.symm c, ρ)]
    · simp
    · rintro ⟨a, b⟩ _ hne
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hne (by simp [h1, h2])
    · simp

/-- The symmetrized spatial stress of the realization's source at the slice `t = 0`. -/
noncomputable def staticS
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (e : Idx 2 ≃ Fin 4) (h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (srcJ cd e h (0, WithLp.toLp 2 x) (eP (e.symm i.succ, e.symm j.succ)) +
    srcJ cd e h (0, WithLp.toLp 2 x) (eP (e.symm j.succ, e.symm i.succ))) / 2

theorem slice_hasFDerivAt (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => ((0 : ℝ), WithLp.toLp 2 y))
      ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap) x := by
  exact (hasFDerivAt_const _ x).prodMk
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt

theorem slice_dir (l : Fin 3) :
    ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap)
      (QEG.Moments.e l) = dirv l.succ := by
  ext k
  · simp [dirv]
  · simp [dirv, QEG.Moments.e, PiLp.single_apply, Pi.single_apply]

/-- **The static stress of the realization.** -/
theorem realization_static_stress (R : AnalyticRealization M 2) (hU : Cited.SymbolUnique (W 2))
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (hcd : densitySym cd = R.K) (e : Idx 2 ≃ Fin 4)
    {h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hstat : ∀ p (s : ℝ), h (p + (s, 0)) = h p)
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hKh : ∀ (t : ℝ) (x : Fin 3 → ℝ), x ∉ K → h (t, WithLp.toLp 2 x) = 0) :
    QEG.Tail.StaticStress K (staticS cd e h) := by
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
  refine ⟨hK, fun i j => ?_, fun x i j hx => ?_, fun x i j => ?_, fun x j => ?_⟩
  · unfold staticS
    have hsl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y : Fin 3 → ℝ => ((0 : ℝ), WithLp.toLp 2 y) :=
      contDiff_const.prodMk (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff
    exact ((((hJs _).comp hsl).add ((hJs _).comp hsl)).div_const 2).of_le (by simp)
  · -- off `K` the field vanishes on an open set
    set U : Set ST := {p | WithLp.ofLp p.2 ∉ K}
    have hUo : IsOpen U := hK.isClosed.isOpen_compl.preimage
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    have h0 : ∀ q ∈ U, h q = 0 := fun q hq => by
      have := hKh q.1 (WithLp.ofLp q.2) hq
      simpa using this
    have hp : ((0 : ℝ), WithLp.toLp 2 x) ∈ U := by simpa [U] using hx
    simp only [staticS, srcJ, euler, d2_eq_zero_of_open hUo h0 hp]
    simp
  · simp only [staticS]; ring
  · -- conservation
    have hcons := realization_source_conserved R hU cd hcd e hh ((0 : ℝ), WithLp.toLp 2 x)
      (eι (e.symm j.succ))
    have hfd : ∀ ρ, ∑ q, relabCoeff (e.symm ρ) q (eι (e.symm j.succ)) *
        fderiv ℝ (fun p => euler (fun μ ν => symCoeff cd (e.symm μ) (e.symm ν))
          (fun μ ν => d2 h μ ν p) q) ((0 : ℝ), WithLp.toLp 2 x) (dirv ρ) =
        fderiv ℝ (fun p => srcJ cd e h p (eP (e.symm ρ, e.symm j.succ))) ((0 : ℝ), WithLp.toLp 2 x) (dirv ρ) +
        fderiv ℝ (fun p => srcJ cd e h p (eP (e.symm j.succ, e.symm ρ))) ((0 : ℝ), WithLp.toLp 2 x) (dirv ρ) := by
      intro ρ
      rw [relab_sum]
      simp only [Equiv.symm_apply_apply]
      rfl
    simp only [hfd] at hcons
    rw [Fin.sum_univ_succ, hJt, hJt, zero_add] at hcons
    have hS : ∀ l, fderiv ℝ (fun y => staticS cd e h y l j) x (QEG.Moments.e l) =
        (fderiv ℝ (fun p => srcJ cd e h p (eP (e.symm l.succ, e.symm j.succ))) ((0 : ℝ), WithLp.toLp 2 x) (dirv l.succ) +
          fderiv ℝ (fun p => srcJ cd e h p (eP (e.symm j.succ, e.symm l.succ))) ((0 : ℝ), WithLp.toLp 2 x) (dirv l.succ)) / 2 := by
      intro l
      have hsl : Differentiable ℝ fun y : Fin 3 → ℝ => ((0 : ℝ), WithLp.toLp 2 y) :=
        fun y => (slice_hasFDerivAt y).differentiableAt
      have d1 : ∀ q, DifferentiableAt ℝ (fun y => srcJ cd e h ((0 : ℝ), WithLp.toLp 2 y) q) x :=
        fun q => (((hJs q).differentiable (by simp)).comp hsl) x
      have hd := HasFDerivAt.const_mul (HasFDerivAt.add
        (d1 (eP (e.symm l.succ, e.symm j.succ))).hasFDerivAt
        (d1 (eP (e.symm j.succ, e.symm l.succ))).hasFDerivAt) (1 / 2 : ℝ)
      have hfun : (fun y => staticS cd e h y l j) = fun y => (1 / 2 : ℝ) *
          ((fun y => srcJ cd e h ((0 : ℝ), WithLp.toLp 2 y) (eP (e.symm l.succ, e.symm j.succ))) +
            (fun y => srcJ cd e h ((0 : ℝ), WithLp.toLp 2 y) (eP (e.symm j.succ, e.symm l.succ)))) y := by
        funext y; simp only [staticS, Pi.add_apply]; ring
      rw [hfun, hd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
      rw [hchain, hchain]; ring
    rw [Finset.sum_congr rfl (fun l _ => hS l), ← Finset.sum_div, div_eq_zero_iff]
    left
    simp only [zero_add] at hcons
    exact hcons

open MeasureTheory QEG.Green in
/-- **Proposition «Universal infrared static Green tail», with the stress of the realization.** The
static stress entering the effective density is the spatial source of the realization's sourced law
for a static field; its conservation is not assumed but is the Noether–Bianchi identity of the
realization. -/
theorem universal_green_tail_realization (hWL : Cited.WeylLiouville) (R : AnalyticRealization M 2)
    (hU : Cited.SymbolUnique (W 2))
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (hcd : densitySym cd = R.K) (e : Idx 2 ≃ Fin 4)
    {h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hstat : ∀ p (s : ℝ), h (p + (s, 0)) = h p)
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hKh : ∀ (t : ℝ) (x : Fin 3 → ℝ), x ∉ K → h (t, WithLp.toLp 2 x) = 0)
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ : Continuous ρ) {Rr : ℝ} (hR : 0 < Rr)
    (hsupp : ∀ x : Fin 3 → ℝ, Rr < ‖WithLp.toLp 2 x‖ → ρ x = 0 ∧ ∀ i, staticS cd e h x i i = 0)
    {z : ℝ} (hz : 0 < z) {φ τ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : LocallyIntegrable φ)
    (hdec : ∃ C R' : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R' ≤ ‖x‖ → |φ x| ≤ C / ‖x‖)
    (hEφ : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      z * (∫ x, τ x * lap f x) + (∫ x, ρ (WithLp.ofLp x) * f x) = 0)
    (hEτ : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      -(1 / 2) * z * (∫ x, τ x * lap f x) + z * (∫ x, φ x * lap f x) +
        (1 / 2) * (∫ x, (∑ i, staticS cd e h (WithLp.ofLp x) i i) * f x) = 0) :
    ∀ᵐ x, 2 * Rr ≤ ‖x‖ →
      |φ x - (∫ y, ρ y) / (8 * Real.pi * z * ‖x‖)| ≤
        2 * Rr * (∫ y : EuclideanSpace ℝ (Fin 3),
          |ρ (WithLp.ofLp y) + ∑ i, staticS cd e h (WithLp.ofLp y) i i|) /
          (8 * Real.pi * z * ‖x‖ ^ 2) :=
  universal_green_tail_EL hWL (realization_static_stress R hU cd hcd e hh hstat K hK hKh)
    hρ hR hsupp hz hφ hdec hEφ hEτ

/-- The energy density `J^{uu}` of the realization's static source on the slice. -/
noncomputable def staticRho
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (e : Idx 2 ≃ Fin 4) (h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  srcJ cd e h (0, WithLp.toLp 2 x) (eP (e.symm 0, e.symm 0))

theorem staticRho_continuous
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (e : Idx 2 ≃ Fin 4) {h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) : Continuous (staticRho cd e h) := by
  have hsl : Continuous fun y : Fin 3 → ℝ => ((0 : ℝ), WithLp.toLp 2 y) :=
    continuous_const.prodMk (PiLp.continuous_toLp 2 _)
  exact (srcJ_smooth cd e hh _).continuous.comp hsl

theorem staticRho_supp
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (e : Idx 2 ≃ Fin 4) {h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (hKh : ∀ (t : ℝ) (x : Fin 3 → ℝ), x ∉ K → h (t, WithLp.toLp 2 x) = 0) (x : Fin 3 → ℝ)
    (hx : x ∉ K) : staticRho cd e h x = 0 := by
  set U : Set ST := {p | WithLp.ofLp p.2 ∉ K}
  have hUo : IsOpen U := hK.isClosed.isOpen_compl.preimage
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have h0 : ∀ q ∈ U, h q = 0 := fun q hq => by
    have := hKh q.1 (WithLp.ofLp q.2) hq
    simpa using this
  have hp : ((0 : ℝ), WithLp.toLp 2 x) ∈ U := by simpa [U] using hx
  simp only [staticRho, srcJ, euler, d2_eq_zero_of_open hUo h0 hp]
  simp

open MeasureTheory QEG.Green in
/-- **Proposition «Universal infrared static Green tail», with the source of the realization.** Both
the energy density `ρ = J^{uu}` and the static stress are the components of the realization's
source for a static, compactly supported field; their regularity, support and conservation are
derived. -/
theorem universal_green_tail_source (hWL : Cited.WeylLiouville) (R : AnalyticRealization M 2)
    (hU : Cited.SymbolUnique (W 2))
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (hcd : densitySym cd = R.K) (e : Idx 2 ≃ Fin 4)
    {h : ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hstat : ∀ p (s : ℝ), h (p + (s, 0)) = h p)
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hKh : ∀ (t : ℝ) (x : Fin 3 → ℝ), x ∉ K → h (t, WithLp.toLp 2 x) = 0)
    {Rr : ℝ} (hR : 0 < Rr) (hKR : ∀ x ∈ K, ‖WithLp.toLp 2 x‖ ≤ Rr)
    {z : ℝ} (hz : 0 < z) {φ τ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : LocallyIntegrable φ)
    (hdec : ∃ C R' : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R' ≤ ‖x‖ → |φ x| ≤ C / ‖x‖)
    (hEφ : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      z * (∫ x, τ x * lap f x) + (∫ x, staticRho cd e h (WithLp.ofLp x) * f x) = 0)
    (hEτ : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      -(1 / 2) * z * (∫ x, τ x * lap f x) + z * (∫ x, φ x * lap f x) +
        (1 / 2) * (∫ x, (∑ i, staticS cd e h (WithLp.ofLp x) i i) * f x) = 0) :
    ∀ᵐ x, 2 * Rr ≤ ‖x‖ →
      |φ x - (∫ y, staticRho cd e h y) / (8 * Real.pi * z * ‖x‖)| ≤
        2 * Rr * (∫ y : EuclideanSpace ℝ (Fin 3),
          |staticRho cd e h (WithLp.ofLp y) + ∑ i, staticS cd e h (WithLp.ofLp y) i i|) /
          (8 * Real.pi * z * ‖x‖ ^ 2) := by
  have hSt := realization_static_stress R hU cd hcd e hh hstat K hK hKh
  refine universal_green_tail_realization hWL R hU cd hcd e hh hstat K hK hKh
    (staticRho_continuous cd e hh) hR (fun x hx => ?_) hz hφ hdec hEφ hEτ
  have hxK : x ∉ K := fun hxK => absurd (hKR x hxK) (not_le.mpr hx)
  exact ⟨staticRho_supp cd e hK hKh x hxK, fun i => hSt.supp x i i hxK⟩

end AnalyticRealization

end QEG.PaperI
