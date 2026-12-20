module

public import Mathlib
public import QEG.PaperIV.Partials1
public import QEG.PaperIV.Partials4

/-!
# Paper IV: closing the hypotheses that stood in for derivations

* Continuity of the inversion (Thm. `thm:qegIVv46oneActionJet`(ii), Supp. Thm. `thm:qegIVv38dynamicScalarSchur`): `resolvent_continuousAt`,
  `schur_remainder_continuous` — the second-order Schur remainder has a coefficient continuous at
  `0`, so the bound is derived rather than cited.
* Equivariance of the representatives (Lemma `equivariantreps`) and the rotation loop
  (Prop. `prop:qegIVv35tensorrotation`): `inner4`, `conjq`, `hq`, `Gm`, `Gm_equivariant`,
  `rotAct`, `Gm_fixed`, `qloop`, `qloop_unit`, `rotation_loop_null_Gm` — the fixed reference and
  the path to it are derived (quaternion conjugation and path-component membership).
* Comparison configuration of the tube (Thm. `thm:confinement`(b)): `comparison_energy`,
  `tube_bounds_derived`.
* Weight of the neutral descendant (Thm. `thm:hypercharges`): `weight_zero_of_trivial`,
  `neutral_descendant_hypercharge_derived` — the proportionality `Y_ν = c w` is replaced by the
  definition of `Y_ν` as the weight of the phase action on the closure datum.
-/

@[expose] public section

open Filter Topology Matrix Quaternion

namespace QEG.PaperIV.Hypotheses


/-! ## Continuity of the inversion, derived (Thm. `thm:qegIVv46oneActionJet`(ii), Supp. Thm. `thm:qegIVv38dynamicScalarSchur`) -/

/-- **The resolvent is continuous at an invertible block**: `s ↦ (Y + s G)⁻¹` is continuous at `0`
when `det Y ≠ 0` (Mathlib: continuity of `Ring.inverse` at a unit and of the adjugate). -/
theorem resolvent_continuousAt {k : Type*} [Fintype k] [DecidableEq k] (Y G : Matrix k k ℝ)
    (hY : Y.det ≠ 0) : ContinuousAt (fun s : ℝ => (Y + s • G)⁻¹) 0 := by
  have hc : ContinuousAt (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) Y := by
    refine continuousAt_matrix_inv Y ?_
    have := NormedRing.inverse_continuousAt (Units.mk0 Y.det hY)
    rwa [Units.val_mk0] at this
  have hl : Continuous (fun s : ℝ => Y + s • G) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact ContinuousAt.comp_of_eq hc hl.continuousAt (by simp)

/-- **Second-order Schur remainder with continuous coefficient**: near `s = 0`,
`S(s) − S(0) − s·S'(0) = s² R(s)` with `R` continuous at `0`; in particular the remainder is
`O(s²)`, hence `o(|s|)` — the bound previously taken from the continuity of inversion is now derived. -/
theorem schur_remainder_continuous {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (Z Gxx : Matrix m m ℝ) (X Gxy : Matrix m k ℝ) (X' Gyx : Matrix k m ℝ) (Y Gy : Matrix k k ℝ)
    (hY : Y.det ≠ 0) :
    ∃ R : ℝ → Matrix m m ℝ, ContinuousAt R 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      (Z + s • Gxx - (X + s • Gxy) * (Y + s • Gy)⁻¹ * (X' + s • Gyx)) - (Z - X * Y⁻¹ * X') -
        s • (Gxx - X * Y⁻¹ * Gyx - Gxy * Y⁻¹ * X' + X * Y⁻¹ * Gy * Y⁻¹ * X') = s ^ 2 • R s := by
  set Yi := Y⁻¹
  refine ⟨fun s => -(X * (Y + s • Gy)⁻¹ * Gy * Yi * Gy * Yi * X') + X * (Y + s • Gy)⁻¹ * Gy * Yi * Gyx +
      Gxy * (Y + s • Gy)⁻¹ * Gy * Yi * X' - Gxy * (Y + s • Gy)⁻¹ * Gyx, ?_, ?_⟩
  · have hr := resolvent_continuousAt Y Gy hY
    have hF : Continuous (fun W : Matrix k k ℝ => -(X * W * Gy * Yi * Gy * Yi * X') +
        X * W * Gy * Yi * Gyx + Gxy * W * Gy * Yi * X' - Gxy * W * Gyx) := by
      fun_prop
    exact hF.continuousAt.comp hr
  · -- invertibility persists near 0
    have hdet : ContinuousAt (fun s : ℝ => (Y + s • Gy).det) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).matrix_det).continuousAt
    have hev : ∀ᶠ s in 𝓝 (0:ℝ), (Y + s • Gy).det ≠ 0 :=
      hdet.eventually_ne (by simpa using hY)
    filter_upwards [hev] with s hs
    have hYi : Y * Yi = 1 := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY)
    have hYs : (Y + s • Gy)⁻¹ * (Y + s • Gy) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs)
    have hshift := QEG.PaperIV.Partials.resolvent_shift Y Gy Yi (Y + s • Gy)⁻¹ s hYi hYs
    exact QEG.PaperIV.Partials.schur_perturbation Z Gxx X Gxy X' Gyx Gy Yi _ s hshift




/-! ## Equivariance of the representatives `G_m` (Lemma `equivariantreps`) and the fixed reference -/

/-- Euclidean inner product on `ℍ ≅ ℝ⁴`. -/
def inner4 (a b : ℍ[ℝ]) : ℝ := (a * star b).re

/-- Conjugation by a quaternion: for a unit `q` this is the rotation `x ↦ q x q̄` of `ℝ³ = Im ℍ`
and an orthogonal map `R̂` of `ℝ⁴ = ℍ`. -/
def conjq (q a : ℍ[ℝ]) : ℍ[ℝ] := q * a * star q

/-- The degree-one map `h(x) = (|x|² − 1, 2x)/(1 + |x|²)` (inverse stereographic projection). -/
noncomputable def hq (x : ℍ[ℝ]) : ℍ[ℝ] :=
  (1 + normSq x)⁻¹ • (((normSq x - 1 : ℝ) : ℍ[ℝ]) + (2 : ℝ) • x)

/-- The representative `G_m(x) = −1₄ + 2 h_m h_mᵀ`, `h_m = h(x)^m`, as an operator on `ℍ = ℝ⁴`. -/
noncomputable def Gm (m : ℕ) (x y : ℍ[ℝ]) : ℍ[ℝ] :=
  -y + (2 * inner4 (hq x ^ m) y) • hq x ^ m

theorem re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

variable {q : ℍ[ℝ]}

theorem star_mul_unit (hq1 : q * star q = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, hq1]

theorem conjq_mul (hq1 : q * star q = 1) (a b : ℍ[ℝ]) :
    conjq q (a * b) = conjq q a * conjq q b := by
  have h := star_mul_unit hq1
  simp only [conjq]
  calc q * (a * b) * star q = q * a * (star q * q) * b * star q := by rw [h]; noncomm_ring
    _ = q * a * star q * (q * b * star q) := by noncomm_ring

theorem conjq_one (hq1 : q * star q = 1) : conjq q 1 = 1 := by simp [conjq, hq1]

theorem conjq_pow (hq1 : q * star q = 1) (a : ℍ[ℝ]) (m : ℕ) :
    conjq q (a ^ m) = conjq q a ^ m := by
  induction m with
  | zero => simp [conjq_one hq1]
  | succ n ih => rw [pow_succ, conjq_mul hq1, ih, pow_succ]

theorem conjq_coe (hq1 : q * star q = 1) (r : ℝ) : conjq q (r : ℍ[ℝ]) = r := by
  simp only [conjq]; rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc, hq1, ← Quaternion.coe_mul_eq_smul, mul_one]

theorem conjq_add (a b : ℍ[ℝ]) : conjq q (a + b) = conjq q a + conjq q b := by
  simp [conjq, mul_add, add_mul]

theorem conjq_smul (r : ℝ) (a : ℍ[ℝ]) : conjq q (r • a) = r • conjq q a := by
  simp [conjq]

theorem conjq_neg (a : ℍ[ℝ]) : conjq q (-a) = -conjq q a := by
  simp [conjq]

theorem normSq_conjq (hq1 : q * star q = 1) (a : ℍ[ℝ]) : normSq (conjq q a) = normSq a := by
  have h1 : normSq q * normSq (star q) = 1 := by
    rw [← map_mul, hq1, map_one]
  simp only [conjq, map_mul]
  calc normSq q * normSq a * normSq (star q) = (normSq q * normSq (star q)) * normSq a := by ring
    _ = normSq a := by rw [h1, one_mul]

theorem re_conjq (hq1 : q * star q = 1) (c : ℍ[ℝ]) : (conjq q c).re = c.re := by
  simp only [conjq]
  rw [re_mul_comm, ← mul_assoc, star_mul_unit hq1, one_mul]

theorem inner4_conjq (hq1 : q * star q = 1) (a b : ℍ[ℝ]) :
    inner4 (conjq q a) (conjq q b) = inner4 a b := by
  simp only [inner4]
  have : conjq q a * star (conjq q b) = conjq q (a * star b) := by
    simp only [conjq, star_mul, star_star]
    calc q * a * star q * (q * (star b * star q)) = q * a * (star q * q) * star b * star q := by
          noncomm_ring
      _ = q * (a * star b) * star q := by rw [star_mul_unit hq1]; noncomm_ring
  rw [this, re_conjq hq1]

theorem hq_conjq (hq1 : q * star q = 1) (x : ℍ[ℝ]) : hq (conjq q x) = conjq q (hq x) := by
  simp only [hq, normSq_conjq hq1, conjq_smul, conjq_add, conjq_coe hq1]

/-- **Equivariance of `G_m`** (Lemma `equivariantreps`, derived): for every unit quaternion `q`,
`G_m(q x q̄) R̂ = R̂ G_m(x)` with `R̂ = conj_q`, i.e. `G_m(R x) = R̂ G_m(x) R̂ᵀ`. -/
theorem Gm_equivariant (hq1 : q * star q = 1) (m : ℕ) (x y : ℍ[ℝ]) :
    Gm m (conjq q x) (conjq q y) = conjq q (Gm m x y) := by
  simp only [Gm, hq_conjq hq1, ← conjq_pow hq1, inner4_conjq hq1, conjq_add, conjq_neg,
    conjq_smul]

/-- The rotation action on configurations: `(R·G)(x) = R̂ᵀ G(R x) R̂`. -/
def rotAct (q : ℍ[ℝ]) (G : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]) (x y : ℍ[ℝ]) : ℍ[ℝ] :=
  star q * G (conjq q x) (conjq q y) * q

/-- **The reference `G_m` is fixed by every rotation** (derived from equivariance): this is the
hypothesis `hfix` of the null-homotopy. -/
theorem Gm_fixed (hq1 : q * star q = 1) (m : ℕ) : rotAct q (Gm m) = Gm m := by
  funext x y
  have h := star_mul_unit hq1
  have he := Gm_equivariant hq1 m x y
  unfold rotAct
  rw [he]
  unfold conjq
  calc star q * (q * Gm m x y * star q) * q = (star q * q) * Gm m x y * (star q * q) := by
        noncomm_ring
    _ = Gm m x y := by rw [h, one_mul, mul_one]

/-- The physical rotation loop `q_t = cos(πt) + sin(πt) u` about a unit imaginary axis `u`
(a loop `R_t` in `SO(3)`, `R_0 = R_1 = id`) consists of unit quaternions. -/
noncomputable def qloop (u : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] :=
  ((Real.cos (Real.pi * t) : ℝ) : ℍ[ℝ]) + Real.sin (Real.pi * t) • u

theorem qloop_unit {u : ℍ[ℝ]} (hu0 : u.re = 0) (hu1 : normSq u = 1) (t : ℝ) :
    qloop u t * star (qloop u t) = 1 := by
  rw [Quaternion.self_mul_star]
  have hu : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    rw [Quaternion.normSq_def', hu0] at hu1; linarith
  have : normSq (qloop u t) = 1 := by
    rw [Quaternion.normSq_def']
    simp only [qloop, Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, hu0,
      Quaternion.imI_add, Quaternion.imI_coe, Quaternion.imI_smul, Quaternion.imJ_add,
      Quaternion.imJ_coe, Quaternion.imJ_smul, Quaternion.imK_add, Quaternion.imK_coe,
      Quaternion.imK_smul, smul_eq_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  rw [this]; rfl

/-- **Free null-homotopy of the rotation loop, with no assumed data** (Prop.
`prop:qegIVv35tensorrotation`): on any space `X` of configurations (coordinatised injectively by
`ι`) on which the rotation loop acts continuously by `R̂ᵀ G(R ·) R̂`, every configuration `G` in
the path component `C_k` of the reference `G_k = G_m` is freely homotopic, through `A(t, γ(s))`,
to the constant loop at `G_k`. The reference is fixed by the equivariance of `G_m`, and the path is
the path-component membership itself. -/
theorem rotation_loop_null_Gm {X : Type*} [TopologicalSpace X] (ι : X → ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ])
    (hι : Function.Injective ι) {u : ℍ[ℝ]} (hu0 : u.re = 0) (hu1 : normSq u = 1)
    (A : ℝ × X → X) (hA : Continuous A) (hAdef : ∀ t G, ι (A (t, G)) = rotAct (qloop u t) (ι G))
    (m : ℕ) (Gk G : X) (hGk : ι Gk = Gm m) (hG : G ∈ pathComponent Gk) :
    ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = G ∧ γ 1 = Gk ∧
      Continuous (fun p : ℝ × ℝ => A (p.2, γ p.1)) ∧ (∀ t, A (t, γ 0) = A (t, G)) ∧
        ∀ t, A (t, γ 1) = Gk := by
  have hfix : ∀ t, A (t, Gk) = Gk := fun t =>
    hι (by rw [hAdef, hGk, Gm_fixed (qloop_unit hu0 hu1 t)])
  obtain ⟨p⟩ := (mem_pathComponent_iff.mp hG).symm
  refine ⟨p.extend, p.continuous_extend, p.extend_zero, p.extend_one, ?_⟩
  exact QEG.PaperIV.Partials.rotation_loop_null A hA Gk G hfix p.extend p.continuous_extend
    p.extend_zero p.extend_one

/-! ## Comparison configuration of the tube (Thm. `thm:confinement`(b)) -/

/-- **Energy of the comparison configuration, derived**: the product vortex on `[0, L]` has the
constant energy density `𝒯_n` per unit length (translation invariance along the tube), and the end
cap at `z = L` is the translate of a fixed cap `ec`; then
`E_cmp(L) = 𝒯_n L + (C₀ + ∫ ec)`, with constant independent of `L`. -/
theorem comparison_energy (T C0 L : ℝ) (ec : ℝ → ℝ) (dens : ℝ → ℝ)
    (hdens : ∀ z ∈ Set.uIcc 0 L, dens z = T) :
    (∫ z in (0)..L, dens z) + C0 + ∫ z, ec (z - L) = T * L + (C0 + ∫ z, ec z) := by
  rw [intervalIntegral.integral_congr (g := fun _ => T) (fun z hz => hdens z hz),
    intervalIntegral.integral_const, MeasureTheory.integral_sub_right_eq_self, smul_eq_mul]
  ring

/-- **Tube bounds without an assumed comparison energy**: `𝒯_n L ≤ E_tube(L) ≤ 𝒯_n L + C`,
with `C = C₀ + ∫ ec` from `comparison_energy`. -/
theorem tube_bounds_derived (T C0 : ℝ) (ec : ℝ → ℝ) (dens : ℝ → ℝ → ℝ) (Etube : ℝ → ℝ)
    (hdens : ∀ L, ∀ z ∈ Set.uIcc 0 L, dens L z = T) (hlow : ∀ L, T * L ≤ Etube L)
    (hmin : ∀ L, Etube L ≤ (∫ z in (0)..L, dens L z) + C0 + ∫ z, ec (z - L)) :
    ∀ L, T * L ≤ Etube L ∧ Etube L ≤ T * L + (C0 + ∫ z, ec z) :=
  QEG.PaperIV.Partials.tube_bounds Etube _ hlow hmin
    (fun L => comparison_energy T C0 L ec (dens L) (hdens L))

/-! ## Weight of the neutral descendant (Thm. `thm:hypercharges`) -/

/-- **A trivial character has weight zero**: if `e^{iYθ} = 1` for all `θ`, then `Y = 0`. -/
theorem weight_zero_of_trivial (Y : ℝ) (h : ∀ θ : ℝ, Complex.exp (Complex.I * Y * θ) = 1) :
    Y = 0 := by
  by_contra hY
  set θ : ℝ := 1 / (|Y| + 1)
  have hθ : 0 < θ := by positivity
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h θ)
  have hre : Y * θ = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.mul_im, Complex.mul_re, mul_comm, mul_left_comm, mul_assoc] using this
  have hsmall : |Y * θ| < 1 := by
    rw [abs_mul, abs_of_pos hθ, show θ = 1 / (|Y| + 1) from rfl, mul_one_div,
      div_lt_one (by positivity)]
    linarith
  have hn0 : n = 0 := by
    by_contra hn0
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have : |Y * θ| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hre, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_gt_three]
  rw [hn0, Int.cast_zero, zero_mul] at hre
  exact hY ((mul_eq_zero.mp hre).resolve_right hθ.ne')

/-- **Neutrality of the neutral descendant, derived from its weight**: the regional phase acts on
the descendant only through its closure datum, the isotropic projector `1`, by axial conjugation;
if `Y_ν` is the weight of that action (`ρ(θ)·1 = e^{iY_νθ}·1`), then `Y_ν = 0` because `1` is fixed
by every axial rotation, and the hypercharges take the Standard Model values. -/
theorem neutral_descendant_hypercharge_derived (YQ Yu Yd YL Ye Yν : ℝ)
    (hu : Yu = YQ + 1 / 2) (hd : Yd = YQ - 1 / 2) (he : Ye = YL - 1 / 2) (hν : Yν = YL + 1 / 2)
    (hC : 3 * YQ + YL = 0)
    (hweight : ∀ θ : ℝ, (QEG.PaperIV.rotZ θ).map ((↑) : ℝ → ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) *
      ((QEG.PaperIV.rotZ θ).map ((↑) : ℝ → ℂ)).transpose =
        Complex.exp (Complex.I * Yν * θ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :
    Yν = 0 ∧ YQ = 1 / 6 ∧ Yu = 2 / 3 ∧ Yd = -1 / 3 ∧ YL = -1 / 2 ∧ Ye = -1 := by
  have h0 : Yν = 0 := by
    refine weight_zero_of_trivial Yν fun θ => ?_
    have hfix := QEG.PaperIV.Partials.closure_axial_fixed θ
    have hmap : (QEG.PaperIV.rotZ θ).map ((↑) : ℝ → ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) *
        ((QEG.PaperIV.rotZ θ).map ((↑) : ℝ → ℂ)).transpose = 1 := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hfix
      simp only [Matrix.mul_one] at h ⊢
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Fin.sum_univ_three, Matrix.one_apply] at h ⊢
      split_ifs at h ⊢ <;> exact_mod_cast h
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) ((hweight θ).symm.trans hmap)
    simpa using this
  obtain ⟨-, -, h⟩ := QEG.PaperIV.hypercharges YQ Yu Yd YL Ye Yν hu hd he hν hC
  obtain ⟨a, b, c', d, e, -⟩ := h h0
  exact ⟨h0, a, b, c', d, e⟩

end QEG.PaperIV.Hypotheses
