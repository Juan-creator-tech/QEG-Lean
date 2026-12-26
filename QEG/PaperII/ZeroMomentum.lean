module

public import QEG.PaperI.CosmologicalTerm
public import Mathlib.Topology.Instances.Matrix
public import QEG.PaperII.SchurMatching

@[expose] public section

/-!
# Paper II: the zero-momentum Hessian of the unmarked carrier vanishes

Supplement, Proposition S2.9, zero-derivative step: the zero-derivative TT term of the reduced
metric action is a volume term whose coefficient vanishes on the unmarked stationary state
(Corollary 6.4). Its carrier form is proved here.

* `zero_momentum_hessian`: for every flat realization `R` and every constant symmetric
  perturbation `h`, the Hessian of the response at `Ḡ` in the constant direction `h` vanishes,
  `E'(emb (constField h)) = 0`. Proof: along the relabelling curve `B(s) = 1 + s X`, `X = ½ G⁻¹ h`,
  the comparison is `B(s)ᵀ G B(s) = G + s h + s² Xᵀ G X`, and the response vanishes on every
  constant comparison `Bᵀ G B` with `det B ≠ 0` (Paper I `no_cosmological_term_flat`, the
  cosmological coefficient is zero); its derivative at `s = 0` is `E'(emb (constField h))`.

So the whole zero-momentum block of the Hessian is zero, a fortiori its TT and mixed blocks.
-/

namespace QEG.PaperII.ZeroMomentum

open Matrix QEG.PaperI QEG.TT Filter Topology

variable {n : ℕ} {M : CarrierModel}

theorem constField_add (A B : Matrix (Idx n) (Idx n) ℝ) :
    constField (A + B) = constField A + constField B := by
  funext x i; simp [constField]

theorem constField_smul (s : ℝ) (A : Matrix (Idx n) (Idx n) ℝ) :
    constField (s • A) = s • constField A := by
  funext x i; simp [constField, Complex.real_smul]

/-- the relabelling curve: `(1 + s X)ᵀ G (1 + s X) = G + s h + s² Xᵀ G X` for `X = ½ G⁻¹ h` -/
theorem relabel_curve (G h : Matrix (Idx n) (Idx n) ℝ) (hG : Gᵀ = G) (hu : IsUnit G.det)
    (hh : hᵀ = h) (s : ℝ) :
    (1 + s • ((1 / 2 : ℝ) • (G⁻¹ * h)))ᵀ * G * (1 + s • ((1 / 2 : ℝ) • (G⁻¹ * h))) =
      G + s • h + s ^ 2 • (((1 / 2 : ℝ) • (G⁻¹ * h))ᵀ * G * ((1 / 2 : ℝ) • (G⁻¹ * h))) := by
  set X := (1 / 2 : ℝ) • (G⁻¹ * h) with hX
  have hXt : Xᵀ * G = (1 / 2 : ℝ) • h := by
    rw [hX, transpose_smul, transpose_mul, hh, transpose_nonsing_inv, hG, smul_mul_assoc,
      Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hGX : G * X = (1 / 2 : ℝ) • h := by
    rw [hX, mul_smul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have e : (1 + s • X)ᵀ * G * (1 + s • X) =
      G + s • (Xᵀ * G + G * X) + s ^ 2 • (Xᵀ * G * X) := by
    simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc,
      smul_add, pow_two]
    abel
  rw [e, hXt, hGX, ← add_smul]
  norm_num

/-- **The zero-momentum Hessian vanishes** (Supplement S2.9, zero-derivative step). -/
theorem zero_momentum_hessian (R : FlatRealization M n) (h : Matrix (Idx n) (Idx n) ℝ)
    (hh : hᵀ = h) : R.E' (R.emb (constField h)) = 0 := by
  set X := (1 / 2 : ℝ) • (R.G⁻¹ * h) with hX
  set K := Xᵀ * R.G * X
  set v := R.emb (constField h)
  set w := R.emb (constField K)
  let c : ℝ → M.Cfg := fun s => R.Gbar + s • v + s ^ 2 • w
  have hc : ∀ s, c s = R.emb (constField ((1 + s • X)ᵀ * R.G * (1 + s • X))) := by
    intro s
    rw [relabel_curve R.G h R.G_symm R.G_unit hh s, constField_add, constField_add,
      constField_smul, constField_smul, map_add, map_add, map_smul, map_smul, ← R.Gbar_flat]
  have hc0 : c 0 = R.Gbar := by simp [c]
  have hdc : HasDerivAt c v 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 • w) ((2 * (0 : ℝ) ^ 1 * 1) • w) 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const w
    simp only [pow_one, mul_zero, zero_mul, zero_smul] at h2
    have := ((hasDerivAt_const (0 : ℝ) R.Gbar).add h1).add h2
    simp only [zero_add, add_zero] at this
    exact this
  have hcomp : HasDerivAt (fun s => M.resp (c s)) (R.E' v) 0 := by
    have hd := R.resp_diff
    rw [← hc0] at hd
    exact hd.comp_hasDerivAt (0 : ℝ) hdc
  have hev : (fun s => M.resp (c s)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hcont : Continuous fun s : ℝ => (1 + s • X).det :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    have hne : ∀ᶠ s in 𝓝 (0 : ℝ), (1 + s • X).det ≠ 0 :=
      hcont.continuousAt.eventually_ne (by simp)
    filter_upwards [hne] with s hs
    rw [hc s]
    exact R.no_cosmological_term_flat _ hs
  have h0 : HasDerivAt (fun s => M.resp (c s)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : M.Cfg →L[ℝ] ℝ)).congr_of_eventuallyEq hev
  exact hcomp.unique h0

open QEG.PaperII.SchurMatching in
/-- **Proposition S2.9 on the carrier: the TT zero stays on the cone.** The zero-momentum blocks are
readings of the Hessian `E'` of the flat realization, `K_PP(0) = a_P ∘ E' ∘ ι_P`,
`K_QP(0) = a_Q ∘ E' ∘ ι_P` (definition of the blocks), and the zero-momentum TT modes are constant
symmetric fields (the `k = 0` fibre). Then `K_eff(0)` annihilates them and `K_eff = O(k²)` there:
the volume form and the vanishing of its coefficient are derived (`zero_momentum_hessian`). -/
theorem schur_tt_zero_carrier (R : FlatRealization M n) {P Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {KPP : ℝ → P →L[ℝ] P} {KPQ : ℝ → Q →L[ℝ] P} {KQP : ℝ → P →L[ℝ] Q} {KQQ : ℝ → Q →L[ℝ] Q}
    (hPPa : AnalyticAt ℝ KPP 0) (hPQa : AnalyticAt ℝ KPQ 0) (hQPa : AnalyticAt ℝ KQP 0)
    (hQQa : AnalyticAt ℝ KQQ 0) (hgap : IsUnit (KQQ 0))
    (ιP : P →L[ℝ] M.Cfg) (aP : (M.Cfg →L[ℝ] ℝ) →L[ℝ] P) (aQ : (M.Cfg →L[ℝ] ℝ) →L[ℝ] Q)
    (hPP : KPP 0 = aP.comp (R.E'.comp ιP)) (hQP : KQP 0 = aQ.comp (R.E'.comp ιP))
    (S : Submodule ℝ P) (hconst : ∀ v ∈ S, ∃ h : Matrix (Idx n) (Idx n) ℝ, hᵀ = h ∧
      ιP v = R.emb (constField h)) :
    (∀ v ∈ S, schur KPP KPQ KQP KQQ 0 v = 0) ∧
      (fun t => schur KPP KPQ KQP KQQ t - schur KPP KPQ KQP KQQ 0) =O[𝓝 0] fun t => ‖t‖ := by
  have hz : ∀ v ∈ S, schur KPP KPQ KQP KQQ 0 v = 0 := by
    intro v hv
    obtain ⟨h, hh, hι⟩ := hconst v hv
    have hE : R.E' (ιP v) = 0 := by rw [hι]; exact zero_momentum_hessian R h hh
    apply schur_zero_of_blocks
    · rw [hPP]; simp [hE]
    · rw [hQP]; simp [hE]
  exact schur_tt_zero hPPa hPQa hQPa hQQa hgap S 0 (fun v hv => by rw [hz v hv, zero_smul]) rfl

end QEG.PaperII.ZeroMomentum
