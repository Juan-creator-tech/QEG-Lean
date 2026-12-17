module

public import QEG.Principle.SubstrateChains
public import QEG.PaperIII.ClosureAssembly
public import QEG.PaperIII.GravityExchange
public import QEG.PaperIII.StoragePort
public import QEG.PaperIII.DualResponse
public import QEG.Gravity.AlphaReturn
public import QEG.Gravity.AlphaStructure
public import QEG.Gravity.CayleyReturn

/-!
# The residue chain of Paper III, derived

The constitutive statements of Paper III use the normalizations `K_Z² = 12π/5`, `K_μ = π`,
`16π K_Z α_prim = 1`, the seed `z = α_prim` and the torsional coupling norm `‖V‖² = 4`. This
module derives each of them and discharges those hypotheses.

* `shape_moment_selected`: `σ_C = 3/5` is the only coefficient of the shell-assembly work of the
  homogeneous ball.
* `flux_residue_selected`: `N_Δ = 1/(4π)` is the only normalization for which the unit kernel
  returns the source value of every test function.
* `gauge_quarter_selected`: `N_g = 1/4` is the only scalar of the forced gluing map on the
  projector of a unit complex line.
* `reading_weight_selected`: the storage form is read with weight `1`. A weight built from the
  recorded scalars `4π` and `σ_C` inserts or removes recorded factors of a chain in which each
  already enters once; the reading with the fewest such factors (clause (c)) has no exponent, and
  it is the only one. A weight built from anything else is an unrecorded coefficient.
* `residue_chain`: `N_C = σ_C/N_Δ = 12π/5`, `K_Z = √N_C`, `16π K_Z α_prim = 1` and
  `α_prim = (1/16π)√(5/12π)`.
* `Kmu_eq`: `K_μ = π`, the quarter-orbit Jacobi factor times the transverse trace;
  `torsionalV_norm`: the torsional coupling vector has `‖V‖² = 4`.
* `primitive_storage_derived`, `determinant_energy_primitive_derived`, `four_readings_derived`,
  `torsional_modulus_factor_derived`, `pullback_identities_derived`, `alpha_window_derived`,
  `lambda_from_return_derived`: the constitutive statements with these hypotheses discharged.
* `cayley_moment_eq`, `alpha_window_structural`: the Cayley moment `q = 1 + ‖w‖²`, the Gram norm
  of the fast image over the bubble of the eliminated characters, is `1 + (86/9) R(ε)`, and the
  fine-structure window follows from the structural data alone.
-/

@[expose] public section

open Real MeasureTheory

namespace QEG.Principle

/-! ## The shape moment -/

/-- **The shape moment `σ_C = 3/5`.** It is the only coefficient of the shell-assembly work of the
homogeneous ball in the unit `Q²/(4πκR)`. -/
theorem shape_moment_selected :
    Selected (fun σ : ℝ => ∀ Q R κ : ℝ, 0 < R → 0 < κ →
      ∫ r in (0 : ℝ)..R, Q * (r / R) ^ 3 / (4 * π * κ * r) * (3 * Q * r ^ 2 / R ^ 3)
        = σ * (Q ^ 2 / (4 * π * κ * R))) (3 / 5) := by
  refine ⟨fun Q R κ hR hκ => QEG.Gravity.Alpha.shell_assembly Q R κ hR hκ, fun σ hσ => ?_⟩
  have h1 := hσ 1 1 1 one_pos one_pos
  rw [QEG.Gravity.Alpha.shell_assembly 1 1 1 one_pos one_pos] at h1
  have hπ : (0 : ℝ) < 1 ^ 2 / (4 * π * 1 * 1) := by positivity
  exact (mul_right_cancel₀ hπ.ne' h1).symm

/-! ## The flux residue -/

/-- **The flux residue `N_Δ = 1/(4π)`.** It is the only normalization `c` for which the unit kernel
`1/|x|` returns the value at the source of every compactly supported test function. -/
theorem flux_residue_selected :
    Selected (fun c : ℝ => ∀ f : QEG.Green.E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      c * ∫ x, (1 / ‖x‖) * (-QEG.Green.lap f x) = f 0) (1 / (4 * π)) := by
  have hπ : 0 < 4 * π := by positivity
  have key : ∀ f : QEG.Green.E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      ∫ x, (1 / ‖x‖) * (-QEG.Green.lap f x) = 4 * π * f 0 := by
    intro f hf hcs
    have h := QEG.Green.fundamental_solution hf hcs
    rw [← h, ← integral_const_mul]
    congr 1; funext x
    simp only [QEG.Green.G0]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · field_simp
  refine ⟨fun f hf hcs => ?_, fun c hc => ?_⟩
  · rw [key f hf hcs]; field_simp
  · let b : ContDiffBump (0 : QEG.Green.E3) := ⟨1, 2, one_pos, one_lt_two⟩
    have h := hc b b.contDiff b.hasCompactSupport
    rw [key b b.contDiff b.hasCompactSupport,
      b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)] at h
    field_simp at h ⊢
    linarith

/-! ## The gauge quarter -/

/-- **The gauge factor `N_g = 1/4`.** The forced gluing map acts on the projector of a unit
complex line as the scalar `1/4`, and on no other scalar. -/
theorem gauge_quarter_selected (ξ : QEG.PaperIII.Phase.W) (hξ : star ξ ⬝ᵥ ξ = 1) :
    Selected (fun c : ℝ => QEG.PaperIII.Phase.gluingMap (QEG.PaperIII.Phase.proj ξ) =
      c • LinearMap.id) (1 / 4) := by
  refine ⟨QEG.PaperIII.Phase.gluingMap_quarter ξ hξ, fun c hc => ?_⟩
  rw [QEG.PaperIII.Phase.gluingMap_quarter ξ hξ] at hc
  have h := congrArg (fun L : QEG.PaperIII.Phase.W →ₗ[ℝ] QEG.PaperIII.Phase.W =>
    (L (fun _ => (1 : ℂ)) 0).re) hc
  simp at h
  linarith

/-! ## The reading weight of the storage form -/

/-- The scalars recorded by the static storage problem: the flux factor `4π = N_Δ⁻¹` and the
shape moment `σ_C`. -/
inductive StorageRecord
  | flux
  | shape
  deriving DecidableEq, Fintype

/-- The values of the recorded scalars. -/
noncomputable def storageValue : StorageRecord → ℝ
  | .flux => 4 * π
  | .shape => 3 / 5

/-- A reading weight built from the recorded scalars, by its exponent on each of them; a weight
built from anything else is an unrecorded coefficient (Paper I, Cor. 3.6). -/
noncomputable def readingWeight (m : StorageRecord → ℤ) : ℝ := ∏ f, storageValue f ^ m f

/-- The number of recorded factors a reading inserts into or removes from the response chain, in
which each recorded scalar already enters once. -/
def extraFactors (m : StorageRecord → ℤ) : ℕ := ∑ f, (m f).natAbs

/-- **The reading weight is `1`.** The reading with the fewest inserted or removed factors
(clause (c)) is the one with no exponent, and it is the only one. -/
theorem reading_weight_selected :
    Selected (fun m : StorageRecord → ℤ => ∀ m', extraFactors m ≤ extraFactors m') 0 := by
  refine ⟨fun m' => by simp [extraFactors], fun m hm => ?_⟩
  have h := hm 0
  simp only [extraFactors, Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero,
    Nat.le_zero] at h
  funext f
  have := (Finset.sum_eq_zero_iff.mp h) f (Finset.mem_univ f)
  simpa using this

theorem readingWeight_zero : readingWeight 0 = 1 := by simp [readingWeight]

/-! ## The residue chain -/

/-- The storage scalar `N_C = σ_C / N_Δ`, read with the selected weight. -/
noncomputable def storageScalar : ℝ := (3 / 5) / (1 / (4 * π)) / readingWeight 0

/-- `K_Z = √N_C`. -/
noncomputable def KZ : ℝ := √storageScalar

/-- `α_prim = N_g N_Δ N_C^{-1/2}`. -/
noncomputable def alphaPrim : ℝ := (1 / 4) * (1 / (4 * π)) / KZ

theorem storageScalar_eq : storageScalar = 12 * π / 5 := by
  rw [storageScalar, readingWeight_zero, div_one]; exact QEG.PaperIII.storage_residue

theorem KZ_pos : 0 < KZ := Real.sqrt_pos.mpr (by rw [storageScalar_eq]; positivity)

theorem KZ_sq : KZ ^ 2 = 12 * π / 5 := by
  rw [KZ, Real.sq_sqrt (by rw [storageScalar_eq]; positivity), storageScalar_eq]

theorem KZ_alphaPrim : 16 * π * KZ * alphaPrim = 1 := by
  have := KZ_pos.ne'
  rw [alphaPrim]; field_simp; ring

theorem alphaPrim_eq : alphaPrim = 1 / (16 * π) * √(5 / (12 * π)) := by
  rw [← QEG.Gravity.Alpha.seed_factorization, alphaPrim, KZ, storageScalar, readingWeight_zero,
    div_one]
  ring

/-- **The residue chain of Paper III.** The shape moment, the flux residue, the gauge factor and
the reading weight are each the only candidate left, and they give `N_C = 12π/5`,
`K_Z² = 12π/5`, `16π K_Z α_prim = 1` and the primitive seed. -/
theorem residue_chain (ξ : QEG.PaperIII.Phase.W) (hξ : star ξ ⬝ᵥ ξ = 1) :
    Selected (fun σ : ℝ => ∀ Q R κ : ℝ, 0 < R → 0 < κ →
      ∫ r in (0 : ℝ)..R, Q * (r / R) ^ 3 / (4 * π * κ * r) * (3 * Q * r ^ 2 / R ^ 3)
        = σ * (Q ^ 2 / (4 * π * κ * R))) (3 / 5) ∧
    Selected (fun c : ℝ => ∀ f : QEG.Green.E3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      c * ∫ x, (1 / ‖x‖) * (-QEG.Green.lap f x) = f 0) (1 / (4 * π)) ∧
    Selected (fun c : ℝ => QEG.PaperIII.Phase.gluingMap (QEG.PaperIII.Phase.proj ξ) =
      c • LinearMap.id) (1 / 4) ∧
    Selected (fun m : StorageRecord → ℤ => ∀ m', extraFactors m ≤ extraFactors m') 0 ∧
    storageScalar = 12 * π / 5 ∧ KZ ^ 2 = 12 * π / 5 ∧ 16 * π * KZ * alphaPrim = 1 ∧
    alphaPrim = 1 / (16 * π) * √(5 / (12 * π)) :=
  ⟨shape_moment_selected, flux_residue_selected, gauge_quarter_selected ξ hξ,
    reading_weight_selected, storageScalar_eq, KZ_sq, KZ_alphaPrim, alphaPrim_eq⟩

/-! ## The constitutive statements with the derived residues -/

theorem primitive_storage_derived :
    type_of% (QEG.PaperIII.primitive_storage KZ KZ_pos KZ_sq) :=
  QEG.PaperIII.primitive_storage KZ KZ_pos KZ_sq

theorem determinant_energy_primitive_derived :
    type_of% (QEG.PaperIII.determinant_energy_primitive KZ KZ_pos KZ_sq) :=
  QEG.PaperIII.determinant_energy_primitive KZ KZ_pos KZ_sq

theorem four_readings_derived (α Fμ FZ FL : ℝ) (hα : 0 < α) (hFμ : 0 < Fμ) (hFZ : 0 < FZ)
    (hFL : FL ≠ 0) :
    type_of% (QEG.PaperIII.four_readings KZ α alphaPrim Fμ FZ FL KZ_pos hα hFμ hFZ hFL KZ_sq
      KZ_alphaPrim) :=
  QEG.PaperIII.four_readings KZ α alphaPrim Fμ FZ FL KZ_pos hα hFμ hFZ hFL KZ_sq KZ_alphaPrim

/-- **The fine-structure window from the derived residues.** With the seed `z = α_prim` and the
finite-history load `ε` given by its integral, the closed return lies in the window. -/
theorem alpha_window_derived :
    let z := alphaPrim
    let ε := ∫ t in (0 : ℝ)..1, 4 * π ^ 2 * z * Real.exp (-z * t)
    let q := 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)))
    let a := 1 / z - 1 + 2 * z / (1 + z * q)
    137.035998 ≤ a ∧ a ≤ 137.036 ∧ 7.2973e-3 ≤ 1 / a ∧ 1 / a ≤ 7.2974e-3 := by
  intro z ε q a
  exact QEG.Gravity.Alpha.alpha_window z ε q a alphaPrim_eq
    (QEG.Gravity.Alpha.history_load z) rfl rfl

/-! ## The torsional readout -/

open Matrix in
/-- The transverse projector of the unit direction `e₃`. -/
noncomputable def transverseP : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - vecMulVec (Pi.single 2 1) (Pi.single 2 1)

theorem e3_unit : (Pi.single 2 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single 2 1 = 1 := by
  simp [dotProduct, Pi.single_apply]

/-- `K_μ`: the quarter-orbit Jacobi factor times the transverse trace (natural volume readout). -/
noncomputable def Kmu : ℝ := (π / 2) / Real.sin (π / 2) * transverseP.trace

theorem Kmu_eq : Kmu = π := by
  have h := (QEG.PaperIII.transverse_projector _ e3_unit).2.1
  rw [Kmu, Real.sin_pi_div_two, div_one, show transverseP.trace = 2 from h]; ring

/-- The torsional coupling vector: the entries of the transverse projector and of its square. -/
noncomputable def torsionalV : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) → ℝ
  | .inl p => transverseP p.1 p.2
  | .inr p => (transverseP * transverseP) p.1 p.2

theorem torsionalV_norm : torsionalV ⬝ᵥ torsionalV = 4 := by
  have h := (QEG.PaperIII.transverse_projector _ e3_unit).2.2.2
  rw [← h]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, torsionalV, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1 <;> rw [Finset.sum_comm] <;> rfl

/-- **The torsional modulus factor with the derived coupling vector.** -/
theorem torsional_modulus_factor_derived (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1) :
    type_of% (QEG.PaperIII.torsional_modulus_factor α hα hα1 torsionalV torsionalV_norm) :=
  QEG.PaperIII.torsional_modulus_factor α hα hα1 torsionalV torsionalV_norm

/-- **The pull-back identities with the derived normalizations `K_μ = π`, `K_Z² = 12π/5`.** -/
theorem pullback_identities_derived (α Fμ FZ : ℝ) (hα : 0 < α) (hFμ : 0 < Fμ) (hFZ : 0 < FZ) :
    let μ := Kmu * α ^ 3 * Fμ
    let Z := KZ * α⁻¹ * FZ
    let c := Z / μ
    let Ke := Z ^ 2 / (4 * Real.pi * μ)
    3 / 5 * Ke⁻¹ = μ * α ^ 2 * FZ⁻¹ ^ 2 ∧
      1 / c ^ 2 = 5 * Real.pi / 12 * α ^ 8 * (Fμ / FZ) ^ 2 := by
  have hKμ : 0 < Kmu := by rw [Kmu_eq]; exact Real.pi_pos
  have h := QEG.PaperIII.pullback_identities Kmu KZ α Fμ FZ hKμ KZ_pos hα hFμ hFZ
  exact ⟨h.2.2.2.2.2.2.2.1 KZ_sq, h.2.2.2.2.2.2.2.2 Kmu_eq KZ_sq⟩

/-- **The quartic coupling from the derived window.** The window of the fine-structure invariant
that `lambda_from_return` reads is the one returned by the derived residues. -/
theorem lambda_from_return_derived :
    let z := alphaPrim
    let ε := ∫ t in (0 : ℝ)..1, 4 * π ^ 2 * z * Real.exp (-z * t)
    let q := 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)))
    let a := 1 / z - 1 + 2 * z / (1 + z * q)
    2.3844e-44 ≤
      1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * (1 / a) ^ 2) ^ 2) ∧
    1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * (1 / a) ^ 2) ^ 2)
      ≤ 2.3847e-44 := by
  intro z ε q a
  have h := alpha_window_derived
  exact QEG.Gravity.Alpha.lambda_from_return (1 / a) h.2.2.1 h.2.2.2

/-! ## The Cayley moment from the structural data -/

section Moment

open QEG.Gravity.Alpha Finset

/-- The bubble over the eliminated characters of `{0,1}³`, with frequencies `√|σ|`. -/
noncomputable def bubble (ε : ℝ) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0), 1 / ((wt σ : ℝ) * (2 * √(wt σ) - ε))

theorem bubble_zero_pos : 0 < bubble 0 := by
  rw [bubble, atlas_sum (fun k => 1 / ((k : ℝ) * (2 * √(k : ℝ) - 0)))]
  simp only [Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, sub_zero]
  positivity

/-- The ray of the source: the cross coefficient of `Q₂² = (3τ² + |S|²)²` over its `τ⁴`
coefficient. -/
noncomputable def sourceRay : ℝ := 6 / 9

theorem sourceRay_eq : sourceRay = 2 / 3 := (source_ray 0 0).2

/-- The normalized fast image `‖w‖²`: the trace vertex three times the unit one and the shear vertex
on the source ray, over the zero-energy normalization. -/
noncomputable def gramMoment (ε : ℝ) : ℝ :=
  (9 * (1 ^ 2 / 2 * bubble ε) + 5 * (sourceRay * 1) ^ 2 / 8 * bubble ε) / (1 ^ 2 / 2 * bubble 0)

/-- **The Cayley moment from the structural data.** `q = 1 + ‖w‖² = 1 + (86/9) R(ε)`. -/
theorem cayley_moment_eq (ε : ℝ) :
    1 + gramMoment ε = 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) +
      1 / (3 * (2 * √3 - ε))) / (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3))) := by
  have h0 := bubble_zero_pos.ne'
  have hg := QEG.Gravity.Cayley.gram_moment 1 (sourceRay * 1) (bubble ε) (bubble ε) (bubble 0)
    (bubble ε) (bubble 0) one_ne_zero h0 h0
  have hr : sourceRay * 1 / 1 = 2 / 3 := by rw [sourceRay_eq]; ring
  have hR : bubble ε / bubble 0 = (3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) +
      1 / (3 * (2 * √3 - ε))) / (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)) := bubble_ratio ε
  rw [gramMoment, hg.1, hr, ← hR]
  have h2 := hg.2
  linarith

/-- **The fine-structure window from the structural data alone.** The seed is the derived
`α_prim`, the finite-history load is its integral, and the moment is the Gram norm of the fast
image over the bubble of the eliminated characters. -/
theorem alpha_window_structural :
    let z := alphaPrim
    let ε := ∫ t in (0 : ℝ)..1, 4 * π ^ 2 * z * Real.exp (-z * t)
    let q := 1 + gramMoment ε
    let a := 1 / z - 1 + 2 * z / (1 + z * q)
    137.035998 ≤ a ∧ a ≤ 137.036 ∧ 7.2973e-3 ≤ 1 / a ∧ 1 / a ≤ 7.2974e-3 := by
  intro z ε q a
  exact alpha_window z ε q a alphaPrim_eq (history_load z) (cayley_moment_eq ε) rfl

end Moment

end QEG.Principle
