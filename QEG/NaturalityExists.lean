module

public import QEG.Naturality

@[expose] public section

/-!
# The Levi-Civita connection is natural (existence)

`leviCivita_natural`: the Levi-Civita operator obeys the affine transformation law
under every second-order change of chart, so the uniqueness theorem
`natural_eq_levi_civita` is not vacuous: there is exactly one natural first-order
connection.

The proof lowers the index: the Christoffel symbols of the first kind transform as
`Γ'_{σμν} = A^d_σ A^α_μ A^β_ν Γ_{dαβ} + (AᵀG)_{σd} B^d_{μν}`, and raising with
`(AᵀGA)⁻¹ = A⁻¹ G⁻¹ (Aᵀ)⁻¹` gives `Γ' = A⁻¹ (Γ(A·,A·) + B)`.
-/

namespace QEG.Naturality

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Christoffel symbols of the first kind. -/
noncomputable def lowered (J : Jet ι) (d α β : ι) : ℝ :=
  (1 / 2) * (J.dg α d β + J.dg β d α - J.dg d α β)

/-- The tensorial part of the transformed first derivatives. -/
noncomputable def tpart (A : Matrix ι ι ℝ) (J : Jet ι) (c k a : ι) : ℝ :=
  ∑ p, ∑ d, ∑ e, A p c * A d k * A e a * J.dg p d e

theorem lowered_tpart (A : Matrix ι ι ℝ) (J : Jet ι) (σ μ ν : ι) :
    (1 / 2) * (tpart A J μ σ ν + tpart A J ν σ μ - tpart A J σ μ ν) =
      ∑ d, A d σ * ∑ α, ∑ β, A α μ * A β ν * lowered J d α β := by
  have hR1 : tpart A J μ σ ν = ∑ d, ∑ α, ∑ β, A d σ * (A α μ * A β ν * J.dg α d β) := by
    unfold tpart
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    ring
  have hR2 : tpart A J ν σ μ = ∑ d, ∑ α, ∑ β, A d σ * (A α μ * A β ν * J.dg β d α) := by
    unfold tpart
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    ring
  have hR3 : tpart A J σ μ ν = ∑ d, ∑ α, ∑ β, A d σ * (A α μ * A β ν * J.dg d α β) := by
    unfold tpart
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    ring
  rw [hR1, hR2, hR3]
  simp only [lowered, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro α _
  apply Finset.sum_congr rfl; intro β _
  ring

/-- The part of the transformed first derivatives that carries `B`. -/
noncomputable def npart (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ) (J : Jet ι) (x y z : ι) : ℝ :=
  ∑ d, (A.transpose * J.g) x d * B d y z

theorem transformJet_dg (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ) (J : Jet ι)
    (hsym : ∀ a b, J.g a b = J.g b a) (c k a : ι) :
    (transformJet A B J).dg c k a = tpart A J c k a + npart A B J a k c + npart A B J k a c := by
  simp only [transformJet, tpart, npart, mul_add, Finset.sum_add_distrib, add_assoc]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl; intro d _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro e _
    rw [hsym d e]; ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro d _
    ring

theorem lowered_transform (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ) (J : Jet ι)
    (hsym : ∀ a b, J.g a b = J.g b a) (hB : ∀ σ μ ν, B σ μ ν = B σ ν μ) (σ μ ν : ι) :
    lowered (transformJet A B J) σ μ ν =
      (∑ d, A d σ * ∑ α, ∑ β, A α μ * A β ν * lowered J d α β) + npart A B J σ μ ν := by
  have hN : ∀ x y z, npart A B J x y z = npart A B J x z y := by
    intro x y z; unfold npart; apply Finset.sum_congr rfl; intro d _; rw [hB]
  show (1 / 2) * ((transformJet A B J).dg μ σ ν + (transformJet A B J).dg ν σ μ -
    (transformJet A B J).dg σ μ ν) = _
  rw [transformJet_dg A B J hsym, transformJet_dg A B J hsym, transformJet_dg A B J hsym,
    ← lowered_tpart]
  rw [hN ν σ μ, hN μ σ ν, hN σ ν μ]
  ring

/-- **The Levi-Civita connection is natural.** -/
theorem leviCivita_natural : Natural (leviCivita (ι := ι)) := by
  intro J A B hJ hA hB
  have hsym : ∀ a b, J.g a b = J.g b a := fun a b => by
    have := congrFun (congrFun hJ.1 b) a
    simpa [Matrix.transpose_apply] using this
  have hAu : IsUnit A.det := Ne.isUnit hA
  have hAtu : IsUnit A.transpose.det := by rw [Matrix.det_transpose]; exact hAu
  have hGu : IsUnit J.g.det := Ne.isUnit hJ.2.1
  have hinv : (A.transpose * J.g * A)⁻¹ = A⁻¹ * J.g⁻¹ * A.transpose⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hk1 : (A.transpose * J.g * A)⁻¹ * A.transpose = A⁻¹ * J.g⁻¹ := by
    rw [hinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAtu, Matrix.mul_one]
  have hk2 : (A.transpose * J.g * A)⁻¹ * (A.transpose * J.g) = A⁻¹ := by
    rw [hinv, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose⁻¹, Matrix.nonsing_inv_mul _ hAtu,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGu, Matrix.mul_one]
  funext ρ μ ν
  set V : ι → ℝ := fun d => ∑ α, ∑ β, A α μ * A β ν * lowered J d α β
  set b : ι → ℝ := fun d => B d μ ν
  -- left side as a matrix-vector product
  have hL : leviCivita (transformJet A B J) ρ μ ν =
      ((A.transpose * J.g * A)⁻¹ *ᵥ (A.transpose *ᵥ V + (A.transpose * J.g) *ᵥ b)) ρ := by
    have : ∀ σ, (1 / 2) * ((transformJet A B J).dg μ σ ν + (transformJet A B J).dg ν σ μ -
        (transformJet A B J).dg σ μ ν) = (A.transpose *ᵥ V + (A.transpose * J.g) *ᵥ b) σ := by
      intro σ
      have := lowered_transform A B J hsym hB σ μ ν
      rw [show lowered (transformJet A B J) σ μ ν = (1 / 2) * ((transformJet A B J).dg μ σ ν +
        (transformJet A B J).dg ν σ μ - (transformJet A B J).dg σ μ ν) from rfl] at this
      rw [this]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, npart, V, b]
    unfold leviCivita
    rw [Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro σ _
    rw [← this σ]
    show 1 / 2 * ((transformJet A B J).g⁻¹ ρ σ * _) = _
    simp only [transformJet]
    ring
  have hL2 : ((A.transpose * J.g * A)⁻¹ *ᵥ (A.transpose *ᵥ V + (A.transpose * J.g) *ᵥ b)) =
      A⁻¹ *ᵥ (J.g⁻¹ *ᵥ V + b) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hk1, hk2,
      Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  -- right side
  have key : ∀ σ, ∑ α, ∑ β, leviCivita J σ α β * A α μ * A β ν = ∑ d, J.g⁻¹ σ d * V d := by
    intro σ
    have h1 : ∀ α β, leviCivita J σ α β = ∑ d, J.g⁻¹ σ d * lowered J d α β := by
      intro α β
      simp only [leviCivita, lowered, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _; ring
    simp only [h1, V, Finset.mul_sum, Finset.sum_mul]
    calc ∑ α, ∑ β, ∑ d, J.g⁻¹ σ d * lowered J d α β * A α μ * A β ν
        = ∑ α, ∑ d, ∑ β, J.g⁻¹ σ d * lowered J d α β * A α μ * A β ν :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ d, ∑ α, ∑ β, J.g⁻¹ σ d * lowered J d α β * A α μ * A β ν := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _
          ring
  have hR : transformConn A B (leviCivita J) ρ μ ν = (A⁻¹ *ᵥ (J.g⁻¹ *ᵥ V + b)) ρ := by
    unfold transformConn
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, key, b]
  rw [hL, hL2, hR]

/-- **There is exactly one natural first-order connection**, and it is Levi-Civita. -/
theorem exists_unique_natural :
    Natural (leviCivita (ι := ι)) ∧
      ∀ C : Jet ι → ι → ι → ι → ℝ, Natural C → ∀ J : Jet ι, J.Admissible → C J = leviCivita J :=
  ⟨leviCivita_natural, fun C hC J hJ => natural_eq_levi_civita C hC J hJ⟩

/-! ## The natural density -/

/-- A zeroth-order density operator is natural when it transforms by `|det A|` under
a linear change of chart. -/
def NaturalDensity (m : Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (g A : Matrix ι ι ℝ), m (A.transpose * g * A) = |A.det| * m g

/-- `√|det G|` is a natural density. -/
theorem sqrt_det_natural : NaturalDensity (fun g : Matrix ι ι ℝ => Real.sqrt |g.det|) := by
  intro g A
  simp only [Matrix.det_mul, Matrix.det_transpose]
  rw [show A.det * g.det * A.det = A.det ^ 2 * g.det by ring, abs_mul, abs_pow,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _)]

/-- **Naturality leaves only the determinant density.** On each congruence class a
natural density is a constant multiple of `√|det G|`: for `g' = Aᵀ g A`,
`m(g') √|det g| = m(g) √|det g'|`. -/
theorem natural_density_ratio (m : Matrix ι ι ℝ → ℝ) (hm : NaturalDensity m)
    (g A : Matrix ι ι ℝ) :
    m (A.transpose * g * A) * Real.sqrt |g.det| =
      m g * Real.sqrt |(A.transpose * g * A).det| := by
  have h := sqrt_det_natural g A
  simp only at h
  rw [hm, h]
  ring

end QEG.Naturality
