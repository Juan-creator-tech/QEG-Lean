module

public import QEG.PaperI.SymplecticDilation
public import QEG.PaperI.DilationCovariance

/-!
# Paper I, Proposition «Dilation covariance of the quantum kinematics», from the field identity

On regular Cauchy data (continuous, compactly supported pairs `(q, v)` on the slice) the reduced
symplectic form `Ω_red` is bilinear (`omegaB`) and the carrier dilation is linear (`dilL`), with
`Ω_red(σ_λ a, σ_λ b) = λ² Ω_red(a, b)` (`omega_dilation`). For a finite family of modes in the energy
frame (Gram matrix of `Ω_red` equal to `B⁻¹`) and the dilated family (Gram `B'⁻¹`), the matrix
identity `σᵀ B'⁻¹ σ = λ² B⁻¹` is therefore a theorem (`gram_dilation`), and the conclusions of
`dilation_covariance_flow` follow with no matrix-level hypothesis on `Ω`
(`dilation_covariance_field`).
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix
open scoped Matrix.Norms.Operator MatrixOrder

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Regular Cauchy data: continuous, compactly supported pairs. -/
def CData : Submodule ℝ ((E3 → ℝ) × (E3 → ℝ)) where
  carrier := {a | Continuous a.1 ∧ HasCompactSupport a.1 ∧ Continuous a.2 ∧ HasCompactSupport a.2}
  add_mem' := by
    rintro a b ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    exact ⟨h1.add k1, h2.add k2, h3.add k3, h4.add k4⟩
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero, continuous_const, HasCompactSupport.zero⟩
  smul_mem' := by
    rintro c a ⟨h1, h2, h3, h4⟩
    exact ⟨continuous_const.mul h1, h2.smul_left, continuous_const.mul h3, h4.smul_left⟩

theorem integrable_pair {f g : E3 → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport (hfc.mul_right)

/-- `Ω_red` as a bilinear form on regular Cauchy data. -/
noncomputable def omegaB : CData →ₗ[ℝ] CData →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => omegaRed a.1 b.1)
    (fun a a' b => by
      obtain ⟨a1, a2, a3, a4⟩ := a.2; obtain ⟨c1, c2, c3, c4⟩ := a'.2; obtain ⟨b1, b2, b3, b4⟩ := b.2
      simp only [omegaRed, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [← integral_add]
      · congr 1; funext x; ring
      · exact (integrable_pair a3 a4 b1).sub (integrable_pair b3 b4 a1)
      · exact (integrable_pair c3 c4 b1).sub (integrable_pair b3 b4 c1))
    (fun c a b => by
      simp only [omegaRed, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul]
      rw [← integral_const_mul]; congr 1; funext x; ring)
    (fun a b b' => by
      obtain ⟨a1, a2, a3, a4⟩ := a.2; obtain ⟨c1, c2, c3, c4⟩ := b'.2; obtain ⟨b1, b2, b3, b4⟩ := b.2
      simp only [omegaRed, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [← integral_add]
      · congr 1; funext x; ring
      · exact (integrable_pair a3 a4 b1).sub (integrable_pair b3 b4 a1)
      · exact (integrable_pair a3 a4 c1).sub (integrable_pair c3 c4 a1))
    (fun c a b => by
      simp only [omegaRed, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul]
      rw [← integral_const_mul]; congr 1; funext x; ring)

/-- The scaling homeomorphism `x ↦ λ⁻¹ x` of the slice. -/
noncomputable def scaleH (lam : ℝ) (hl : 0 < lam) : E3 ≃ₜ E3 :=
  Homeomorph.smulOfNeZero lam⁻¹ (inv_ne_zero hl.ne')

/-- The carrier dilation as a linear map of regular Cauchy data. -/
noncomputable def dilL (lam : ℝ) (hl : 0 < lam) : CData →ₗ[ℝ] CData where
  toFun a := ⟨dilCauchy lam a.1, by
    obtain ⟨h1, h2, h3, h4⟩ := a.2
    refine ⟨h1.comp (continuous_const_smul _), ?_, continuous_const.mul (h3.comp (continuous_const_smul _)), ?_⟩
    · exact h2.comp_homeomorph (scaleH lam hl)
    · exact (h4.comp_homeomorph (scaleH lam hl)).mul_left⟩
  map_add' a b := by
    ext x <;> simp [dilCauchy, mul_add]
  map_smul' c a := by
    ext x <;> simp [dilCauchy] ; ring

/-- **Proposition «Dilation covariance of the quantum kinematics», from the field identity.** For a
family of modes `e` in the energy frame of `B` (Gram matrix of `Ω_red` equal to `B⁻¹`), the dilated
family `e'` in the energy frame of `B'`, the dilation acting by `σ` between them, and time
translation of dilated solutions equal to the dilation of the translation by `t/λ`: `σ` is `√λ`
times an orthogonal map, commutes with the complex structures and scales the frequency metric by
`λ²`. -/
theorem dilation_covariance_field {ι : Type} [Fintype ι] [DecidableEq ι] (lam : ℝ) (hl : 0 < lam)
    (e e' : ι → CData) (σ B B' : Matrix ι ι ℝ)
    (hT : ∀ j, dilL lam hl (e j) = ∑ i, σ i j • e' i)
    (hE : Matrix.of (fun i j => omegaB (e i) (e j)) = B⁻¹)
    (hE' : Matrix.of (fun i j => omegaB (e' i) (e' j)) = B'⁻¹)
    (hB : Bᵀ = -B) (hu : IsUnit B) (hB' : B'ᵀ = -B') (hu' : IsUnit B')
    (hflow : ∀ t : ℝ, NormedSpace.exp (t • B') * σ = σ * NormedSpace.exp ((t / lam) • B)) :
    σᵀ * σ = lam • (1 : Matrix ι ι ℝ) ∧
      σ * (B * (CFC.sqrt (Bᵀ * B))⁻¹) = (B' * (CFC.sqrt (B'ᵀ * B'))⁻¹) * σ ∧
      σᵀ * (B'⁻¹ * (B' * (CFC.sqrt (B'ᵀ * B'))⁻¹)) * σ =
        lam ^ 2 • (B⁻¹ * (B * (CFC.sqrt (Bᵀ * B))⁻¹)) := by
  have hΩ : σᵀ * B'⁻¹ * σ = lam ^ 2 • B⁻¹ := by
    rw [← hE, ← hE']
    exact gram_dilation omegaB (dilL lam hl) lam
      (fun x y => omega_dilation lam hl x.1 y.1) e e' σ hT
  exact FieldFock.dilation_covariance_flow B B' σ hB hu hB' hu' lam hl hΩ hflow

end QEG.PaperI
