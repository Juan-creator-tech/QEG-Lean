module

public import QEG.PaperI.ClosureFromPostulate
public import QEG.PaperI.Geometry
public import QEG.PaperI.Locality
public import QEG.PaperI.StageTangent
public import QEG.PaperI.PrimitiveBlock

/-!
# Paper I: returns, readouts and natural constructions over the one world (l. 1392-1430, 1509-1550, 1590-1635)

* l. 1392: `return_isometry` (a return of the recorded data preserves the recorded Hessian: the last step of the derivation of the proposition at l. 539), `return_tangent`,
  `relative_unit_of_postulate`.
* l. 1509: `familyWorld`, `readout_of_postulate`, `readout_isometry`: the complete data of a family are its linear relations and the comparison on its combinations.
* l. 1590: `density_of_natural`, `density_exists`: the natural density, on the nondegenerate symmetric forms and with naturality under invertible changes of chart only;
  `levi_civita_iff`: the Levi-Civita connection is the torsion-free metric one.

(l. 1559, constructions are local, is `Reached.local` in `Locality`: a construction is made in steps, each from a point or its immediate neighbours, clause (c).)
-/

@[expose] public section

namespace QEG.PaperI

open Matrix Topology QEG.TT QEG.PaperI.Symbol

variable {W : World}

/-! ### returns of the complete recorded data (l. 1392) -/
section returns
variable (hW : W.SingleSubstrate)
include hW

/-- **(i) A closed same-complete-datum return preserves the recorded Hessian**: `R*HR = H` -/
theorem return_isometry {V : Type} (H : V → V → ℝ) (R : V → V) (P : (recordedFormWorld W.B H fun _ _ => R).Part W) (v w : V) : H (R v) (R w) = H v w :=
  recorded_form_preserved (P.single hW) 0 0 v w

/-- **(i) for the degree-normalized tangent** `L_x = m⁻¹DR_x` of a return homogeneous of degree `m`, when it is itself such a return; it takes `x` to `R x` -/
theorem return_tangent {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (H : V → V → ℝ) (R : V → V) (D : V →L[ℝ] V) (x : V) (m : ℕ) (hm : 1 ≤ m) (hD : HasFDerivAt R D x)
    (hhom : ∀ t : ℝ, 0 < t → R (t • x) = t ^ m • R x) (P : (recordedFormWorld W.B H fun _ _ => ⇑((m : ℝ)⁻¹ • D)).Part W) :
    (∀ v w, H (((m : ℝ)⁻¹ • D) v) (((m : ℝ)⁻¹ • D) w) = H v w) ∧ ((m : ℝ)⁻¹ • D) x = R x :=
  ⟨return_isometry hW H _ P, euler_tangent R D x m hm hD hhom⟩

/-- **(ii)** For two returns of the same complete datum, `T = R₂⁻¹R₁` is an `H`-isometry; and if `T = λU` with `λ > 0` and `U` an `H`-isometry, then `λ = 1`. `H` is positive. -/
theorem relative_unit_of_postulate {V : Type} [AddCommGroup V] [Module ℝ V] [Nontrivial V] (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hpos : ∀ v, v ≠ 0 → 0 < H v v) (R₁ R₂ : V ≃ₗ[ℝ] V)
    (P₁ : (recordedFormWorld W.B (fun v w => H v w) fun _ _ => ⇑R₁).Part W) (P₂ : (recordedFormWorld W.B (fun v w => H v w) fun _ _ => ⇑R₂).Part W) :
    (∀ v w, H (R₂.symm (R₁ v)) (R₂.symm (R₁ w)) = H v w) ∧
      ∀ (U : V →ₗ[ℝ] V) (lam : ℝ), 0 < lam → (∀ v w, H (U v) (U w) = H v w) → (∀ v, R₂.symm (R₁ v) = lam • U v) → lam = 1 := by
  have h1 := return_isometry hW _ _ P₁
  have h2 := return_isometry hW _ _ P₂
  have hT : ∀ v w, H (R₂.symm (R₁ v)) (R₂.symm (R₁ w)) = H v w := fun v w => by
    rw [← h2, R₂.apply_symm_apply, R₂.apply_symm_apply, h1]
  refine ⟨hT, fun U lam hl hU hTU => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine relative_unit H ⟨v, v, (hpos v hv).ne'⟩ U hU hl fun a b => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, ← hTU, ← hTU, hT]
end returns

/-! ### complete comparison (l. 1509) -/

/-- **A finite family of increments with its complete data**: the operations constructed at this stage are the composition of increments and the comparison `F`, so the complete data of a
family are its linear relations and the values of `F` on its combinations; what is read is a kinematic readout. -/
def familyWorld (Bearer : Type) {V : Type} [AddCommGroup V] [Module ℝ V] (F : V → ℝ) {r : ℕ} {Z : Type} (R : (Fin r → V) → Z → ℝ) : World where
  B := Bearer
  ι := Z
  X _ := Fin r → V
  D _ := Set (Fin r → ℝ) × ((Fin r → ℝ) → ℝ)
  desc _ u := ({c | ∑ i, c i • u i = 0}, fun c => F (∑ i, c i • u i))
  O z u := R u z

/-- **Every unmarked readout factors through the linear relations and the Gram matrix** `Γ_ij = ¼[F(v_i + v_j) − F(v_i − v_j)]` -/
theorem readout_of_postulate {n : ℕ} (K : RawCarrier W n) (hW : W.SingleSubstrate) {r : ℕ} {Z : Type} (R : (Fin r → K.V) → Z → ℝ) (P : (familyWorld W.B K.F R).Part W)
    (u w : Fin r → K.V) (hrel : ∀ c : Fin r → ℝ, ∑ i, c i • u i = 0 ↔ ∑ i, c i • w i = 0)
    (hgram : ∀ i j, (K.F (u i + u j) - K.F (u i - u j)) / 4 = (K.F (w i + w j) - K.F (w i - w j)) / 4) : R u = R w := by
  obtain ⟨B, hBs, hB, hpol⟩ := (K.carrier hW).model.bilinear_reconstruction
  have hF : ∀ c : Fin r → ℝ, K.F (∑ i, c i • u i) = K.F (∑ i, c i • w i) :=
    ((K.carrier hW).model.complete_data_iff_gram B hBs hB u w).2 fun i j => ((hpol (u i) (u j)).trans (hgram i j)).trans (hpol (w i) (w j)).symm
  funext z
  exact World.no_uncaused_difference (P.single hW) z (x := u) (y := w) (Prod.ext (Set.ext hrel) (funext hF))

/-- **and it is constant on the orbits of the carrier isometries** -/
theorem readout_isometry {n : ℕ} (K : RawCarrier W n) (hW : W.SingleSubstrate) {r : ℕ} {Z : Type} (R : (Fin r → K.V) → Z → ℝ) (P : (familyWorld W.B K.F R).Part W)
    (A : K.V ≃ₗ[ℝ] K.V) (hA : ∀ v, K.F (A v) = K.F v) (u : Fin r → K.V) : R (fun i => A (u i)) = R u := by
  refine readout_of_postulate K hW R P _ _ (fun c => ?_) fun i j => by rw [← map_add, ← map_sub, hA, hA]
  have e : ∑ i, c i • A (u i) = A (∑ i, c i • u i) := by simp [map_sum]
  rw [e, map_eq_zero_iff A A.injective]

/-! ### the natural density (l. 1590) -/

/-- **Proposition «Natural density and connection», (i).** A density `f(G_x)` of order zero, natural under the invertible linear changes of chart, that is one on every orthonormal frame
(on the forms `diag(±1)`), is `√|det G|` on every nondegenerate symmetric form. -/
theorem density_of_natural {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Matrix ι ι ℝ → ℝ) (hf : ∀ G A : Matrix ι ι ℝ, Gᵀ = G → G.det ≠ 0 → A.det ≠ 0 → f (Aᵀ * G * A) = |A.det| * f G)
    (hunit : ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → f (diagonal σ) = 1) (G : Matrix ι ι ℝ) (hs : Gᵀ = G) (hd : G.det ≠ 0) : f G = Real.sqrt |G.det| := by
  obtain ⟨F, Finv, σ, hF, hσ, hfr⟩ := Block.exists_sign_frame G hs hd
  have hFd : F.det ≠ 0 := fun h => by
    have := congrArg Matrix.det hF; rw [det_mul, h, mul_zero, det_one] at this; exact zero_ne_one this
  have h1 : |F.det| * f G = 1 := by rw [← hf G F hs hd hFd, hfr, hunit σ hσ]
  have h2 : |F.det| ^ 2 * |G.det| = 1 := by
    have h := congrArg (fun M => |Matrix.det M|) hfr
    simp only [det_mul, det_transpose, abs_mul, det_diagonal] at h
    have h3 : |∏ i, σ i| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => by rcases hσ i with e | e <;> rw [e] <;> simp
    rw [h3] at h; nlinarith [h]
  have hp : 0 < |F.det| := abs_pos.2 hFd
  have h4 : f G = |F.det|⁻¹ := by field_simp; linarith
  have h5 : |G.det| = (|F.det|⁻¹) ^ 2 := by field_simp; linarith
  rw [h5, Real.sqrt_sq (by positivity), h4]

/-- existence in (i): the density is natural and is one on orthonormal frames -/
theorem density_exists {ι : Type*} [Fintype ι] [DecidableEq ι] : (∀ G A : Matrix ι ι ℝ, √|(Aᵀ * G * A).det| = |A.det| * √|G.det|) ∧
    ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → √|(diagonal σ).det| = 1 := by
  refine ⟨fun G A => ?_, fun σ hσ => ?_⟩
  · rw [det_mul, det_mul, det_transpose, show A.det * G.det * A.det = A.det ^ 2 * G.det by ring, abs_mul, abs_of_nonneg (sq_nonneg A.det), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  · rw [det_diagonal, Finset.abs_prod, Finset.prod_eq_one fun i _ => by rcases hσ i with e | e <;> rw [e] <;> simp, Real.sqrt_one]

section connection
open QEG.Naturality
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- `Γ` has no torsion and preserves the metric of the jet -/
def TorsionFreeMetric (J : Jet ι) (C : ι → ι → ι → ℝ) : Prop :=
  (∀ ρ μ ν, C ρ μ ν = C ρ ν μ) ∧ ∀ k a b, J.dg k a b = ∑ σ, J.g b σ * C σ k a + ∑ σ, J.g a σ * C σ k b
/-- **(ii) The Levi-Civita connection is characterized by `T = 0` and `∇G = 0`** -/
theorem levi_civita_iff (J : Jet ι) (hJ : J.Admissible) (C : ι → ι → ι → ℝ) : TorsionFreeMetric J C ↔ C = leviCivita J := by
  obtain ⟨hs, hd, hdg⟩ := hJ
  have hu : IsUnit J.g.det := isUnit_iff_ne_zero.2 hd
  have low : ∀ (T : ι → ℝ) (a : ι), ∑ σ, J.g a σ * ∑ τ, J.g⁻¹ σ τ * T τ = T a := fun T a => by
    have h : J.g *ᵥ (J.g⁻¹ *ᵥ T) = T := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    exact congrFun h a
  have up : ∀ (T : ι → ℝ) (a : ι), ∑ σ, J.g⁻¹ a σ * ∑ τ, J.g σ τ * T τ = T a := fun T a => by
    have h : J.g⁻¹ *ᵥ (J.g *ᵥ T) = T := by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    exact congrFun h a
  constructor
  · rintro ⟨h1, h2⟩
    funext ρ μ ν
    have h3 : ∀ σ, J.dg μ σ ν + J.dg ν σ μ - J.dg σ μ ν = 2 * ∑ τ, J.g σ τ * C τ μ ν := fun σ => by
      rw [h2 μ σ ν, h2 ν σ μ, h2 σ μ ν]
      simp only [h1 _ ν μ, h1 _ ν σ, h1 _ μ σ]
      ring
    show _ = 1 / 2 * ∑ σ, J.g⁻¹ ρ σ * (J.dg μ σ ν + J.dg ν σ μ - J.dg σ μ ν)
    simp only [h3, mul_left_comm _ (2 : ℝ)]
    rw [← Finset.mul_sum, up (fun τ => C τ μ ν) ρ]; ring
  · rintro rfl
    have h4 : ∀ a k b, ∑ σ, J.g a σ * leviCivita J σ k b = 1 / 2 * (J.dg k a b + J.dg b a k - J.dg a k b) := fun a k b => by
      rw [← low (fun τ => J.dg k τ b + J.dg b τ k - J.dg τ k b) a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by show _ * (1 / 2 * _) = _; ring
    refine ⟨fun ρ μ ν => ?_, fun k a b => ?_⟩
    · show 1 / 2 * _ = 1 / 2 * _
      congr 1; exact Finset.sum_congr rfl fun σ _ => by rw [hdg σ μ ν]; ring
    · rw [h4, h4, hdg k b a, hdg b k a, hdg a b k]; ring
end connection

end QEG.PaperI
