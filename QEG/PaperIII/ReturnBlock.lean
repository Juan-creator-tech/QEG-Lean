module

public import Mathlib

/-!
# Paper III, §6–7: storage domain, dressed phase block and the scalar return data

* `rotation_transitive`, `storage_domain_ball` (Lemma 6.11): proper rotations of `ℝ³` act
  transitively on each sphere (a product of two reflections), so a connected, open, bounded
  storage domain containing the source centre and invariant under `SO(3)` is a ball `B_R`.
* `incidence_multiplicities` (Thm. 7.24, Thm. 7.17(iii)): the binary incidence characters of
  `{0,1}³` have Hamming weights `1, 2, 3` with multiplicities `(3, 3, 1)`, seven in all.
* `diagonal_commutes_projector` (Thm. 7.19): a diagonal edge weight commutes with every
  coordinate projector, so the non-spatial Walsh components decouple from the source.
* `schur_phase_elimination` (Thm. 7.22): for the block form `[[K_ph, Bᵀ], [B, K_⊥]]` with
  `K_⊥ > 0`, the minimum over the complement is `K_ph - Bᵀ K_⊥⁻¹ B`, attained at
  `y = -K_⊥⁻¹ B x`.
* `resolvent_trace_unitary` (Thm. 7.26): unitarily equivalent representatives have the same
  resolvent traces.
-/

@[expose] public section

open Matrix Submodule

namespace QEG.PaperIII

/-! ## Isotropy fixes the storage domain -/

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem rotation_transitive (x y : E3) (h : ‖x‖ = ‖y‖) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, LinearMap.det (R.toLinearEquiv.toLinearMap) = 1 ∧ R x = y := by
  by_cases hxy : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, by simp, by simp [hxy]⟩
  -- a vector orthogonal to `y`
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (ℝ ∙ y)ᗮ, w ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro hb
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y)
    rw [hb, finrank_bot, add_zero, finrank_euclideanSpace, Fintype.card_fin] at h1
    have h2 : Module.finrank ℝ (ℝ ∙ y) ≤ 1 := by
      by_cases hy : y = 0
      · subst hy; rw [span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
      · rw [finrank_span_singleton hy]
    omega
  have hdet : ∀ v : E3, v ≠ 0 →
      LinearMap.det (reflection (ℝ ∙ v)ᗮ).toLinearEquiv.toLinearMap = -1 := by
    intro v hv
    have := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ v)ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at this
    exact this
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  refine ⟨(reflection (ℝ ∙ (x - y))ᗮ).trans (reflection (ℝ ∙ w)ᗮ), ?_, ?_⟩
  · have : ((reflection (ℝ ∙ (x - y))ᗮ).trans (reflection (ℝ ∙ w)ᗮ)).toLinearEquiv.toLinearMap =
        (reflection (ℝ ∙ w)ᗮ).toLinearEquiv.toLinearMap ∘ₗ
          (reflection (ℝ ∙ (x - y))ᗮ).toLinearEquiv.toLinearMap := rfl
    rw [this, LinearMap.det_comp, hdet w hw0, hdet _ hxy']
    norm_num
  · rw [LinearIsometryEquiv.trans_apply, reflection_sub h, reflection_eq_self_iff,
      mem_orthogonal_singleton_iff_inner_right]
    exact mem_orthogonal_singleton_iff_inner_left.mp hw

theorem storage_domain_ball (D : Set E3) (hopen : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hconn : IsPreconnected D) (h0 : (0 : E3) ∈ D)
    (hinv : ∀ R : E3 ≃ₗᵢ[ℝ] E3, LinearMap.det R.toLinearEquiv.toLinearMap = 1 →
      ∀ x ∈ D, R x ∈ D) :
    ∃ R : ℝ, 0 < R ∧ D = Metric.ball 0 R := by
  have hnorm : ∀ x ∈ D, ∀ y : E3, ‖y‖ = ‖x‖ → y ∈ D := by
    intro x hx y hy
    obtain ⟨R, hR, hRx⟩ := rotation_transitive x y hy.symm
    exact hRx ▸ hinv R hR x hx
  set S : Set ℝ := norm '' D with hSdef
  have hSbdd : BddAbove S := by
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall 0
    refine ⟨r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa using hr hx
  have hSne : S.Nonempty := ⟨‖(0 : E3)‖, 0, h0, rfl⟩
  have hSconn : IsPreconnected S := hconn.image _ continuous_norm.continuousOn
  have h0S : (0 : ℝ) ∈ S := ⟨0, h0, norm_zero⟩
  have hball : ∀ x ∈ D, ∃ ε > 0, Metric.ball x ε ⊆ D := fun x hx => Metric.isOpen_iff.mp hopen x hx
  refine ⟨sSup S, ?_, ?_⟩
  · obtain ⟨ε, hε, hεD⟩ := hball 0 h0
    set v : E3 := (ε / 2) • EuclideanSpace.single 0 1
    have hv : ‖v‖ = ε / 2 := by
      rw [norm_smul, EuclideanSpace.single, PiLp.norm_single]; simp [abs_of_pos hε]
    have hvD : v ∈ D := hεD (by rw [mem_ball_zero_iff, hv]; linarith)
    have : ε / 2 ≤ sSup S := le_csSup hSbdd ⟨v, hvD, hv⟩
    linarith
  · ext y
    rw [mem_ball_zero_iff]
    constructor
    · intro hy
      by_cases hy0 : y = 0
      · subst hy0
        obtain ⟨ε, hε, hεD⟩ := hball 0 h0
        set v : E3 := (ε / 2) • EuclideanSpace.single 0 1
        have hv : ‖v‖ = ε / 2 := by
          rw [norm_smul, EuclideanSpace.single, PiLp.norm_single]; simp [abs_of_pos hε]
        have hvD : v ∈ D := hεD (by rw [mem_ball_zero_iff, hv]; linarith)
        have : ε / 2 ≤ sSup S := le_csSup hSbdd ⟨v, hvD, hv⟩
        rw [norm_zero]; linarith
      · obtain ⟨ε, hε, hεD⟩ := hball y hy
        have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        set z : E3 := y + (ε / 2 / ‖y‖) • y
        have hz : ‖z‖ = ‖y‖ + ε / 2 := by
          have : z = (1 + ε / 2 / ‖y‖) • y := by simp [z, add_smul]
          rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp
        have hzD : z ∈ D := hεD (by
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity :
            (0 : ℝ) ≤ ε / 2 / ‖y‖)]
          field_simp
          linarith)
        have : ‖z‖ ≤ sSup S := le_csSup hSbdd ⟨z, hzD, rfl⟩
        linarith
    · intro hy
      obtain ⟨s, ⟨x, hx, rfl⟩, hs⟩ := exists_lt_of_lt_csSup hSne hy
      obtain ⟨z, hz, hzy⟩ := hSconn.Icc_subset h0S ⟨x, hx, rfl⟩ ⟨norm_nonneg y, hs.le⟩
      exact hnorm z hz y hzy.symm

/-! ## Incidence multiplicities and the decoupled non-spatial components -/

/-- Hamming weight of a binary incidence character of `{0,1}³`. -/
def hammingWeight (σ : Fin 3 → Fin 2) : ℕ := ∑ i, (σ i : ℕ)

theorem incidence_multiplicities :
    (Finset.univ.filter fun σ : Fin 3 → Fin 2 => hammingWeight σ = 1).card = 3 ∧
    (Finset.univ.filter fun σ : Fin 3 → Fin 2 => hammingWeight σ = 2).card = 3 ∧
    (Finset.univ.filter fun σ : Fin 3 → Fin 2 => hammingWeight σ = 3).card = 1 ∧
    (Finset.univ.filter fun σ : Fin 3 → Fin 2 => σ ≠ 0).card = 7 := by
  decide

theorem diagonal_commutes_projector {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℝ)
    (s : Set n) [DecidablePred (· ∈ s)] :
    diagonal w * diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) =
      diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) * diagonal w := by
  simp only [diagonal_mul_diagonal, mul_comm]

/-! ## The dressed phase block -/

/-- Exact elimination of the positive complement: the effective phase stiffness is the Schur
complement `K_ph - Bᵀ K_⊥⁻¹ B`, attained at `y = -K_⊥⁻¹ B x`. -/
theorem schur_phase_elimination {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Kph : Matrix m m ℝ) (B : Matrix n m ℝ) (Kp : Matrix n n ℝ) (hK : Kp.PosDef) (x : m → ℝ) :
    (∀ y : n → ℝ, x ⬝ᵥ (Kph - Bᵀ * Kp⁻¹ * B) *ᵥ x ≤
      x ⬝ᵥ Kph *ᵥ x + 2 * (y ⬝ᵥ B *ᵥ x) + y ⬝ᵥ Kp *ᵥ y) ∧
    x ⬝ᵥ Kph *ᵥ x + 2 * ((-(Kp⁻¹ *ᵥ (B *ᵥ x))) ⬝ᵥ B *ᵥ x) +
        (-(Kp⁻¹ *ᵥ (B *ᵥ x))) ⬝ᵥ Kp *ᵥ (-(Kp⁻¹ *ᵥ (B *ᵥ x))) =
      x ⬝ᵥ (Kph - Bᵀ * Kp⁻¹ * B) *ᵥ x := by
  have hu : IsUnit Kp.det := (Matrix.isUnit_iff_isUnit_det Kp).mp hK.isUnit
  have hsymm : Kpᵀ = Kp := by
    have := hK.1; rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this; exact this
  set b := B *ᵥ x
  set u := Kp⁻¹ *ᵥ b
  have hKu : Kp *ᵥ u = b := by
    simp only [u, mulVec_mulVec, mul_nonsing_inv Kp hu, one_mulVec]
  have hsym : ∀ v w : n → ℝ, v ⬝ᵥ Kp *ᵥ w = w ⬝ᵥ Kp *ᵥ v := by
    intro v w
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]
  have hcross : x ⬝ᵥ (Bᵀ * Kp⁻¹ * B) *ᵥ x = b ⬝ᵥ u := by
    simp only [b, u, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hub : u ⬝ᵥ b = b ⬝ᵥ u := dotProduct_comm _ _
  have hexp : ∀ y : n → ℝ, (y + u) ⬝ᵥ Kp *ᵥ (y + u) =
      y ⬝ᵥ Kp *ᵥ y + 2 * (y ⬝ᵥ b) + b ⬝ᵥ u := by
    intro y
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hKu, hsym u y, hKu, hub]
    ring
  have hpsd : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ Kp *ᵥ v := by
    intro v
    have := (posSemidef_iff_dotProduct_mulVec.mp hK.posSemidef).2 v
    simpa using this
  rw [sub_mulVec, dotProduct_sub, hcross]
  refine ⟨fun y => ?_, ?_⟩
  · have := hpsd (y + u); rw [hexp] at this; linarith
  · rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_dotProduct, hKu, hub]
    ring

/-! ## Unitary universality of the return -/

theorem resolvent_trace_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) (z : ℂ) :
    ((z • 1 - U * A * star U)⁻¹).trace = ((z • 1 - A)⁻¹).trace := by
  have h1 : star U * U = 1 := hU.1
  have h2 : U * star U = 1 := hU.2
  have hconj : z • 1 - U * A * star U = U * (z • 1 - A) * star U := by
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, h2]
  have hUinv : U⁻¹ = star U := Matrix.inv_eq_left_inv h1
  have hsUinv : (star U)⁻¹ = U := Matrix.inv_eq_left_inv h2
  rw [hconj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hsUinv, hUinv, trace_mul_comm,
    mul_assoc, h1, mul_one]

end QEG.PaperIII
