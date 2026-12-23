module

public import QEG.Unification.Chain.Invariants

/-!
# The joint response on every metric of the carrier's signature

**Starting points**: `flat_form` (`Invariants`), `dens_natural` and `dens_phase` (`JointDensity`). By naturality the form of the response at
`s η` holds at every metric `G = Bᵀ (s η) B`:

`𝓛 = c · G^{ac}G^{bd} R_{abcd} + z · f_{μν}f^{μν} + θ · |det G|^{-1/2} ε^{abcd} f_{ab} f_{cd}`   (`joint_form`),

with one triple of constants for the whole carrier.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperI QEG.PaperII QEG.Unification.Grading

variable {N : ℕ}

/-- a metric of the signature of `s η` -/
def OnSheet (s : ℝ) (g : M4) : Prop := ∃ B : M4, B.det ≠ 0 ∧ g = Bᵀ * (s • eta) * B

theorem ff_pb (B : M4) (f : Ten 2) : ff (pb B f) = pb B (ff f) := by
  funext I
  conv_rhs => rw [vec4 I, pb_four]
  show pb B f ![I 0, I 1] * pb B f ![I 2, I 3] = ∑ a, ∑ b, ∑ c, ∑ d, B a (I 0) * B b (I 1) * B c (I 2) * B d (I 3) * (f ![a, b] * f ![c, d])
  rw [pb_two, pb_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- The contraction as a sum over multi-indices. -/
theorem Con_eq (W : M4) (T : Ten 4) : Con W T = ∑ I : Fin 4 → Fin 4, W (I 0) (I 2) * W (I 1) (I 3) * T I := by
  rw [sum_ten_four]; rfl

theorem Con_pb (W B : M4) (T : Ten 4) : Con W (pb B T) = Con (B * W * Bᵀ) T := by
  have h : ∀ i k, (B * W * Bᵀ) i k = ∑ a, ∑ c, B i a * W a c * B k c := fun i k => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [Con_eq, Con_eq]
  simp only [pb_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [h, h, sum_ten_four]
  show ∑ a, ∑ b, ∑ c, ∑ d, W a c * W b d * ((∏ i, B (J i) ((![a, b, c, d] : Fin 4 → Fin 4) i)) * T J) = _
  have h2 : ∀ (X Y : Fin 4 → Fin 4 → ℝ) (t : ℝ), (∑ a, ∑ c, X a c) * (∑ b, ∑ d, Y b d) * t = ∑ a, ∑ b, ∑ c, ∑ d, X a c * Y b d * t := by
    intro X Y t
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_mul _ _ _
  rw [h2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_four]
  show W a c * W b d * (B (J 0) a * B (J 1) b * B (J 2) c * B (J 3) d * T J) = _
  ring

theorem eps_row (r : Fin 4 → Fin 4 → ℝ) : Matrix.det (Matrix.of r) = ∑ I : Fin 4 → Fin 4, (∏ i, r i (I i)) * eps (I 0) (I 1) (I 2) (I 3) := by
  have h : r = fun i => ∑ a, r i a • eb a := by
    funext i j; simp [eb, Finset.sum_apply, Pi.single_apply]
  have h1 : Matrix.det (Matrix.of r) = Matrix.detRowAlternating (R := ℝ) (n := Fin 4) r := rfl
  rw [h1]
  conv_lhs => rw [h]
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1

theorem Eps_eq (T : Ten 4) : Eps T = ∑ I : Fin 4 → Fin 4, eps (I 0) (I 1) (I 2) (I 3) * T I := by
  rw [sum_ten_four]; rfl

theorem Eps_pb (B : M4) (T : Ten 4) : Eps (pb B T) = B.det * Eps T := by
  rw [Eps_eq, Eps_eq, Finset.mul_sum]
  simp only [pb_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 : (∑ I : Fin 4 → Fin 4, (∏ i, B (J i) (I i)) * eps (I 0) (I 1) (I 2) (I 3)) = eps (J 0) (J 1) (J 2) (J 3) * B.det := by
    rw [← eps_row, eps, ← Matrix.det_mul]
    congr 1
    ext i j
    have : ∀ a, ∑ x, eb a x * B x j = B a j := fun a => by simp [eb, Pi.single_apply]
    fin_cases i <;> simp [Matrix.mul_apply, this]
  calc _ = (∑ I : Fin 4 → Fin 4, (∏ i, B (J i) (I i)) * eps (I 0) (I 1) (I 2) (I 3)) * T J := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun I _ => by ring
    _ = _ := by rw [h1]; ring

/-- the curvature symmetries do not depend on the chart -/
theorem algCurv_pb (B : M4) (R : Ten 4) (h : AlgCurv (cur4 R)) : AlgCurv (cur4 (pb B R)) where
  anti₁ a b c d := by
    simp only [cur4, pb_four]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := h.anti₁ q p r s
    simp only [cur4] at this
    rw [this]; ring
  anti₂ a b c d := by
    simp only [cur4, pb_four]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := h.anti₂ p q s r
    simp only [cur4] at this
    rw [this]; ring
  bianchi a b c d := by
    simp only [cur4, pb_four]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    -- rename the last three summation indices cyclically
    have e1 : ∑ q, ∑ r, ∑ s, B p a * B q c * B r d * B s b * R ![p, q, r, s] =
        ∑ q, ∑ r, ∑ s, B p a * B r c * B s d * B q b * R ![p, r, s, q] :=
      (sum_cyc fun x y z => B p a * B x c * B y d * B z b * R ![p, x, y, z]).symm
    have e2 : ∑ q, ∑ r, ∑ s, B p a * B q d * B r b * B s c * R ![p, q, r, s] =
        ∑ q, ∑ r, ∑ s, B p a * B s d * B q b * B r c * R ![p, s, q, r] :=
      sum_cyc fun x y z => B p a * B z d * B x b * B y c * R ![p, z, x, y]
    rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have := h.bianchi p q r s
    simp only [cur4] at this
    linear_combination B p a * B q b * B r c * B s d * this

theorem Con_smul (s : ℝ) (W : M4) (T : Ten 4) : Con (s • W) T = s ^ 2 * Con W T := by
  simp only [Con, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eta_sq : eta * eta = 1 := by
  rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> norm_num

theorem eta_det : eta.det = -1 := by rw [eta, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num

/-- the orientation of a frame can be chosen -/
theorem OnSheet.pos {s : ℝ} {g : M4} (h : OnSheet s g) : ∃ B : M4, 0 < B.det ∧ g = Bᵀ * (s • eta) * B := by
  obtain ⟨B, hB, hg⟩ := h
  rcases lt_or_gt_of_ne hB with h1 | h1
  · let R : M4 := Matrix.diagonal ![1, 1, 1, -1]
    have hR : Rᵀ * eta * R = eta := by
      rw [Matrix.diagonal_transpose, eta, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; fin_cases i <;> norm_num
    refine ⟨R * B, ?_, ?_⟩
    · rw [Matrix.det_mul, show R.det = -1 by rw [Matrix.det_diagonal, Fin.prod_univ_four]; norm_num]; linarith
    · rw [hg, transpose_mul]
      calc Bᵀ * (s • eta) * B = Bᵀ * (Rᵀ * (s • eta) * R) * B := by rw [iso_smul hR]
        _ = _ := by simp only [Matrix.mul_assoc]
  · exact ⟨B, h1, hg⟩

/-- **The joint response of the second grade on the metrics of one signature.** -/
theorem joint_form {Bearer : Type} {𝓛 : JPt N → ℝ} (hS : (jointWorld Bearer 𝓛).SingleSubstrate) {s : ℝ} (hs : s ^ 2 = 1)
    (hreg : ContDiffAt ℝ 2 (fun j => 𝓛 ⟨s • eta, 0, 0, j⟩) 0) (h2 : ∀ t, 0 < t → ∀ p, 𝓛 (p.refine t) = t ^ 2 * 𝓛 p)
    (hW : Cited.WeylRankFour) : ∃ c z θ : ℝ, ∀ p : JPt N, OnSheet s p.g → (cur2 (jF p.jets))ᵀ = -cur2 (jF p.jets) → AlgCurv (cur4 (jR p.jets)) →
      𝓛 p = c * Con p.g⁻¹ (jR p.jets) + z * Con p.g⁻¹ (ff (jF p.jets)) + θ * ((Real.sqrt |p.g.det|)⁻¹ * Eps (ff (jF p.jets))) := by
  let φ : Jets N → ℝ := fun j => 𝓛 ⟨s • eta, 0, 0, j⟩
  have hφ2 : ∀ t, 0 < t → ∀ j, φ (wt t j) = t ^ 2 * φ j := fun t ht j => by
    have := h2 t ht ⟨s • eta, 0, 0, j⟩
    simpa [JPt.refine, φ] using this
  have hrel : ∀ (B : M4) (g : M4) (j : Jets N), (⟨g, 0, 0, j⟩ : JPt N).relab B = ⟨Bᵀ * g * B, 0, 0, pbJ B j⟩ := fun B g j => by
    simp only [JPt.relab, Matrix.mulVec_zero, JPt.mk.injEq, true_and, and_true]
    exact Subtype.ext (by simp)
  have hinv : ∀ Λ : M4, Λᵀ * eta * Λ = eta → Λ.det = 1 → ∀ j, φ (pbJ Λ j) = φ j := fun Λ h3 h4 j => by
    have := dens_natural hS Λ (by rw [h4]; norm_num) ⟨s • eta, 0, 0, j⟩
    rwa [hrel, iso_smul h3] at this
  obtain ⟨c, z, θ, hform⟩ := flat_form hreg hφ2 hinv hW
  refine ⟨c, z, θ, fun p hp hf hR => ?_⟩
  obtain ⟨B, hB, hg⟩ := hp.pos
  have hu : IsUnit B.det := (ne_of_gt hB).isUnit
  have e1 : 𝓛 p = φ (pbJ B⁻¹ p.jets) := by
    have h5 := dens_natural hS B hB ⟨s • eta, 0, 0, pbJ B⁻¹ p.jets⟩
    rw [hrel, ← hg] at h5
    rw [dens_phase hS p]
    refine Eq.trans ?_ h5
    congr 2
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
      exact ((pb_mul _ _ _).symm.trans (by rw [Matrix.nonsing_inv_mul _ hu, pb_one])).symm
  have hf' : (cur2 (jF (pbJ B⁻¹ p.jets)))ᵀ = -cur2 (jF (pbJ B⁻¹ p.jets)) := by
    show (cur2 (pb B⁻¹ (jF p.jets)))ᵀ = -cur2 (pb B⁻¹ (jF p.jets))
    rw [cur2_pb, transpose_mul, transpose_mul, transpose_transpose, hf]; simp [Matrix.mul_assoc]
  have hd : (s • eta)⁻¹ = s • eta := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, eta_sq, ← sq, hs, one_smul]
  have hgi : p.g⁻¹ = s • (B⁻¹ * eta * (B⁻¹)ᵀ) := by
    rw [hg, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hd, Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hsq : Real.sqrt |p.g.det| = B.det := by
    have : p.g.det = -(s ^ 2) ^ 2 * B.det ^ 2 := by
      rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, eta_det, Fintype.card_fin]; ring
    rw [this, hs, show (-1 ^ 2 * B.det ^ 2 : ℝ) = -(B.det ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hB.le]
  have hC : ∀ T : Ten 4, Con p.g⁻¹ T = Con eta (pb B⁻¹ T) := fun T => by rw [hgi, Con_smul, hs, one_mul, Con_pb]
  have hE : ∀ T : Ten 4, Eps (pb B⁻¹ T) = (Real.sqrt |p.g.det|)⁻¹ * Eps T := fun T => by
    rw [Eps_pb, hsq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [e1, hC, hC, ← hE, ← ff_pb]
  exact hform _ hf' (algCurv_pb _ _ hR)

end QEG.Unification.Chain
