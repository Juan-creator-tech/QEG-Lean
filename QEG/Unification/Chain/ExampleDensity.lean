module

public import QEG.Unification.Chain.Constants
public import QEG.Unification.Chain.Reindex
public import QEG.Unification.Chain.Order

/-!
# The example of the joint response: its density

The density `ℒ₀ = R + z f_{μν}f^{μν}` on the jets, read in a world, satisfies the postulate (`world_single`), is the selected density with `c = 1`, `θ = 0` on every metric of either
signature (`selected_ex`), and the reading of its orders satisfies the postulate (`order_single`).
-/

@[expose] public section

namespace QEG.Unification.Chain.Example

open MeasureTheory Matrix QEG.Connection QEG.PaperI QEG.PaperI.EH QEG.PaperII QEG.Unification.Grading Filter Topology

local notation "X" => (Fin 4 → ℝ)

/-- **The density of the example.** -/
noncomputable def L₀ (z : ℝ) (p : JPt 0) : ℝ := Con p.g⁻¹ (jR p.jets) + z * Con p.g⁻¹ (ff (jF p.jets))

theorem ff_smul (t : ℝ) (f : Ten 2) : ff (t • f) = t ^ 2 • ff f := by
  funext I; simp only [ff, Pi.smul_apply, smul_eq_mul]; ring

theorem Con_smul_right (t : ℝ) (W : M4) (T : Ten 4) : Con W (t • T) = t * Con W T := by
  simp only [Con_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Con_relab {B : M4} (hB : 0 < B.det) (g : M4) (T : Ten 4) : Con (Bᵀ * g * B)⁻¹ (pb B T) = Con g⁻¹ T := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB.ne'
  have hut : IsUnit Bᵀ.det := by rwa [det_transpose]
  rw [Con_pb, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  congr 1
  calc B * (B⁻¹ * (g⁻¹ * Bᵀ⁻¹)) * Bᵀ = (B * B⁻¹) * g⁻¹ * (Bᵀ⁻¹ * Bᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hu, nonsing_inv_mul _ hut, Matrix.one_mul, Matrix.mul_one]

theorem L₀_relab (z : ℝ) {B : M4} (hB : 0 < B.det) (p : JPt 0) : L₀ z (p.relab B) = L₀ z p := by
  show Con (Bᵀ * p.g * B)⁻¹ (pb B (jR p.jets)) + z * Con (Bᵀ * p.g * B)⁻¹ (ff (pb B (jF p.jets))) = _
  rw [ff_pb, Con_relab hB, Con_relab hB]; rfl

theorem L₀_refine (z t : ℝ) (p : JPt 0) : L₀ z (p.refine t) = t ^ 2 * L₀ z p := by
  have h1 : jR (p.refine t).jets = t ^ 2 • jR p.jets := by
    show t ^ (((k0 : Fin (0 + 2)) : ℕ) + 2) • p.jets.2 k0 = _; rfl
  have h2 : jF (p.refine t).jets = t • jF p.jets := by
    show t ^ (((k0 : Fin (0 + 2)) : ℕ) + 1) • p.jets.1 k0 = _
    rw [show ((k0 : Fin (0 + 2)) : ℕ) + 1 = 1 from rfl, pow_one]; rfl
  show Con p.g⁻¹ (jR (p.refine t).jets) + z * Con p.g⁻¹ (ff (jF (p.refine t).jets)) = _
  rw [h1, h2, ff_smul, Con_smul_right, Con_smul_right]; unfold L₀; ring

/-- **The world of the density satisfies the postulate.** -/
theorem world_single (z : ℝ) : (jointWorld Unit (L₀ z)).SingleSubstrate := by
  refine ratioWorld_single (fun _ a b h => ?_) (fun _ t => t ^ 2) (fun _ t ht => pow_ne_zero 2 ht.ne') fun _ t a b _ h => ?_
  · cases h with
    | relab B hB p => exact L₀_relab z hB a
    | twist ξ σ p => rfl
  · have : b = JPt.refine t a := h
    rw [this]; exact L₀_refine z t a

theorem L₀_regular (z : ℝ) (g : M4) : ContDiffAt ℝ 2 (fun j : Jets 0 => L₀ z ⟨g, 0, 0, j⟩) 0 := by
  have e1 : ∀ I, ContDiff ℝ 2 fun j : Jets 0 => jR j I := fun I =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_snd (k0 : Fin (0 + 2))) I
  have e2 : ∀ I, ContDiff ℝ 2 fun j : Jets 0 => jF j I := fun I =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_fst (k0 : Fin (0 + 2))) I
  unfold L₀
  simp only [Con_eq, ff]
  exact ((ContDiff.sum fun I _ => contDiff_const.mul (e1 I)).add (contDiff_const.mul (ContDiff.sum fun I _ => contDiff_const.mul ((e2 _).mul (e2 _))))).contDiffAt

/-- on every symmetric nondegenerate metric it is `R + z f²` -/
theorem L₀_eq (z : ℝ) {G : X → M4} (hs : ∀ x, (G x)ᵀ = G x) (hd : ∀ x, (G x).det ≠ 0) (a : Fin 4 → X → ℝ) (x : X) :
    L₀ z (jpt 0 G a x) = QEG.Connection.scalar G x + z * fSq G a x := by
  rw [← Con_lowR G x (hs x) (hd x)]; rfl

theorem selected_ex (z : ℝ) {s : ℝ} (hs : s ^ 2 = 1) : Selected (L₀ z) s 1 z 0 := fun G a hG x => by
  rw [L₀_eq z (fun y => (hG.sheet y).symm) (fun y => (hG.sheet y).det_ne hs)]; ring

/-! ### its orders -/

theorem L₀_smul (z : ℝ) (g : M4) (t : ℝ) (j : Jets 0) : L₀ z ⟨g, 0, 0, t • j⟩ = t * Con g⁻¹ (jR j) + t ^ 2 * (z * Con g⁻¹ (ff (jF j))) := by
  have h1 : jR (t • j) = t • jR j := rfl
  have h2 : jF (t • j) = t • jF j := rfl
  show Con g⁻¹ (jR (t • j)) + z * Con g⁻¹ (ff (jF (t • j))) = _
  rw [h1, h2, ff_smul, Con_smul_right, Con_smul_right]; ring

/-- beyond the first order the density of the example is the square of the field strength -/
theorem remainder_ex (z : ℝ) (g : M4) (j : Jets 0) : remainder (fun j => L₀ z ⟨g, 0, 0, j⟩) j = ((z * Con g⁻¹ (ff (jF j)) : ℝ) : ℂ) := by
  have hC : ContDiffAt ℝ 1 (fun j : Jets 0 => L₀ z ⟨g, 0, 0, j⟩) 0 := (L₀_regular z g).of_le (by norm_num)
  have hd := (hC.differentiableAt (by norm_num)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => t • j) j 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const j
  have h1 : HasDerivAt (fun t : ℝ => L₀ z ⟨g, 0, 0, t • j⟩) (fderiv ℝ (fun j : Jets 0 => L₀ z ⟨g, 0, 0, j⟩) 0 j) 0 := by
    have hd' : HasFDerivAt (fun j : Jets 0 => L₀ z ⟨g, 0, 0, j⟩) (fderiv ℝ (fun j : Jets 0 => L₀ z ⟨g, 0, 0, j⟩) 0) ((fun t : ℝ => t • j) 0) := by simpa only [zero_smul] using hd
    exact hd'.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun t : ℝ => L₀ z ⟨g, 0, 0, t • j⟩) (Con g⁻¹ (jR j)) 0 := by
    simp_rw [L₀_smul]
    refine (((hasDerivAt_id (0 : ℝ)).mul_const _).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv ?_
    simp
  unfold remainder
  rw [ite_eq_left hC, h1.unique h2]
  congr 1
  show Con g⁻¹ (jR j) + z * Con g⁻¹ (ff (jF j)) - Con g⁻¹ (jR j) = _
  ring

/-- **The reading of its orders satisfies the postulate.** -/
theorem order_single (z : ℝ) (g : M4) : (orderWorld Unit (remainder fun j : Jets 0 => L₀ z ⟨g, 0, 0, j⟩)).SingleSubstrate := by
  refine World.singleSubstrate_iff.2 ⟨⟨(), fun _ => rfl⟩, order_determined_of_poly 2 (fun t _ j => ?_) ?_⟩
  · rw [remainder_ex, remainder_ex, show jF (t • j) = t • jF j from rfl, ff_smul, Con_smul_right]
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two, Complex.real_smul]
    push_cast; ring
  · have e : (remainder fun j : Jets 0 => L₀ z ⟨g, 0, 0, j⟩) = fun j => ((z * Con g⁻¹ (ff (jF j)) : ℝ) : ℂ) := funext (remainder_ex z g)
    rw [e]
    have e2 : ∀ I, ContDiff ℝ (2 : ℕ) fun j : Jets 0 => jF j I := fun I => contDiff_pi.1 (contDiff_pi.1 contDiff_fst (k0 : Fin (0 + 2))) I
    refine (Complex.ofRealCLM.contDiff.comp ?_).contDiffAt
    simp only [Con_eq, ff]
    exact contDiff_const.mul (ContDiff.sum fun I _ => contDiff_const.mul ((e2 _).mul (e2 _)))

end QEG.Unification.Chain.Example
