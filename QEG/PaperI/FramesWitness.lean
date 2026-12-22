module

public import QEG.PaperI.FlatFromModel

/-!
# Paper I: the flat state satisfies the postulate for its frames

A constant nondegenerate section satisfies the postulate with the frames as presentations
(`flat_frames_single`), so the hypothesis `UnmarkedSection.single_frames` can be fulfilled; by
`UnmarkedSection.riemann_zero` the states that fulfil it are flat.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.TT Hann

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- An affine map carrying one frame to another, when it multiplies the comparison values by `c`. -/
theorem flat_congr (G₀ : Matrix (Idx n) (Idx n) ℝ) (p q : Frame n) {c : ℝ} (hc : 0 < c)
    (h : q.1.2ᵀ * G₀ * q.1.2 = c • (p.1.2ᵀ * G₀ * p.1.2)) : FrameCongr (fun _ => G₀) p q := by
  have hpu : IsUnit p.1.2.det := isUnit_iff_ne_zero.mpr p.2
  have hqu : IsUnit q.1.2.det := isUnit_iff_ne_zero.mpr q.2
  set B := q.1.2 * p.1.2⁻¹ with hB
  have hBi : (p.1.2 * q.1.2⁻¹) * B = 1 := by
    rw [hB, Matrix.mul_assoc, ← Matrix.mul_assoc q.1.2⁻¹, nonsing_inv_mul _ hqu, Matrix.one_mul,
      mul_nonsing_inv _ hpu]
  have hj : ∀ x, jacW (fun x => lin B x + (q.1.1 - lin B p.1.1)) x = B := fun x => by
    rw [jacW_add_const, jacW_lin]
  have hBG : Bᵀ * G₀ * B = c • G₀ := by
    rw [hB, transpose_mul]
    have : (p.1.2⁻¹)ᵀ * q.1.2ᵀ * G₀ * (q.1.2 * p.1.2⁻¹) =
        (p.1.2⁻¹)ᵀ * (q.1.2ᵀ * G₀ * q.1.2) * p.1.2⁻¹ := by simp only [Matrix.mul_assoc]
    rw [this, h, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have : (p.1.2⁻¹)ᵀ * (p.1.2ᵀ * G₀ * p.1.2) * p.1.2⁻¹ =
        (p.1.2 * p.1.2⁻¹)ᵀ * G₀ * (p.1.2 * p.1.2⁻¹) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [this, mul_nonsing_inv _ hpu]; simp
  refine ⟨_, _, isDiffeo_affine B _ hBi (q.1.1 - lin B p.1.1), ⟨c, hc, ?_⟩, by simp, ?_⟩
  · rw [pullT_vecF]; congr 1; funext x; rw [hj, hBG]; rfl
  · rw [hj, hB, Matrix.mul_assoc, nonsing_inv_mul _ hpu, Matrix.mul_one]

/-- A congruence multiplies the comparison values of a frame by its scale. -/
theorem congr_values (G₀ : Matrix (Idx n) (Idx n) ℝ) {p q : Frame n}
    (h : FrameCongr (fun _ => G₀) p q) :
    ∃ c : ℝ, 0 < c ∧ q.1.2ᵀ * G₀ * q.1.2 = c • (p.1.2ᵀ * G₀ * p.1.2) := by
  obtain ⟨φ, ψ, -, ⟨c, hc, hp⟩, -, hj⟩ := h
  refine ⟨c, hc, ?_⟩
  have h1 : (jacW φ p.1.1)ᵀ * G₀ * jacW φ p.1.1 = c • G₀ :=
    congrFun (vecF_inj ((pullT_vecF φ _).symm.trans hp)) p.1.1
  rw [← hj, transpose_mul]
  have : p.1.2ᵀ * (jacW φ p.1.1)ᵀ * G₀ * (jacW φ p.1.1 * p.1.2) =
      p.1.2ᵀ * ((jacW φ p.1.1)ᵀ * G₀ * jacW φ p.1.1) * p.1.2 := by simp only [Matrix.mul_assoc]
  rw [this, h1, Matrix.mul_smul, Matrix.smul_mul]

/-- **The flat state satisfies the postulate for its frames.** -/
theorem flat_frames_single (G₀ : Matrix (Idx n) (Idx n) ℝ) :
    (ratioWorld Unit (frameKind (fun _ : W n => G₀))).SingleSubstrate := by
  classical
  have key : ∀ (r p q : Frame n) (d : ℝ), 0 < d →
      q.1.2ᵀ * G₀ * q.1.2 = d • (p.1.2ᵀ * G₀ * p.1.2) →
      (FrameCongr (fun _ => G₀) r q ↔ FrameCongr (fun _ => G₀) r p) := by
    intro r p q d hd h
    constructor
    · intro hq
      obtain ⟨c, hc, h1⟩ := congr_values G₀ hq
      refine flat_congr G₀ r p (mul_pos (inv_pos.mpr hd) hc) ?_
      rw [mul_smul, ← h1, h, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    · intro hp
      obtain ⟨c, hc, h1⟩ := congr_values G₀ hp
      refine flat_congr G₀ r q (mul_pos hd hc) ?_
      rw [mul_smul, ← h1, h]
  refine ratioWorld_single ?_ (fun _ _ => 1) (fun _ _ _ => one_ne_zero) ?_
  · intro r p q h
    have := key r p q 1 one_pos (by rw [one_smul]; exact h.symm)
    simp only [frameKind, this]
  · intro r s p q hs h
    have := key r p q (s * s) (mul_pos hs hs) (by
      rw [h.2]; simp [transpose_smul, smul_smul])
    simp only [frameKind, this, one_mul]

end QEG.PaperI
