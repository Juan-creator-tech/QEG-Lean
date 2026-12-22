module

public import QEG.PaperI.FlatFromModel

/-!
# Paper I: the flat state satisfies the postulate for its frames

A constant section satisfies `UnmarkedSection.single_frames` (`flat_frames_single`), so that condition can
be fulfilled.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.TT Hann

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- An affine map carrying one frame to another, with the same comparison values. -/
theorem flat_congr (G₀ : Matrix (Idx n) (Idx n) ℝ) (p q : Frame n) 
    (h : q.1.2ᵀ * G₀ * q.1.2 = p.1.2ᵀ * G₀ * p.1.2) : FrameCongr (fun _ => G₀) p q := by
  have hpu : IsUnit p.1.2.det := isUnit_iff_ne_zero.mpr p.2
  have hqu : IsUnit q.1.2.det := isUnit_iff_ne_zero.mpr q.2
  set B := q.1.2 * p.1.2⁻¹ with hB
  have hBi : (p.1.2 * q.1.2⁻¹) * B = 1 := by
    rw [hB, Matrix.mul_assoc, ← Matrix.mul_assoc q.1.2⁻¹, nonsing_inv_mul _ hqu, Matrix.one_mul,
      mul_nonsing_inv _ hpu]
  have hj : ∀ x, jacW (fun x => lin B x + (q.1.1 - lin B p.1.1)) x = B := fun x => by
    rw [jacW_add_const, jacW_lin]
  have hBG : Bᵀ * G₀ * B = G₀ := by
    rw [hB, transpose_mul]
    have : (p.1.2⁻¹)ᵀ * q.1.2ᵀ * G₀ * (q.1.2 * p.1.2⁻¹) =
        (p.1.2⁻¹)ᵀ * (q.1.2ᵀ * G₀ * q.1.2) * p.1.2⁻¹ := by simp only [Matrix.mul_assoc]
    rw [this, h]
    have : (p.1.2⁻¹)ᵀ * (p.1.2ᵀ * G₀ * p.1.2) * p.1.2⁻¹ =
        (p.1.2 * p.1.2⁻¹)ᵀ * G₀ * (p.1.2 * p.1.2⁻¹) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [this, mul_nonsing_inv _ hpu]; simp
  refine ⟨_, _, isDiffeo_affine B _ hBi (q.1.1 - lin B p.1.1), ?_, by simp, ?_⟩
  · rw [pullT_vecF]; congr 1; funext x; rw [hj, hBG]
  · rw [hj, hB, Matrix.mul_assoc, nonsing_inv_mul _ hpu, Matrix.mul_one]

/-- A congruence preserves the comparison values of a frame. -/
theorem congr_values (G₀ : Matrix (Idx n) (Idx n) ℝ) {p q : Frame n}
    (h : FrameCongr (fun _ => G₀) p q) : q.1.2ᵀ * G₀ * q.1.2 = p.1.2ᵀ * G₀ * p.1.2 := by
  obtain ⟨φ, ψ, -, hp, -, hj⟩ := h
  have h1 : (jacW φ p.1.1)ᵀ * G₀ * jacW φ p.1.1 = G₀ :=
    congrFun (vecF_inj ((pullT_vecF φ _).symm.trans hp)) p.1.1
  rw [← hj, transpose_mul]
  have : p.1.2ᵀ * (jacW φ p.1.1)ᵀ * G₀ * (jacW φ p.1.1 * p.1.2) =
      p.1.2ᵀ * ((jacW φ p.1.1)ᵀ * G₀ * jacW φ p.1.1) * p.1.2 := by simp only [Matrix.mul_assoc]
  rw [this, h1]

/-- **The flat state satisfies `single_frames`.** -/
theorem flat_frames_single (G₀ : Matrix (Idx n) (Idx n) ℝ) :
    (ratioWorld Unit (frameKind (fun _ : W n => G₀))).SingleSubstrate := by
  classical
  refine ratioWorld_single ?_ (fun _ _ => 1) (fun _ _ _ => one_ne_zero) (fun _ _ _ _ _ h => h.elim)
  intro r p q (h : p.1.2ᵀ * G₀ * p.1.2 = q.1.2ᵀ * G₀ * q.1.2)
  have : FrameCongr (fun _ => G₀) r q ↔ FrameCongr (fun _ => G₀) r p :=
    ⟨fun hq => flat_congr G₀ r p (h.trans (congr_values G₀ hq)),
      fun hp => flat_congr G₀ r q (h.symm.trans (congr_values G₀ hp))⟩
  simp only [frameKind, this]

end QEG.PaperI
