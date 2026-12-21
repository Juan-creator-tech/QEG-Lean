module

public import Mathlib

/-!
# Paper I, Theorem «The primitive field block carries a unique Fock representation», (i)

On a finite family of modes (a finite-dimensional reduced Cauchy space `(Z, Ω)`, `Ω(x,y) = xᵀWy`)
with Hamiltonian generator `A` (`Ω(Ax,y) = −Ω(x,Ay)`) and positive energy `E(x) = ½Ω(x,Ax)`:

* `ker_zero`: `A` is injective;
* `energy_frame`: in an energy-orthonormal frame `A` becomes a skew-symmetric `B` (the energy inner
  product `Ω(x, A y)` is the dot product), and `Ω` becomes `B⁻¹`;
* `field_J`: with `|B| = (BᵀB)^{1/2} = (−B²)^{1/2}` (continuous functional calculus) and
  `J = B|B|⁻¹`: `J² = −1`, `J` commutes with `B` (hence with the flow), `J` preserves the energy
  and `Ω`, and `g = Ω(·, J·)` is positive;
* `field_J_mode`: on a mode, `B² = −ω²`, `|B| = ω` and `J = B/ω = J_freq`.

The extension to the completion of infinitely many modes (spectral theorem, Stone's theorem) and
the uniqueness of the positive-frequency structure (Kay 1979) and of the Fock representation are
standard functional analysis.
-/

@[expose] public section

namespace QEG.PaperI.FieldFock

open Matrix
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem transpose_eq_conj (M : Matrix n n ℝ) : Mᴴ = Mᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial M

/-- **`ker A = 0`**: positive energy makes the generator injective. -/
theorem ker_zero (W A : Matrix n n ℝ) (hE : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ (A *ᵥ x))) :
    Function.Injective (A *ᵥ ·) := by
  intro x y h
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
  have := hE _ hz
  simp only [mulVec_sub, h, sub_self, mulVec_zero, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- **The energy frame**: `W A` is symmetric positive definite, its square root `L` is invertible,
and `L A L⁻¹` is skew-symmetric. -/
theorem energy_frame (W A : Matrix n n ℝ) (hW : Wᵀ = -W) (hskew : Aᵀ * W = -(W * A))
    (hE : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ (A *ᵥ x))) :
    ∃ L : Matrix n n ℝ, IsUnit L ∧ Lᵀ = L ∧ L * L = W * A ∧
      (L * A * L⁻¹)ᵀ = -(L * A * L⁻¹) := by
  set S := W * A with hSd
  have hSt : Sᵀ = S := by
    rw [hSd, transpose_mul, hW, Matrix.mul_neg, hskew, neg_neg]
  have hSpd : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by rw [IsHermitian, transpose_eq_conj, hSt])
      fun x hx => ?_
    have := hE x hx
    simpa [hSd, mulVec_mulVec] using this
  have hS0 : 0 ≤ S := hSpd.posSemidef.nonneg
  set L := CFC.sqrt S
  have hLL : L * L = S := CFC.sqrt_mul_sqrt_self S hS0
  have hL0 : 0 ≤ L := CFC.sqrt_nonneg S
  have hLt : Lᵀ = L := by
    have := hL0.posSemidef.isHermitian
    rw [IsHermitian, transpose_eq_conj] at this; exact this
  have hLu : IsUnit L := by
    rw [isUnit_iff_isUnit_det]
    have : L.det * L.det = S.det := by rw [← det_mul, hLL]
    have hSd' : S.det ≠ 0 := (hSpd.isUnit.map detMonoidHom : _) |> fun h => h.ne_zero
    exact isUnit_iff_ne_zero.mpr fun h0 => hSd' (by rw [← this, h0, zero_mul])
  refine ⟨L, hLu, hLt, hLL, ?_⟩
  have hLinvt : (L⁻¹)ᵀ = L⁻¹ := by rw [transpose_nonsing_inv, hLt]
  -- conjugating both sides by `L` gives `W A A` and `−W A A`
  have h1 : L * (L * A * L⁻¹) * L = W * A * A := by
    rw [show L * (L * A * L⁻¹) * L = (L * L) * A * (L⁻¹ * L) by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det L).mp hLu), Matrix.mul_one, hLL]
  have h2 : L * (L * A * L⁻¹)ᵀ * L = -(W * A * A) := by
    rw [transpose_mul, transpose_mul, hLinvt, hLt,
      show L * (L⁻¹ * (Aᵀ * L)) * L = (L * L⁻¹) * Aᵀ * (L * L) by simp only [Matrix.mul_assoc],
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det L).mp hLu), Matrix.one_mul, hLL, hSd,
      ← Matrix.mul_assoc, hskew, Matrix.neg_mul]
  have hinj : ∀ X Y : Matrix n n ℝ, L * X * L = L * Y * L → X = Y := by
    intro X Y h
    have hu := (isUnit_iff_isUnit_det L).mp hLu
    have := congrArg (fun Z => L⁻¹ * Z * L⁻¹) h
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul] at this
    simpa [Matrix.mul_assoc, mul_nonsing_inv _ hu] using this
  apply hinj
  rw [h2, Matrix.mul_neg, Matrix.neg_mul, h1]

/-- **Theorem «Field Fock», (i), on a finite family of modes, in the energy frame.** -/
theorem field_J (B : Matrix n n ℝ) (hB : Bᵀ = -B) (hu : IsUnit B) :
    ∃ P J : Matrix n n ℝ, P = CFC.sqrt (Bᵀ * B) ∧ J = B * P⁻¹ ∧ P * P = -(B * B) ∧
      Commute P B ∧ J * J = -1 ∧ Commute J B ∧ Jᵀ * J = 1 ∧ Jᵀ * B⁻¹ * J = B⁻¹ ∧
      ∀ x, x ≠ 0 → 0 < x ⬝ᵥ ((B⁻¹ * J) *ᵥ x) := by
  have hS0 : 0 ≤ Bᵀ * B := by
    have := posSemidef_conjTranspose_mul_self B
    rw [transpose_eq_conj] at this; exact this.nonneg
  have hBB : Bᵀ * B = -(B * B) := by rw [hB, Matrix.neg_mul]
  set P := CFC.sqrt (Bᵀ * B) with hPd
  have hPP : P * P = -(B * B) := by rw [CFC.sqrt_mul_sqrt_self _ hS0, hBB]
  have hP0 : 0 ≤ P := CFC.sqrt_nonneg _
  have hPt : Pᵀ = P := by
    have := hP0.posSemidef.isHermitian
    rw [IsHermitian, transpose_eq_conj] at this; exact this
  have hBdet := (isUnit_iff_isUnit_det B).mp hu
  have hPu : IsUnit P.det := by
    have : P.det * P.det = (B.det) * (B.det) * (-1) ^ Fintype.card n := by
      rw [← det_mul, hPP, det_neg, det_mul]; ring
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at this
    have h1 : B.det * B.det ≠ 0 := mul_ne_zero hBdet.ne_zero hBdet.ne_zero
    have h2 : ((-1 : ℝ) ^ Fintype.card n) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero h1 h2 this.symm
  have hcomm : Commute P B := by
    have hc : Commute (Bᵀ * B) B := by
      rw [hBB]; exact ((Commute.refl B).mul_left (Commute.refl B)).neg_left
    rw [hPd, CFC.sqrt_eq_cfc]
    exact hc.cfc_nnreal _
  have hPinvB : P⁻¹ * B = B * P⁻¹ := by
    calc P⁻¹ * B = P⁻¹ * B * (P * P⁻¹) := by rw [mul_nonsing_inv _ hPu, Matrix.mul_one]
      _ = P⁻¹ * (P * B) * P⁻¹ := by
          rw [show P⁻¹ * B * (P * P⁻¹) = P⁻¹ * (B * P) * P⁻¹ by simp only [Matrix.mul_assoc],
            ← hcomm.eq]
      _ = B * P⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hPu, Matrix.one_mul]
  have hBBu : IsUnit (B * B).det := by rw [det_mul]; exact hBdet.mul hBdet
  have hPinv2 : P⁻¹ * P⁻¹ = -(B * B)⁻¹ := by
    rw [← Matrix.mul_inv_rev, hPP]
    apply Matrix.inv_eq_right_inv
    rw [neg_mul_neg, mul_nonsing_inv _ hBBu]
  obtain ⟨J, hJd⟩ : ∃ J, J = B * P⁻¹ := ⟨_, rfl⟩
  have hJJ : J * J = -1 := by
    calc J * J = B * (P⁻¹ * B) * P⁻¹ := by rw [hJd]; simp only [Matrix.mul_assoc]
      _ = (B * B) * (P⁻¹ * P⁻¹) := by rw [hPinvB]; simp only [Matrix.mul_assoc]
      _ = -1 := by rw [hPinv2, Matrix.mul_neg, mul_nonsing_inv _ hBBu]
  have hJB : Commute J B := by
    show J * B = B * J
    rw [hJd, Matrix.mul_assoc, ← hPinvB]
  have hPinvt : (P⁻¹)ᵀ = P⁻¹ := by rw [transpose_nonsing_inv, hPt]
  have hJt : Jᵀ = -(P⁻¹ * B) := by
    rw [hJd, transpose_mul, hPinvt, hB, Matrix.mul_neg]
  have hJtJ : Jᵀ * J = 1 := by
    rw [hJt, hJd, Matrix.neg_mul,
      show P⁻¹ * B * (B * P⁻¹) = P⁻¹ * (B * B) * P⁻¹ by simp only [Matrix.mul_assoc],
      show B * B = -(P * P) by rw [hPP, neg_neg], Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      show P⁻¹ * (P * P) * P⁻¹ = (P⁻¹ * P) * (P * P⁻¹) by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ hPu, mul_nonsing_inv _ hPu, Matrix.one_mul]
  have hBinvJ : B⁻¹ * J = P⁻¹ := by
    rw [hJd, ← Matrix.mul_assoc, nonsing_inv_mul _ hBdet, Matrix.one_mul]
  have hOmega : Jᵀ * B⁻¹ * J = B⁻¹ := by
    calc Jᵀ * B⁻¹ * J = Jᵀ * (B⁻¹ * J) := Matrix.mul_assoc _ _ _
      _ = -(P⁻¹ * B * P⁻¹) := by rw [hBinvJ, hJt, Matrix.neg_mul]
      _ = -(B * (P⁻¹ * P⁻¹)) := by rw [hPinvB, Matrix.mul_assoc]
      _ = B * (B * B)⁻¹ := by rw [hPinv2, Matrix.mul_neg, neg_neg]
      _ = B⁻¹ := by
          rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hBdet, Matrix.one_mul]
  have hPpd : P.PosDef := (hP0.posSemidef.posDef_iff_isUnit).mpr ((isUnit_iff_isUnit_det P).mpr hPu)
  have hPinvpd : (P⁻¹).PosDef := hPpd.inv
  refine ⟨P, J, rfl, hJd, hPP, hcomm, hJJ, hJB, hJtJ, hOmega, fun x hx => ?_⟩
  rw [hBinvJ]
  have := hPinvpd.dotProduct_mulVec_pos hx
  simpa using this

/-- **On a mode, `J = J_freq`**: if `B² = −ω²` with `ω > 0`, then `|B| = ω` and `J = B/ω`. -/
theorem field_J_mode (B : Matrix n n ℝ) (hB : Bᵀ = -B) (ω : ℝ) (hω : 0 < ω)
    (hmode : B * B = -(ω ^ 2 • (1 : Matrix n n ℝ))) :
    CFC.sqrt (Bᵀ * B) = ω • (1 : Matrix n n ℝ) ∧
      B * (CFC.sqrt (Bᵀ * B))⁻¹ = ω⁻¹ • B := by
  have hBB : Bᵀ * B = ω ^ 2 • (1 : Matrix n n ℝ) := by rw [hB, Matrix.neg_mul, hmode, neg_neg]
  have hsq : CFC.sqrt (Bᵀ * B) = ω • (1 : Matrix n n ℝ) := by
    rw [hBB, CFC.sqrt_eq_iff _ _ (by
        rw [nonneg_iff_posSemidef]; exact (PosSemidef.one.smul (by positivity)))
      (by rw [nonneg_iff_posSemidef]; exact (PosSemidef.one.smul hω.le))]
    rw [smul_mul_smul_comm, Matrix.one_mul, sq]
  refine ⟨hsq, ?_⟩
  have hinv : (ω • (1 : Matrix n n ℝ))⁻¹ = ω⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ hω.ne', one_smul]
  rw [hsq, hinv, Matrix.mul_smul, Matrix.mul_one]

end QEG.PaperI.FieldFock
