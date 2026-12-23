module

public import QEG.PaperI.PrimitiveBlock

/-!
# The sign frame of the primitive block is a choice of presentation (for `n ≥ 2`)

A sign frame of the comparison with two transverse directions of equal sign exists as soon as there are
two transverse directions: Sylvester gives a sign frame (`exists_sign_frame`), and among the signs of
`.inl 0`, `.inr 0`, `.inr 1` two agree, so a transposition of frame vectors puts them at `.inr 0`, `.inr 1`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.TT QEG.PaperI.Block

/-- **A sign frame with two transverse directions of equal sign**, for `n ≥ 2`. -/
theorem exists_pole_frame {n : ℕ} (hn : 2 ≤ n) (G : Matrix (Idx n) (Idx n) ℝ) (hs : Gᵀ = G) (hd : G.det ≠ 0) :
    ∃ F Finv : Matrix (Idx n) (Idx n) ℝ, ∃ σ : Idx n → ℝ, Finv * F = 1 ∧ (∀ μ, σ μ = 1 ∨ σ μ = -1) ∧
      Fᵀ * G * F = Matrix.diagonal σ ∧ ∃ A B : Fin n, A ≠ B ∧ σ (.inr A) = σ (.inr B) := by
  obtain ⟨F, Finv, σ, hFi, hσ, hfr⟩ := exists_sign_frame G hs hd
  set a : Fin n := ⟨0, by omega⟩
  set b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  -- a transposition of frame vectors bringing two equal signs to `.inr a`, `.inr b`
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Idx n), σ (e (.inr a)) = σ (e (.inr b)) := by
    by_cases h1 : σ (.inr a) = σ (.inr b)
    · exact ⟨Equiv.refl _, h1⟩
    have hne1 : (Sum.inr a : Idx n) ≠ Sum.inl 0 := Sum.inr_ne_inl
    have hne2 : (Sum.inr b : Idx n) ≠ Sum.inl 0 := Sum.inr_ne_inl
    have hne3 : (Sum.inr a : Idx n) ≠ Sum.inr b := fun h => hab (Sum.inr_injective h)
    have hxy : σ (.inl 0) = σ (.inr a) ∨ σ (.inl 0) = σ (.inr b) := by
      rcases hσ (.inl 0) with hx | hx <;> rcases hσ (.inr a) with hy | hy <;>
        rcases hσ (.inr b) with hz | hz <;> simp_all
    rcases hxy with h | h
    · refine ⟨Equiv.swap (.inl 0) (.inr b), ?_⟩
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne3, Equiv.swap_apply_right, h]
    · refine ⟨Equiv.swap (.inl 0) (.inr a), ?_⟩
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne2 hne3.symm, h]
  refine ⟨F.submatrix id e, Finv.submatrix e id, σ ∘ e, ?_, fun μ => hσ (e μ), ?_, a, b, hab, he⟩
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hFi]
    exact submatrix_one_equiv e
  · have h1 : (F.submatrix id e)ᵀ * G * F.submatrix id e = (Fᵀ * G * F).submatrix e e := by
      rw [transpose_submatrix, ← submatrix_id_id G, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
        ← submatrix_mul _ _ _ _ _ Function.bijective_id]
      simp
    rw [h1, hfr]
    exact submatrix_diagonal_equiv σ e

end QEG.PaperI
