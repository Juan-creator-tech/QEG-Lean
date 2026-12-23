module

public import QEG.PaperI.FieldReturn

/-!
# Paper I, the returned datum of a mode stays in the real block (l. 3008-3010)

«By the history clause of Proposition «Formal content of the reflexive clause» the configuration of the
returned datum evolves by automorphisms of `W_k`.» The source is clause (e), Reflexivity (l. 463-467): a
primitive return returns already recorded data to the same substrate rather than replacing them by an
unrecorded datum.

The recorded datum of a homogeneous mode at the base point of the slice is its real polarization `w`, whose
imaginary part is zero. A returned datum with another imaginary part would be a datum delivered in place of
the recorded one. The reading `returnedImWorld` presents the imaginary part of the datum before and after
the return, with no recorded datum distinguishing them; the postulate makes them equal (`returned_im_zero`).
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock

open Matrix QEG.TT QEG.PaperI

variable {n : ℕ}

/-- the data of a transverse homogeneous mode, a pair of positions of its history and a component -/
def ModeIndex (G : Matrix (Idx n) (Idx n) ℝ) (ds : Idx n → ℝ) {E : Type} (ev : E → slice ds → Idx n × Idx n → ℂ) : Type :=
  {u : E // ∃ ξ w, Transverse G ds ξ ∧ IsMode ξ w (ev u)} × (ℝ × ℝ) × (Idx n × Idx n)

/-- The imaginary part of the datum of a mode at the base point, before (`false`) and after (`true`) a
return. No recorded datum distinguishes them: the recorded data of the block lie in the real block `W_k`
(l. 3008-3010), and a changed imaginary part would be a datum delivered in place of the recorded one
(clause (e), l. 463-467). -/
noncomputable def returnedImWorld (Bearer : Type) (G : Matrix (Idx n) (Idx n) ℝ) (ds : Idx n → ℝ) {E : Type}
    (ev : E → slice ds → Idx n × Idx n → ℂ) (hist : ℝ → E → ℝ → E) : World where
  B := Bearer
  ι := ModeIndex G ds ev
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O i returned := if returned then (ev (hist i.2.1.1 i.1.1 i.2.1.2) 0 i.2.2).im else (ev i.1.1 0 i.2.2).im

theorem chr_zero (ξ : Idx n → ℝ) : chr ξ (0 : Idx n → ℝ) = 1 := by simp [chr]

/-- **The returned datum of a mode is real at the base point**, from the postulate. -/
theorem returned_im_zero {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ} {E : Type}
    {ev : E → slice ds → Idx n × Idx n → ℂ} {hist : ℝ → E → ℝ → E}
    (h : (returnedImWorld Bearer G ds ev hist).SingleSubstrate) (ξ : Idx n → ℝ) (hξ : Transverse G ds ξ)
    (w : TI n) (u : E) (hu : IsMode ξ w (ev u)) (a b : ℝ) (p : Idx n × Idx n) :
    (ev (hist a u b) 0 p).im = 0 := by
  have h1 := World.no_uncaused_difference h (⟨u, ξ, w, hξ, hu⟩, (a, b), p) (x := true) (y := false) rfl
  simp only [returnedImWorld, if_true, Bool.false_eq_true, if_false] at h1
  rw [h1, hu]
  simp [chr]

end QEG.PaperI.FieldBlock
