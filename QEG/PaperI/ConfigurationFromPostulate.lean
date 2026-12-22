module

public import QEG.PaperI.Reconstruction
public import QEG.PaperI.OnePostulate

/-!
# The configuration variable, from the postulate (Paper I, l. 1640, part (i))

The proof of part (i) of the lemma «Configuration space»: the physical data of the carrier are its
comparisons `F_x`; a further configuration variable that changed an output without changing the
comparisons would be a difference with no bearer, which `Principle 1` excludes. With the polarization
of `no_other_configuration_variable`, every scalar readout of a carrier state is a function of the
section `G` alone.
-/

@[expose] public section

namespace QEG.PaperI

/-- **The reading of a candidate configuration variable.** A carrier state `s` is described by its
comparisons `F s`; the quantity is the value `Ψ s` of the candidate variable. -/
noncomputable def configurationWorld (Bearer S : Type) {V : Type} (F : S → V → ℝ) (Ψ : S → ℝ) : World where
  B := Bearer
  ι := Unit
  X _ := S
  D _ := V → ℝ
  desc _ s := F s
  O _ s := Ψ s

/-- **A variable that the comparisons do not fix is excluded** (l. 1672-1676): two states with the same
comparisons give every scalar variable the same value. -/
theorem configuration_variable_of_postulate {Bearer S V : Type} {F : S → V → ℝ} {Ψ : S → ℝ}
    (h : (configurationWorld Bearer S F Ψ).SingleSubstrate) {s s' : S} (hF : F s = F s') : Ψ s = Ψ s' :=
  World.no_uncaused_difference h () hF

/-- **Lemma «Configuration space», (i): no other configuration variable.** For comparisons
`F s (v) = B s (v, v)` with `B s` symmetric, every scalar variable read in a world with the postulate
is a function of the section `B s`; and the section is itself fixed by the comparisons (polarization). -/
theorem configuration_is_section {W : World} (hW : W.SingleSubstrate) {Bearer S V : Type}
    [AddCommGroup V] [Module ℝ V] (B : S → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ s u v, B s u v = B s v u) (Ψ : S → ℝ)
    (hP : (configurationWorld Bearer S (fun s v => B s v v) Ψ).Part W) {s s' : S} :
    ((fun v => B s v v) = (fun v => B s' v v) ↔ B s = B s') ∧ (B s = B s' → Ψ s = Ψ s') := by
  have hpol := CarrierModel.no_other_configuration_variable (fun _ : V → ℝ => ()) (B s) (B s') (hB s) (hB s')
  refine ⟨hpol.1, fun hs => configuration_variable_of_postulate (hP.single hW) ?_⟩
  simp [hs]

end QEG.PaperI
