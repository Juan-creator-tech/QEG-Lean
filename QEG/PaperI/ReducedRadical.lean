module

public import QEG.PaperI.Quotient

/-!
# Paper I, Proposition «Covariant symplectic structure» (l. 3796): the degeneracy directions are the relabellings

At a nonzero characteristic momentum, the reduced symplectic pairing of two on-shell Cauchy data `(h, π)`, `(h', π')`
is `ω(h, π; h', π') = Σ_{A,B} (π_{AB} h'_{AB} − π'_{AB} h_{AB})` on their transverse blocks (the first expression of
`(eq:qegreducedsymplectic)`, mode by mode). Its degeneracy directions are exactly the relabellings
(`reduced_radical`): a relabelling pairs to zero with every datum, and a datum pairing to zero with every on-shell
datum is a relabelling of both its configuration and its momentum. The step from the modes to fields with spatially
compact data (existence of the TT gauge) is standard theory, cited in `CITED.md`.
-/

@[expose] public section

namespace QEG.PaperI

open QEG.TT

variable {n : ℕ}

/-- The reduced symplectic pairing of two Cauchy data at one characteristic momentum. -/
noncomputable def omegaRedTT (h π h' π' : Idx n → Idx n → ℝ) : ℝ :=
  ∑ A, ∑ B, (π (.inr A) (.inr B) * h' (.inr A) (.inr B) - π' (.inr A) (.inr B) * h (.inr A) (.inr B))

theorem gauge_transverse (κ : ℝ) (ξ : Idx n → ℝ) (A B : Fin n) : QEG.TT.gauge κ ξ (.inr A) (.inr B) = 0 := by
  simp [QEG.TT.gauge, QEG.TT.kl]

theorem embed_zero : embed (0 : Fin n → Fin n → ℝ) = 0 := by
  funext μ ν; rcases μ with a | A <;> rcases ν with b | B <;> rfl

private theorem sq_sum_zero {f : Fin n → Fin n → ℝ} (h : ∑ A, ∑ B, f A B * f A B = 0) : ∀ A B, f A B = 0 := by
  intro A B
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun A _ => Finset.sum_nonneg fun B _ => mul_self_nonneg (f A B))).1 h A
    (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => mul_self_nonneg (f A B))).1 h1 B (Finset.mem_univ _)
  exact mul_self_eq_zero.1 h2

/-- **The degeneracy directions of the reduced form are exactly the relabellings.** -/
theorem reduced_radical (hn : 0 < n) {κ : ℝ} (hκ : κ ≠ 0) :
    (∀ (ξ η : Idx n → ℝ) (h' π' : Idx n → Idx n → ℝ), omegaRedTT (QEG.TT.gauge κ ξ) (QEG.TT.gauge κ η) h' π' = 0) ∧
    ∀ h π : Idx n → Idx n → ℝ, Symm h → Symm π → (∀ μ ν, E κ h μ ν = 0) → (∀ μ ν, E κ π μ ν = 0) →
      (∀ h' π' : Idx n → Idx n → ℝ, Symm h' → Symm π' → (∀ μ ν, E κ h' μ ν = 0) → (∀ μ ν, E κ π' μ ν = 0) →
        omegaRedTT h π h' π' = 0) →
      (∃ ξ, h = QEG.TT.gauge κ ξ) ∧ ∃ η, π = QEG.TT.gauge κ η := by
  refine ⟨fun ξ η h' π' => by simp [omegaRedTT, gauge_transverse], fun h π hs hπ hE hπE hrad => ?_⟩
  obtain ⟨hq1, hq2, -⟩ := tt_quotient hn κ hκ
  have h0 := hq2 0 (fun _ _ => rfl) (by simp)
  rw [embed_zero] at h0
  -- pairing with `(0, embed h_T)` and with `(embed π_T, 0)`
  obtain ⟨hsy, htr⟩ := hq1 h hs hE
  obtain ⟨psy, ptr⟩ := hq1 π hπ hπE
  obtain ⟨S1, E1, e1⟩ := hq2 (fun A B => h (.inr A) (.inr B)) hsy htr
  obtain ⟨S2, E2, e2⟩ := hq2 (fun A B => π (.inr A) (.inr B)) psy ptr
  have hT : ∀ A B, h (.inr A) (.inr B) = 0 := by
    have := hrad 0 _ h0.1 S1 h0.2.1 E1
    simp only [omegaRedTT, e1, Pi.zero_apply, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero] at this
    exact sq_sum_zero this
  have pT : ∀ A B, π (.inr A) (.inr B) = 0 := by
    have := hrad _ 0 S2 h0.1 E2 h0.2.1
    simp only [omegaRedTT, e2, Pi.zero_apply, zero_mul, sub_zero] at this
    exact sq_sum_zero this
  have par : ∀ x : Idx n → Idx n → ℝ, Symm x → (∀ μ ν, E κ x μ ν = 0) → (∀ A B, x (.inr A) (.inr B) = 0) →
      ∃ ξ, x = QEG.TT.gauge κ ξ := by
    intro x hx hxE hxT
    obtain ⟨ξ, hξ⟩ := (kernel_parametrization hn hκ x hx hxE).1
    have : (fun A B => x (.inr A) (.inr B)) = 0 := funext fun A => funext fun B => hxT A B
    rw [this, embed_zero] at hξ
    exact ⟨ξ, funext fun μ => funext fun ν => by simpa using hξ μ ν⟩
  exact ⟨par h hs hE hT, par π hπ hπE pT⟩

end QEG.PaperI
