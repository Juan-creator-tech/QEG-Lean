module

public import QEG.Unification.RelativeCoupling
public import QEG.Unification.RadiativeContent

/-!
# One relative parameter on the radiative content `ℋ_TT ⊕ ℋ_ph` (Theorem 5.1)

The radiative content at the null momentum `k₀` is `Hrad = sym0 × Hph`, with the rotations about
`k₀` acting with weight two on the strain plane (`strain_weight_two`) and with weight one on the
connection plane (`phase_weight_one`). Every symmetric bilinear form on `Hrad` that is invariant
under these rotations has no mixed block and one coefficient per block; with a nonzero tensor
block, the only parameter that distinguishes the two blocks is one real number
(`radiative_one_relative`). The proof transports `one_relative_parameter` along the
identifications of the two planes with `ℂ`.
-/

@[expose] public section

namespace QEG.Unification

open Complex Module QEG.PaperII

/-- The connection plane identified with `ℂ`. -/
noncomputable def phEquiv : Hph ≃ₗ[ℝ] ℂ := polEquiv.symm.trans vecEquiv

/-- The joint rotation of the radiative content about `k₀`. -/
noncomputable def rotRad (θ : ℝ) : Hrad →ₗ[ℝ] Hrad := (rotS θ).prodMap (rotPh θ)

theorem sym0_rot (θ : ℝ) (z : ℂ) : sym0Equiv.symm (rot 2 θ z) = rotS θ (sym0Equiv.symm z) := by
  apply sym0Equiv.injective
  rw [LinearEquiv.apply_symm_apply, strain_weight_two, LinearEquiv.apply_symm_apply]

theorem ph_rot (θ : ℝ) (z : ℂ) : phEquiv.symm (rot 1 θ z) = rotPh θ (phEquiv.symm z) := by
  apply phEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  have := phase_weight_one θ (phEquiv.symm z)
  simp only [phEquiv, LinearEquiv.trans_apply] at this ⊢
  rw [this]
  congr 1
  simp

/-- **One relative parameter on the radiative content** (Theorem 5.1). A symmetric bilinear form
on `ℋ_TT ⊕ ℋ_ph` invariant under the rotations about the momentum, with a nonzero tensor block,
has no mixed block and is `κ₂ (⟨·,·⟩_TT + r ⟨·,·⟩_ph)` for a nonzero `κ₂` and a unique `r`. -/
theorem radiative_one_relative (Q : Hrad →ₗ[ℝ] Hrad →ₗ[ℝ] ℝ) (hQs : ∀ x y, Q x y = Q y x)
    (hQ : ∀ θ x y, Q (rotRad θ x) (rotRad θ y) = Q x y)
    (hT : ∃ s s' : sym0, Q (s, 0) (s', 0) ≠ 0) :
    (∀ s p, Q (s, 0) (0, p) = 0) ∧ ∃ κ₂ : ℝ, κ₂ ≠ 0 ∧ ∃! r : ℝ, ∀ x y : Hrad,
      Q x y = κ₂ * (eucl (sym0Equiv x.1) (sym0Equiv y.1) +
        r * eucl (phEquiv x.2) (phEquiv y.2)) := by
  let eT : ℂ →ₗ[ℝ] Hrad := (LinearMap.inl ℝ sym0 Hph) ∘ₗ sym0Equiv.symm.toLinearMap
  let eP : ℂ →ₗ[ℝ] Hrad := (LinearMap.inr ℝ sym0 Hph) ∘ₗ phEquiv.symm.toLinearMap
  let B₂ : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := (Q.comp eT).compl₂ eT
  let B₁ : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := (Q.comp eP).compl₂ eP
  let X : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := (Q.comp eT).compl₂ eP
  have rT : ∀ θ z, eT (rot 2 θ z) = rotRad θ (eT z) := by
    intro θ z; simp [eT, rotRad, sym0_rot]
  have rP : ∀ θ z, eP (rot 1 θ z) = rotRad θ (eP z) := by
    intro θ z; simp [eP, rotRad, ph_rot]
  have h₂s : ∀ z w, B₂ z w = B₂ w z := fun z w => hQs _ _
  have h₁s : ∀ z w, B₁ z w = B₁ w z := fun z w => hQs _ _
  have h₂ : ∀ θ z w, B₂ (rot 2 θ z) (rot 2 θ w) = B₂ z w := by
    intro θ z w
    change Q (eT _) (eT _) = Q (eT z) (eT w)
    rw [rT, rT, hQ]
  have h₁ : ∀ θ z w, B₁ (rot 1 θ z) (rot 1 θ w) = B₁ z w := by
    intro θ z w
    change Q (eP _) (eP _) = Q (eP z) (eP w)
    rw [rP, rP, hQ]
  have hX : ∀ θ z w, X (rot 2 θ z) (rot 1 θ w) = X z w := by
    intro θ z w
    change Q (eT _) (eP _) = Q (eT z) (eP w)
    rw [rT, rP, hQ]
  have hB₂ : B₂ ≠ 0 := by
    obtain ⟨s, s', hss⟩ := hT
    intro h0
    apply hss
    have := LinearMap.congr_fun₂ h0 (sym0Equiv s) (sym0Equiv s')
    simpa [B₂, eT] using this
  obtain ⟨hX0, κ₂, hκ₂ne, hκ₂, r, hr, hruniq⟩ :=
    one_relative_parameter B₂ B₁ X h₂s h₁s h₂ h₁ hX hB₂
  have hmix : ∀ s p, Q (s, 0) (0, p) = 0 := by
    intro s p
    have := LinearMap.congr_fun₂ hX0 (sym0Equiv s) (phEquiv p)
    simpa [X, eT, eP] using this
  have hdec : ∀ x : Hrad, x = eT (sym0Equiv x.1) + eP (phEquiv x.2) := by
    intro x; ext <;> simp [eT, eP]
  have hfull : ∀ (r' : ℝ), (∀ z w, B₁ z w = κ₂ * r' * eucl z w) → ∀ x y : Hrad,
      Q x y = κ₂ * (eucl (sym0Equiv x.1) (sym0Equiv y.1) +
        r' * eucl (phEquiv x.2) (phEquiv y.2)) := by
    intro r' hr' x y
    rw [hdec x, hdec y]
    simp only [map_add, LinearMap.add_apply]
    have e1 : Q (eT (sym0Equiv x.1)) (eT (sym0Equiv y.1)) = κ₂ * eucl (sym0Equiv x.1) (sym0Equiv y.1) :=
      hκ₂ _ _
    have e2 : Q (eP (phEquiv x.2)) (eP (phEquiv y.2)) = κ₂ * r' * eucl (phEquiv x.2) (phEquiv y.2) :=
      hr' _ _
    have e3 : Q (eT (sym0Equiv x.1)) (eP (phEquiv y.2)) = 0 := by
      have := LinearMap.congr_fun₂ hX0 (sym0Equiv x.1) (phEquiv y.2); simpa [X] using this
    have e4 : Q (eP (phEquiv x.2)) (eT (sym0Equiv y.1)) = 0 := by
      rw [hQs]
      have := LinearMap.congr_fun₂ hX0 (sym0Equiv y.1) (phEquiv x.2); simpa [X] using this
    have f1 : (eT (sym0Equiv x.1) + eP (phEquiv x.2)).1 = x.1 := by simp [eT, eP]
    have f2 : (eT (sym0Equiv y.1) + eP (phEquiv y.2)).1 = y.1 := by simp [eT, eP]
    have f3 : (eT (sym0Equiv x.1) + eP (phEquiv x.2)).2 = x.2 := by simp [eT, eP]
    have f4 : (eT (sym0Equiv y.1) + eP (phEquiv y.2)).2 = y.2 := by simp [eT, eP]
    rw [f1, f2, f3, f4, e1, e2, e3, e4]
    ring
  refine ⟨hmix, κ₂, hκ₂ne, r, hfull r hr, fun r' hr' => hruniq r' fun z w => ?_⟩
  have := hr' (eP z) (eP w)
  have g1 : (eP z).1 = 0 := by simp [eP]
  have g2 : (eP w).1 = 0 := by simp [eP]
  have g3 : (eP z).2 = phEquiv.symm z := by simp [eP]
  have g4 : (eP w).2 = phEquiv.symm w := by simp [eP]
  rw [g1, g2, g3, g4] at this
  simp only [map_zero, LinearEquiv.apply_symm_apply] at this
  change Q (eP z) (eP w) = _
  rw [this]
  simp [eucl]
  ring

end QEG.Unification
