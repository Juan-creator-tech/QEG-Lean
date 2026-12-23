module

public import QEG.Unification.Chain.Master
public import QEG.PaperI.HeisenbergSchrodinger

/-!
# The readings of the quantum and of the phase origins, fulfilled

* `form_single`: a representation of the increments with the character `exp(iA/ħ)`, `ħ ≠ 0`, satisfies the postulate in the reading of Paper I (`Heisenberg.formWorld`).
* `quantum_exists`: with the cited Schrödinger representation, the waves of the carrier at any finite family of momenta (`carrierOmega`) have such a representation for every `ħ > 0`.
* `origin_single`, `frame_single`, `adm_single`: the readings of `phase_descent`.
* `selected_unique`: the coefficient of the phase in the selected density is determined by the density.
-/

@[expose] public section

namespace QEG.PaperI

/-- a part of a part is a part -/
def World.Part.trans {A B C : World} (P : A.Part B) (Q : B.Part C) : A.Part C where
  b := P.b.trans Q.b
  i j := Q.i (P.i j)
  x j p := Q.x _ (P.x j p)
  d j p q h := Q.d _ _ _ (P.d j p q h)
  o j p := (Q.o _ _).trans (P.o j p)

end QEG.PaperI

namespace QEG.Unification.Chain.Example

open Matrix QEG.PaperI QEG.PaperII

theorem form_single {Bearer : Type} (hB : ∃ b : Bearer, ∀ a, a = b) {Z H : Type} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ}
    (ρ : Heisenberg.Rep Ω H) {ħ : ℝ} (hħ : ħ ≠ 0) (hχ : ∀ A, ρ.χ A = Complex.exp (Complex.I * A / ħ)) : (Heisenberg.formWorld Bearer ρ).SingleSubstrate := by
  refine World.singleSubstrate_iff.2 ⟨hB, fun p (Ω₁ : {Ω' : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ // (∀ x y, Ω' y x = -Ω' x y) ∧ ∀ x y, ρ.π x 0 * ρ.π y 0 = ρ.χ (Ω' x y) • (ρ.π y 0 * ρ.π x 0)})
    (Ω₂ : {Ω' : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ // (∀ x y, Ω' y x = -Ω' x y) ∧ ∀ x y, ρ.π x 0 * ρ.π y 0 = ρ.χ (Ω' x y) • (ρ.π y 0 * ρ.π x 0)}) _ => ?_⟩
  show Ω₁.1 p.1 p.2 = Ω₂.1 p.1 p.2
  obtain ⟨x, y⟩ := p
  rcases subsingleton_or_nontrivial H with hs | hn
  · have : x = 0 := ρ.faithful x 0 (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
    subst this; simp
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have key : ∀ t : ℝ, ρ.χ (t * Ω₁.1 x y) = ρ.χ (t * Ω₂.1 x y) := fun t => by
      have h1 := Ω₁.2.2 (t • x) y
      rw [Ω₂.2.2 (t • x) y] at h1
      have h2 := sub_eq_zero.2 h1
      rw [← sub_smul, smul_eq_zero] at h2
      rcases h2 with h2 | h2
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2; exact (sub_eq_zero.1 h2).symm
      · exfalso
        have u1 := ρ.unit y 0
        have u2 := ρ.unit (t • x) 0
        have h3 : (1 : H →L[ℂ] H) = 0 := by
          calc (1 : H →L[ℂ] H) = star (ρ.π (t • x) 0) * (star (ρ.π y 0) * ρ.π y 0) * ρ.π (t • x) 0 := by
                rw [Unitary.star_mul_self_of_mem u1, mul_one, Unitary.star_mul_self_of_mem u2]
            _ = star (ρ.π (t • x) 0) * star (ρ.π y 0) * (ρ.π y 0 * ρ.π (t • x) 0) := by simp only [mul_assoc]
            _ = 0 := by rw [h2, mul_zero]
        exact hv (by simpa using congrArg (fun f : H →L[ℂ] H => f v) h3)
    by_contra hne
    have hd : Ω₁.1 x y - Ω₂.1 x y ≠ 0 := sub_ne_zero.2 hne
    have h1 := key (Real.pi * ħ / (Ω₁.1 x y - Ω₂.1 x y))
    rw [hχ, hχ] at h1
    have h0 : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    have hd' : (Ω₁.1 x y : ℂ) - Ω₂.1 x y ≠ 0 := by exact_mod_cast hd
    have h2 : Complex.I * ((Real.pi * ħ / (Ω₁.1 x y - Ω₂.1 x y) * Ω₁.1 x y : ℝ) : ℂ) / ħ = Complex.I * ((Real.pi * ħ / (Ω₁.1 x y - Ω₂.1 x y) * Ω₂.1 x y : ℝ) : ℂ) / ħ + Real.pi * Complex.I := by
      push_cast; field_simp; ring
    rw [h2, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one] at h1
    exact Complex.exp_ne_zero _ (by linear_combination (-(1 / 2 : ℂ)) * h1)

/-- the finite families of momenta, with their weights -/
def Family := Σ m : ℕ, {w : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) // (∀ i, w.1 i ≠ 0) ∧ (∀ i, w.2.1 i ≠ 0) ∧ ∀ i, w.2.2 i ≠ 0}

/-- the symplectic form of the carrier at a family -/
def Family.Ω (f : Family) : Waves (Fin (f.1 + 1)) →ₗ[ℝ] Waves (Fin (f.1 + 1)) →ₗ[ℝ] ℝ := carrierOmega f.2.1.1 f.2.1.2.1 f.2.1.2.2

/-- **The quantum of the carrier in a world**: a continuous representation of its waves with the character `exp(iA/ħ)`, read in the world. -/
def HasQuantum (𝒲 : World) (ħ : ℝ) (f : Family) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (ρ : Heisenberg.Rep f.Ω H), Continuous ρ.χ ∧ (∀ A, ρ.χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) ∧
    Nonempty ((Heisenberg.formWorld 𝒲.B ρ).Part 𝒲)

theorem quantum_exists (hSch : Heisenberg.Cited.SchroedingerRepresentation) {ħ : ℝ} (hħ : 0 < ħ) (f : Family) :
    ∃ V : World, V.B = Unit ∧ V.SingleSubstrate ∧ HasQuantum V ħ f := by
  obtain ⟨H, i1, i2, i3, ρ, -, -, h⟩ := hSch (Waves (Fin (f.1 + 1))) f.Ω (carrierOmega_anti _ _ _) (carrierOmega_nondeg f.2.2.1 f.2.2.2.1 f.2.2.2.2) ħ hħ
  have hc : ∀ A, ρ.χ A = Complex.exp (Complex.I * (A / ħ : ℝ)) := fun A => by rw [h]; push_cast; ring_nf
  refine ⟨Heisenberg.formWorld Unit ρ, rfl, form_single ⟨(), fun _ => rfl⟩ ρ hħ.ne' h, H, i1, i2, i3, ρ, ?_, hc, ⟨⟨Equiv.refl _, id, fun _ => id, fun _ _ _ h => h, fun _ _ => rfl⟩⟩⟩
  rw [funext hc]; fun_prop

theorem HasQuantum.trans {V 𝒲 : World} {ħ : ℝ} {f : Family} (h : HasQuantum V ħ f) (hV : V.B = 𝒲.B) (P : V.Part 𝒲) : HasQuantum 𝒲 ħ f := by
  obtain ⟨H, i1, i2, i3, ρ, h1, h2, ⟨Q⟩⟩ := h
  refine ⟨H, i1, i2, i3, ρ, h1, h2, ?_⟩
  rw [← hV]; exact ⟨Q.trans P⟩

/-! ### The phase origins -/

/-- the changes of frame leave the phases -/
@[reducible] def fixPhase : MulAction Lorentz.LorH (AddCircle (2 * Real.pi)) where
  smul _ o := o
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- a quantity of the phases that does not depend on the origin -/
noncomputable def originRead (B : Type) : World := originWorld B (AddCircle (2 * Real.pi)) fun (_ : Unit) (_ : AddCircle (2 * Real.pi)) => (0 : ℝ)

/-- the phase frame induced by the metric frames: the same phase for all -/
noncomputable def frameRead (B : Type) : World := @frameWorld B Lorentz.LorH (AddCircle (2 * Real.pi)) _ fixPhase fun _ => 0

/-- every connection is admissible -/
noncomputable def admRead (B : Type) : World := admWorld B fun _ => Set.univ

variable {B : Type} (hB : ∃ b : B, ∀ a, a = b)
include hB

theorem origin_single : (originRead B).SingleSubstrate := World.singleSubstrate_iff.2 ⟨hB, fun _ _ _ _ => rfl⟩

theorem frame_single : (frameRead B).SingleSubstrate := World.singleSubstrate_iff.2 ⟨hB, fun _ x y h => by
  have key : ∀ x y : Lorentz.LorH × AddCircle (2 * Real.pi), (Quot.mk (fun p p' : Lorentz.LorH × AddCircle (2 * Real.pi) => ∃ Λ : Lorentz.LorH, p' = (Λ • p.1, p.2)) x) = Quot.mk _ y → x.2 = y.2 := fun x y h =>
    congrArg (Quot.lift (fun p : Lorentz.LorH × AddCircle (2 * Real.pi) => p.2) (by rintro p p' ⟨Λ, rfl⟩; rfl)) h
  have h2 := key x y h
  unfold frameRead frameWorld
  dsimp only
  by_cases hx : x.2 = (0 : AddCircle (2 * Real.pi))
  · rw [ite_eq_left hx, ite_eq_left (h2 ▸ hx)]
  · rw [ite_eq_right hx, ite_eq_right (h2 ▸ hx)]⟩

theorem adm_single : (admRead B).SingleSubstrate := World.singleSubstrate_iff.2 ⟨hB, fun _ x y _ => by
  classical
  unfold admRead admWorld
  dsimp only
  exact if_congr (iff_of_true (Set.mem_univ _) (Set.mem_univ _)) rfl rfl⟩

omit hB

/-! ### The coefficient of the phase -/

/-- **The coefficient of the phase is determined by the density.** -/
theorem selected_unique {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ c' z' θ' : ℝ} (hs : s ^ 2 = 1) (h : Selected 𝓛 s c z θ) (h' : Selected 𝓛 s c' z' θ') : z = z' := by
  let a : Fin 4 → (Fin 4 → ℝ) → ℝ := fun ν x => if ν = 1 then x 0 else 0
  have hG : SheetField s (fun _ : Fin 4 → ℝ => s • eta) := ⟨fun _ _ => contDiff_const, fun _ => ⟨1, by simp, by simp⟩⟩
  have h1 := (phase_part h hG a 0).symm.trans (phase_part h' hG a 0)
  have hd : ∀ μ ν, dd (a ν) μ 0 = if ν = 1 ∧ μ = 0 then 1 else 0 := fun μ ν => by
    by_cases hν : ν = 1
    · subst hν
      have : a 1 = fun x => (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ) x := by funext x; simp [a]
      rw [this, dd, ContinuousLinearMap.fderiv]
      simp [Pi.single_apply, eq_comm]
    · have : a ν = fun _ => 0 := by funext x; simp [a, hν]
      rw [this]; simp [dd, hν]
  have hc : ∀ μ ν, curv a μ ν 0 = (if ν = 1 ∧ μ = 0 then 1 else 0) - if μ = 1 ∧ ν = 0 then 1 else 0 := fun μ ν => by unfold curv; rw [hd, hd]
  have hdual : fDual a 0 = 0 := by
    unfold fDual
    simp only [hc]
    have e1 : QEG.Unification.Grading.eps 0 1 0 1 = 0 := det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    have e2 : QEG.Unification.Grading.eps 0 1 1 0 = 0 := det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
    have e3 : QEG.Unification.Grading.eps 1 0 0 1 = 0 := det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
    have e4 : QEG.Unification.Grading.eps 1 0 1 0 = 0 := det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    simp [Fin.sum_univ_four, e1, e2, e3, e4]
  have hdet : Real.sqrt |(s • eta).det| = 1 := by
    rw [det_smul, eta_det, Fintype.card_fin, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; norm_num
  have hinv : (s • eta)⁻¹ = s • eta := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hs, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [eta, Matrix.mul_apply, Matrix.diagonal_apply]
  have hff : ffG (s • eta)⁻¹ (fMat a 0) = -2 := by
    rw [hinv]
    unfold ffG fMat
    simp only [Matrix.of_apply, hc]
    simp [Fin.sum_univ_four, eta, Matrix.diagonal]
    nlinarith
  rw [hdual, mul_zero, mul_zero, add_zero, add_zero] at h1
  unfold Lph Lph' at h1
  rw [hff, hdet] at h1
  linarith

end QEG.Unification.Chain.Example
