module

public import QEG.PaperI.HistoryRealization

/-!
# Paper I, persistence of the return: the generator and its character

`g B g⁻¹ = χ(g) B` with `χ(g) = ±1`, since the return is natural up to the unmarked orientation of the
history (`generator_sign`), and `χ` is continuous (`character_continuous`), so it is `1` on a connected
family (`character_connected`).
-/

@[expose] public section

namespace QEG.PaperI

/-! ### Generators of one-parameter groups on a finite-dimensional space -/

section Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exp_apply_deriv (A : E →L[ℝ] E) (w : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A) w) (NormedSpace.exp (s • A) (A w)) s := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s w)
  simpa using this

theorem exp_apply_deriv0 (A : E →L[ℝ] E) (w : E) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A) w) (A w) 0 := by
  have := exp_apply_deriv A w 0
  simpa using this

/-- A generator preserves every subspace preserved by its group. -/
theorem generator_preserves (A : E →L[ℝ] E) (S : Submodule ℝ E)
    (h : ∀ (r : ℝ), ∀ w ∈ S, NormedSpace.exp (r • A) w ∈ S) : ∀ w ∈ S, A w ∈ S := by
  intro w hw
  have hcl : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  refine hcl.mem_of_tendsto (exp_apply_deriv0 A w).tendsto_slope_zero
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [zero_add, zero_smul, NormedSpace.exp_zero]
  exact S.smul_mem _ (S.sub_mem (h t w hw) hw)

/-- **The sign of the generator under a map natural up to orientation.** -/
theorem generator_sign (A L : E →L[ℝ] E) (S : Submodule ℝ E)
    (h : (∀ (r : ℝ), ∀ w ∈ S, NormedSpace.exp (r • A) (L w) = L (NormedSpace.exp (r • A) w)) ∨
      ∀ (r : ℝ), ∀ w ∈ S, NormedSpace.exp (r • A) (L w) = L (NormedSpace.exp ((-r) • A) w)) :
    (∀ w ∈ S, A (L w) = L (A w)) ∨ ∀ w ∈ S, A (L w) = -L (A w) := by
  rcases h with h | h
  · refine Or.inl fun w hw => ?_
    have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (exp_apply_deriv0 A w)
    exact (exp_apply_deriv0 A (L w)).unique (h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => h r w hw))
  · refine Or.inr fun w hw => ?_
    have hn : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • A) w) (-(A w)) 0 := by
      have h0 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A) w) (A w) (-(0 : ℝ)) := by
        rw [neg_zero]; exact exp_apply_deriv0 A w
      have := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using this
    have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hn
    have h3 := (exp_apply_deriv0 A (L w)).unique (h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => h r w hw))
    rw [h3, map_neg]

/-- **The character of a family of isometries is continuous, derived.** -/
theorem character_continuous {X : Type*} [TopologicalSpace X] (A : E →L[ℝ] E) (S : Submodule ℝ E)
    (ρ : X → E → E) (hρc : ∀ w, Continuous fun Q => ρ Q w) (hρ0 : ∀ Q, ρ Q 0 = 0) (Ks : Set X)
    (hρn : ∀ Q ∈ Ks, ∀ w, ‖ρ Q w‖ = ‖w‖) (e : X) (he : ∀ w, ρ e w = w)
    (h : ∀ Q ∈ Ks, (∀ w ∈ S, A (ρ Q w) = ρ Q (A w)) ∨ ∀ w ∈ S, A (ρ Q w) = -ρ Q (A w)) :
    ∃ χ : X → ℝ, Continuous χ ∧ (∀ Q ∈ Ks, χ Q = 1 ∨ χ Q = -1) ∧ χ e = 1 ∧
      ∀ Q ∈ Ks, ∀ w ∈ S, A (ρ Q w) = χ Q • ρ Q (A w) := by
  by_cases h0 : ∀ w ∈ S, A w = 0
  · refine ⟨fun _ => 1, continuous_const, fun _ _ => Or.inl rfl, rfl, fun Q hQ w hw => ?_⟩
    rcases h Q hQ with h1 | h1 <;> rw [h1 w hw, h0 w hw, hρ0] <;> simp
  · push Not at h0
    obtain ⟨w₀, hw₀, hne⟩ := h0
    have hN0 : ‖A w₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    let χ : X → ℝ := fun Q => inner ℝ (A (ρ Q w₀)) (ρ Q (A w₀)) / ‖A w₀‖ ^ 2
    have hval : ∀ Q ∈ Ks, (χ Q = 1 ∧ ∀ w ∈ S, A (ρ Q w) = ρ Q (A w)) ∨
        (χ Q = -1 ∧ ∀ w ∈ S, A (ρ Q w) = -ρ Q (A w)) := by
      intro Q hQ
      rcases h Q hQ with h1 | h1
      · refine Or.inl ⟨?_, h1⟩
        simp only [χ, h1 w₀ hw₀, real_inner_self_eq_norm_sq, hρn Q hQ, div_self hN0]
      · refine Or.inr ⟨?_, h1⟩
        simp only [χ, h1 w₀ hw₀, inner_neg_left, real_inner_self_eq_norm_sq, hρn Q hQ, neg_div,
          div_self hN0]
    refine ⟨χ, ?_, fun Q hQ => (hval Q hQ).imp And.left And.left, ?_, fun Q hQ w hw => ?_⟩
    · exact ((A.continuous.comp (hρc w₀)).inner (hρc (A w₀))).div_const _
    · simp only [χ, he, real_inner_self_eq_norm_sq, div_self hN0]
    · rcases hval Q hQ with ⟨e, h1⟩ | ⟨e, h1⟩
      · rw [e, one_smul]; exact h1 w hw
      · rw [e, neg_one_smul]; exact h1 w hw

/-- A one-parameter group on a subspace, read on the whole space. -/
theorem exp_intertwine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (ι : F →L[ℝ] E) (A : F →L[ℝ] F)
    (A' : E →L[ℝ] E) (h : ∀ w, A' (ι w) = ι (A w)) (s : ℝ) (w : F) :
    NormedSpace.exp (s • A') (ι w) = ι (NormedSpace.exp (s • A) w) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hd : ∀ r, HasDerivAt (fun r : ℝ => NormedSpace.exp ((s - r) • A') (ι (NormedSpace.exp (r • A) w))) 0 r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((s - r) • A')) (-(NormedSpace.exp ((s - r) • A') * A')) r := by
      have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A' (s - r)).scomp r ((hasDerivAt_id r).const_sub s)
      simpa [Function.comp_def] using this
    have h2 := ι.hasFDerivAt.comp_hasDerivAt r (exp_apply_deriv A w r)
    have h3 := h1.clm_apply h2
    have hc : NormedSpace.exp (r • A) (A w) = A (NormedSpace.exp (r • A) w) := by
      have : Commute (NormedSpace.exp (r • A)) A := ((Commute.refl A).smul_left r).exp_left
      exact congrArg (fun L : F →L[ℝ] F => L w) this.eq
    refine h3.congr_deriv ?_
    simp [hc, h]
  have hconst := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) 0 s
  simpa using hconst

end Generator

/-- **On a connected family the character is `1`**: the return commutes with the connected group. -/
theorem character_connected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {χ : X → ℝ}
    (hc : Continuous χ) (hv : ∀ x, χ x = 1 ∨ χ x = -1) {e : X} (he : χ e = 1) (x : X) : χ x = 1 := by
  rcases hv x with h | h
  · exact h
  · exfalso
    obtain ⟨y, hy⟩ := intermediate_value_univ x e hc (show (0 : ℝ) ∈ Set.Icc (χ x) (χ e) by
      rw [h, he]; constructor <;> norm_num)
    rcases hv y with h1 | h1 <;> rw [h1] at hy <;> norm_num at hy

end QEG.PaperI
