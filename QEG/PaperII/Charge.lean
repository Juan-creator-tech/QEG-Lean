module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 5: integer character weights

The return of the transverse polarization is a compact `U(1)`, the circle `ℝ/2πℤ`. A
descendant sector is acted on through a continuous character of that circle.

* `zero_of_discrete`: a continuous real function vanishing at `0` and taking values in
  `2πℤ` vanishes everywhere.
* `char_real`: every continuous additive map `ℝ → ℝ/2πℤ` is `x ↦ c x` for one real `c`
  (lift through the covering map, then continuity and additivity).
* `integer_weight`: every continuous character of the circle is `θ ↦ n θ` with `n ∈ ℤ`.
  The charges of the descendant sectors are integers.
-/

namespace QEG.PaperII

open Real

/-- A continuous function into `2πℤ` that vanishes at `0` vanishes everywhere. -/
theorem zero_of_discrete (g : ℝ → ℝ) (hg : Continuous g) (h0 : g 0 = 0)
    (hint : ∀ t, ∃ n : ℤ, g t = n * (2 * π)) (t : ℝ) : g t = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := hint t
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hne hn
  have hpi := Real.pi_pos
  have hval : π ∈ Set.uIcc (g 0) (g t) ∨ -π ∈ Set.uIcc (g 0) (g t) := by
    rcases lt_or_gt_of_ne hn0 with h | h
    · right
      have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr h
      rw [h0, hn, Set.mem_uIcc]; right; constructor <;> nlinarith
    · left
      have : (1 : ℝ) ≤ n := by exact_mod_cast h
      rw [h0, hn, Set.mem_uIcc]; left; constructor <;> nlinarith
  have ivt := intermediate_value_uIcc (a := 0) (b := t) hg.continuousOn
  rcases hval with hv | hv
  · obtain ⟨s, -, hs⟩ := ivt hv
    obtain ⟨m, hm⟩ := hint s
    rw [hs] at hm
    have h1 : (1 : ℝ) = 2 * m := by nlinarith
    have : (1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  · obtain ⟨s, -, hs⟩ := ivt hv
    obtain ⟨m, hm⟩ := hint s
    rw [hs] at hm
    have h1 : (-1 : ℝ) = 2 * m := by nlinarith
    have : (-1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega

/-- **Continuous characters of the line into the circle.** -/
theorem char_real (χ : ℝ →+ AddCircle (2 * π)) (hχ : Continuous χ) :
    ∃ c : ℝ, ∀ x, χ x = ((c * x : ℝ) : AddCircle (2 * π)) := by
  haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
  have cov := AddCircle.isCoveringMap_coe (𝕜 := ℝ) (p := 2 * π)
  obtain ⟨F, ⟨hF0, hFl⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨χ, hχ⟩ 0 0 (by simp)
  have hFx : ∀ x, ((F x : ℝ) : AddCircle (2 * π)) = χ x := fun x => congrFun hFl x
  have hadd : ∀ s t, F (s + t) = F s + F t := by
    intro s t
    have := zero_of_discrete (fun t => F (s + t) - F s - F t)
      (by fun_prop) (by simp [hF0]) (fun t => by
        have h : (((F (s + t) - F s - F t : ℝ)) : AddCircle (2 * π)) = 0 := by
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hFx, hFx, hFx, map_add]; abel
        obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * π)).mp h
        exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩) t
    linarith
  let FA : ℝ →+ ℝ := ⟨⟨F, by simpa using hF0⟩, hadd⟩
  refine ⟨F 1, fun x => ?_⟩
  have hlin : F x = x * F 1 := by
    have := map_real_smul FA F.continuous x 1
    simpa [FA, smul_eq_mul] using this
  rw [← hFx x, hlin]; congr 1; ring

/-- **Integer weights.** Every continuous character of the circle `ℝ/2πℤ` is
`θ ↦ n θ` for one integer `n`. -/
theorem integer_weight (χ : AddCircle (2 * π) →+ AddCircle (2 * π)) (hχ : Continuous χ) :
    ∃ n : ℤ, ∀ θ, χ θ = n • θ := by
  haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
  let ψ : ℝ →+ AddCircle (2 * π) := χ.comp (QuotientAddGroup.mk' _)
  obtain ⟨c, hc⟩ := char_real ψ (hχ.comp continuous_quotient_mk')
  have hper : ((c * (2 * π) : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [← hc]; show χ ((2 * π : ℝ) : AddCircle (2 * π)) = 0
    rw [AddCircle.coe_period, map_zero]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * π)).mp hper
  have hcn : c = n := by
    rw [zsmul_eq_mul] at hn
    have : (2 * π) * (n - c) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; have := Real.pi_pos; linarith
    · linarith
  refine ⟨n, fun θ => ?_⟩
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    have := hc x
    simp only [ψ, AddMonoidHom.coe_comp, QuotientAddGroup.coe_mk', Function.comp_apply] at this
    rw [this, hcn, ← zsmul_eq_mul]
    rfl

end QEG.PaperII
