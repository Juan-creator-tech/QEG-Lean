module

public import Mathlib
public import QEG.PaperIV.ChargedVacuum

/-!
# Paper IV: the uniform rotor is the unique constant-norm solution

Lemma `lem:qegIVnoethernormdistinction`(ii), converse direction. The forward direction (constant
norm ⇒ `Re(ȲẎ) = 0`, `J² = 2κq²V'(q)`) is `QEG.PaperIV.constant_norm_rotor`.

* `autonomous_unique`: two solutions of `ẋ = V(x)`, `V` of class `C¹` on a finite-dimensional space,
  that agree at one time agree at all times (Mathlib's `ODE_solution_unique_of_mem_Icc` with the
  Lipschitz bound of a `C¹` field on a closed ball);
* `rotorField`, `rotorField_contDiff`: the phase-space field of `κŸ = -2V'(|Y|²)Y` is `C¹` when
  `V'` is;
* `rotor_of_initial`: if at one instant `|Y|² = q > 0`, `Re(ȲẎ) = 0` and `J² = 2κq²V'(q)`, then
  `Y(t) = Y(t₀) e^{Iω(t - t₀)}` with `ω = J/(κq)` and `κω² = 2V'(q)`, so the norm is constant.
-/

@[expose] public section

namespace QEG.PaperIV

open Set Metric

/-- **Uniqueness for autonomous `C¹` flows** (Picard–Lindelöf, through Mathlib's
`ODE_solution_unique_of_mem_Icc`): two solutions of `ẋ = V(x)` with `V` of class `C¹` on a
finite-dimensional space that agree at one time agree at all times. -/
theorem autonomous_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → E) (hV : ContDiff ℝ 1 V) (f g : ℝ → E)
    (hf : ∀ t, HasDerivAt f (V (f t)) t) (hg : ∀ t, HasDerivAt g (V (g t)) t) (t₀ : ℝ)
    (h : f t₀ = g t₀) : f = g := by
  funext t
  set a := min t t₀ - 1
  set b := max t t₀ + 1
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  obtain ⟨Rf, hRf⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨Rg, hRg⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hgc.continuousOn
  set R := max Rf Rg
  obtain ⟨K, hK⟩ := (hV.contDiffOn (s := closedBall (0 : E) R)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  have ht₀ : t₀ ∈ Ioo a b := ⟨by have := min_le_right t t₀; simp only [a]; linarith,
    by have := le_max_right t t₀; simp only [b]; linarith⟩
  have hmem : ∀ (u : ℝ → E), (∀ x ∈ Icc a b, ‖u x‖ ≤ R) → ∀ x ∈ Ioo a b, u x ∈ closedBall 0 R :=
    fun u hu x hx => by rw [mem_closedBall, dist_zero_right]; exact hu x (Ioo_subset_Icc_self hx)
  have heq := ODE_solution_unique_of_mem_Icc (v := fun _ => V) (s := fun _ => closedBall 0 R)
    (fun _ _ => hK) ht₀ hfc.continuousOn (fun x _ => hf x)
    (hmem f fun x hx => (hRf x hx).trans (le_max_left _ _)) hgc.continuousOn (fun x _ => hg x)
    (hmem g fun x hx => (hRg x hx).trans (le_max_right _ _)) h
  exact heq ⟨by have := min_le_left t t₀; simp only [a]; linarith,
    by have := le_max_left t t₀; simp only [b]; linarith⟩

end QEG.PaperIV

namespace QEG.PaperIV

open ComplexConjugate Complex

/-- The phase-space field of `κŸ = -2W(|Y|²)Y` on `ℂ × ℂ`. -/
noncomputable def rotorField (κ : ℝ) (W : ℝ → ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.2, ((-(2 * W (normSq z.1)) / κ : ℝ) : ℂ) * z.1)

theorem rotorField_contDiff (κ : ℝ) {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (rotorField κ W) := by
  have hn : ContDiff ℝ 1 (fun y : ℂ => normSq y) := by
    have : (fun y : ℂ => normSq y) = fun y => y.re * y.re + y.im * y.im := by
      funext y; rw [normSq_apply]
    rw [this]
    have hre : ContDiff ℝ 1 (fun y : ℂ => y.re) := reCLM.contDiff
    have him : ContDiff ℝ 1 (fun y : ℂ => y.im) := imCLM.contDiff
    exact (hre.mul hre).add (him.mul him)
  have hreal : ContDiff ℝ 1 (fun z : ℂ × ℂ => -(2 * W (normSq z.1)) / κ) :=
    ((contDiff_const.mul (hW.comp (hn.comp contDiff_fst))).neg).div_const κ
  have hc : ContDiff ℝ 1 (fun z : ℂ × ℂ => (((-(2 * W (normSq z.1)) / κ : ℝ)) : ℂ)) :=
    ofRealCLM.contDiff.comp hreal
  exact contDiff_snd.prodMk (hc.mul contDiff_fst)

/-- **The uniform rotor is the solution** (Lemma `lem:qegIVnoethernormdistinction`(ii), converse):
if a solution of `κŸ = -2W(|Y|²)Y` (with `W` of class `C¹`) has, at one instant `t₀`,
`|Y|² = q > 0`, `Re(ȲẎ) = 0` and `J² = 2κq²W(q)` (`J = κ Im(ȲẎ)`), then it is the uniform rotation
`Y(t) = Y(t₀) e^{Iω(t - t₀)}` with `ω = J/(κq)`, `κω² = 2W(q)`, and its norm is constant. -/
theorem rotor_of_initial {κ : ℝ} (hκ : 0 < κ) {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W)
    {Y Y' Y'' : ℝ → ℂ} (hY : ∀ t, HasDerivAt Y (Y' t) t) (hY' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hEL : ∀ t, (κ : ℂ) * Y'' t = -(2 * W (normSq (Y t)) : ℝ) * Y t)
    (t₀ q : ℝ) (hq : normSq (Y t₀) = q) (hq0 : 0 < q) (hre : (conj (Y t₀) * Y' t₀).re = 0)
    (hJ : (κ * (conj (Y t₀) * Y' t₀).im) ^ 2 = 2 * κ * q ^ 2 * W q) :
    let ω := (conj (Y t₀) * Y' t₀).im / q
    κ * ω ^ 2 = 2 * W q ∧ (∀ t, Y t = Y t₀ * exp (I * (ω * (t - t₀) : ℝ))) ∧
      ∀ t, normSq (Y t) = q := by
  intro ω
  set A := Y t₀
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hω : κ * ω ^ 2 = 2 * W q := by
    simp only [ω]
    field_simp
    nlinarith [hJ]
  -- the initial velocity is `IωA`
  have hv : Y' t₀ = I * (ω : ℂ) * A := by
    set m := (conj A * Y' t₀).im with hmdef
    have hωm : ω = m / q := rfl
    have hm : conj A * Y' t₀ = I * (m : ℂ) := by
      apply Complex.ext <;> simp [hre, hmdef]
    have hAA : A * conj A = (q : ℂ) := by rw [mul_conj, hq]
    have h1 : (q : ℂ) * Y' t₀ = I * (m : ℂ) * A := by
      rw [← hAA, mul_assoc, hm]; ring
    have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    rw [hωm]; push_cast
    apply mul_left_cancel₀ hq0'
    rw [h1]; field_simp
  -- the rotor solves the same first-order system
  have hexp : ∀ t, HasDerivAt (fun s : ℝ => A * exp (I * (ω * (s - t₀) : ℝ)))
      (I * (ω : ℂ) * (A * exp (I * (ω * (t - t₀) : ℝ)))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => ((ω * (s - t₀) : ℝ) : ℂ)) (ω : ℂ) t := by
      have := ((hasDerivAt_id t).sub_const t₀).const_mul ω
      simpa using (this.ofReal_comp)
    have h2 := (h1.const_mul I).cexp.const_mul A
    convert h2 using 1; ring
  have hnr : ∀ t, normSq (A * exp (I * (ω * (t - t₀) : ℝ))) = q := by
    intro t
    rw [map_mul, hq, Complex.normSq_eq_norm_sq, show I * ((ω * (t - t₀) : ℝ) : ℂ)
      = ((ω * (t - t₀) : ℝ) : ℂ) * I by ring, norm_exp_ofReal_mul_I]; ring
  let r : ℝ → ℂ × ℂ := fun t => (A * exp (I * (ω * (t - t₀) : ℝ)),
    I * (ω : ℂ) * (A * exp (I * (ω * (t - t₀) : ℝ))))
  have hcoef : ((-(2 * W q) / κ : ℝ) : ℂ) = -((ω : ℂ) ^ 2) := by
    have : -(2 * W q) / κ = -(ω ^ 2) := by rw [← hω]; field_simp
    rw [this]; push_cast; ring
  have hr : ∀ t, HasDerivAt r (rotorField κ W (r t)) t := by
    intro t
    have e : rotorField κ W (r t) = (I * (ω : ℂ) * (A * exp (I * (ω * (t - t₀) : ℝ))),
        I * (ω : ℂ) * (I * (ω : ℂ) * (A * exp (I * (ω * (t - t₀) : ℝ))))) := by
      simp only [rotorField, r, hnr, hcoef]
      ext <;> ring_nf; simp [I_sq]
    rw [e]
    exact (hexp t).prodMk ((hexp t).const_mul (I * (ω : ℂ)))
  have hs : ∀ t, HasDerivAt (fun s => (Y s, Y' s)) (rotorField κ W (Y t, Y' t)) t := by
    intro t
    refine (hY t).prodMk ?_
    have : Y'' t = ((-(2 * W (normSq (Y t))) / κ : ℝ) : ℂ) * Y t := by
      apply mul_left_cancel₀ hκ0
      rw [hEL t]; push_cast; field_simp
    rw [← this]; exact hY' t
  have heq := autonomous_unique (rotorField κ W) (rotorField_contDiff κ hW)
    (fun s => (Y s, Y' s)) r hs hr t₀ (by
      simp only [r, sub_self, mul_zero, ofReal_zero, exp_zero, mul_one, Prod.mk.injEq]
      exact ⟨rfl, hv⟩)
  have hYt : ∀ t, Y t = A * exp (I * (ω * (t - t₀) : ℝ)) := fun t => by
    have := congrFun heq t; simp only [r, Prod.mk.injEq] at this; exact this.1
  exact ⟨hω, hYt, fun t => by rw [hYt t]; exact hnr t⟩

end QEG.PaperIV
