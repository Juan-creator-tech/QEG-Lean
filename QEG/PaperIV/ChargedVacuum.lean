module

public import Mathlib

/-!
# Paper IV: vacuum, phase moment and co-rotating condensate of the charged plane

* `charged_vacuum_unique`, `vacuum_circle`: the positive charged potential has the unique vacuum
  `Y = 0`; the vacuum circle `|Y| = v` is the minimum set of the augmented potential;
* `phase_moment_conserved`, `norm_second_derivative`, `constant_norm_rotor`: Noether conservation
  of `J = κ Im(ȲẎ)`, the norm equation, and the constant-norm rotor (`J² = 2κq²V'(q)`);
* `corotating`, `charge_strictMono`: the co-rotating condensate and the monotone map `v ↦ J`.
-/

@[expose] public section

open Complex

namespace QEG.PaperIV

section ChargedPlane
variable (V0 c2 c4 : ℝ)

/-- The charged-plane potential `V_Π(q) = V₀ + c₂ q + c₄ q²`. -/
def VPi (q : ℝ) : ℝ := V0 + c2 * q + c4 * q ^ 2

/-- Its derivative `V_Π'(q) = c₂ + 2c₄ q`. -/
def dVPi (q : ℝ) : ℝ := c2 + 2 * c4 * q

/-- Augmented potential `Ṽ_η(q) = V_Π(q) - (η/2)(q - v²)`. -/
noncomputable def Vaug (v η q : ℝ) : ℝ := VPi V0 c2 c4 q - η / 2 * (q - v ^ 2)

variable {V0 c2 c4}

/-- **Unique vacuum `Y = 0`** (Corollary `unselectedvacuum`, (i)). -/
theorem charged_vacuum_unique (hc2 : 0 ≤ c2) (hc4 : 0 < c4) {q : ℝ} (hq : 0 < q) :
    VPi V0 c2 c4 q - V0 > 0 := by
  unfold VPi; nlinarith [mul_pos hc4 (mul_pos hq hq)]

/-- (ii): with the multiplier `η = 2c₂ + 4c₄v²`, the augmented potential is the completed
square `c₄(q - v²)²` above its value at `v²`, so its minimum set is the circle `|Y| = v`. -/
theorem vacuum_circle (hc4 : 0 < c4) (v q : ℝ) :
    Vaug V0 c2 c4 v (2 * c2 + 4 * c4 * v ^ 2) q - Vaug V0 c2 c4 v (2 * c2 + 4 * c4 * v ^ 2) (v ^ 2)
      = c4 * (q - v ^ 2) ^ 2 ∧
    (Vaug V0 c2 c4 v (2 * c2 + 4 * c4 * v ^ 2) q =
        Vaug V0 c2 c4 v (2 * c2 + 4 * c4 * v ^ 2) (v ^ 2) ↔ q = v ^ 2) := by
  have h : Vaug V0 c2 c4 v (2 * c2 + 4 * c4 * v ^ 2) q -
      Vaug V0 c2 c4 v (2 * c2 + 4 * c4 * v ^ 2) (v ^ 2) = c4 * (q - v ^ 2) ^ 2 := by
    unfold Vaug VPi; ring
  refine ⟨h, ?_⟩
  constructor
  · intro he
    have : c4 * (q - v ^ 2) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hc4.ne'
    nlinarith [pow_eq_zero_iff (n := 2) (a := q - v ^ 2) two_ne_zero |>.mp this]
  · rintro rfl; rfl

/-- **Co-rotating condensate** (Proposition `fixedcharge`): the co-rotating potential is the
augmented one up to a constant with `η = κω²`; its nonzero homogeneous stationary state has
`η = 2V'(v²)`, which is the multiplier, and carries `J = κωv²` with `J² = 2κv⁴V'(v²)`. -/
theorem corotating (κ ω v : ℝ) :
    (∀ q, VPi V0 c2 c4 q - 1 / 2 * κ * ω ^ 2 * q =
        Vaug V0 c2 c4 v (κ * ω ^ 2) q - κ * ω ^ 2 * v ^ 2 / 2) ∧
    (deriv (fun q => VPi V0 c2 c4 q - 1 / 2 * κ * ω ^ 2 * q) (v ^ 2) = 0 ↔
        κ * ω ^ 2 = 2 * dVPi c2 c4 (v ^ 2)) ∧
    (κ * ω ^ 2 = 2 * dVPi c2 c4 (v ^ 2) →
        κ * ω ^ 2 = 2 * c2 + 4 * c4 * v ^ 2 ∧
        (κ * ω * v ^ 2) ^ 2 = 2 * κ * v ^ 4 * dVPi c2 c4 (v ^ 2)) := by
  refine ⟨fun q => by unfold Vaug; ring, ?_, fun h => ⟨by rw [h]; unfold dVPi; ring, ?_⟩⟩
  · have hd : HasDerivAt (fun q => VPi V0 c2 c4 q - 1 / 2 * κ * ω ^ 2 * q)
        (c2 + 2 * c4 * v ^ 2 - 1 / 2 * κ * ω ^ 2) (v ^ 2) := by
      unfold VPi
      have := ((((hasDerivAt_id (v ^ 2)).const_mul c2).const_add V0).add
        (((hasDerivAt_id (v ^ 2)).pow 2).const_mul c4)).sub ((hasDerivAt_id (v ^ 2)).const_mul
          (1 / 2 * κ * ω ^ 2))
      convert this using 1
      · funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id]
      · simp only [id]; push_cast; ring
    rw [hd.deriv]; unfold dVPi; constructor <;> intro h <;> linarith
  · calc (κ * ω * v ^ 2) ^ 2 = κ * (κ * ω ^ 2) * v ^ 4 := by ring
      _ = _ := by rw [h]; ring

/-- `v ↦ J = v²√(2κV'(v²))` is strictly increasing on `v > 0`. -/
theorem charge_strictMono (hκ : 0 < κ) (hc2 : 0 ≤ c2) (hc4 : 0 < c4) :
    StrictMonoOn (fun v : ℝ => v ^ 2 * √(2 * κ * dVPi c2 c4 (v ^ 2))) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have h2 : a ^ 2 < b ^ 2 := by nlinarith
  have hs : √(2 * κ * dVPi c2 c4 (a ^ 2)) < √(2 * κ * dVPi c2 c4 (b ^ 2)) := by
    apply Real.sqrt_lt_sqrt
    · unfold dVPi; positivity
    · unfold dVPi; nlinarith [mul_pos hκ hc4]
  have hs0 : 0 < √(2 * κ * dVPi c2 c4 (a ^ 2)) :=
    Real.sqrt_pos.mpr (by unfold dVPi; positivity)
  calc a ^ 2 * √(2 * κ * dVPi c2 c4 (a ^ 2)) < b ^ 2 * √(2 * κ * dVPi c2 c4 (a ^ 2)) :=
        mul_lt_mul_of_pos_right h2 hs0
    _ < b ^ 2 * √(2 * κ * dVPi c2 c4 (b ^ 2)) := mul_lt_mul_of_pos_left hs (by positivity)

end ChargedPlane

open ComplexConjugate

section PhaseMoment

lemma hasDerivAt_conj_mul {Y Y' : ℝ → ℂ} {A B : ℂ} {t : ℝ} (hY : HasDerivAt Y A t)
    (hY' : HasDerivAt Y' B t) :
    HasDerivAt (fun s => conj (Y s) * Y' s) (conj A * Y' t + conj (Y t) * B) t := by
  have h1 : HasDerivAt (fun s => star (Y s)) (star A) t := hY.star
  exact h1.mul hY'

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

/-- (i) Noether: `J = κ Im(Ȳ Ẏ)` is conserved along `κŸ = -2V'(|Y|²)Y`. -/
theorem phase_moment_conserved (κ : ℝ) (W : ℝ → ℝ) {Y Y' Y'' : ℝ → ℂ}
    (hY : ∀ t, HasDerivAt Y (Y' t) t) (hY' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hEL : ∀ t, (κ : ℂ) * Y'' t = -(2 * W (normSq (Y t)) : ℝ) * Y t) (t : ℝ) :
    HasDerivAt (fun s => κ * (conj (Y s) * Y' s).im) 0 t := by
  have h := (hasDerivAt_im (hasDerivAt_conj_mul (hY t) (hY' t))).const_mul κ
  convert h using 1
  have e : κ * (conj (Y t) * Y'' t).im = (conj (Y t) * ((κ : ℂ) * Y'' t)).im := by
    simp [Complex.mul_im]; ring
  have e2 : (conj (Y' t) * Y' t).im = 0 := by simp [Complex.mul_im]; ring
  rw [Complex.add_im, mul_add, e2, mul_zero, zero_add, e, hEL]
  simp [Complex.mul_im]; ring

/-- The norm `q = |Y|²` satisfies `q̇ = 2Re(ȲẎ)` and `q̈ = 2|Ẏ|² - (4/κ)V'(q) q`. -/
theorem norm_second_derivative {κ : ℝ} (hκ : κ ≠ 0) (W : ℝ → ℝ) {Y Y' Y'' : ℝ → ℂ}
    (hY : ∀ t, HasDerivAt Y (Y' t) t) (hY' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hEL : ∀ t, (κ : ℂ) * Y'' t = -(2 * W (normSq (Y t)) : ℝ) * Y t) (t : ℝ) :
    HasDerivAt (fun s => normSq (Y s)) (2 * (conj (Y t) * Y' t).re) t ∧
    HasDerivAt (fun s => 2 * (conj (Y s) * Y' s).re)
      (2 * normSq (Y' t) - 4 / κ * W (normSq (Y t)) * normSq (Y t)) t := by
  constructor
  · have h := hasDerivAt_re (hasDerivAt_conj_mul (hY t) (hY t))
    have e : (fun s => normSq (Y s)) = fun s => (conj (Y s) * Y s).re := by
      funext s; simp [Complex.normSq_apply, Complex.mul_re]
    rw [e]; convert h using 1
    simp [Complex.mul_re]; ring
  · have h := (hasDerivAt_re (hasDerivAt_conj_mul (hY t) (hY' t))).const_mul 2
    convert h using 1
    have hY2 : Y'' t = (-(2 * W (normSq (Y t))) / κ : ℝ) * Y t := by
      have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
      apply mul_left_cancel₀ hκc
      rw [hEL t]; push_cast; field_simp
    rw [hY2]
    simp [Complex.mul_re, Complex.normSq_apply]
    field_simp
    ring

/-- (ii), constant norm: a solution with `|Y|² ≡ q > 0` has `Re(ȲẎ) = 0` and
`J² = 2κq²V'(q)`, hence `J ≠ 0` when `κ, V'(q) > 0`. -/
theorem constant_norm_rotor {κ : ℝ} (hκ : 0 < κ) (W : ℝ → ℝ) {Y Y' Y'' : ℝ → ℂ}
    (hY : ∀ t, HasDerivAt Y (Y' t) t) (hY' : ∀ t, HasDerivAt Y' (Y'' t) t)
    (hEL : ∀ t, (κ : ℂ) * Y'' t = -(2 * W (normSq (Y t)) : ℝ) * Y t)
    {q : ℝ} (hq : ∀ t, normSq (Y t) = q) (t : ℝ) :
    (conj (Y t) * Y' t).re = 0 ∧
      (κ * (conj (Y t) * Y' t).im) ^ 2 = 2 * κ * q ^ 2 * W q := by
  have hre : ∀ s, (conj (Y s) * Y' s).re = 0 := by
    intro s
    have h1 := (norm_second_derivative hκ.ne' W hY hY' hEL s).1
    have h0 : HasDerivAt (fun s => normSq (Y s)) 0 s := by
      have : (fun s => normSq (Y s)) = fun _ => q := funext hq
      rw [this]; exact hasDerivAt_const _ _
    have := h1.unique h0; linarith
  refine ⟨hre t, ?_⟩
  have h2 := (norm_second_derivative hκ.ne' W hY hY' hEL t).2
  have h0 : HasDerivAt (fun s => 2 * (conj (Y s) * Y' s).re) 0 t := by
    have : (fun s => 2 * (conj (Y s) * Y' s).re) = fun _ => 0 := by funext s; rw [hre s]; ring
    rw [this]; exact hasDerivAt_const _ _
  have hv := h2.unique h0
  rw [hq t] at hv
  have hns : normSq (conj (Y t) * Y' t) = q * normSq (Y' t) := by
    rw [Complex.normSq_mul, Complex.normSq_conj, hq t]
  have hsq : (conj (Y t) * Y' t).im ^ 2 = q * normSq (Y' t) := by
    rw [← hns, Complex.normSq_apply, hre t]; ring
  have hY'2 : normSq (Y' t) = 2 / κ * W q * q := by
    have : 4 / κ * W q * q = 2 * (2 / κ * W q * q) := by ring
    linarith
  rw [mul_pow, hsq, hY'2]; field_simp


end PhaseMoment

end QEG.PaperIV
