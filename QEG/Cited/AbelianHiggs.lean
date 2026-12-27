module

public import Mathlib

/-!
# Cited classical theorems: the critical Abelian–Higgs model on the plane

Convention of the repository for standard results that are cited rather than re-proved: the
classical statement is written here precisely as a `Prop` (`JaffeTaubesFlux`, `TaubesVortices`),
with its reference, and enters a QEG theorem only as an explicit hypothesis. What is proved is
the applicability: that the QEG object satisfies the hypotheses of the classical theorem, and
what follows from it. No axiom is added.

Proved here: the field-level Bogomolny identity `density = |D₊Φ|² + (B - ½(1-|Φ|²))² + B + curl J`
(with commuting mixed partials), its conjugate, and the Bogomolny bound `T ≥ π|n|` with equality
exactly on the Bogomolny equations of the sign of `n`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QEG.Cited

/-- The plane. -/
abbrev E2 := ℝ × ℝ

/-- Partial derivative in direction `w`. -/
noncomputable def pd (w : E2) (f : E2 → ℝ) (x : E2) : ℝ := fderiv ℝ f x w

lemma pd_add {w : E2} {f g : E2 → ℝ} {x : E2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : pd w (fun y => f y + g y) x = pd w f x + pd w g x := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  unfold pd; rw [h.fderiv]; rfl

lemma pd_sub {w : E2} {f g : E2 → ℝ} {x : E2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : pd w (fun y => f y - g y) x = pd w f x - pd w g x := by
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  unfold pd; rw [h.fderiv]; rfl

lemma pd_mul {w : E2} {f g : E2 → ℝ} {x : E2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : pd w (fun y => f y * g y) x = f x * pd w g x + pd w f x * g x := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold pd; rw [h.fderiv]; simp; ring

/-- Mixed partials commute for `C²` functions. -/
lemma pd_comm {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (v w : E2) (x : E2) :
    pd v (pd w f) x = pd w (pd v f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have e : ∀ u u' : E2, pd u (pd u' f) x = fderiv ℝ (fderiv ℝ f) x u u' := by
    intro u u'
    have h : HasFDerivAt (fun y => fderiv ℝ f y u')
        ((fderiv ℝ (fderiv ℝ f) x).flip u') x := by
      have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const u' x)
      simpa using this
    show fderiv ℝ (fun y => fderiv ℝ f y u') x u = _
    rw [h.fderiv]; rfl
  rw [e, e]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w

lemma differentiableAt_pd {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (w x : E2) :
    DifferentiableAt ℝ (pd w f) x := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact (hd x).clm_apply (differentiableAt_const w)


lemma differentiable_pd {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (w : E2) :
    Differentiable ℝ (pd w f) := fun x => differentiableAt_pd hf w x

/-- Unit directions. -/
def e₁ : E2 := (1, 0)
def e₂ : E2 := (0, 1)

/-- An Abelian–Higgs configuration on the plane: `Φ = y₁ + i y₂`, connection `a = (a₁, a₂)`. -/
structure AHField where
  y₁ : E2 → ℝ
  y₂ : E2 → ℝ
  a₁ : E2 → ℝ
  a₂ : E2 → ℝ

namespace AHField
variable (F : AHField)

/-- Real and imaginary parts of the covariant derivatives `D_k Φ = ∂_k Φ - i a_k Φ`. -/
noncomputable def D1r (x : E2) : ℝ := pd e₁ F.y₁ x + F.a₁ x * F.y₂ x
noncomputable def D1i (x : E2) : ℝ := pd e₁ F.y₂ x - F.a₁ x * F.y₁ x
noncomputable def D2r (x : E2) : ℝ := pd e₂ F.y₁ x + F.a₂ x * F.y₂ x
noncomputable def D2i (x : E2) : ℝ := pd e₂ F.y₂ x - F.a₂ x * F.y₁ x
/-- Magnetic field `B = ∂₁a₂ - ∂₂a₁`. -/
noncomputable def B (x : E2) : ℝ := pd e₁ F.a₂ x - pd e₂ F.a₁ x
/-- `|Φ|²`. -/
def q (x : E2) : ℝ := F.y₁ x ^ 2 + F.y₂ x ^ 2
/-- Supercurrent `J_k = Im(Φ̄ D_k Φ)`. -/
noncomputable def J1 (x : E2) : ℝ := F.y₁ x * F.D1i x - F.y₂ x * F.D1r x
noncomputable def J2 (x : E2) : ℝ := F.y₁ x * F.D2i x - F.y₂ x * F.D2r x
/-- Its curl `∂₁J₂ - ∂₂J₁`. -/
noncomputable def curlJ (x : E2) : ℝ := pd e₁ F.J2 x - pd e₂ F.J1 x

/-- Normalized Abelian–Higgs energy density, coupling `λ`:
`B² + |D₁Φ|² + |D₂Φ|² + (λ/4)(1 - |Φ|²)²`. -/
noncomputable def density (lam : ℝ) (x : E2) : ℝ :=
  F.B x ^ 2 + (F.D1r x ^ 2 + F.D1i x ^ 2 + F.D2r x ^ 2 + F.D2i x ^ 2) + lam / 4 * (1 - F.q x) ^ 2

/-- Smoothness used throughout: `C²` fields. -/
def Regular : Prop :=
  ContDiff ℝ 2 F.y₁ ∧ ContDiff ℝ 2 F.y₂ ∧ ContDiff ℝ 2 F.a₁ ∧ ContDiff ℝ 2 F.a₂

/-- The curl of the current in first-order form (mixed partials commute). -/
theorem curlJ_eq (hF : F.Regular) (x : E2) :
    F.curlJ x = 2 * (pd e₁ F.y₁ x * pd e₂ F.y₂ x - pd e₁ F.y₂ x * pd e₂ F.y₁ x) - F.B x * F.q x
      - F.a₂ x * (2 * (F.y₁ x * pd e₁ F.y₁ x + F.y₂ x * pd e₁ F.y₂ x))
      + F.a₁ x * (2 * (F.y₁ x * pd e₂ F.y₁ x + F.y₂ x * pd e₂ F.y₂ x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  have d1 := h1.differentiable (by norm_num)
  have d2 := h2.differentiable (by norm_num)
  have d3 := h3.differentiable (by norm_num)
  have d4 := h4.differentiable (by norm_num)
  have p11 := differentiable_pd h1 e₁
  have p12 := differentiable_pd h1 e₂
  have p21 := differentiable_pd h2 e₁
  have p22 := differentiable_pd h2 e₂
  have c1 := pd_comm h1 e₁ e₂ x
  have c2 := pd_comm h2 e₁ e₂ x
  unfold curlJ J1 J2 D1r D1i D2r D2i B q
  simp (disch := fun_prop) only [pd_sub, pd_add, pd_mul]
  rw [c1, c2]
  ring

/-- **Bogomolny identity** at critical coupling `λ = 1`:
`density = |D₊Φ|² + (B - ½(1 - |Φ|²))² + B + ∂₁J₂ - ∂₂J₁`, with `D₊ = D₁ + iD₂`. -/
theorem bogomolny_identity (hF : F.Regular) (x : E2) :
    F.density 1 x = ((F.D1r x - F.D2i x) ^ 2 + (F.D1i x + F.D2r x) ^ 2)
      + (F.B x - (1 - F.q x) / 2) ^ 2 + F.B x + F.curlJ x := by
  rw [F.curlJ_eq hF x]
  unfold density D1r D1i D2r D2i q
  ring

/-- Conjugate identity: `density = |D₋Φ|² + (B + ½(1 - |Φ|²))² - B - (∂₁J₂ - ∂₂J₁)`. -/
theorem antibogomolny_identity (hF : F.Regular) (x : E2) :
    F.density 1 x = ((F.D1r x + F.D2i x) ^ 2 + (F.D1i x - F.D2r x) ^ 2)
      + (F.B x + (1 - F.q x) / 2) ^ 2 - F.B x - F.curlJ x := by
  rw [F.curlJ_eq hF x]
  unfold density D1r D1i D2r D2i q
  ring

/-- Normalized energy `T = ½ ∫ density` and flux `∫ B`. -/
noncomputable def energy (lam : ℝ) : ℝ := 1 / 2 * ∫ x, F.density lam x
noncomputable def flux : ℝ := ∫ x, F.B x

/-- Finite energy at critical coupling. -/
def FiniteEnergy : Prop := Integrable (F.density 1)

/-- Integral flux and vanishing boundary current (the content cited from Jaffe–Taubes). -/
def FluxQuantized (n : ℤ) : Prop :=
  Integrable F.B ∧ Integrable F.curlJ ∧ ∫ x, F.curlJ x = 0 ∧ F.flux = 2 * Real.pi * n

/-- The Bogomolny equations of positive (`D₊Φ = 0`, `B = ½(1-|Φ|²)`) and negative sign. -/
def BogomolnyPlus : Prop :=
  ∀ x, F.D1r x - F.D2i x = 0 ∧ F.D1i x + F.D2r x = 0 ∧ F.B x = (1 - F.q x) / 2
def BogomolnyMinus : Prop :=
  ∀ x, F.D1r x + F.D2i x = 0 ∧ F.D1i x - F.D2r x = 0 ∧ F.B x = -((1 - F.q x) / 2)

lemma continuous_pd {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (w : E2) : Continuous (pd w f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_parts (hF : F.Regular) :
    Continuous F.D1r ∧ Continuous F.D1i ∧ Continuous F.D2r ∧ Continuous F.D2i ∧
      Continuous F.B ∧ Continuous F.q := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  have c1 := h1.continuous; have c2 := h2.continuous
  have c3 := h3.continuous; have c4 := h4.continuous
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold D1r; exact (continuous_pd h1 e₁).add (c3.mul c2)
  · unfold D1i; exact (continuous_pd h2 e₁).sub (c3.mul c1)
  · unfold D2r; exact (continuous_pd h1 e₂).add (c4.mul c2)
  · unfold D2i; exact (continuous_pd h2 e₂).sub (c4.mul c1)
  · unfold B; exact (continuous_pd h4 e₁).sub (continuous_pd h3 e₂)
  · unfold q; fun_prop

/-- Generic bound: from a pointwise identity `density = S + s·B + s·curlJ` with `S ≥ 0`
continuous, integral flux gives `T ≥ s π n`, with equality iff `S ≡ 0`. -/
lemma bound_of_identity {S : E2 → ℝ} {s : ℝ} {n : ℤ} (hS0 : ∀ x, 0 ≤ S x) (hSc : Continuous S)
    (hid : ∀ x, F.density 1 x = S x + s * F.B x + s * F.curlJ x)
    (hE : F.FiniteEnergy) (hQ : F.FluxQuantized n) :
    s * Real.pi * n ≤ F.energy 1 ∧ (F.energy 1 = s * Real.pi * n ↔ ∀ x, S x = 0) := by
  obtain ⟨hB, hC, hC0, hfl⟩ := hQ
  have hSeq : S = fun x => F.density 1 x - s * F.B x - s * F.curlJ x := by
    funext x; rw [hid x]; ring
  have hSi : Integrable S := by rw [hSeq]; exact (hE.sub (hB.const_mul s)).sub (hC.const_mul s)
  have hint : ∫ x, F.density 1 x = (∫ x, S x) + s * (2 * Real.pi * n) := by
    have : (fun x => F.density 1 x) = fun x => S x + (s * F.B x + s * F.curlJ x) := by
      funext x; rw [hid x]; ring
    have hBC : Integrable (fun x => s * F.B x + s * F.curlJ x) :=
      (hB.const_mul s).add (hC.const_mul s)
    have i1 : ∫ x, (s * F.B x + s * F.curlJ x) = s * (2 * Real.pi * n) := by
      rw [integral_add (hB.const_mul s) (hC.const_mul s), integral_const_mul, integral_const_mul,
        hC0]
      have : ∫ x, F.B x = 2 * Real.pi * n := hfl
      rw [this]; ring
    rw [this, integral_add hSi hBC, i1]
  have hSnn : 0 ≤ ∫ x, S x := integral_nonneg hS0
  have hen : F.energy 1 = 1 / 2 * (∫ x, S x) + s * Real.pi * n := by
    unfold energy; rw [hint]; ring
  refine ⟨by rw [hen]; linarith, ?_⟩
  rw [hen]
  constructor
  · intro h
    have h0 : ∫ x, S x = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg hS0 hSi).mp h0
    have := (Continuous.ae_eq_iff_eq volume hSc continuous_const).mp hae
    intro x; exact congrFun this x
  · intro h
    have : (fun x => S x) = fun _ => 0 := funext h
    rw [this]; simp

/-- **Bogomolny bound** (Paper IV, Thm. `bpsspectrum`(i)): for a regular finite-energy
configuration of flux `2πn` with vanishing boundary current, `T ≥ π|n|`; `T = πn` iff the
positive Bogomolny equations hold, and `T = -πn` iff the negative ones hold. -/
theorem bogomolny_bound (hF : F.Regular) {n : ℤ} (hE : F.FiniteEnergy) (hQ : F.FluxQuantized n) :
    Real.pi * |(n : ℝ)| ≤ F.energy 1 ∧
      (F.energy 1 = Real.pi * n ↔ F.BogomolnyPlus) ∧
      (F.energy 1 = -(Real.pi * n) ↔ F.BogomolnyMinus) := by
  obtain ⟨cD1r, cD1i, cD2r, cD2i, cB, cq⟩ := F.continuous_parts hF
  have hp := F.bound_of_identity (S := fun x => ((F.D1r x - F.D2i x) ^ 2 + (F.D1i x + F.D2r x) ^ 2)
      + (F.B x - (1 - F.q x) / 2) ^ 2) (s := 1) (fun x => by positivity) (by fun_prop)
      (fun x => by rw [F.bogomolny_identity hF x]; ring) hE hQ
  have hm := F.bound_of_identity (S := fun x => ((F.D1r x + F.D2i x) ^ 2 + (F.D1i x - F.D2r x) ^ 2)
      + (F.B x + (1 - F.q x) / 2) ^ 2) (s := -1) (fun x => by positivity) (by fun_prop)
      (fun x => by rw [F.antibogomolny_identity hF x]; ring) hE hQ
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total 0 (n : ℝ) with h | h
    · rw [abs_of_nonneg h]; linarith [hp.1]
    · rw [abs_of_nonpos h]; linarith [hm.1]
  · rw [show Real.pi * n = 1 * Real.pi * n by ring, hp.2]
    constructor
    · intro h x
      have := h x
      have a1 := sq_nonneg (F.D1r x - F.D2i x); have a2 := sq_nonneg (F.D1i x + F.D2r x)
      have a3 := sq_nonneg (F.B x - (1 - F.q x) / 2)
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · intro h x
      obtain ⟨e1, e2, e3⟩ := h x
      simp [e1, e2, e3]
  · rw [show -(Real.pi * n) = -1 * Real.pi * n by ring, hm.2]
    constructor
    · intro h x
      have := h x
      have a1 := sq_nonneg (F.D1r x + F.D2i x); have a2 := sq_nonneg (F.D1i x - F.D2r x)
      have a3 := sq_nonneg (F.B x + (1 - F.q x) / 2)
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · intro h x
      obtain ⟨e1, e2, e3⟩ := h x
      simp [e1, e2, e3]

/-- `Φ = y₁ + i y₂` as a complex function. -/
noncomputable def Phi (x : E2) : ℂ := (F.y₁ x : ℂ) + (F.y₂ x : ℂ) * Complex.I

/-- Smooth configurations. -/
def Smooth : Prop :=
  ContDiff ℝ ∞ F.y₁ ∧ ContDiff ℝ ∞ F.y₂ ∧ ContDiff ℝ ∞ F.a₁ ∧ ContDiff ℝ ∞ F.a₂

lemma Smooth.regular {F : AHField} (h : F.Smooth) : F.Regular :=
  ⟨h.1.of_le (by norm_cast), h.2.1.of_le (by norm_cast),
    h.2.2.1.of_le (by norm_cast), h.2.2.2.of_le (by norm_cast)⟩

end AHField


namespace AHField

/-- Charge conjugation `(Φ, a) ↦ (Φ̄, -a)`. -/
def conj (F : AHField) : AHField := ⟨F.y₁, fun x => -F.y₂ x, fun x => -F.a₁ x, fun x => -F.a₂ x⟩

lemma pd_neg {w : E2} {f : E2 → ℝ} (x : E2) : pd w (fun y => -f y) x = -pd w f x := by
  unfold pd; rw [show (fun y => -f y) = -f from rfl, fderiv_neg]; rfl

variable (F : AHField)

lemma conj_parts (x : E2) :
    F.conj.D1r x = F.D1r x ∧ F.conj.D1i x = -F.D1i x ∧ F.conj.D2r x = F.D2r x ∧
      F.conj.D2i x = -F.D2i x ∧ F.conj.B x = -F.B x ∧ F.conj.q x = F.q x := by
  simp only [conj, D1r, D1i, D2r, D2i, B, q, pd_neg]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

lemma conj_J (x : E2) : F.conj.J1 x = -F.J1 x ∧ F.conj.J2 x = -F.J2 x := by
  obtain ⟨a, b, c, d, -, -⟩ := F.conj_parts x
  simp only [J1, J2, a, b, c, d]; simp only [conj]; constructor <;> ring

lemma conj_curlJ (x : E2) : F.conj.curlJ x = -F.curlJ x := by
  have h1 : F.conj.J1 = fun y => -F.J1 y := funext fun y => (F.conj_J y).1
  have h2 : F.conj.J2 = fun y => -F.J2 y := funext fun y => (F.conj_J y).2
  simp only [curlJ, h1, h2, pd_neg]; ring

lemma conj_density (lam : ℝ) (x : E2) : F.conj.density lam x = F.density lam x := by
  obtain ⟨a, b, c, d, e, f⟩ := F.conj_parts x
  simp only [density, a, b, c, d, e, f]; ring

lemma conj_smooth (hF : F.Smooth) : F.conj.Smooth :=
  ⟨hF.1, hF.2.1.neg, hF.2.2.1.neg, hF.2.2.2.neg⟩

lemma conj_conj : F.conj.conj = F := by cases F; simp [conj]

lemma conj_energy (lam : ℝ) : F.conj.energy lam = F.energy lam := by
  simp only [energy, F.conj_density]

lemma conj_finiteEnergy : F.conj.FiniteEnergy ↔ F.FiniteEnergy := by
  have : F.conj.density 1 = F.density 1 := funext (F.conj_density 1)
  simp only [FiniteEnergy, this]

lemma conj_flux : F.conj.flux = -F.flux := by
  simp only [flux, fun x => (F.conj_parts x).2.2.2.2.1, integral_neg]

lemma conj_fluxQuantized {n : ℤ} (h : F.FluxQuantized n) : F.conj.FluxQuantized (-n) := by
  obtain ⟨hB, hC, hC0, hfl⟩ := h
  have eB : F.conj.B = fun x => -F.B x := funext fun x => (F.conj_parts x).2.2.2.2.1
  have eC : F.conj.curlJ = fun x => -F.curlJ x := funext F.conj_curlJ
  refine ⟨by rw [eB]; exact hB.neg, by rw [eC]; exact hC.neg, by rw [eC, integral_neg, hC0]; simp,
    by rw [conj_flux, hfl]; push_cast; ring⟩

/-- Conjugation exchanges the two Bogomolny systems. -/
lemma conj_bogomolny : F.conj.BogomolnyPlus ↔ F.BogomolnyMinus := by
  constructor
  · intro h x
    obtain ⟨a, b, c, d, e, f⟩ := F.conj_parts x
    obtain ⟨p, q', r⟩ := h x
    rw [a, d] at p; rw [b, c] at q'; rw [e, f] at r
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h x
    obtain ⟨a, b, c, d, e, f⟩ := F.conj_parts x
    obtain ⟨p, q', r⟩ := h x
    exact ⟨by rw [a, d]; linarith, by rw [b, c]; linarith, by rw [e, f]; linarith⟩

lemma conj_phi (x : E2) : F.conj.Phi x = starRingEnd ℂ (F.Phi x) := by
  simp only [Phi, conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

end AHField

/-- The plane as `ℂ`. -/
noncomputable def toC (x : E2) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

/-- `Φ` has zero divisor `d`: its zeros are the points of `d`, each vanishing to the order of its
multiplicity. -/
def AHField.HasDivisor (F : AHField) (d : Multiset E2) : Prop :=
  (∀ x, F.Phi x = 0 ↔ x ∈ d) ∧
    ∀ p ∈ d, ∃ h : E2 → ℂ, ContinuousAt h p ∧ h p ≠ 0 ∧
      ∀ᶠ x in nhds p, F.Phi x = (toC x - toC p) ^ d.count p * h x

/-- Gauge equivalence `Φ' = e^{iχ}Φ`, `a' = a + dχ`. -/
def AHField.GaugeEquiv (F G : AHField) : Prop :=
  ∃ χ : E2 → ℝ, ContDiff ℝ ∞ χ ∧ ∀ x, G.Phi x = Complex.exp ((χ x : ℂ) * Complex.I) * F.Phi x ∧
    G.a₁ x = F.a₁ x + pd e₁ χ x ∧ G.a₂ x = F.a₂ x + pd e₂ χ x

/-! ### Cited classical theorems

Each is stated precisely as a proposition and enters the QEG results as an explicit hypothesis;
nothing here is assumed as an axiom. -/

/-- **Jaffe–Taubes** (*Vortices and Monopoles*, 1980, Ch. III): a smooth finite-energy
configuration of the critical Abelian–Higgs model has integral flux `2πn` and vanishing boundary
current. -/
def JaffeTaubesFlux : Prop :=
  ∀ F : AHField, F.Smooth → F.FiniteEnergy → ∃ n : ℤ, F.FluxQuantized n

/-- **Taubes' vortex theorem** (Taubes, CMP 72 (1980); Jaffe–Taubes, Thm. III.1.1): for every
nonempty multiset `d` of points there is a smooth finite-energy solution of the Bogomolny equations
with divisor `d` and flux `2π|d|`, unique up to gauge. -/
def TaubesVortices : Prop :=
  ∀ d : Multiset E2, 0 < Multiset.card d →
    (∃ F : AHField, F.Smooth ∧ F.FiniteEnergy ∧ F.BogomolnyPlus ∧ F.HasDivisor d ∧
        F.flux = 2 * Real.pi * Multiset.card d) ∧
      ∀ F G : AHField, F.Smooth → F.FiniteEnergy → F.BogomolnyPlus → F.HasDivisor d →
        G.Smooth → G.FiniteEnergy → G.BogomolnyPlus → G.HasDivisor d → F.GaugeEquiv G

namespace AHField

/-- Sum of configurations and scalar multiple (variations). -/
def add (F H : AHField) : AHField :=
  ⟨fun x => F.y₁ x + H.y₁ x, fun x => F.y₂ x + H.y₂ x, fun x => F.a₁ x + H.a₁ x,
    fun x => F.a₂ x + H.a₂ x⟩

def smul (t : ℝ) (H : AHField) : AHField :=
  ⟨fun x => t * H.y₁ x, fun x => t * H.y₂ x, fun x => t * H.a₁ x, fun x => t * H.a₂ x⟩

/-- Compactly supported variations. -/
def CompactSupport (H : AHField) : Prop :=
  HasCompactSupport H.y₁ ∧ HasCompactSupport H.y₂ ∧ HasCompactSupport H.a₁ ∧
    HasCompactSupport H.a₂

/-- Critical point of the normalized energy at `λ = 1`: vanishing first variation along every
smooth compactly supported variation. -/
def IsCritical (F : AHField) : Prop :=
  ∀ H : AHField, H.Smooth → H.CompactSupport →
    HasDerivAt (fun t : ℝ => (F.add (H.smul t)).energy 1) 0 0

lemma add_smooth {F H : AHField} (hF : F.Smooth) (hH : H.Smooth) : (F.add H).Smooth :=
  ⟨hF.1.add hH.1, hF.2.1.add hH.2.1, hF.2.2.1.add hH.2.2.1, hF.2.2.2.add hH.2.2.2⟩

lemma smul_smooth {H : AHField} (hH : H.Smooth) (t : ℝ) : (H.smul t).Smooth :=
  ⟨contDiff_const.mul hH.1, contDiff_const.mul hH.2.1, contDiff_const.mul hH.2.2.1,
    contDiff_const.mul hH.2.2.2⟩

end AHField

/-- **Taubes' equivalence theorem** (Taubes, CMP 75 (1980); Jaffe–Taubes, Ch. III): at critical
coupling every smooth finite-energy critical point solves the Bogomolny equations of one sign. -/
def TaubesEquivalence : Prop :=
  ∀ F : AHField, F.Smooth → F.FiniteEnergy → F.IsCritical → F.BogomolnyPlus ∨ F.BogomolnyMinus

/-! ### Zero modes and Weinberg's index theorem -/

/-- A variation `(η₁, η₂, b₁, b₂)` of the fields, as a function with values in `ℝ⁴`. -/
abbrev Variation := E2 → (Fin 4 → ℝ)

/-- Linearized Bogomolny system at `F` together with the background gauge condition
`∂₁b₁ + ∂₂b₂ = y₁η₂ - y₂η₁` (orthogonality to the gauge orbit). -/
def AHField.LinBogomolny (F : AHField) (H : Variation) (x : E2) : Prop :=
  let η₁ := fun y => H y 0
  let η₂ := fun y => H y 1
  let b₁ := fun y => H y 2
  let b₂ := fun y => H y 3
  (pd e₁ η₁ x + b₁ x * F.y₂ x + F.a₁ x * η₂ x) - (pd e₂ η₂ x - b₂ x * F.y₁ x - F.a₂ x * η₁ x) = 0 ∧
  (pd e₁ η₂ x - b₁ x * F.y₁ x - F.a₁ x * η₁ x) + (pd e₂ η₁ x + b₂ x * F.y₂ x + F.a₂ x * η₂ x) = 0 ∧
  (pd e₁ b₂ x - pd e₂ b₁ x) + (F.y₁ x * η₁ x + F.y₂ x * η₂ x) = 0 ∧
  (pd e₁ b₁ x + pd e₂ b₂ x) - (F.y₁ x * η₂ x - F.y₂ x * η₁ x) = 0

lemma pd_apply_add {f g : E2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (w x : E2) :
    pd w (f + g) x = pd w f x + pd w g x := pd_add (hf x) (hg x)

lemma pd_apply_smul {f : E2 → ℝ} (hf : Differentiable ℝ f) (k : ℝ) (w x : E2) :
    pd w (k • f) x = k * pd w f x := by
  have h : HasFDerivAt (fun y => k * f y) (k • fderiv ℝ f x) x := (hf x).hasFDerivAt.const_mul k
  unfold pd; rw [show k • f = fun y => k * f y from rfl, h.fderiv]; simp

lemma differentiable_component {H : Variation} (s : ContDiff ℝ ∞ H) (i : Fin 4) :
    Differentiable ℝ (fun y => H y i) := by
  have : ContDiff ℝ ∞ (fun y => H y i) := contDiff_pi.mp s i
  exact this.differentiable (by simp)

/-- Smooth zero modes with square-integrable components of the linearized Bogomolny system: a real vector space. -/
def AHField.zeroModes (F : AHField) : Submodule ℝ Variation where
  carrier := {H | ContDiff ℝ ∞ H ∧ (∀ i, MemLp (fun x => H x i) 2) ∧ ∀ x, F.LinBogomolny H x}
  add_mem' := by
    rintro H₁ H₂ ⟨s1, l1, h1⟩ ⟨s2, l2, h2⟩
    refine ⟨s1.add s2, fun i => (l1 i).add (l2 i), fun x => ?_⟩
    have d1 : ∀ i, Differentiable ℝ (fun y => H₁ y i) := fun i =>
      differentiable_component s1 i
    have d2 : ∀ i, Differentiable ℝ (fun y => H₂ y i) := fun i =>
      differentiable_component s2 i
    have e : ∀ i w, pd w (fun y => (H₁ + H₂) y i) x = pd w (fun y => H₁ y i) x + pd w (fun y => H₂ y i) x :=
      fun i w => pd_add (d1 i x) (d2 i x)
    obtain ⟨a1, b1, c1, f1⟩ := h1 x
    obtain ⟨a2, b2, c2, f2⟩ := h2 x
    simp only [AHField.LinBogomolny, e] at *
    simp only [Pi.add_apply]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  zero_mem' := by
    refine ⟨contDiff_const, fun i => MemLp.zero, fun x => ?_⟩
    have : ∀ w, pd w (fun _ : E2 => (0 : ℝ)) x = 0 := fun w => by simp [pd]
    simp [AHField.LinBogomolny, this]
  smul_mem' := by
    rintro k H ⟨s, l, h⟩
    refine ⟨contDiff_const.smul s, fun i => (l i).const_smul k, fun x => ?_⟩
    have d : ∀ i, Differentiable ℝ (fun y => H y i) := fun i =>
      differentiable_component s i
    have e : ∀ i w, pd w (fun y => (k • H) y i) x = k * pd w (fun y => H y i) x := by
      intro i w
      have hk : HasFDerivAt (fun y => k * H y i) (k • fderiv ℝ (fun y => H y i) x) x :=
        (d i x).hasFDerivAt.const_mul k
      unfold pd; rw [show (fun y => (k • H) y i) = fun y => k * H y i from rfl, hk.fderiv]; simp
    obtain ⟨a1, b1, c1, f1⟩ := h x
    simp only [AHField.LinBogomolny, e] at *
    simp only [Pi.smul_apply, smul_eq_mul]
    refine ⟨by linear_combination k * a1, by linear_combination k * b1,
      by linear_combination k * c1, by linear_combination k * f1⟩

/-- **Weinberg's index theorem** (E. Weinberg, Phys. Rev. D 19 (1979) 3008): at a vortex of the
critical model with divisor `d` the zero modes of the gauge-fixed linearized Bogomolny system form
a real space of dimension `2|d|`. -/
def WeinbergIndex : Prop :=
  ∀ (d : Multiset E2) (F : AHField), F.Smooth → F.FiniteEnergy → F.BogomolnyPlus →
    F.HasDivisor d → Module.finrank ℝ F.zeroModes = 2 * Multiset.card d

/-! ### Second variation at a Bogomolny solution -/

lemma integral_pd_eq_zero {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (w : E2) :
    ∫ x, pd w g x = 0 := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hpc : Continuous (pd w g) := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpcs : HasCompactSupport (pd w g) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E2 →L[ℝ] ℝ => L w) (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E2 => (1 : ℝ)) (g := g) (v := w)
    (by simpa using (integrable_zero E2 ℝ volume))
    (by have := hpc.integrable_of_hasCompactSupport (μ := volume) hpcs; simp only [one_mul]; exact this)
    (by have := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc; simp only [one_mul]; exact this)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd x)
  simpa [pd] using h

lemma pd_eq_zero_of_not_mem {f : E2 → ℝ} {x : E2} (hx : x ∉ tsupport f) (w : E2) : pd w f x = 0 := by
  have : x ∉ Function.support (fderiv ℝ f) := fun h => hx (support_fderiv_subset ℝ h)
  simp only [Function.mem_support, not_not] at this
  simp [pd, this]

lemma pd_add_smul {f g : E2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (t : ℝ)
    (w x : E2) : pd w (fun y => f y + t * g y) x = pd w f x + t * pd w g x := by
  have h : HasFDerivAt (fun y => f y + t * g y) (fderiv ℝ f x + t • fderiv ℝ g x) x :=
    (hf x).hasFDerivAt.add ((hg x).hasFDerivAt.const_mul t)
  unfold pd; rw [h.fderiv]; simp

namespace AHField

/-- The linearized Bogomolny map at `F` applied to `H` (three components). -/
noncomputable def L1 (F H : AHField) (x : E2) : ℝ :=
  (pd e₁ H.y₁ x + H.a₁ x * F.y₂ x + F.a₁ x * H.y₂ x) - (pd e₂ H.y₂ x - H.a₂ x * F.y₁ x - F.a₂ x * H.y₁ x)
noncomputable def L2 (F H : AHField) (x : E2) : ℝ :=
  (pd e₁ H.y₂ x - H.a₁ x * F.y₁ x - F.a₁ x * H.y₁ x) + (pd e₂ H.y₁ x + H.a₂ x * F.y₂ x + F.a₂ x * H.y₂ x)
noncomputable def L3 (F H : AHField) (x : E2) : ℝ :=
  (pd e₁ H.a₂ x - pd e₂ H.a₁ x) + (F.y₁ x * H.y₁ x + F.y₂ x * H.y₂ x)
/-- Quadratic remainders. -/
def Q1 (H : AHField) (x : E2) : ℝ := H.a₁ x * H.y₂ x + H.a₂ x * H.y₁ x
def Q2 (H : AHField) (x : E2) : ℝ := -(H.a₁ x * H.y₁ x) + H.a₂ x * H.y₂ x
noncomputable def Q3 (H : AHField) (x : E2) : ℝ := (H.y₁ x ^ 2 + H.y₂ x ^ 2) / 2

section Var
variable {F H : AHField} (hF : F.Regular) (hH : H.Regular) (t : ℝ) (x : E2)
include hF hH

lemma var_parts :
    (F.add (H.smul t)).D1r x = F.D1r x + t * (pd e₁ H.y₁ x + H.a₁ x * F.y₂ x + F.a₁ x * H.y₂ x)
        + t ^ 2 * (H.a₁ x * H.y₂ x) ∧
    (F.add (H.smul t)).D1i x = F.D1i x + t * (pd e₁ H.y₂ x - H.a₁ x * F.y₁ x - F.a₁ x * H.y₁ x)
        - t ^ 2 * (H.a₁ x * H.y₁ x) ∧
    (F.add (H.smul t)).D2r x = F.D2r x + t * (pd e₂ H.y₁ x + H.a₂ x * F.y₂ x + F.a₂ x * H.y₂ x)
        + t ^ 2 * (H.a₂ x * H.y₂ x) ∧
    (F.add (H.smul t)).D2i x = F.D2i x + t * (pd e₂ H.y₂ x - H.a₂ x * F.y₁ x - F.a₂ x * H.y₁ x)
        - t ^ 2 * (H.a₂ x * H.y₁ x) ∧
    (F.add (H.smul t)).B x = F.B x + t * (pd e₁ H.a₂ x - pd e₂ H.a₁ x) ∧
    (F.add (H.smul t)).q x = F.q x + t * (2 * (F.y₁ x * H.y₁ x + F.y₂ x * H.y₂ x))
        + t ^ 2 * (H.y₁ x ^ 2 + H.y₂ x ^ 2) := by
  obtain ⟨f1, f2, f3, f4⟩ := hF
  obtain ⟨g1, g2, g3, g4⟩ := hH
  have D := fun (f g : E2 → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (w : E2) =>
    pd_add_smul (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) t w x
  simp only [D1r, D1i, D2r, D2i, B, q, add, smul, D _ _ f1 g1, D _ _ f2 g2, D _ _ f3 g3,
    D _ _ f4 g4]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

lemma var_squares (hB : F.BogomolnyPlus) :
    ((F.add (H.smul t)).D1r x - (F.add (H.smul t)).D2i x) = t * L1 F H x + t ^ 2 * Q1 H x ∧
    ((F.add (H.smul t)).D1i x + (F.add (H.smul t)).D2r x) = t * L2 F H x + t ^ 2 * Q2 H x ∧
    ((F.add (H.smul t)).B x - (1 - (F.add (H.smul t)).q x) / 2) =
      t * L3 F H x + t ^ 2 * Q3 H x := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := var_parts hF hH t x
  obtain ⟨b1, b2, b3⟩ := hB x
  rw [e1, e2, e3, e4, e5, e6]
  simp only [L1, L2, L3, Q1, Q2, Q3]
  refine ⟨by linear_combination b1, by linear_combination b2, by linear_combination b3⟩

end Var

/-- **Second variation at a Bogomolny solution** (Paper IV, Thm. `bpsspectrum`(ii)): along a
smooth compactly supported variation `H`, the energy is the quartic
`T(F + tH) = T(F) + t²/2 ‖LH‖² + t³ ⟨LH, QH⟩ + t⁴/2 ‖QH‖²`, with `L` the linearized Bogomolny map;
hence the Hessian is the square `L*L ≥ 0`, vanishing exactly on `ker L`. -/
theorem second_variation {F H : AHField} (hF : F.Smooth) (hE : F.FiniteEnergy)
    (hB : F.BogomolnyPlus) (hH : H.Smooth) (hc : H.CompactSupport) (t : ℝ) :
    (F.add (H.smul t)).FiniteEnergy ∧
    (F.add (H.smul t)).energy 1 = F.energy 1
      + t ^ 2 / 2 * (∫ x, (L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2))
      + t ^ 3 * (∫ x, (L1 F H x * Q1 H x + L2 F H x * Q2 H x + L3 F H x * Q3 H x))
      + t ^ 4 / 2 * (∫ x, (Q1 H x ^ 2 + Q2 H x ^ 2 + Q3 H x ^ 2)) := by
  have hFr := hF.regular
  have hHr := hH.regular
  set Fp := F.add (H.smul t) with hFp
  have hFpr : Fp.Regular := (add_smooth hF (smul_smooth hH t)).regular
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨f1, f2, f3, f4⟩ := hFr
  obtain ⟨g1, g2, g3, g4⟩ := hHr
  -- the compact set carrying the variation
  set K := tsupport H.y₁ ∪ tsupport H.y₂ ∪ tsupport H.a₁ ∪ tsupport H.a₂ with hKdef
  have hK : IsCompact K := ((c1.isCompact.union c2.isCompact).union c3.isCompact).union c4.isCompact
  have van : ∀ x ∉ K, H.y₁ x = 0 ∧ H.y₂ x = 0 ∧ H.a₁ x = 0 ∧ H.a₂ x = 0 ∧
      (∀ w, pd w H.y₁ x = 0) ∧ (∀ w, pd w H.y₂ x = 0) ∧ (∀ w, pd w H.a₁ x = 0) ∧
      (∀ w, pd w H.a₂ x = 0) := by
    intro x hx
    simp only [hKdef, Set.mem_union, not_or] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
    exact ⟨image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
      image_eq_zero_of_notMem_tsupport h3, image_eq_zero_of_notMem_tsupport h4,
      fun w => pd_eq_zero_of_not_mem h1 w, fun w => pd_eq_zero_of_not_mem h2 w,
      fun w => pd_eq_zero_of_not_mem h3 w, fun w => pd_eq_zero_of_not_mem h4 w⟩
  have parts := fun x => var_parts ⟨f1, f2, f3, f4⟩ ⟨g1, g2, g3, g4⟩ t x
  have sq := fun x => var_squares ⟨f1, f2, f3, f4⟩ ⟨g1, g2, g3, g4⟩ t x hB
  -- continuity of the pieces
  have cpd := fun {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (w : E2) => continuous_pd hf w
  have cL1 : Continuous (L1 F H) := by
    unfold L1
    exact ((cpd g1 e₁).add (g3.continuous.mul f2.continuous) |>.add
      (f3.continuous.mul g2.continuous)).sub (((cpd g2 e₂).sub (g4.continuous.mul f1.continuous)).sub
      (f4.continuous.mul g1.continuous))
  have cL2 : Continuous (L2 F H) := by
    unfold L2
    exact (((cpd g2 e₁).sub (g3.continuous.mul f1.continuous)).sub
      (f3.continuous.mul g1.continuous)).add (((cpd g1 e₂).add (g4.continuous.mul f2.continuous)).add
      (f4.continuous.mul g2.continuous))
  have cL3 : Continuous (L3 F H) := by
    unfold L3
    exact ((cpd g4 e₁).sub (cpd g3 e₂)).add ((f1.continuous.mul g1.continuous).add
      (f2.continuous.mul g2.continuous))
  have cQ1 : Continuous (Q1 H) := by unfold Q1; fun_prop
  have cQ2 : Continuous (Q2 H) := by unfold Q2; fun_prop
  have cQ3 : Continuous (Q3 H) := by unfold Q3; fun_prop
  have vL : ∀ x ∉ K, L1 F H x = 0 ∧ L2 F H x = 0 ∧ L3 F H x = 0 ∧ Q1 H x = 0 ∧ Q2 H x = 0 ∧
      Q3 H x = 0 := by
    intro x hx
    obtain ⟨a, b, c, d, pa, pb, pc, pd'⟩ := van x hx
    simp only [L1, L2, L3, Q1, Q2, Q3, a, b, c, d, pa, pb, pc, pd']
    norm_num
  have intA : Integrable (fun x => L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2) :=
    (by fun_prop : Continuous fun x => L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => by
        obtain ⟨a, b, c, -, -, -⟩ := vL x hx; simp [a, b, c])
  have intM : Integrable (fun x => L1 F H x * Q1 H x + L2 F H x * Q2 H x + L3 F H x * Q3 H x) :=
    (by fun_prop : Continuous fun x => L1 F H x * Q1 H x + L2 F H x * Q2 H x + L3 F H x * Q3 H x)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => by
        obtain ⟨a, b, c, -, -, -⟩ := vL x hx; simp [a, b, c])
  have intC : Integrable (fun x => Q1 H x ^ 2 + Q2 H x ^ 2 + Q3 H x ^ 2) :=
    (by fun_prop : Continuous fun x => Q1 H x ^ 2 + Q2 H x ^ 2 + Q3 H x ^ 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => by
        obtain ⟨-, -, -, a, b, c⟩ := vL x hx; simp [a, b, c])
  -- the currents differ by compactly supported C¹ functions
  have cd1 := fun {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (w : E2) =>
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_const (c := w)) :
      ContDiff ℝ 1 (pd w f))
  have hFpr' := hFpr
  obtain ⟨p1, p2, p3, p4⟩ := hFpr'
  have cJ : ∀ G : AHField, ContDiff ℝ 2 G.y₁ → ContDiff ℝ 2 G.y₂ → ContDiff ℝ 2 G.a₁ →
      ContDiff ℝ 2 G.a₂ → ContDiff ℝ 1 G.J1 ∧ ContDiff ℝ 1 G.J2 := by
    intro G h1 h2 h3 h4
    have l1 := h1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have l2 := h2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have l3 := h3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have l4 := h4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    constructor
    · exact (l1.mul ((cd1 h2 e₁).sub (l3.mul l1))).sub (l2.mul ((cd1 h1 e₁).add (l3.mul l2)))
    · exact (l1.mul ((cd1 h2 e₂).sub (l4.mul l1))).sub (l2.mul ((cd1 h1 e₂).add (l4.mul l2)))
  obtain ⟨jF1, jF2⟩ := cJ F f1 f2 f3 f4
  obtain ⟨jP1, jP2⟩ := cJ Fp p1 p2 p3 p4
  have Jeq : ∀ x ∉ K, Fp.J1 x = F.J1 x ∧ Fp.J2 x = F.J2 x := by
    intro x hx
    obtain ⟨a, b, c, d, pa, pb, pc, pd'⟩ := van x hx
    obtain ⟨e1, e2, e3, e4, -, -⟩ := parts x
    rw [← hFp] at e1 e2 e3 e4
    simp only [pa, pb, pc, pd', a, b, c, d, mul_zero, zero_mul, add_zero, sub_zero] at e1 e2 e3 e4
    have y1 : Fp.y₁ x = F.y₁ x := by
      show F.y₁ x + t * H.y₁ x = F.y₁ x; rw [a]; ring
    have y2 : Fp.y₂ x = F.y₂ x := by
      show F.y₂ x + t * H.y₂ x = F.y₂ x; rw [b]; ring
    simp only [J1, J2, e1, e2, e3, e4, y1, y2]; exact ⟨trivial, trivial⟩
  have dJ1 : ContDiff ℝ 1 (fun x => Fp.J1 x - F.J1 x) := jP1.sub jF1
  have dJ2 : ContDiff ℝ 1 (fun x => Fp.J2 x - F.J2 x) := jP2.sub jF2
  have sJ1 : HasCompactSupport (fun x => Fp.J1 x - F.J1 x) :=
    HasCompactSupport.intro hK fun x hx => by rw [(Jeq x hx).1, sub_self]
  have sJ2 : HasCompactSupport (fun x => Fp.J2 x - F.J2 x) :=
    HasCompactSupport.intro hK fun x hx => by rw [(Jeq x hx).2, sub_self]
  have curl_eq : ∀ x, Fp.curlJ x = F.curlJ x + (pd e₁ (fun y => Fp.J2 y - F.J2 y) x
      - pd e₂ (fun y => Fp.J1 y - F.J1 y) x) := by
    intro x
    have d1 := jP1.differentiable (by norm_num); have d2 := jP2.differentiable (by norm_num)
    have d3 := jF1.differentiable (by norm_num); have d4 := jF2.differentiable (by norm_num)
    simp only [curlJ, pd_sub (d2 x) (d4 x), pd_sub (d1 x) (d3 x)]; ring
  -- the pointwise decomposition of the density
  have dens : ∀ x, Fp.density 1 x = F.density 1 x
      + (t ^ 2 * (L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2)
        + 2 * t ^ 3 * (L1 F H x * Q1 H x + L2 F H x * Q2 H x + L3 F H x * Q3 H x)
        + t ^ 4 * (Q1 H x ^ 2 + Q2 H x ^ 2 + Q3 H x ^ 2))
      + t * (pd e₁ H.a₂ x - pd e₂ H.a₁ x)
      + (pd e₁ (fun y => Fp.J2 y - F.J2 y) x - pd e₂ (fun y => Fp.J1 y - F.J1 y) x) := by
    intro x
    rw [Fp.bogomolny_identity hFpr x, F.bogomolny_identity ⟨f1, f2, f3, f4⟩ x, curl_eq x]
    obtain ⟨s1, s2, s3⟩ := sq x
    obtain ⟨b1, b2, b3⟩ := hB x
    obtain ⟨-, -, -, -, e5, -⟩ := parts x
    rw [← hFp] at s1 s2 s3 e5
    rw [s1, s2, s3, e5, b1, b2, show F.B x - (1 - F.q x) / 2 = 0 by linarith]
    ring
  have i1 : Integrable (fun x => pd e₁ H.a₂ x - pd e₂ H.a₁ x) := by
    have h1 : Integrable (pd e₁ H.a₂) := (continuous_pd g4 e₁).integrable_of_hasCompactSupport
      ((c4.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E2 →L[ℝ] ℝ => L e₁) (by simp))
    have h2 : Integrable (pd e₂ H.a₁) := (continuous_pd g3 e₂).integrable_of_hasCompactSupport
      ((c3.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E2 →L[ℝ] ℝ => L e₂) (by simp))
    exact h1.sub h2
  have pdint : ∀ {g : E2 → ℝ}, ContDiff ℝ 1 g → HasCompactSupport g → ∀ w,
      Integrable (pd w g) := by
    intro g hg hgc w
    exact ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hgc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E2 →L[ℝ] ℝ => L w) (by simp))
  have i2 : Integrable (fun x => pd e₁ (fun y => Fp.J2 y - F.J2 y) x
      - pd e₂ (fun y => Fp.J1 y - F.J1 y) x) :=
    (pdint dJ2 sJ2 e₁).sub (pdint dJ1 sJ1 e₂)
  set S : E2 → ℝ := fun x => t ^ 2 * (L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2)
        + 2 * t ^ 3 * (L1 F H x * Q1 H x + L2 F H x * Q2 H x + L3 F H x * Q3 H x)
        + t ^ 4 * (Q1 H x ^ 2 + Q2 H x ^ 2 + Q3 H x ^ 2) with hS
  set T1 : E2 → ℝ := fun x => t * (pd e₁ H.a₂ x - pd e₂ H.a₁ x) with hT1
  set T2 : E2 → ℝ := fun x => pd e₁ (fun y => Fp.J2 y - F.J2 y) x
      - pd e₂ (fun y => Fp.J1 y - F.J1 y) x with hT2
  have iS : Integrable S :=
    ((intA.const_mul _).add (intM.const_mul _)).add (intC.const_mul _)
  have iT1 : Integrable T1 := i1.const_mul t
  have iT2 : Integrable T2 := i2
  have hEfun : Fp.density 1 = fun x => F.density 1 x + S x + T1 x + T2 x := funext dens
  have iDS : Integrable (fun x => F.density 1 x + S x) := hE.add iS
  have iDST : Integrable (fun x => F.density 1 x + S x + T1 x) := iDS.add iT1
  have z1 : ∫ x, T1 x = 0 := by
    rw [hT1, integral_const_mul, integral_sub (pdint (g4.of_le (by norm_num)) c4 e₁)
      (pdint (g3.of_le (by norm_num)) c3 e₂), integral_pd_eq_zero (g4.of_le (by norm_num)) c4,
      integral_pd_eq_zero (g3.of_le (by norm_num)) c3, sub_self, mul_zero]
  have z2 : ∫ x, T2 x = 0 := by
    rw [hT2, integral_sub (pdint dJ2 sJ2 e₁) (pdint dJ1 sJ1 e₂), integral_pd_eq_zero dJ2 sJ2,
      integral_pd_eq_zero dJ1 sJ1, sub_self]
  have zS : ∫ x, S x = t ^ 2 * (∫ x, (L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2))
      + 2 * t ^ 3 * (∫ x, (L1 F H x * Q1 H x + L2 F H x * Q2 H x + L3 F H x * Q3 H x))
      + t ^ 4 * ∫ x, (Q1 H x ^ 2 + Q2 H x ^ 2 + Q3 H x ^ 2) := by
    have hA' : Integrable (fun x => t ^ 2 * (L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2)) :=
      intA.const_mul _
    have hM' : Integrable (fun x => 2 * t ^ 3 *
        (L1 F H x * Q1 H x + L2 F H x * Q2 H x + L3 F H x * Q3 H x)) := intM.const_mul _
    have hC' : Integrable (fun x => t ^ 4 * (Q1 H x ^ 2 + Q2 H x ^ 2 + Q3 H x ^ 2)) :=
      intC.const_mul _
    have hAM : Integrable (fun x => t ^ 2 * (L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2) +
        2 * t ^ 3 * (L1 F H x * Q1 H x + L2 F H x * Q2 H x + L3 F H x * Q3 H x)) := hA'.add hM'
    simp only [hS]
    rw [integral_add hAM hC', integral_add hA' hM', integral_const_mul,
      integral_const_mul, integral_const_mul]
  refine ⟨?_, ?_⟩
  · rw [FiniteEnergy, hEfun]
    exact iDST.add iT2
  · unfold energy
    rw [hEfun, integral_add iDST iT2, integral_add iDS iT1, integral_add hE iS, z1, z2, zS]
    ring

end AHField


namespace AHField

/-- The Hessian form `‖LH‖²` is nonnegative and vanishes exactly on the kernel of the linearized
Bogomolny map. -/
theorem hessian_form {F H : AHField} (hF : F.Regular) (hH : H.Regular)
    (hi : Integrable (fun x => L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2)) :
    0 ≤ ∫ x, (L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2) ∧
      (∫ x, (L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2) = 0 ↔
        ∀ x, L1 F H x = 0 ∧ L2 F H x = 0 ∧ L3 F H x = 0) := by
  obtain ⟨f1, f2, f3, f4⟩ := hF
  obtain ⟨g1, g2, g3, g4⟩ := hH
  have cpd := fun {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (w : E2) => continuous_pd hf w
  have cL1 : Continuous (L1 F H) := by
    unfold L1
    exact ((cpd g1 e₁).add (g3.continuous.mul f2.continuous) |>.add
      (f3.continuous.mul g2.continuous)).sub (((cpd g2 e₂).sub (g4.continuous.mul f1.continuous)).sub
      (f4.continuous.mul g1.continuous))
  have cL2 : Continuous (L2 F H) := by
    unfold L2
    exact (((cpd g2 e₁).sub (g3.continuous.mul f1.continuous)).sub
      (f3.continuous.mul g1.continuous)).add (((cpd g1 e₂).add (g4.continuous.mul f2.continuous)).add
      (f4.continuous.mul g2.continuous))
  have cL3 : Continuous (L3 F H) := by
    unfold L3
    exact ((cpd g4 e₁).sub (cpd g3 e₂)).add ((f1.continuous.mul g1.continuous).add
      (f2.continuous.mul g2.continuous))
  have hnn : ∀ x, 0 ≤ L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2 := fun x => by positivity
  refine ⟨integral_nonneg hnn, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hae := (integral_eq_zero_iff_of_nonneg hnn hi).mp h
    have hc : Continuous (fun x => L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2) := by fun_prop
    have := (Continuous.ae_eq_iff_eq volume hc continuous_const).mp hae
    intro x
    have hx : L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2 = 0 := congrFun this x
    have a1 := sq_nonneg (L1 F H x); have a2 := sq_nonneg (L2 F H x)
    have a3 := sq_nonneg (L3 F H x)
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · have : (fun x => L1 F H x ^ 2 + L2 F H x ^ 2 + L3 F H x ^ 2) = fun _ => 0 := by
      funext x; obtain ⟨a, b, c⟩ := h x; simp [a, b, c]
    rw [this]; simp

/-- Intertwining of the two orderings of a factorized operator (Paper IV, Thm. `bpsspectrum`(ii)):
for `ω ≠ 0`, `D` maps `ker(D*D - ω²)` onto `ker(DD* - ω²)`, with inverse `ω⁻² D*`. -/
theorem intertwining {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (D : V →ₗ[ℝ] W) (Ds : W →ₗ[ℝ] V) {om : ℝ} (hom : om ≠ 0) {u : V}
    (hu : Ds (D u) = om ^ 2 • u) :
    D (Ds (D u)) = om ^ 2 • D u ∧ (om ^ 2)⁻¹ • Ds (D u) = u ∧ (u ≠ 0 → D u ≠ 0) := by
  refine ⟨by rw [hu, map_smul], by rw [hu, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hom), one_smul],
    fun hu0 hD => hu0 ?_⟩
  have : om ^ 2 • u = 0 := by rw [← hu, hD, map_zero]
  exact (smul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hom)

end AHField


namespace AHField

/-- **Flux is constant along a path** `F + sH` of smooth finite-energy configurations (Paper IV,
Cor. `radialclasses`), applying the cited flux quantization: the flux is affine in `s` and lies
in `2πℤ`, hence it is constant. -/
theorem flux_constant (hJT : JaffeTaubesFlux) {F H : AHField}
    (hP : ∀ s : ℝ, (F.add (H.smul s)).Smooth ∧ (F.add (H.smul s)).FiniteEnergy) (s : ℝ) :
    (F.add (H.smul s)).flux = (F.add (H.smul 0)).flux := by
  have hfl : ∀ s, ∃ n : ℤ, (F.add (H.smul s)).flux = 2 * Real.pi * n ∧
      Integrable (F.add (H.smul s)).B := by
    intro s
    obtain ⟨n, hB, -, -, h⟩ := hJT _ (hP s).1 (hP s).2
    exact ⟨n, h, hB⟩
  -- the magnetic field is affine in `s`
  have hr0 := (hP 0).1.regular
  have hr1 := (hP 1).1.regular
  have Baff : ∀ s x, (F.add (H.smul s)).B x =
      (F.add (H.smul 0)).B x + s * ((F.add (H.smul 1)).B x - (F.add (H.smul 0)).B x) := by
    intro s x
    have d := fun (s' : ℝ) => (hP s').1.regular
    have dF : Differentiable ℝ F.a₁ ∧ Differentiable ℝ F.a₂ ∧ Differentiable ℝ H.a₁ ∧
        Differentiable ℝ H.a₂ := by
      obtain ⟨-, -, a0, b0⟩ := hr0
      obtain ⟨-, -, a1, b1⟩ := hr1
      have ea : ∀ s', (F.add (H.smul s')).a₁ = fun y => F.a₁ y + s' * H.a₁ y := fun _ => rfl
      have eb : ∀ s', (F.add (H.smul s')).a₂ = fun y => F.a₂ y + s' * H.a₂ y := fun _ => rfl
      rw [ea] at a0 a1; rw [eb] at b0 b1
      have da0 := a0.differentiable (by norm_num); have da1 := a1.differentiable (by norm_num)
      have db0 := b0.differentiable (by norm_num); have db1 := b1.differentiable (by norm_num)
      simp only [zero_mul, add_zero, one_mul] at da0 db0 da1 db1
      refine ⟨da0, db0, ?_, ?_⟩
      · have h := da1.sub da0
        have e : ((fun y => F.a₁ y + H.a₁ y) - fun y => F.a₁ y) = H.a₁ := by
          funext y; simp
        rwa [e] at h
      · have h := db1.sub db0
        have e : ((fun y => F.a₂ y + H.a₂ y) - fun y => F.a₂ y) = H.a₂ := by
          funext y; simp
        rwa [e] at h
    obtain ⟨fa, fb, ha, hb⟩ := dF
    simp only [B, add, smul, pd_add_smul fa ha, pd_add_smul fb hb]; ring
  obtain ⟨n0, h0, i0⟩ := hfl 0
  obtain ⟨n1, h1, i1⟩ := hfl 1
  have flaff : ∀ s, (F.add (H.smul s)).flux =
      (F.add (H.smul 0)).flux + s * ((F.add (H.smul 1)).flux - (F.add (H.smul 0)).flux) := by
    intro s
    unfold flux
    simp_rw [Baff s]
    have hi : Integrable (fun x => s * ((F.add (H.smul 1)).B x - (F.add (H.smul 0)).B x)) :=
      (i1.sub i0).const_mul s
    rw [integral_add i0 hi, integral_const_mul, integral_sub i1 i0]
  -- integrality forces the slope to vanish
  set k := n1 - n0 with hk
  have hslope : (F.add (H.smul 1)).flux - (F.add (H.smul 0)).flux = 2 * Real.pi * k := by
    rw [h0, h1, hk]; push_cast; ring
  have hk0 : k = 0 := by
    by_contra hne
    obtain ⟨m, hm, -⟩ := hfl (1 / (2 * k))
    rw [flaff, hslope, h0] at hm
    have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hne
    have : 2 * Real.pi * n0 + Real.pi = 2 * Real.pi * m := by
      rw [← hm]; field_simp
    have hpi := Real.pi_pos
    have h2 : (2 * (n0 : ℝ) + 1) = 2 * m := by
      have := mul_right_cancel₀ hpi.ne' (show (2 * (n0 : ℝ) + 1) * Real.pi = 2 * m * Real.pi by
        linarith)
      exact this
    have h3 : (2 * n0 + 1 : ℤ) = 2 * m := by exact_mod_cast h2
    omega
  rw [flaff s, hslope, hk0]; simp

end AHField


namespace AHField

/-! ### Translation zero modes -/

/-- The covariant translation modes `(D_wΦ, ι_w F)` for `w = e₁, e₂`. -/
noncomputable def transMode1 (F : AHField) : Variation := fun x => ![F.D1r x, F.D1i x, 0, F.B x]
noncomputable def transMode2 (F : AHField) : Variation := fun x => ![F.D2r x, F.D2i x, -F.B x, 0]

/-- The Bogomolny defects. -/
noncomputable def Ebog1 (F : AHField) (x : E2) : ℝ := F.D1r x - F.D2i x
noncomputable def Ebog2 (F : AHField) (x : E2) : ℝ := F.D1i x + F.D2r x
noncomputable def Ebog3 (F : AHField) (x : E2) : ℝ := F.B x - (1 - F.q x) / 2

lemma pd_div_const {w : E2} {f : E2 → ℝ} {x : E2} (hf : DifferentiableAt ℝ f x) (k : ℝ) :
    pd w (fun y => f y / k) x = pd w f x / k := by
  have h : HasFDerivAt (fun y => f y / k) (k⁻¹ • fderiv ℝ f x) x := by
    simpa [div_eq_mul_inv, mul_comm] using hf.hasFDerivAt.const_mul k⁻¹
  unfold pd; rw [h.fderiv]; simp [div_eq_mul_inv, mul_comm]

lemma pd_const' (w : E2) (c : ℝ) (x : E2) : pd w (fun _ => c) x = 0 := by simp [pd]

lemma pd_sq {w : E2} {f : E2 → ℝ} {x : E2} (hf : DifferentiableAt ℝ f x) :
    pd w (fun y => f y ^ 2) x = 2 * f x * pd w f x := by
  have h : HasFDerivAt (fun y => f y ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
    simpa using hf.hasFDerivAt.pow 2
  unfold pd; rw [h.fderiv]; simp

lemma pd_zero_fun {f : E2 → ℝ} (h : ∀ x, f x = 0) (w x : E2) : pd w f x = 0 := by
  have : f = fun _ => 0 := funext h
  subst this; simp [pd]

/-- **Translation modes are zero modes** of the gauge-fixed linearized Bogomolny system: each
equation is a derivative of a Bogomolny defect (identities with commuting mixed partials). -/
theorem transModes_linBogomolny {F : AHField} (hF : F.Smooth) (hB : F.BogomolnyPlus) (x : E2) :
    F.LinBogomolny F.transMode1 x ∧ F.LinBogomolny F.transMode2 x := by
  have hr := hF.regular
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have z1 : ∀ y, F.Ebog1 y = 0 := fun y => (hB y).1
  have z2 : ∀ y, F.Ebog2 y = 0 := fun y => (hB y).2.1
  have z3 : ∀ y, F.Ebog3 y = 0 := fun y => by unfold Ebog3; linarith [(hB y).2.2]
  have d1 := h1.differentiable (by norm_num); have d2 := h2.differentiable (by norm_num)
  have d3 := h3.differentiable (by norm_num); have d4 := h4.differentiable (by norm_num)
  have p11 := differentiable_pd h1 e₁; have p12 := differentiable_pd h1 e₂
  have p21 := differentiable_pd h2 e₁; have p22 := differentiable_pd h2 e₂
  have p31 := differentiable_pd h3 e₁; have p32 := differentiable_pd h3 e₂
  have p41 := differentiable_pd h4 e₁; have p42 := differentiable_pd h4 e₂
  have c1 := pd_comm h1 e₁ e₂ x; have c2 := pd_comm h2 e₁ e₂ x
  have c3 := pd_comm h3 e₁ e₂ x; have c4 := pd_comm h4 e₁ e₂ x
  have E1f : ∀ w, pd w (fun y => (pd e₁ F.y₁ y + F.a₁ y * F.y₂ y) -
      (pd e₂ F.y₂ y - F.a₂ y * F.y₁ y)) x = 0 := fun w => pd_zero_fun z1 w x
  have E2f : ∀ w, pd w (fun y => (pd e₁ F.y₂ y - F.a₁ y * F.y₁ y) +
      (pd e₂ F.y₁ y + F.a₂ y * F.y₂ y)) x = 0 := fun w => pd_zero_fun z2 w x
  have E3f : ∀ w, pd w (fun y => (pd e₁ F.a₂ y - pd e₂ F.a₁ y) -
      (1 - (F.y₁ y ^ 2 + F.y₂ y ^ 2)) / 2) x = 0 := fun w => pd_zero_fun z3 w x
  have g11 := E1f e₁; have g12 := E1f e₂
  have g21 := E2f e₁; have g22 := E2f e₂
  have g31 := E3f e₁; have g32 := E3f e₂
  simp (disch := fun_prop) only [pd_sub, pd_add, pd_mul, pd_neg, pd_div_const, pd_sq, pd_const']
    at g11 g12 g21 g22 g31 g32
  have e1 := z1 x; have e2 := z2 x
  simp only [Ebog1, Ebog2, D1r, D1i, D2r, D2i] at e1 e2
  simp only [LinBogomolny, transMode1, transMode2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [D1r, D1i, D2r, D2i, B]
  simp (disch := fun_prop) only [pd_sub, pd_add, pd_mul, pd_neg, pd_div_const, pd_sq, pd_const']
  rw [c1, c2, c3, c4] at *
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · linear_combination g11 + F.a₁ x * e2
  · linear_combination g21 - F.a₁ x * e1
  · linear_combination g31
  · linear_combination F.y₂ x * e1 - F.y₁ x * e2 + g32
  · linear_combination g12 + F.a₂ x * e2
  · linear_combination g22 - F.a₂ x * e1
  · linear_combination g32
  · linear_combination F.y₁ x * e1 + F.y₂ x * e2 - g31

end AHField


namespace AHField

lemma contDiff_pd_top {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (w : E2) : ContDiff ℝ ∞ (pd w f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma smooth_parts {F : AHField} (hF : F.Smooth) :
    ContDiff ℝ ∞ F.D1r ∧ ContDiff ℝ ∞ F.D1i ∧ ContDiff ℝ ∞ F.D2r ∧ ContDiff ℝ ∞ F.D2i ∧
      ContDiff ℝ ∞ F.B := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_pd_top h1 e₁).add (h3.mul h2)
  · exact (contDiff_pd_top h2 e₁).sub (h3.mul h1)
  · exact (contDiff_pd_top h1 e₂).add (h4.mul h2)
  · exact (contDiff_pd_top h2 e₂).sub (h4.mul h1)
  · exact (contDiff_pd_top h4 e₁).sub (contDiff_pd_top h3 e₂)

lemma memLp_of_sq_le {f g : E2 → ℝ} (hf : Continuous f) (hg : Integrable g)
    (hle : ∀ x, f x ^ 2 ≤ g x) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact hg.mono' (hf.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle x)

/-- The two translation modes lie in the space of zero modes. -/
theorem transModes_mem {F : AHField} (hF : F.Smooth) (hE : F.FiniteEnergy) (hB : F.BogomolnyPlus) :
    F.transMode1 ∈ F.zeroModes ∧ F.transMode2 ∈ F.zeroModes := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := smooth_parts hF
  have hr := hF.regular
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := F.continuous_parts hr
  have dle : ∀ x, F.D1r x ^ 2 ≤ F.density 1 x ∧ F.D1i x ^ 2 ≤ F.density 1 x ∧
      F.D2r x ^ 2 ≤ F.density 1 x ∧ F.D2i x ^ 2 ≤ F.density 1 x ∧ F.B x ^ 2 ≤ F.density 1 x := by
    intro x
    have := sq_nonneg (F.D1r x); have := sq_nonneg (F.D1i x); have := sq_nonneg (F.D2r x)
    have := sq_nonneg (F.D2i x); have := sq_nonneg (F.B x); have := sq_nonneg (1 - F.q x)
    unfold density; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  have l1 := memLp_of_sq_le c1 hE fun x => (dle x).1
  have l2 := memLp_of_sq_le c2 hE fun x => (dle x).2.1
  have l3 := memLp_of_sq_le c3 hE fun x => (dle x).2.2.1
  have l4 := memLp_of_sq_le c4 hE fun x => (dle x).2.2.2.1
  have l5 := memLp_of_sq_le c5 hE fun x => (dle x).2.2.2.2
  refine ⟨⟨?_, fun i => ?_, fun x => (transModes_linBogomolny hF hB x).1⟩,
    ⟨?_, fun i => ?_, fun x => (transModes_linBogomolny hF hB x).2⟩⟩
  · refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [transMode1]
    · exact s1
    · exact s2
    · exact contDiff_const
    · exact s5
  · fin_cases i <;> simp [transMode1]
    · exact l1
    · exact l2
    · exact l5
  · refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [transMode2]
    · exact s3
    · exact s4
    · exact s5.neg
    · exact contDiff_const
  · fin_cases i <;> simp [transMode2]
    · exact l3
    · exact l4
    · exact l5.neg

/-- **The kernel of the unit vortex is spanned by the two translations** (Paper IV, Thm.
`defectexistence`, `n = 1`), applying Weinberg's index theorem: the two covariant translation
modes are independent zero modes (the magnetic field of a vortex of nonzero flux is not
identically zero) and the zero-mode space has dimension two. -/
theorem transModes_span (hW : WeinbergIndex) {F : AHField} {p : E2} (hF : F.Smooth)
    (hE : F.FiniteEnergy) (hB : F.BogomolnyPlus) (hd : F.HasDivisor {p}) (hfl : F.flux ≠ 0) :
    Submodule.span ℝ (Set.range ![(⟨F.transMode1, (transModes_mem hF hE hB).1⟩ : F.zeroModes),
      ⟨F.transMode2, (transModes_mem hF hE hB).2⟩]) = ⊤ := by
  have hdim : Module.finrank ℝ F.zeroModes = 2 := by
    have := hW {p} F hF hE hB hd; simpa using this
  obtain ⟨x0, hx0⟩ : ∃ x0, F.B x0 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hfl
    simp [flux, h]
  have hli : LinearIndependent ℝ ![(⟨F.transMode1, (transModes_mem hF hE hB).1⟩ : F.zeroModes),
      ⟨F.transMode2, (transModes_mem hF hE hB).2⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := congrArg (fun m : F.zeroModes => (m : Variation) x0) hst
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply] at h
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [transMode1, transMode2] at h2 h3
    rcases h3 with h3 | h3
    · rcases h2 with h2 | h2
      · exact ⟨h3, h2⟩
      · exact absurd h2 hx0
    · exact absurd h3 hx0
  exact hli.span_eq_top_of_card_eq_finrank (by simp [hdim])

end AHField


/-- **Exponential approach to the vacuum** (Jaffe–Taubes, *Vortices and Monopoles*, Thm. III.8.1):
a smooth finite-energy solution of the Bogomolny equations approaches the vacuum with every rate
`1 - ε < 1`: `|1 - |Φ|²|`, `|B|` and `|DΦ|` are `O(e^{-(1-ε)|x|})`. -/
def JaffeTaubesDecay : Prop :=
  ∀ F : AHField, F.Smooth → F.FiniteEnergy → F.BogomolnyPlus → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, ∀ x : E2, |1 - F.q x| ≤ C * Real.exp (-(1 - ε) * ‖x‖) ∧
      |F.B x| ≤ C * Real.exp (-(1 - ε) * ‖x‖) ∧
      F.D1r x ^ 2 + F.D1i x ^ 2 + F.D2r x ^ 2 + F.D2i x ^ 2 ≤ (C * Real.exp (-(1 - ε) * ‖x‖)) ^ 2


/-- **Subunitarity of Bogomolny vortices** (cited: Jaffe–Taubes, *Vortices and Monopoles*,
Thm. III.8.1 and the maximum principle for `Δ log|Φ|² = |Φ|² - 1` off the zeros): a smooth
finite-energy Bogomolny solution with nonzero flux has `|Φ| < 1` everywhere. -/
def JaffeTaubesSubunit : Prop :=
  ∀ F : AHField, F.Smooth → F.FiniteEnergy → F.BogomolnyPlus → ∀ n : ℤ, n ≠ 0 →
    F.FluxQuantized n → ∀ x, F.q x < 1


/-- **Zeros of a vortex** (cited: Jaffe–Taubes, *Vortices and Monopoles*, Ch. III, Thm. III.1.1 and
Sect. III.6: a smooth finite-energy Bogomolny solution of flux `2πn` has exactly `n` zeros counted
with multiplicity): a smooth finite-energy Bogomolny solution with nonzero flux has a zero. -/
def JaffeTaubesZero : Prop :=
  ∀ F : AHField, F.Smooth → F.FiniteEnergy → F.BogomolnyPlus → F.flux ≠ 0 → ∃ x, F.q x = 0


/-- **Zeros of a vortex are finitely many** (cited: Jaffe–Taubes, *Vortices and Monopoles*, Ch. III,
Thm. III.1.1 and Sect. III.6: the zeros are isolated, with multiplicities summing to `n`). -/
def JaffeTaubesZerosFinite : Prop :=
  ∀ F : AHField, F.Smooth → F.FiniteEnergy → F.BogomolnyPlus → F.flux ≠ 0 → {x | F.q x = 0}.Finite

end QEG.Cited
