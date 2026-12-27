module

public import Mathlib

/-!
# Paper III, Supplementary Propositions S11.3 (constitutive polarity) and S11.1 (residual-symmetry Schur reduction)

* `legendre_dual`: for `K > 0`, `sup_u (⟨J,u⟩ − ½⟨u,Ku⟩) = ½⟨J,K⁻¹J⟩`, attained at `u = K⁻¹J`.
* `constitutive_polarity`: under `K ↦ gK`, `g > 0`, the storage scales by `g` and the dual source functional by
  `g⁻¹`; at amplitude level `g^{1/2}` and `g^{−1/2}`.
* `schur_compression_pos`: the scalar `D_λ = ⟨v, C v⟩` of a positive closure on a unit vector is positive (the
  commutant being scalar on an absolutely irreducible block is Schur's lemma over `ℝ`, cited; for the shear block
  `Sym²₀` it is `QEG.Std.commutant_sym_traceless`).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

theorem legendre_dual {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) (hK : K.PosDef) (J : n → ℝ) :
    IsGreatest (Set.range fun u : n → ℝ => J ⬝ᵥ u - 1 / 2 * (u ⬝ᵥ (K *ᵥ u))) (1 / 2 * (J ⬝ᵥ (K⁻¹ *ᵥ J))) := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).1 hK.isUnit
  set w := K⁻¹ *ᵥ J with hw
  have hKw : K *ᵥ w = J := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hs : Kᵀ = K := hK.1.isSymm
  have hsym : ∀ x y : n → ℝ, x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have key : ∀ u, J ⬝ᵥ u - 1 / 2 * (u ⬝ᵥ (K *ᵥ u)) = 1 / 2 * (J ⬝ᵥ w) - 1 / 2 * ((u - w) ⬝ᵥ (K *ᵥ (u - w))) := by
    intro u
    have e1 : (u - w) ⬝ᵥ (K *ᵥ (u - w)) = u ⬝ᵥ (K *ᵥ u) - 2 * (u ⬝ᵥ J) + w ⬝ᵥ J := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hKw, hsym w u, hKw]; ring
    rw [e1, dotProduct_comm u J, dotProduct_comm w J]; ring
  refine ⟨⟨w, ?_⟩, ?_⟩
  · show J ⬝ᵥ w - 1 / 2 * (w ⬝ᵥ (K *ᵥ w)) = 1 / 2 * (J ⬝ᵥ w)
    rw [hKw, dotProduct_comm w J]; ring
  · rintro _ ⟨u, rfl⟩
    show J ⬝ᵥ u - 1 / 2 * (u ⬝ᵥ (K *ᵥ u)) ≤ 1 / 2 * (J ⬝ᵥ w)
    rw [key]
    have := hK.posSemidef.dotProduct_mulVec_nonneg (u - w)
    simp only [star_trivial] at this
    linarith

/-- **Constitutive polarity** (S11.3): under `K ↦ gK`, `g > 0`, the stored energy acquires `g` and the dual source
functional `g⁻¹`; the amplitudes, positive square roots, acquire `√g` and `√g⁻¹ = g^{−1/2}`. -/
theorem constitutive_polarity {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) (hK : K.PosDef) {g : ℝ}
    (hg : 0 < g) (u J : n → ℝ) :
    1 / 2 * (u ⬝ᵥ ((g • K) *ᵥ u)) = g * (1 / 2 * (u ⬝ᵥ (K *ᵥ u))) ∧
      1 / 2 * (J ⬝ᵥ ((g • K)⁻¹ *ᵥ J)) = g⁻¹ * (1 / 2 * (J ⬝ᵥ (K⁻¹ *ᵥ J))) ∧
      (∀ E Es : ℝ, 0 ≤ E → 0 ≤ Es → Real.sqrt (g * E) = Real.sqrt g * Real.sqrt E ∧
        Real.sqrt (g⁻¹ * Es) = (Real.sqrt g)⁻¹ * Real.sqrt Es) := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).1 hK.isUnit
  have hinv : (g • K)⁻¹ = g⁻¹ • K⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hg.ne', one_smul, Matrix.nonsing_inv_mul _ hdet]
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  · rw [hinv, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  · intro E Es _ _
    exact ⟨Real.sqrt_mul hg.le E, by rw [Real.sqrt_mul (inv_nonneg.2 hg.le), Real.sqrt_inv]⟩

/-- **The compressed scalar is positive** (S11.1): for a positive closure `C` and a unit vector `v`, `⟨v, C v⟩ > 0`;
that the compression to an absolutely irreducible block is the scalar `⟨v, C v⟩` is Schur's lemma over `ℝ` (cited;
for the shear block, `QEG.Std.commutant_sym_traceless`). -/
theorem schur_compression_pos {n : Type*} [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) (hC : C.PosDef)
    (v : n → ℝ) (hv : v ≠ 0) (D : ℝ) (hD : v ⬝ᵥ (C *ᵥ v) = D) : 0 < D := by
  have := hC.dotProduct_mulVec_pos hv
  simp only [star_trivial] at this
  rwa [hD] at this

section CharacterForm
open Real

/-- **Proposition S11.2 (orbit part)**: a positive continuous character of the additive orbit
variable is exponential, `χ(t) = e^{Γt}` with `Γ = log χ(1)` (continuous additive maps are linear). -/
theorem exp_character (χ : ℝ → ℝ) (hc : Continuous χ) (hpos : ∀ t, 0 < χ t)
    (hm : ∀ s t, χ (s + t) = χ s * χ t) : ∀ t, χ t = exp (Real.log (χ 1) * t) := by
  let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => Real.log (χ t)) (fun s t => by
    rw [hm, Real.log_mul (hpos s).ne' (hpos t).ne'])
  have hf : Continuous f := hc.log (fun t => (hpos t).ne')
  intro t
  have h := map_real_smul f hf t 1
  simp only [smul_eq_mul, mul_one] at h
  have : Real.log (χ t) = Real.log (χ 1) * t := by
    change f t = _; rw [h]; simp [f]; ring
  rw [← this, Real.exp_log (hpos t)]

/-- **Proposition S11.2 (rescaling generators)**: a positive continuous multiplicative character
of the positive rescalings is a real power, `ψ(g) = g^q`. -/
theorem power_character (ψ : ℝ → ℝ) (hc : ContinuousOn ψ (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < ψ x)
    (hm : ∀ x y, 0 < x → 0 < y → ψ (x * y) = ψ x * ψ y) :
    ∀ x, 0 < x → ψ x = x ^ (Real.log (ψ (exp 1))) := by
  have hc' : Continuous (fun t => ψ (exp t)) :=
    hc.comp_continuous Real.continuous_exp (fun t => Real.exp_pos t)
  have h := exp_character (fun t => ψ (exp t)) hc' (fun t => hpos _ (exp_pos t))
    (fun s t => by simp only [Real.exp_add]; exact hm _ _ (exp_pos s) (exp_pos t))
  intro x hx
  have := h (Real.log x)
  simp only [Real.exp_log hx] at this
  rw [this, Real.rpow_def_of_pos hx]; ring_nf

/-- **Proposition S11.2 (commutativity)**: a positive character of the commutative monoid generated
by the orbit and the rescaling generators is the product of its restrictions. -/
theorem character_product {n : ℕ} (D : ℝ → (Fin n → ℝ) → ℝ) (hpos : ∀ t g, 0 < D t g)
    (hm : ∀ t t' g g', D (t + t') (g * g') = D t g * D t' g') (t : ℝ) (g : Fin n → ℝ) :
    D t g = D t 1 * ∏ a, D 0 (Pi.mulSingle a (g a)) := by
  have h1 : D 0 1 = 1 := by
    have h := hm 0 0 1 1
    simp only [add_zero, mul_one] at h
    have hp := hpos 0 1
    nlinarith
  have hprod : ∀ s : Finset (Fin n), D 0 (∏ a ∈ s, Pi.mulSingle a (g a)) =
      ∏ a ∈ s, D 0 (Pi.mulSingle a (g a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h1]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, ← hm, add_zero]
  have hg : g = ∏ a, Pi.mulSingle a (g a) := (Finset.univ_prod_mulSingle g).symm
  conv_lhs => rw [hg, show t = t + 0 by ring, show (∏ a, Pi.mulSingle a (g a)) =
    1 * ∏ a, Pi.mulSingle a (g a) by rw [one_mul]]
  rw [hm, hprod]

/-- **Proposition S11.2 (positive character form)**: on the monoid of the orbit traversal and the
constitutive rescalings, `D(t, g) = e^{Γt} ∏_a g_a^{q_a}`. -/
theorem positive_character_form {n : ℕ} (D : ℝ → (Fin n → ℝ) → ℝ) (hpos : ∀ t g, 0 < D t g)
    (hm : ∀ t t' g g', D (t + t') (g * g') = D t g * D t' g')
    (hct : Continuous fun t => D t 1)
    (hca : ∀ a, ContinuousOn (fun x => D 0 (Pi.mulSingle a x)) (Set.Ioi 0))
    (t : ℝ) (g : Fin n → ℝ) (hg : ∀ a, 0 < g a) :
    D t g = exp (Real.log (D 1 1) * t) *
      ∏ a, g a ^ Real.log (D 0 (Pi.mulSingle a (exp 1))) := by
  rw [character_product D hpos hm t g]
  congr 1
  · exact exp_character (fun t => D t 1) hct (fun t => hpos t 1)
      (fun s t => by have := hm s t 1 1; rwa [one_mul] at this) t
  · refine Finset.prod_congr rfl (fun a _ => ?_)
    exact power_character (fun x => D 0 (Pi.mulSingle a x)) (hca a) (fun x _ => hpos 0 _)
      (fun x y _ _ => by
        have := hm 0 0 (Pi.mulSingle a x) (Pi.mulSingle a y)
        rwa [add_zero, ← Pi.mulSingle_mul] at this) (g a) (hg a)

end CharacterForm

end QEG.PaperIII
