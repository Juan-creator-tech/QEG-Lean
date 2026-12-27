module

public import Mathlib
public import QEG.PaperIV.Carrier
public import QEG.PaperIV.Volumetric
public import QEG.PaperIV.ShearProvenance
public import QEG.PaperIV.RecordBridge

/-!
# Paper IV, Prop. `cor:linearconsistency`: the primitive potential of the literal spatial carrier

Neutral formalization (no `QEG.Principle`/`QEG.Gravity` import) of Prop. 3.6 and Cor. 3.7.

* `comparison_split`: the Hilbert–Schmidt comparison of a symmetric strain is `h(E,E) = I₁²/3 + I₂`,
  so `c_Q h(E,E) = (c_Q/3) I₁² + c_Q I₂`;
* `shear_weight_zero`: an on-site form `aI₁² + bI₂` with no mass on the TT element `diag(1,−1,0)` has
  `b = 0` (`shear_massless`, long II Prop. 15.2);
* `record_form_shifts`: a local term `c₂Q₂`, `Q₂ = 3τ² + s²`, adds `6c₂` and `2c₂` to the squared
  trace and shear frequencies (unit kinetic coefficient);
* `regulator_weight`: one coefficient reproduces both shell-regulator shifts `μ_τ = 3ν`, `μ_S = ν`
  (Paper III Cor. S5.11) iff `c₂ = ν/2`;
* `cell_weight`: with `ν = ν_cell = ρ_vac ℓ³/E_*` (Paper III Def. S3.1 (iv)) the weight per unit volume
  is `c₂ = ρ_vac/2`;
* `trace_weight_selected`: among the candidates `c_Q/3`, `0`, `ν/2` only `ν/2` survives;
* `Vlit`, `pure_trace`, `ray`, `hessian_origin`, `hessian_traceless`: the literal potential
  `V₀ + c₂I₁² + c₄Q_src²`, its pure-trace restriction and its Hessian at the origin.
-/

@[expose] public section

namespace QEG.PaperIV.LiteralPotential

open Matrix QEG.PaperIV

/-! ### Quadratic comparison of a whitened strain -/

/-- **The comparison of a symmetric strain**: `h(E,E) = tr E² = I₁²/3 + I₂`. -/
theorem comparison_split (E : Matrix (Fin 3) (Fin 3) ℝ) :
    (E * E).trace = inv1 E ^ 2 / 3 + inv2 E := by
  set c := E.trace / 3
  have e : (E - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (E - c • 1) = E * E - (2 * c) • E + (c * c) • 1 := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, smul_smul]
    module
  have h3 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp
  simp only [inv1, inv2, tracefree]
  rw [e, trace_add, trace_sub, trace_smul, trace_smul, h3, smul_eq_mul, smul_eq_mul]
  simp only [c]; ring

/-- `c_Q h(E,E) = (c_Q/3) I₁² + c_Q I₂`. -/
theorem comparison_weights (cQ : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    cQ * (E * E).trace = cQ / 3 * inv1 E ^ 2 + cQ * inv2 E := by
  rw [comparison_split]; ring

/-! ### On-site quadratic weights -/

/-- The TT element `diag(1,−1,0)` has `I₁ = 0`, `I₂ = 2`. -/
theorem tt_invariants :
    inv1 (diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0 ∧
      inv2 (diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 2 := by
  have h0 : (diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ).trace = 0 := tt_element.2.1
  refine ⟨h0, ?_⟩
  simp only [inv2, tracefree, h0, zero_div, zero_smul, sub_zero, diagonal_mul_diagonal, trace_diagonal,
    Fin.sum_univ_three]
  norm_num

/-- **The shear weight vanishes** (Prop. `cor:linearconsistency`, part (ii)): the restriction of an
on-site form `aI₁² + bI₂` to the TT plane is `b‖S_TT‖²`, a shear mass; the massless TT plane
(`shear_massless`, long II Prop. 15.2) gives `b = 0`. -/
theorem shear_weight_zero (a b : ℝ)
    (hTT : a * inv1 (diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 +
      b * inv2 (diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0) : b = 0 := by
  obtain ⟨h1, h2⟩ := tt_invariants
  obtain ⟨hS, htr, _, hne⟩ := tt_element
  have hsq : ((diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) *
      diagonal ![1, -1, 0]).trace = 2 := by
    have := comparison_split (diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ)
    rw [this, h1, h2]; ring
  have := shear_massless (2 * b) _ hS hne (by rw [hsq]; rw [h1, h2] at hTT; linarith)
  linarith

/-! ### The vacuum-cell weight -/

/-- **Frequency shifts of a local record term** (Paper III Remark S5.6): the local term `c₂Q₂`,
`Q₂ = 3τ² + s²`, is the quadratic potential `½(6c₂)τ² + ½(2c₂)s²`; with unit kinetic coefficient its
second derivatives, the shifts of the squared trace and shear frequencies, are `6c₂` and `2c₂`. -/
theorem record_form_shifts (c₂ τ s : ℝ) :
    c₂ * (3 * τ ^ 2 + s ^ 2) = 1 / 2 * (6 * c₂) * τ ^ 2 + 1 / 2 * (2 * c₂) * s ^ 2 ∧
    deriv (fun t : ℝ => deriv (fun u : ℝ => c₂ * (3 * u ^ 2 + s ^ 2)) t) τ = 6 * c₂ ∧
    deriv (fun t : ℝ => deriv (fun u : ℝ => c₂ * (3 * τ ^ 2 + u ^ 2)) t) s = 2 * c₂ := by
  have d1 : ∀ t : ℝ, deriv (fun u : ℝ => c₂ * (3 * u ^ 2 + s ^ 2)) t = 6 * c₂ * t := fun t => by
    have : HasDerivAt (fun u : ℝ => c₂ * (3 * u ^ 2 + s ^ 2)) (6 * c₂ * t) t := by
      have := (((hasDerivAt_pow 2 t).const_mul 3).add_const (s ^ 2)).const_mul c₂
      convert this using 1; push_cast; ring
    exact this.deriv
  have d2 : ∀ t : ℝ, deriv (fun u : ℝ => c₂ * (3 * τ ^ 2 + u ^ 2)) t = 2 * c₂ * t := fun t => by
    have : HasDerivAt (fun u : ℝ => c₂ * (3 * τ ^ 2 + u ^ 2)) (2 * c₂ * t) t := by
      have := (((hasDerivAt_pow 2 t)).const_add (3 * τ ^ 2)).const_mul c₂
      convert this using 1; push_cast; ring
    exact this.deriv
  refine ⟨by ring, ?_, ?_⟩
  · simp_rw [d1]; simp
  · simp_rw [d2]; simp

/-- **The regulator weight** (Paper III Remark S5.6 with Cor. S5.11): one local coefficient `c₂`
whose shifts `(6c₂, 2c₂)` equal the shell-regulator shifts `(μ_τ, μ_S) = (3ν, ν)` exists and is
`c₂ = ν/2`; the trace equation alone already forces it, and the shear equation then holds, so the
two shifts keep the shape of the one form `Q₂`. -/
theorem regulator_weight (ν c₂ : ℝ) : (6 * c₂ = 3 * ν ∧ 2 * c₂ = ν) ↔ c₂ = ν / 2 := by
  constructor
  · rintro ⟨h, _⟩; linarith
  · rintro rfl; constructor <;> ring

/-- **The weight per unit volume** (Paper III Def. S3.1 (iii)–(iv)): `c₂ = ν_cell/2` in units of
`E_*` per volume `ℓ³`, with `ν_cell = ρ_vac ℓ³/E_*`, is `c₂ E_*/ℓ³ = ρ_vac/2`. -/
theorem cell_weight (ρ ℓ Es c₂ : ℝ) (hℓ : 0 < ℓ) (hE : 0 < Es) (hc : c₂ = (ρ * ℓ ^ 3 / Es) / 2) :
    c₂ * Es / ℓ ^ 3 = ρ / 2 := by
  subst hc; field_simp

/-- **The trace weight among the generated candidates** (Prop. `cor:linearconsistency`(ii)): the
candidates are the trace restriction `c_Q/3` of the comparison read on site, the primitive law
(no on-site value, `0`) and the vacuum cell `ν/2`. On the zero character the comparison, an edge
term, contributes nothing (Paper III Cor. S5.5), so the reading `c_Q/3` would have to add no shift
there (`hzero`); in the presence of the vacuum cell the homogeneous trace carries its shift
`μ_τ = 3ν ≠ 0` (`hcell`). Only `ν/2` survives. -/
theorem trace_weight_selected (cQ ν a : ℝ) (hν : 0 < ν)
    (hcand : a = cQ / 3 ∨ a = 0 ∨ a = ν / 2)
    (hzero : a = cQ / 3 → 6 * a = 0) (hcell : 6 * a = 3 * ν) : a = ν / 2 := by
  rcases hcand with h | h | h
  · have := hzero h; linarith
  · subst h; linarith
  · exact h

/-! ### The literal potential and its Hessian -/

/-- The literal potential `V_lit = V₀ + c₂I₁² + c₄Q_src²` with the generated record `Q_src`
(`LogStrain.Qsrc`, equal to the chain's record by `Qsrc_eq_recordQ`). -/
noncomputable def Vlit (V₀ c₂ c₄ : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  V₀ + c₂ * inv1 E ^ 2 + c₄ * LogStrain.Qsrc E ^ 2

theorem Qsrc_eq_inv (E : Matrix (Fin 3) (Fin 3) ℝ) : LogStrain.Qsrc E = inv1 E ^ 2 + inv2 E := rfl

/-- On pure-trace strains `E = (x/3)·1` the literal potential is the scalar-port polynomial
`f(I₁) = V₀ + c₂I₁² + c₄I₁⁴` (eq. `volumetricpotential`). -/
theorem pure_trace (V₀ c₂ c₄ x : ℝ) :
    Vlit V₀ c₂ c₄ ((x / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = V₀ + c₂ * x ^ 2 + c₄ * x ^ 4 := by
  have h1 : inv1 ((x / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = x := by
    simp [inv1, trace_smul, Matrix.trace_one]
  have h2 : inv2 ((x / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    simp [inv2, tracefree, trace_smul, Matrix.trace_one]
  simp only [Vlit, Qsrc_eq_inv, h1, h2]; ring

/-- Along a ray `t h` the literal potential is `V₀ + c₂t²I₁(h)² + c₄t⁴Q_src(h)²`. -/
theorem ray (V₀ c₂ c₄ t : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    Vlit V₀ c₂ c₄ (t • h) = V₀ + c₂ * inv1 h ^ 2 * t ^ 2 + c₄ * LogStrain.Qsrc h ^ 2 * t ^ 4 := by
  obtain ⟨h1, h2, _⟩ := invariants_scaling t h
  simp only [Vlit, Qsrc_eq_inv, h1, h2]; ring

/-- **The Hessian at the homogeneous origin**: along every direction `h` the second derivative of
`V_lit(t h)` at `t = 0` is `2c₂ I₁(h)²`; the quartic adds nothing there. -/
theorem hessian_origin (V₀ c₂ c₄ : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => Vlit V₀ c₂ c₄ (s • h)) t)
      (2 * c₂ * inv1 h ^ 2) (0 : ℝ) := by
  have hd : (fun t : ℝ => deriv (fun s : ℝ => Vlit V₀ c₂ c₄ (s • h)) t) =
      fun t => 2 * c₂ * inv1 h ^ 2 * t + 4 * c₄ * LogStrain.Qsrc h ^ 2 * t ^ 3 := by
    funext t
    simp_rw [ray]
    have : HasDerivAt (fun s : ℝ => V₀ + c₂ * inv1 h ^ 2 * s ^ 2 + c₄ * LogStrain.Qsrc h ^ 2 * s ^ 4)
        (2 * c₂ * inv1 h ^ 2 * t + 4 * c₄ * LogStrain.Qsrc h ^ 2 * t ^ 3) t := by
      have := (((hasDerivAt_pow 2 t).const_mul (c₂ * inv1 h ^ 2)).const_add V₀).add
        ((hasDerivAt_pow 4 t).const_mul (c₄ * LogStrain.Qsrc h ^ 2))
      convert this using 1; push_cast; ring
    exact this.deriv
  rw [hd]
  have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂ * inv1 h ^ 2)).add
    ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * c₄ * LogStrain.Qsrc h ^ 2))
  convert this using 1
  · funext y; simp
  · simp

/-- The Hessian vanishes on every traceless direction, the TT planes included. -/
theorem hessian_traceless (V₀ c₂ c₄ : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : h.trace = 0) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => Vlit V₀ c₂ c₄ (s • h)) t) 0 (0 : ℝ) := by
  have := hessian_origin V₀ c₂ c₄ h
  rwa [show inv1 h = 0 from hh, sq, mul_zero, mul_zero] at this


/-! ### Proposition `prop:qegIVtraceShearQuartic`: the `(9,6,1)` source quartic -/

/-- **The `(9,6,1)` ray** (Prop. `prop:qegIVtraceShearQuartic`): for `E = τb_Θ + S`, `tr S = 0`, the
generated quartic `c₄Q_src²` (Paper III Prop. 7.7, `Qsrc_trace_shear`) is
`c₄(3τ² + ‖S‖²)² = c₄(9τ⁴ + 6τ²‖S‖² + ‖S‖⁴)`; the weight `3` is `(√3)²`, `tr E = √3 τ`. -/
theorem source_quartic_ray (c₄ τ : ℝ) (Sh : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Sh.trace = 0) (hSt : Shᵀ = Sh) :
    c₄ * LogStrain.Qsrc (τ • QEG.Unification.Chain.traceB + Sh) ^ 2 =
        c₄ * (3 * τ ^ 2 + (Sh * Shᵀ).trace) ^ 2 ∧
      c₄ * (3 * τ ^ 2 + (Sh * Shᵀ).trace) ^ 2 =
        c₄ * (9 * τ ^ 4 + 6 * τ ^ 2 * (Sh * Shᵀ).trace + (Sh * Shᵀ).trace ^ 2) ∧
      inv1 (τ • QEG.Unification.Chain.traceB + Sh) = √3 * τ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by rw [Qsrc_trace_shear τ Sh hS hSt], ?_, ?_⟩
  · have := source_ray c₄ τ (Sh * Shᵀ).trace
    rw [mul_pow, h3] at this; exact this
  · simp only [inv1, trace_add, trace_smul, hS, QEG.Unification.Chain.traceB, trace_one,
      Fintype.card_fin, smul_eq_mul]
    field_simp; push_cast; rw [h3]; ring

/-- **The Hessian of the source quartic** at a record `z` of an inner-product space (the direct sum
`ℝ ⊕ Sym²₀`): `4c₄‖z‖²‖h‖² + 8c₄⟨z,h⟩²`, zero at `z = 0` and positive definite at `z ≠ 0`. -/
theorem source_quartic_hessian_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₄ : ℝ) (hc : 0 < c₄) (z h : E) :
    HasDerivAt (fun t : ℝ => 2 * c₄ * (‖z‖ ^ 2 + 2 * t * inner ℝ z h + t ^ 2 * ‖h‖ ^ 2)
        * (2 * inner ℝ z h + 2 * t * ‖h‖ ^ 2))
      (4 * c₄ * ‖z‖ ^ 2 * ‖h‖ ^ 2 + 8 * c₄ * inner ℝ z h ^ 2) 0 ∧
    (z = 0 → 4 * c₄ * ‖z‖ ^ 2 * ‖h‖ ^ 2 + 8 * c₄ * inner ℝ z h ^ 2 = 0) ∧
    (z ≠ 0 → h ≠ 0 → 0 < 4 * c₄ * ‖z‖ ^ 2 * ‖h‖ ^ 2 + 8 * c₄ * inner ℝ z h ^ 2) := by
  obtain ⟨-, -, hd, hv⟩ := source_quartic_hessian c₄ z h
  refine ⟨?_, fun hz => by subst hz; simp, fun hz hh => source_quartic_posdef hc hz hh⟩
  have := hd 0
  rw [← hv]; convert this using 2; ring

/-! ### Proposition `prop:markedchart`: affine pullback and the cubic Taylor chart -/

/-- **The literal potential split by invariants**: `V_lit = f(I₁) + 2c₄I₁²I₂ + c₄I₂²` with the
scalar-port polynomial `f(I₁) = V₀ + c₂I₁² + c₄I₁⁴`. -/
theorem vlit_split (V₀ c₂ c₄ : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    Vlit V₀ c₂ c₄ E = (V₀ + c₂ * inv1 E ^ 2 + c₄ * inv1 E ^ 4) + 2 * c₄ * inv1 E ^ 2 * inv2 E +
      c₄ * inv2 E ^ 2 := by
  simp only [Vlit, Qsrc_eq_inv]; ring

/-- **The extra shear term at a pure-trace marked state**: along `I₁ = I₁* + εy`, `I₂ = ε²t₂`
(`t₂ = tr Y_TF²`), the part `2c₄I₁²I₂ + c₄I₂²` beyond `f` is `ε²·2c₄I₁*²t₂` plus terms of order
`ε³`. -/
theorem extra_shear_term (c₄ I y t₂ : ℝ) : ∃ P : ℝ → ℝ, Continuous P ∧ ∀ e : ℝ,
    2 * c₄ * (I + e * y) ^ 2 * (e ^ 2 * t₂) + c₄ * (e ^ 2 * t₂) ^ 2 =
      e ^ 2 * (2 * c₄ * I ^ 2 * t₂) + e ^ 3 * P e :=
  ⟨fun e => 4 * c₄ * I * y * t₂ + e * (2 * c₄ * y ^ 2 * t₂ + c₄ * t₂ ^ 2), by fun_prop,
    fun e => by ring⟩

/-! ### Corollary `cor:volumetric` -/

/-- **Algebraic quadratic terms are volumetric** (Cor. `cor:volumetric`): an `SO(3)`-invariant
quadratic form on symmetric strains with no Hessian on the TT element is `q_V I₁²`; with the trace
weight of Prop. `cor:linearconsistency`, `q_V = c₂`. -/
theorem algebraic_volumetric (B : LinearMap.BilinForm ℝ Volumetric.M3) (hB : ∀ E F, B E F = B F E)
    (hinv : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ E : Volumetric.M3, Eᵀ = E →
      B (R * E * Rᵀ) (R * E * Rᵀ) = B E E)
    (hTT : Volumetric.fd B 1 (-1) 0 = 0) :
    ∃ q : ℝ, ∀ E : Volumetric.M3, E.IsHermitian → B E E = q * inv1 E ^ 2 :=
  Volumetric.so3_invariant_volumetric B hB hinv hTT

end QEG.PaperIV.LiteralPotential
