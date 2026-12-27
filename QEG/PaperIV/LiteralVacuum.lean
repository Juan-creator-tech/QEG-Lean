module

public import QEG.PaperIV.LiteralPotential
public import QEG.PaperIV.MatrixFunctions
public import QEG.PaperIII.ReturnClockCell
public import QEG.PaperIII.ModalChain
public import QEG.PaperV.UV

/-!
# Paper IV, Prop. `cor:linearconsistency` (proposed revision): the vacuum enters through the volume

The homogeneous vacuum is an energy density `ρ_vac` per natural volume (Paper III Def. S3.1 (iii));
on a strained element its energy is `ρ_vac · dμ_G/dμ_Ḡ = ρ_vac √det e^E = ρ_vac e^{I₁/2}`.

* `vacuum_volume_factor`: `√det e^E = e^{I₁/2}` for symmetric `E`: the vacuum energy depends on the
  strain through `I₁` alone, so it adds no shear term;
* `vacuum_trace_derivatives`: `d/dI₁ (ρe^{I₁/2}) = ρ/2` (the vacuum channel) and
  `d²/dI₁² = ρ/4` at the homogeneous point, so the on-site trace weight is `c₂ = ρ_vac/8`;
* `vacuum_no_shear`: along a traceless direction the vacuum energy is constant;
* `trace_weight_newton`: on the single substrate, with the cell slope read on the common cone,
  `ρ_vac = 1/(2πcL_cell²)` (Paper III Prop. S3.3) and `𝒢⁽⁰⁾ = 1/(16πc)` (Paper III Cor. 10.30) give
  `c₂ = ρ_vac/8 = 𝒢⁽⁰⁾/L_cell²`, and with `Λ = 8π𝒢ρ_vac/c⁴` (Paper V Prop. 14.3, `vacuum_channel`)
  `Λ = 64π(𝒢⁽⁰⁾)²/(c⁴L_cell²)`.
-/

@[expose] public section

namespace QEG.PaperIV.LiteralVacuum

open Matrix Real QEG.PaperIII QEG.PaperI QEG.Unification.Chain QEG.Gravity.Alpha

/-- **The natural-volume factor of a symmetric strain**: `√det e^E = e^{I₁/2}`. -/
theorem vacuum_volume_factor (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsHermitian) :
    √(NormedSpace.exp E).det = exp (QEG.PaperIV.inv1 E / 2) := by
  rw [QEG.PaperIV.det_exp_symm E hE, ← exp_half]; rfl

/-- **The vacuum energy along the trace**: `f(x) = ρe^{x/2}` has `f'(0) = ρ/2` (the linear vacuum
channel) and `f''(0) = ρ/4`; the on-site quadratic coefficient `½f''(0)` is `ρ/8`. -/
theorem vacuum_trace_derivatives (ρ : ℝ) :
    HasDerivAt (fun x : ℝ => ρ * exp (x / 2)) (ρ / 2) 0 ∧
    HasDerivAt (fun x : ℝ => deriv (fun y : ℝ => ρ * exp (y / 2)) x) (ρ / 4) 0 ∧
    1 / 2 * (ρ / 4) = ρ / 8 := by
  have d1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ρ * exp (y / 2)) (ρ * exp (x / 2) / 2) x := fun x => by
    have := (((hasDerivAt_id' x).div_const 2).exp).const_mul ρ
    convert this using 1; ring
  have hd : (fun x : ℝ => deriv (fun y : ℝ => ρ * exp (y / 2)) x) = fun x => ρ / 2 * exp (x / 2) := by
    funext x; rw [(d1 x).deriv]; ring
  refine ⟨by simpa using d1 0, ?_, by ring⟩
  rw [hd]
  have := (((hasDerivAt_id' (0 : ℝ)).div_const 2).exp).const_mul (ρ / 2)
  convert this using 1; simp only [zero_div, exp_zero]; ring

/-- **No shear from the vacuum**: along a traceless symmetric direction `S` the vacuum energy
`ρ√det e^{tS}` is constant, so its Hessian on every TT plane vanishes. -/
theorem vacuum_no_shear (ρ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.IsHermitian) (htr : S.trace = 0)
    (t : ℝ) : ρ * √(NormedSpace.exp (t • S)).det = ρ := by
  have hts : (t • S).IsHermitian := by
    simp only [IsHermitian, conjTranspose_smul, star_trivial, hS.eq]
  rw [vacuum_volume_factor _ hts]
  simp [QEG.PaperIV.inv1, trace_smul, htr]

/-- **The trace weight is Newton's coefficient per cell area** (proposed Prop. `cor:linearconsistency`):
on the single substrate, take the action cell of the torsional port with its slope read on the common
cone of the phase carrier, `c₀ = Z₀/μ₀`. Then `ρ_vac = 1/(2πc₀L_cell²)` (Paper III Prop. S3.3,
`port_cell_syzygies`), the on-site trace weight `c₂ = ρ_vac/8` equals `𝒢⁽⁰⁾/L_cell²` with
`𝒢⁽⁰⁾ = K_Z²ε₀ = 1/(16πc₀)` (Paper III Cor. 10.30, `primitive_storage_seed`), and the vacuum channel
`Λ = 8π𝒢⁽⁰⁾ρ_vac/c₀⁴` (Paper V Prop. 14.3) is `Λ = 64π(𝒢⁽⁰⁾)²/(c₀⁴L_cell²)`. -/
theorem trace_weight_newton {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲)
    (T : TorsionalPort) (hℓ : 0 < T.ell) (speed : ℝ)
    (hc : 0 < Real.sqrt (12 * π / 5) / P.z / (π * P.z ^ 3))
    (oneCone : (factorWorld 𝒲.B fun b : Bool =>
      if b then speed else Real.sqrt (12 * π / 5) / P.z / (π * P.z ^ 3)).Part 𝒲)
    (e : ℝ → ℝ) (hp : Function.Periodic e (2 * π))
    (hE : ∫ x in (0 : ℝ)..2 * π, e x =
      (T.cell (Real.sqrt (12 * π / 5) / P.z / (π * P.z ^ 3)) hc speed oneCone).Estar) (ρ : ℝ)
    (hρ : ρ * (T.cell (Real.sqrt (12 * π / 5) / P.z / (π * P.z ^ 3)) hc speed oneCone).Lcell ^ 3 =
      (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, e (0 - θ)) (Λ : ℝ)
    (hΛ : 2 * ((Real.sqrt (12 * π / 5) / P.z / (π * P.z ^ 3)) ^ 3 / (16 * π *
        (Real.sqrt (12 * π / 5) ^ 2 * ((π * P.z ^ 3) / (Real.sqrt (12 * π / 5) / P.z) ^ 2)))) * Λ =
      ρ / (Real.sqrt (12 * π / 5) / P.z / (π * P.z ^ 3))) :
    let c0 := Real.sqrt (12 * π / 5) / P.z / (π * P.z ^ 3)
    let G0 := Real.sqrt (12 * π / 5) ^ 2 * ((π * P.z ^ 3) / (Real.sqrt (12 * π / 5) / P.z) ^ 2)
    let L := (T.cell c0 hc speed oneCone).Lcell
    G0 = 1 / (16 * π * c0) ∧ ρ = 1 / (2 * π * c0 * L ^ 2) ∧ ρ / 8 = G0 / L ^ 2 ∧
      Λ = 64 * π * G0 ^ 2 / (c0 ^ 4 * L ^ 2) := by
  intro c0 G0 L
  have hG : G0 = 1 / (16 * π * c0) := (primitive_storage_seed P h𝒲).1
  obtain ⟨-, hL, -, hEs, hν, -⟩ := port_cell_syzygies h𝒲 T c0 hc speed oneCone e hp hE ρ hρ
  have hpi := Real.pi_pos
  have hc0 : 0 < c0 := hc
  have hρv : ρ = 1 / (2 * π * c0 * L ^ 2) := by
    simp only [L]; rw [hL]
    rw [hEs] at hν
    field_simp at hν ⊢
    nlinarith [hν]
  have hGne : G0 ≠ 0 := by rw [hG]; positivity
  have hΛv : Λ = 8 * π * G0 / c0 ^ 4 * ρ :=
    QEG.PaperV.vacuum_channel G0 c0 ρ Λ hGne hc0.ne' hΛ
  have hLpos : 0 < L := by
    simp only [L]; rw [hL]; positivity
  refine ⟨hG, hρv, ?_, ?_⟩
  · rw [hρv, hG]; field_simp; ring
  · rw [hΛv, hρv, hG]; field_simp; ring

/-! ### The literal potential with the vacuum volume term (Prop. `cor:linearconsistency`, v86) -/

/-- The on-site vacuum term: by definition the remainder of `ρe^{x/2}` after its value and its
linear (volume) term, `U_vac(x) = ρ(e^{x/2} − 1 − x/2)`; `c₂ = ½U''(0)` does not depend on that
split, since the linear term has no second derivative. -/
noncomputable def Uvac (ρ x : ℝ) : ℝ := ρ * (exp (x / 2) - 1 - x / 2)

/-- `V_lit = V₀ + U_vac(I₁) + c₄Q_src²`. -/
noncomputable def VlitVac (V₀ ρ c₄ : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  V₀ + Uvac ρ (QEG.PaperIV.inv1 E) + c₄ * QEG.PaperIV.LogStrain.Qsrc E ^ 2

/-- Pure trace: `f(I₁) = V₀ + U_vac(I₁) + c₄I₁⁴` (eq. `volumetricpotential`). -/
theorem pure_trace_vac (V₀ ρ c₄ x : ℝ) :
    VlitVac V₀ ρ c₄ ((x / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = V₀ + Uvac ρ x + c₄ * x ^ 4 := by
  have h1 : QEG.PaperIV.inv1 ((x / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = x := by
    simp [QEG.PaperIV.inv1, trace_smul, Matrix.trace_one]
  have h2 : QEG.PaperIV.inv2 ((x / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    simp [QEG.PaperIV.inv2, QEG.PaperIV.tracefree, trace_smul, Matrix.trace_one]
  simp only [VlitVac, QEG.PaperIV.LiteralPotential.Qsrc_eq_inv, h1, h2]; ring

/-- Along a ray: `V_lit(th) = V₀ + U_vac(tI₁(h)) + c₄t⁴Q_src(h)²`. -/
theorem ray_vac (V₀ ρ c₄ t : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    VlitVac V₀ ρ c₄ (t • h) = V₀ + Uvac ρ (t * QEG.PaperIV.inv1 h) +
      c₄ * QEG.PaperIV.LogStrain.Qsrc h ^ 2 * t ^ 4 := by
  obtain ⟨h1, h2, _⟩ := QEG.PaperIV.invariants_scaling t h
  simp only [VlitVac, QEG.PaperIV.LiteralPotential.Qsrc_eq_inv, h1, h2]; ring

/-- **The Hessian at the homogeneous origin** (v86): along `h`, the second derivative of
`V_lit(th)` at `t = 0` is `2c₂I₁(h)²` with `c₂ = ρ/8`; the quartic adds nothing there. -/
theorem hessian_origin_vac (V₀ ρ c₄ : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => VlitVac V₀ ρ c₄ (s • h)) t)
      (2 * (ρ / 8) * QEG.PaperIV.inv1 h ^ 2) (0 : ℝ) := by
  set a := QEG.PaperIV.inv1 h
  set q := QEG.PaperIV.LogStrain.Qsrc h
  have d1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => VlitVac V₀ ρ c₄ (s • h))
      (ρ * (a / 2 * exp (t * a / 2) - a / 2) + 4 * c₄ * q ^ 2 * t ^ 3) t := fun t => by
    simp_rw [ray_vac]
    have e : HasDerivAt (fun s : ℝ => s * a / 2) (a / 2) t := by
      simpa using ((hasDerivAt_id' t).mul_const a).div_const 2
    have hU : HasDerivAt (fun s : ℝ => Uvac ρ (s * a))
        (ρ * (a / 2 * exp (t * a / 2) - a / 2)) t := by
      have := ((e.exp.sub_const 1).sub e).const_mul ρ
      convert this using 1
      · funext s; simp only [Uvac, Pi.sub_apply]
      · ring
    have := (hU.const_add V₀).add ((hasDerivAt_pow 4 t).const_mul (c₄ * q ^ 2))
    convert this using 1
    · push_cast; ring
  have hd : (fun t : ℝ => deriv (fun s : ℝ => VlitVac V₀ ρ c₄ (s • h)) t) =
      fun t => ρ * (a / 2 * exp (t * a / 2) - a / 2) + 4 * c₄ * q ^ 2 * t ^ 3 :=
    funext fun t => (d1 t).deriv
  rw [hd]
  have e : HasDerivAt (fun s : ℝ => s * a / 2) (a / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const a).div_const 2
  have := ((((e.exp).const_mul (a / 2)).sub_const (a / 2)).const_mul ρ).add
    ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * c₄ * q ^ 2))
  convert this using 1
  simp; ring

/-- The Hessian vanishes on every traceless direction, the TT planes included. -/
theorem hessian_traceless_vac (V₀ ρ c₄ : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : h.trace = 0) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => VlitVac V₀ ρ c₄ (s • h)) t) 0 (0 : ℝ) := by
  have := hessian_origin_vac V₀ ρ c₄ h
  rwa [show QEG.PaperIV.inv1 h = 0 from hh, sq, mul_zero, mul_zero] at this

/-- `f'(x) = ½ρ(e^{x/2} − 1) + 4c₄x³` for `f = V₀ + U_vac + c₄x⁴`. -/
theorem f_deriv (V₀ ρ c₄ x : ℝ) : HasDerivAt (fun x : ℝ => V₀ + Uvac ρ x + c₄ * x ^ 4)
    (ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3) x := by
  have h := ((((hasDerivAt_id' x).div_const 2).exp.sub_const 1).sub
    ((hasDerivAt_id' x).div_const 2)).const_mul ρ
  have h2 := (hasDerivAt_pow 4 x).const_mul c₄
  convert (h.const_add V₀).add h2 using 1
  · funext y; simp only [Uvac, Pi.add_apply, Pi.sub_apply]
  · push_cast; ring

/-- `f''(x) = ¼ρe^{x/2} + 12c₄x²`. -/
theorem f_deriv2 (ρ c₄ x : ℝ) : HasDerivAt (fun x : ℝ => ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3)
    (ρ / 4 * exp (x / 2) + 12 * c₄ * x ^ 2) x := by
  have h := (((hasDerivAt_id' x).div_const 2).exp.sub_const 1).const_mul (ρ / 2)
  have h2 := (hasDerivAt_pow 3 x).const_mul (4 * c₄)
  convert h.add h2 using 1; push_cast; ring

/-- **Properties of the scalar-port function** (Prop. `cor:linearconsistency`, v86): for `ρ > 0`,
`c₄ ≥ 0`, `f = V₀ + U_vac + c₄x⁴` is strictly convex, `f(x) > f(0)` for `x ≠ 0`, and `f'(x)` has
the sign of `x`; `f''(0) = ρ/4 = 2c₂`. -/
theorem scalar_port_properties (V₀ ρ c₄ : ℝ) (hρ : 0 < ρ) (hc : 0 ≤ c₄) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ => V₀ + Uvac ρ x + c₄ * x ^ 4) ∧
    (∀ x : ℝ, x ≠ 0 → V₀ + Uvac ρ 0 + c₄ * 0 ^ 4 < V₀ + Uvac ρ x + c₄ * x ^ 4) ∧
    (∀ x : ℝ, 0 < x → 0 < ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3) ∧
    (∀ x : ℝ, x < 0 → ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3 < 0) ∧
    ρ / 4 * exp (0 / 2) + 12 * c₄ * 0 ^ 2 = 2 * (ρ / 8) := by
  refine ⟨?_, ?_, ?_, ?_, by simp; ring⟩
  · apply strictConvexOn_of_deriv2_pos convex_univ (by unfold Uvac; fun_prop)
    intro x _
    have e1 : deriv (fun x : ℝ => V₀ + Uvac ρ x + c₄ * x ^ 4) =
        fun x => ρ / 2 * (exp (x / 2) - 1) + 4 * c₄ * x ^ 3 :=
      funext fun x => (f_deriv V₀ ρ c₄ x).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      Function.id_comp, e1]
    rw [(f_deriv2 ρ c₄ x).deriv]
    have := exp_pos (x / 2); positivity
  · intro x hx
    have h1 : x / 2 + 1 < exp (x / 2) := add_one_lt_exp (by intro h; apply hx; linarith)
    have h4 : 0 ≤ c₄ * x ^ 4 := by positivity
    simp only [Uvac]; norm_num; nlinarith
  · intro x hx
    have : 1 < exp (x / 2) := one_lt_exp_iff.2 (by linarith)
    have : 0 ≤ 4 * c₄ * x ^ 3 := by positivity
    nlinarith
  · intro x hx
    have : exp (x / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 4 * c₄ * x ^ 3 ≤ 0 := by
      have : x ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx.le
      nlinarith
    nlinarith

end QEG.PaperIV.LiteralVacuum
