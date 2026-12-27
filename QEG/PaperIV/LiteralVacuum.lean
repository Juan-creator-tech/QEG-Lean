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

end QEG.PaperIV.LiteralVacuum
