module

public import QEG.PaperIV.LiteralPotential
public import QEG.PaperIII.ReturnClockCell
public import QEG.PaperIII.EdgeWeight

/-!
# Paper IV, Prop. `cor:linearconsistency` on the chain: the on-site trace weight `c₂ = ρ_vac/2`

Composition of `LiteralPotential.trace_weight_selected` with the audited Paper III rows:

* the vacuum-cell ratio `ν_cell = ρ_vac ℓ³/E_* = 1/(2πc⁶) > 0` (`port_cell_syzygies`, Paper III
  Prop. S3.3, row S 784, on the single substrate);
* the comparison, an edge term, adds nothing on the zero character (`zero_character_massless`,
  Paper III Cor. S5.5, row S 1296).

The import closure of this module reaches the older layer through `ReturnClockCell` (constants are
not used; `scripts/old_layer_check.lean`); the neutral content is in `LiteralPotential`.
-/

@[expose] public section

namespace QEG.PaperIV.LiteralChain

open Matrix QEG.PaperIII QEG.PaperIV.LiteralPotential QEG.PaperI QEG.Unification.Chain QEG.Gravity.Alpha

/-- **The on-site trace weight of the literal carrier** (Prop. `cor:linearconsistency`(ii)). On the
single substrate, let `ν = ρ_vac ℓ³/E_*` be the vacuum-cell ratio of the torsional cell. Let `a`
be the on-site trace weight, a candidate among `c_Q/3`, `0`, `ν/2`; if it is the comparison's trace
restriction read on site, its shift `6a` on the homogeneous (zero) character is the action of the
edge term there (`hread`); in the presence of the vacuum cell the homogeneous trace carries the
cell's shift `μ_τ = 3ν` (`hcell`). Then `a = ν/2`, its value per unit volume is `ρ_vac/2`, and it
is positive. -/
theorem onsite_trace_weight {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (c : ℝ)
    (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲)
    (e : ℝ → ℝ) (hp : Function.Periodic e (2 * Real.pi))
    (hE : ∫ x in (0 : ℝ)..2 * Real.pi, e x = (T.cell c hc speed oneCone).Estar) (ρ : ℝ)
    (hρ : ρ * (T.cell c hc speed oneCone).Lcell ^ 3 =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi, e (0 - θ))
    (hℓ : 0 < T.ell)
    (I : Incidence 𝒲) {m : Type*} [Fintype m] (A : Matrix m m ℝ) (v : m → ℝ) (hv : v ≠ 0)
    (cQ a : ℝ)
    (hcand : a = cQ / 3 ∨ a = 0 ∨ a = (ρ * T.ell ^ 3 / (T.cell c hc speed oneCone).Estar) / 2)
    (hread : a = cQ / 3 →
      ∀ σ, tensorOp I A (fun c => walsh (fun _ => false) c • v) σ = (6 * a) • v)
    (hcell : 6 * a = 3 * (ρ * T.ell ^ 3 / (T.cell c hc speed oneCone).Estar)) :
    let ν := ρ * T.ell ^ 3 / (T.cell c hc speed oneCone).Estar
    a = ν / 2 ∧ a * (T.cell c hc speed oneCone).Estar / T.ell ^ 3 = ρ / 2 ∧ 0 < a := by
  intro ν
  obtain ⟨-, -, -, hEs, hν, -⟩ :=
    port_cell_syzygies h𝒲 T c hc speed oneCone e hp hE ρ hρ
  have hνpos : 0 < ν := by
    show 0 < ρ * T.ell ^ 3 / (T.cell c hc speed oneCone).Estar
    rw [hν]; positivity
  have hEpos : 0 < (T.cell c hc speed oneCone).Estar := by rw [hEs]; positivity
  have hzero : a = cQ / 3 → 6 * a = 0 := fun h => by
    have h0 := zero_character_massless h𝒲 I A v (fun _ => false)
    rw [hread h (fun _ => false)] at h0
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · exact absurd h1 hv
  have ha := trace_weight_selected cQ ν a hνpos hcand hzero hcell
  refine ⟨ha, cell_weight ρ T.ell _ a hℓ hEpos ha, by rw [ha]; positivity⟩

end QEG.PaperIV.LiteralChain
