module

public import QEG.Unification.Chain.QGStorage
public import QEG.PaperII.Quartic

/-!
# The quartic storage of the complete Hamiltonian (CJP Eq. `Hfull`: `H = H₂ + H₄`, `H₄ = c₄𝒬² ≥ 0`, `c₄ > 0`)

**Starting points**: the cell storage of the world (`PhaseFast.CellStorage`, `QGStorage.cell_storage`: the record of each
site is stored on a scalar port `u ↦ ⟨d, u⟩` with the least energy, the shear with weight one), the trace–shear record
`𝒬 = recordQ` (Paper III, Thm. 7.5: `3τ² + |S|²` on the cell value), and Paper II's minimum-storage law
(`PaperII.Quartic.storage_law`, Thm. 9.3).

The quartic storage of the carrier is the stored energy of its record: `H₄ = c₄𝒬²`, with the same `c₄ = 1/(2‖d‖²)` that
gives the initial couplings of the flow (`initial_storage`, `hray_of_storage`). `paperII_bridge` identifies the least
storage `leastE` of the chain with Paper II's section `B = D*(DD*)⁻¹` and its `c₄ = 1/(2DD*)` for the determination
`D = ⟨d, ·⟩`, so the two are the same law. The common dense core (finite Hermite combinations) and the self-adjointness
of `H = H₂ + H₄` by the representation theorem of closed positive forms (Kato, VI.2.6) are cited (`CITED.md`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperI
attribute [local instance] CellStorage.ng CellStorage.ip

/-- **Paper II's minimum-storage law on the port of the chain**: for the determination `D = ⟨d, ·⟩` of a Hilbert port,
`DD* = ‖d‖²`, Paper II's `c₄ = 1/(2DD*)` is `1/(2‖d‖²)`, and the least storage `leastE d q` is the storage
`½‖B q‖²` of Paper II's minimum-storage section. -/
theorem paperII_bridge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {d : H}
    (hd : d ≠ 0) (q : ℝ) :
    QEG.PaperII.Quartic.DDstar (innerSL ℝ d) = ‖d‖ ^ 2 ∧
    QEG.PaperII.Quartic.c4 (innerSL ℝ d) = 1 / (2 * ‖d‖ ^ 2) ∧
    leastE d q = 1 / 2 * ‖QEG.PaperII.Quartic.B (innerSL ℝ d) q‖ ^ 2 := by
  have hr : QEG.PaperII.Quartic.rieszVec (innerSL ℝ d) = d := by
    unfold QEG.PaperII.Quartic.rieszVec
    rw [LinearIsometryEquiv.symm_apply_eq]; ext x; simp
  have hD : innerSL ℝ d ≠ 0 := by
    intro h; apply hd
    have := congrArg (fun f => f d) h
    simp only [innerSL_apply_apply, ContinuousLinearMap.zero_apply, real_inner_self_eq_norm_sq] at this
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg d])
  have hDD : QEG.PaperII.Quartic.DDstar (innerSL ℝ d) = ‖d‖ ^ 2 := by
    unfold QEG.PaperII.Quartic.DDstar; rw [hr]
  have hc : QEG.PaperII.Quartic.c4 (innerSL ℝ d) = 1 / (2 * ‖d‖ ^ 2) := by
    unfold QEG.PaperII.Quartic.c4; rw [hDD]
  refine ⟨hDD, hc, ?_⟩
  rw [leastE_eq hd, (QEG.PaperII.Quartic.storage_law hD q).1, hc]

/-- **The quartic storage of the carrier** (CJP Eq. `Hfull`): the stored energy of the record of a site with cell value
`E = τ b_Θ + S` is `H₄ = c₄𝒬²`, `𝒬 = 3τ² + |S|²` the trace–shear record, with `c₄ = 1/(2‖d‖²) > 0` the coefficient of
the initial couplings of the flow; `H₄ ≥ 0`, and `H₄` is homogeneous of degree four in the cell value. -/
theorem full_storage {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : CellStorage 𝒲) (c : Fin 3 → Bool) :
    0 < 1 / (2 * ‖S.d fun _ => false‖ ^ 2) ∧
    ∀ (τ : ℝ) (Sh : Matrix (Fin 3) (Fin 3) ℝ), trace Sh = 0 →
      leastE (S.d c) (recordQ S.shearW (τ • traceB + Sh)) =
        1 / (2 * ‖S.d fun _ => false‖ ^ 2) * (3 * τ ^ 2 + trace (Sh * Shᵀ)) ^ 2 ∧
      0 ≤ leastE (S.d c) (recordQ S.shearW (τ • traceB + Sh)) ∧
      ∀ t : ℝ, leastE (S.d c) (recordQ S.shearW ((t * τ) • traceB + t • Sh)) =
        t ^ 4 * leastE (S.d c) (recordQ S.shearW (τ • traceB + Sh)) := by
  have hpos : 0 < 1 / (2 * ‖S.d fun _ => false‖ ^ 2) := by
    have := norm_pos_iff.2 (S.ne fun _ => false); positivity
  refine ⟨hpos, fun τ Sh hS => ⟨cell_storage h𝒲 S c τ Sh hS, ?_, fun t => ?_⟩⟩
  · rw [cell_storage h𝒲 S c τ Sh hS]; positivity
  · have hS' : trace (t • Sh) = 0 := by rw [trace_smul, hS, smul_zero]
    rw [cell_storage h𝒲 S c (t * τ) (t • Sh) hS', cell_storage h𝒲 S c τ Sh hS]
    simp only [transpose_smul, smul_mul_smul_comm, trace_smul, smul_eq_mul]
    ring

end QEG.Unification.Chain
