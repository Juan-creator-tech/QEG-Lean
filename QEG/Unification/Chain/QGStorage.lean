module

public import QEG.Unification.Chain.PhaseFast
public import QEG.Principle.TraceCellDerived

/-!
# The initial storage of the cell (CJP row 495, `λ_{i,0} = (9, 6, 1)γ₄`; Paper IV Thm. «Stored quartic of the generated
record»; Paper III Thm. 7.5)

**Starting points**: the cell storage of the world (`PhaseFast.CellStorage`: the record of each site is stored on a
scalar port with the least energy, `leastE_eq`, and the shear enters the record with weight one, `oneShear`); the
trace–shear record `recordQ` (Paper III, Theorem 7.5: `recordQ 1 E = (tr E)² + |S|²`).

* `cell_record`: on `E = τ b_Θ + S` (`b_Θ = 1/√3`, `S` traceless), `recordQ 1 E = 3τ² + |S|²`.
* `cell_storage`: the stored energy of a site is `c₄(3τ² + |S|²)²`, on the ray `(9, 6, 1)` of `(τ⁴, τ²|S|², |S|⁴)`.
* `initial_storage`: the initial quartic couplings of the flow, the coefficients of the cell storage in the canonical
  units of the step (`H₄ = ¼ Σ λ_i …`, potential `ν V_sp`), obey `hray` with `γ₄ = 4νc₄`, hence
  `λ_{i,0} = (9, 6, 1)γ₄` (`Principle.initial_quartics`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperI

attribute [local instance] CellStorage.ng CellStorage.ip

/-- **The record of a cell value** `E = τ b_Θ + S`: `recordQ 1 E = 3τ² + |S|²` (Paper III, Theorem 7.5). -/
theorem cell_record (τ : ℝ) (Sh : Matrix (Fin 3) (Fin 3) ℝ) (hS : trace Sh = 0) :
    recordQ 1 (τ • traceB + Sh) = 3 * τ ^ 2 + trace (Sh * Shᵀ) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := by positivity
  have htr : trace (τ • traceB + Sh) = √3 * τ := by
    rw [trace_add, trace_smul, hS, traceB, trace_smul, trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]; field_simp; push_cast; rw [h3]; ring
  have htf : traceFree (τ • traceB + Sh) = Sh := by
    unfold traceFree; rw [htr, traceB, smul_smul]
    have : τ * (1 / √3) = √3 * τ / 3 := by field_simp; rw [h3]
    rw [this]; abel
  rw [recordQ_eq, htr, htf, mul_pow, h3]

/-- **The storage of a site**: `c₄(3τ² + |S|²)²`, with the shear weight one (`oneShear`, the exclusion of Paper III's
Riesz map) and the least storage on the scalar port (`leastE_eq`). -/
theorem cell_storage {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : CellStorage 𝒲) (c : Fin 3 → Bool) (τ : ℝ)
    (Sh : Matrix (Fin 3) (Fin 3) ℝ) (hS : trace Sh = 0) :
    leastE (S.d c) (recordQ S.shearW (τ • traceB + Sh)) =
      1 / (2 * ‖S.d fun _ => false‖ ^ 2) * (3 * τ ^ 2 + trace (Sh * Shᵀ)) ^ 2 := by
  have hW : S.shearW = 1 := by
    have h := one_factor (S.oneShear.single h𝒲) true false
    simpa only [if_true, Bool.false_eq_true, if_false] using h
  rw [hW, leastE_eq (S.ne c), S.coeff h𝒲 c, cell_record τ Sh hS]

/-- **The initial quartic couplings** (CJP row 495; Paper V, the cell potential `ν V_sp` with quartic
`(λ_QEG/4)(3τ² + |S|²)²`, `c₄ = λ_QEG/4`). The initial couplings of the flow are the coefficients of the cell storage in
the canonical units of the step, where the quartic is written `¼ Σ (λ₁ τ⁴ + λ₂ τ²|S|² + λ₃ |S|⁴)` and the potential
carries the factor `ν`: `¼ (λ₁ τ⁴ + λ₂ τ² s + λ₃ s²) = ν · (stored energy)`. Paper V's cell quartic is the stored
quartic `c₄Q_src²` (Def. S1.9, citing Paper II Thms 13.3, 13.5 and Paper IV Props 3.3, 3.6, 3.8), which `cell_storage`
derives from the postulate. Then `hray` holds with `γ₄ = 4νc₄`, and
`λ_{i,0} = (9, 6, 1)γ₄`. -/
theorem initial_storage {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : CellStorage 𝒲) (ν : ℝ) (l0 l1 l2 : ℝ)
    (hcell : ∀ (τ : ℝ) (Sh : Matrix (Fin 3) (Fin 3) ℝ), trace Sh = 0 →
      1 / 4 * (l0 * τ ^ 4 + l1 * τ ^ 2 * trace (Sh * Shᵀ) + l2 * trace (Sh * Shᵀ) ^ 2) =
        ν * leastE (S.d fun _ => false) (recordQ S.shearW (τ • traceB + Sh))) :
    (∀ τ s : ℝ, 0 ≤ s → l0 * τ ^ 4 + l1 * τ ^ 2 * s + l2 * s ^ 2 =
      4 * ν * (1 / (2 * ‖S.d fun _ => false‖ ^ 2)) * (3 * τ ^ 2 + s) ^ 2) ∧
    l0 = 9 * (4 * ν * (1 / (2 * ‖S.d fun _ => false‖ ^ 2))) ∧
    l1 = 6 * (4 * ν * (1 / (2 * ‖S.d fun _ => false‖ ^ 2))) ∧
    l2 = 4 * ν * (1 / (2 * ‖S.d fun _ => false‖ ^ 2)) := by
  set c₄ := 1 / (2 * ‖S.d fun _ => false‖ ^ 2)
  -- a traceless symmetric matrix of norm `s`: `√(s/2) diag(1, -1, 0)`
  have hfam : ∀ s : ℝ, 0 ≤ s → ∃ Sh : Matrix (Fin 3) (Fin 3) ℝ, trace Sh = 0 ∧ trace (Sh * Shᵀ) = s := by
    intro s hs
    refine ⟨Real.sqrt (s / 2) • Matrix.diagonal ![1, -1, 0], ?_, ?_⟩
    · simp [trace_smul, Matrix.trace_diagonal, Fin.sum_univ_three]
    · simp only [transpose_smul, Matrix.diagonal_transpose, smul_mul_smul_comm, Matrix.diagonal_mul_diagonal,
        trace_smul, Matrix.trace_diagonal, Fin.sum_univ_three]
      simp
      rw [div_mul_div_comm, Real.mul_self_sqrt hs, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  have hray : ∀ τ s : ℝ, 0 ≤ s → l0 * τ ^ 4 + l1 * τ ^ 2 * s + l2 * s ^ 2 = 4 * ν * c₄ * (3 * τ ^ 2 + s) ^ 2 := by
    intro τ s hs
    obtain ⟨Sh, h0, hn⟩ := hfam s hs
    have := hcell τ Sh h0
    rw [cell_storage h𝒲 S _ τ Sh h0, hn] at this
    linarith
  have e1 := hray 1 0 le_rfl
  have e2 := hray 0 1 zero_le_one
  have e3 := hray 1 1 zero_le_one
  norm_num at e1 e2 e3
  exact ⟨hray, by linarith, by linarith, by linarith⟩

/-- **The hypothesis `hray` of the flow chain** (`Principle.carrier_iteration_generated`) from the cell storage, at
the scale `4νc₄ = γ₄`; the value `γ₄ = gammaQEG` is the input of row 495 (the quartic scale read from `α_ret`). -/
theorem hray_of_storage {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : CellStorage 𝒲) (ν γ : ℝ) (l : Fin 3 → ℝ)
    (hcell : ∀ (τ : ℝ) (Sh : Matrix (Fin 3) (Fin 3) ℝ), trace Sh = 0 →
      1 / 4 * (l 0 * τ ^ 4 + l 1 * τ ^ 2 * trace (Sh * Shᵀ) + l 2 * trace (Sh * Shᵀ) ^ 2) =
        ν * leastE (S.d fun _ => false) (recordQ S.shearW (τ • traceB + Sh)))
    (hγ : 4 * ν * (1 / (2 * ‖S.d fun _ => false‖ ^ 2)) = γ) :
    ∀ τ s : ℝ, l 0 * τ ^ 4 + l 1 * τ ^ 2 * s + l 2 * s ^ 2 = γ * (3 * τ ^ 2 + s) ^ 2 := by
  obtain ⟨-, h0, h1, h2⟩ := initial_storage h𝒲 S ν (l 0) (l 1) (l 2) hcell
  intro τ s
  rw [h0, h1, h2, hγ]; ring

end QEG.Unification.Chain
