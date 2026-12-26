module

public import QEG.PaperII.ScalingGluing

@[expose] public section

/-!
# Paper III, §4: the laboratory-dimension quotient and the degree ledger (Theorems 4.1, 4.2)

The laboratory lattice `𝒟_lab = ℤ⟨L, T, M, Q, Θ⟩` is `Fin 5 → ℤ` (exponents of length, time, mass,
charge, temperature). An intrinsic degree is an additive map `φ : 𝒟_lab → ℤ`.

* On the mechanical sublattice `φ` is the rank-one grading `π_QEG` of Paper I (row 3645, F;
  `piQEG`): `φ(L^a T^b M^c) = a + b + c`.
* Charge is the transported carrier coordinate, a carrier increment, so `φ(Q) = 1`
  (Supplement, degree ledger, «Current» and «Charge»).
* The trace response `F_T` is a ratio of two compliances on one line, so its intrinsic degree is
  zero; with `k_tr = (μ/c²) F_T` this fixes `φ(Θ) = 1` (Supplement, «Charge and temperature»).

Then `φ` is the sum of the exponents (`lab_quotient`), and every entry of the degree ledger and of
the table of Theorem 4.2 follows (`degree_table`).
-/

namespace QEG.PaperIII.Lab

/-- exponent vector `L^a T^b M^c Q^q Θ^θ` -/
def dim (a b c q θ : ℤ) : Fin 5 → ℤ := ![a, b, c, q, θ]

/-- the laboratory dimension of the trace response `F_T = k_tr c² / μ`, with
`k_tr = M L² T⁻² Θ⁻¹`, `c = L T⁻¹`, `μ = M L Q⁻²` -/
def dimFT : Fin 5 → ℤ := dim 2 (-2) 1 0 (-1) + 2 • dim 1 (-1) 0 0 0 - dim 1 0 1 (-2) 0

/-- **The laboratory-dimension quotient** (Theorem 4.2). -/
theorem lab_quotient (φ : (Fin 5 → ℤ) →+ ℤ)
    (hmech : ∀ a b c : ℤ, φ (dim a b c 0 0) = PaperII.Scaling.piQEG (a, b, c))
    (hQ : φ (dim 0 0 0 1 0) = 1) (hFT : φ dimFT = 0) (a b c q θ : ℤ) :
    φ (dim a b c q θ) = a + b + c + q + θ := by
  have hsplit : ∀ a b c q θ : ℤ, dim a b c q θ = dim a b c 0 0 + q • dim 0 0 0 1 0 +
      θ • dim 0 0 0 0 1 := by
    intro a b c q θ; ext i; fin_cases i <;> simp [dim]
  have hm : ∀ a b c : ℤ, φ (dim a b c 0 0) = a + b + c := by
    intro a b c; rw [hmech]; rfl
  have hΘ : φ (dim 0 0 0 0 1) = 1 := by
    have e : dimFT = dim 3 (-4) 0 0 0 + 2 • dim 0 0 0 1 0 - dim 0 0 0 0 1 := by
      ext i; fin_cases i <;> simp [dimFT, dim]
    rw [e, map_sub, map_add, map_nsmul, hm, hQ] at hFT
    simp at hFT; linarith
  rw [hsplit, map_add, map_add, map_zsmul, map_zsmul, hm, hQ, hΘ]
  simp

/-- **The degree table** (Theorems 4.1 and 4.2): `c, μ, ε, Z, K_e, k_tr, G` have degree zero,
`ħ` degree two, the charge degree one, frequency `−1`, curvature `−2`. -/
theorem degree_table (φ : (Fin 5 → ℤ) →+ ℤ)
    (hmech : ∀ a b c : ℤ, φ (dim a b c 0 0) = PaperII.Scaling.piQEG (a, b, c))
    (hQ : φ (dim 0 0 0 1 0) = 1) (hFT : φ dimFT = 0) :
    φ (dim 1 (-1) 0 0 0) = 0 ∧ φ (dim 1 0 1 (-2) 0) = 0 ∧ φ (dim (-3) 2 (-1) 2 0) = 0 ∧
    φ (dim 2 (-1) 1 (-2) 0) = 0 ∧ φ (dim 3 (-2) 1 (-2) 0) = 0 ∧ φ (dim 2 (-2) 1 0 (-1)) = 0 ∧
    φ (dim 3 (-2) (-1) 0 0) = 0 ∧ φ (dim 2 (-1) 1 0 0) = 2 ∧ φ (dim 0 0 0 1 0) = 1 ∧
    φ (dim 0 (-1) 0 0 0) = -1 ∧ φ (dim (-2) 0 0 0 0) = -2 ∧ φ (dim 2 (-2) 1 0 0) = 1 ∧
    φ (dim 1 (-1) 1 0 0) = 1 := by
  have h := lab_quotient φ hmech hQ hFT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h] <;> norm_num

/-- non-vacuity: the sum of exponents satisfies the hypotheses -/
theorem lab_nonvacuous :
    ∃ φ : (Fin 5 → ℤ) →+ ℤ, (∀ a b c : ℤ, φ (dim a b c 0 0) = PaperII.Scaling.piQEG (a, b, c)) ∧
      φ (dim 0 0 0 1 0) = 1 ∧ φ dimFT = 0 := by
  let φ : (Fin 5 → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ i, v i, map_zero' := by simp,
      map_add' := fun x y => by simp [Finset.sum_add_distrib] }
  refine ⟨φ, fun a b c => ?_, ?_, ?_⟩
  · simp [φ, dim, Fin.sum_univ_five, PaperII.Scaling.piQEG]
  · simp [φ, dim, Fin.sum_univ_five]
  · simp [φ, dimFT, dim, Fin.sum_univ_five]

end QEG.PaperIII.Lab
