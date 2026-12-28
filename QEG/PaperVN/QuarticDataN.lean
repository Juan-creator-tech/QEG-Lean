module

public import Mathlib
public import QEG.PaperVN.RunningDomN
public import QEG.UnifN.QGRemainderSources

/-!
# Paper V: the cell quartic as data for the realization of the remainder

The bounds on the higher-order parts (`remainder_cells`, `remainder_dressed`, `mass_lip_point`,
`FastPointData`) use the cell quartic `V`, its derivatives `H₁`, `H₂` along a retained direction, and
only the following of their properties: the pointwise envelopes (constants `81/2`, `81`, `729/8` at
scale `q`), the absolute envelopes `|V| ≤ (9q/4) Ysq²`, `|H₂| ≤ (27q/8) Ysq`, nonnegativity, convexity
and parity of `V` and `H₂`, and the domination `|H₁| ≤ (9q/(2√8 t)) Ysq + (2tK/√8) V`.
`QuarticData q` bundles them; `rankOne` is the source quartic (`K = 1`), `running` the quartic of a step
of the flow inside the fine window (`K = 1/m`, `m = min(A, B, C)`).
-/

@[expose] public section

open Finset Matrix

namespace QEG.PaperVN.QuarticData

open QEG.PaperVN.RunningQuartic

/-- The cell quartic with the properties used by the remainder bounds. -/
structure QuarticData (q : ℝ) where
  V : (Fin 8 → Fin 6 → ℝ) → ℝ
  H1 : (Fin 6 → ℝ) → (Fin 8 → Fin 6 → ℝ) → ℝ
  H2 : (Fin 6 → ℝ) → (Fin 8 → Fin 6 → ℝ) → ℝ
  K : ℝ
  hK1 : 1 ≤ K
  hK : K ≤ 1.3
  V_nonneg : ∀ y, 0 ≤ V y
  V_convex : ConvexOn ℝ Set.univ V
  V_sq_pt : ∀ y, V y ^ 2 ≤ 81 / 2 * q ^ 2 * ∑ c, QEG.UnifN.cellSq (y c) ^ 4
  V_abs : ∀ y, |V y| ≤ 9 * q / 4 * QEG.PaperVN.FastSector.Ysq y ^ 2
  H1_sq_pt : ∀ e, e ⬝ᵥ e = 1 → ∀ y, H1 e y ^ 2 ≤ 81 * q ^ 2 * ∑ c, QEG.UnifN.cellSq (y c) ^ 3
  H1_dom : ∀ e, e ⬝ᵥ e = 1 → ∀ t, 0 < t → ∀ y,
    |H1 e y| ≤ 9 * q / (2 * √8 * t) * QEG.PaperV.FastRealization.Ysq y + 2 * t * K / √8 * V y
  H2_sq_pt : ∀ e, e ⬝ᵥ e = 1 → ∀ y, H2 e y ^ 2 ≤ 729 / 8 * q ^ 2 * ∑ c, QEG.UnifN.cellSq (y c) ^ 2
  H2_abs : ∀ e, e ⬝ᵥ e = 1 → ∀ y, |H2 e y| ≤ 27 * q / 8 * QEG.PaperVN.FastSector.Ysq y
  H2_nonneg : ∀ e y, 0 ≤ H2 e y
  H2_sq_convex : ∀ e, ConvexOn ℝ Set.univ (fun y => H2 e y ^ 2)
  H2_even : ∀ e y, H2 e (-y) = H2 e y

/-- **The source quartic** as quartic data. -/
noncomputable def rankOne (κ q : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hq : 0 < q) : QuarticData q where
  V := QEG.PaperVN.FastSector.V0 κ q
  H1 := QEG.PaperVN.FastSector.H1 κ q
  H2 := QEG.PaperVN.FastSector.H2 κ q
  K := 1
  hK1 := le_rfl
  hK := by norm_num
  V_nonneg := QEG.PaperVN.FastRealization.V0_nonneg κ q hq.le
  V_convex := QEG.UnifN.V0_convex κ q h0 h3 hq.le
  V_sq_pt := QEG.UnifN.V0_sq_pt κ q h0 h3
  V_abs := QEG.PaperVN.FastSector.V0_bound κ q h0 h3 hq.le
  H1_sq_pt := fun e he => QEG.UnifN.H1_sq_pt κ q h0 h3 e he
  H1_dom := fun e he t ht y => by
    simpa using QEG.PaperVN.FastRealization.H1_dom κ q h0 h3 hq e he ht y
  H2_sq_pt := fun e he => QEG.UnifN.H2_sq_pt κ q h0 h3 e he
  H2_abs := fun e he => QEG.PaperVN.FastSector.H2_bound κ q h0 h3 hq.le e he
  H2_nonneg := QEG.UnifN.H2_nonneg κ q h0 h3 hq.le
  H2_sq_convex := QEG.UnifN.H2_sq_convex κ q h0 h3 hq.le
  H2_even := QEG.UnifN.H2_even κ q

/-- absolute envelope of the running quartic -/
theorem V0r_abs {A B C κ q : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hq : 0 ≤ q) (y : Fin 8 → Fin 6 → ℝ) :
    |V0r A B C κ q y| ≤ 9 * q / 4 * QEG.PaperVN.FastSector.Ysq y ^ 2 := by
  rw [abs_of_nonneg (V0r_nonneg hA hA1 hB hB1 hC hC1 h0 hq y)]
  unfold V0r QEG.PaperVN.FastSector.Ysq
  have hc : ∀ c, qcell A B C κ (y c) ≤ 9 * ((y c ⬝ᵥ y c) * ∑ c', y c' ⬝ᵥ y c') := by
    intro c
    obtain ⟨-, u⟩ := qcell_le hA hA1 hB hB1 hC hC1 h0 (y c)
    obtain ⟨Q0, Q1⟩ := cell_Q_le h0 h3 (y c)
    unfold QEG.UnifN.cellSq at Q1
    have hq' : y c ⬝ᵥ y c ≤ ∑ c', y c' ⬝ᵥ y c' := Finset.single_le_sum (f := fun c => y c ⬝ᵥ y c)
      (fun c _ => QEG.PaperVN.FastSector.dot_self_nonneg _) (Finset.mem_univ c)
    have hp := QEG.PaperVN.FastSector.dot_self_nonneg (y c)
    have h2 : (pp (y c) + ss κ (y c)) ^ 2 ≤ (3 * (y c ⬝ᵥ y c)) ^ 2 := pow_le_pow_left₀ Q0 Q1 2
    have := mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 9 * (y c ⬝ᵥ y c))
    nlinarith
  have := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hc c
  rw [← Finset.mul_sum, ← Finset.sum_mul] at this
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ q / 4)
  nlinarith

/-- absolute envelope of the second derivative of the running quartic -/
theorem H2r_abs {A B C κ q : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hq : 0 ≤ q) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    (y : Fin 8 → Fin 6 → ℝ) :
    |H2r A B C κ q e y| ≤ 27 * q / 8 * QEG.PaperVN.FastSector.Ysq y := by
  obtain ⟨d0, d1⟩ := cell_Q_le h0 h3 (dir8 e)
  unfold QEG.UnifN.cellSq at d1
  rw [dir8_sq e he] at d1
  have hb : ∀ c, |qcell2 A B C κ (y c) (dir8 e)| ≤ 27 / 2 * (y c ⬝ᵥ y c) := by
    intro c
    have l := qcell2_le hA hA1 hB hB1 hC hC1 h0 (y c) (dir8 e)
    obtain ⟨Q0, Q1⟩ := cell_Q_le h0 h3 (y c)
    have hX := Xabs_sq h0 h3 (y c) (dir8 e)
    rw [dir8_sq e he] at hX
    have hv := QEG.PaperVN.FastSector.dot_self_nonneg (y c)
    unfold QEG.UnifN.cellSq at Q1
    have := mul_le_mul Q1 d1 d0 (by positivity)
    nlinarith
  unfold H2r QEG.PaperVN.FastSector.Ysq
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q / 4)]
  have := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hb c)
  rw [← Finset.mul_sum] at this
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ q / 4)
  linarith

/-- **The running quartic of a step** as quartic data: factors `m ≤ A, B, C ≤ 1`, `B² ≤ 3AC`, `1/m ≤ 1.3`. -/
noncomputable def running (A B C κ q m : ℝ) (hm : 0 < m) (hmA : m ≤ A) (hmB : m ≤ B) (hmC : m ≤ C)
    (hA1 : A ≤ 1) (hB1 : B ≤ 1) (hC1 : C ≤ 1) (hBC : B ^ 2 ≤ 3 * A * C) (hm13 : 1 / m ≤ 1.3)
    (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hq : 0 < q) : QuarticData q where
  V := V0r A B C κ q
  H1 := H1r A B C κ q
  H2 := H2r A B C κ q
  K := 1 / m
  hK1 := by rw [le_div_iff₀ hm]; linarith
  hK := hm13
  V_nonneg := V0r_nonneg (hm.le.trans hmA) hA1 (hm.le.trans hmB) hB1 (hm.le.trans hmC) hC1 h0 hq.le
  V_convex := V0r_convex (hm.trans_le hmA) (hm.le.trans hmB) h0 hBC hq.le
  V_sq_pt := V0r_sq_pt (hm.le.trans hmA) hA1 (hm.le.trans hmB) hB1 (hm.le.trans hmC) hC1 h0 h3
  V_abs := V0r_abs (hm.le.trans hmA) hA1 (hm.le.trans hmB) hB1 (hm.le.trans hmC) hC1 h0 h3 hq.le
  H1_sq_pt := fun e he => H1r_sq_pt (hm.le.trans hmA) hA1 (hm.le.trans hmB) hB1 (hm.le.trans hmC) hC1 h0 h3 e he
  H1_dom := fun e he t ht y => by
    have := H1r_dom hm hmA hmB hmC hA1 hB1 hC1 h0 h3 hq e he ht y
    have e2 : 2 * t / (√8 * m) = 2 * t * (1 / m) / √8 := by field_simp
    rw [e2] at this; exact this
  H2_sq_pt := fun e he => H2r_sq_pt (hm.le.trans hmA) hA1 (hm.le.trans hmB) hB1 (hm.le.trans hmC) hC1 h0 h3 e he
  H2_abs := fun e he => H2r_abs (hm.le.trans hmA) hA1 (hm.le.trans hmB) hB1 (hm.le.trans hmC) hC1 h0 h3 hq.le e he
  H2_nonneg := fun e => H2r_nonneg (hm.trans_le hmA) (hm.le.trans hmB) h0 hBC hq.le e
  H2_sq_convex := fun e => H2r_sq_convex (hm.trans_le hmA) (hm.le.trans hmB) h0 hBC hq.le e
  H2_even := H2r_even A B C κ q

end QEG.PaperVN.QuarticData
