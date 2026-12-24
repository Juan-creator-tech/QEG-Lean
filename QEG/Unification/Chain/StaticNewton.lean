module

public import QEG.Unification.Chain.Modulus
public import QEG.Unification.Chain.Constants
public import QEG.PaperI.StaticTailExample

/-!
# The Newton coefficient of the static limit of the joint action (Theorem 5.1, the tensor coefficient)

**Starting points**: the coefficient of the curvature as the modulus of the response (`modulus`), the universal infrared
static Green tail of the realization (Paper I, `StaticTail.green_tail`), the Fierz–Pauli form on the static TT block
(`StaticTail.lgen_tt`), the constants of the joint action (`newtonG`).

* `symbol_density`: the symbol of a density is fixed by its density symbol.
* `static_stiffness`: on the flat realization of signs `(s, −s, −s, −s)`, the static TT stiffness of the realization is
  `s c / 2`.
* `static_newton`: the static field of a source of compact support has the tail `φ = Q₀/(8πz r)` with `z = |c|/2`; hence
  `|G_N| = (c_l³/4) · 1/(8πz)`: the Newton coefficient of the joint action is the coefficient of the static Green tail
  of the carrier, in the unit `c_l`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperI.StaticTail QEG.PaperI.Symplectic AnalyticRealization

local notation "N2" => Fintype.card (Idx 2 × Idx 2)

variable {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- the symbol of a density is fixed by its density symbol -/
theorem symbol_density {n : ℕ} {cd₁ cd₂ : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
    Fin (Fintype.card (Idx n × Idx n)) → ℝ} (h : densitySym cd₁ = densitySym cd₂) (k : Idx n → ℝ)
    (H : Matrix (Idx n) (Idx n) ℝ) : symbolQ (c6 cd₁) k H = symbolQ (c6 cd₂) k H := by
  have h1 := pair_density cd₁ (WithLp.toLp 2 k) H
  have h2 := pair_density cd₂ (WithLp.toLp 2 k) H
  rw [h] at h1
  exact_mod_cast h1.symm.trans h2

/-- a static TT test pair: the covector `e₁` and the strain `e₂ ⊗ e₂ − e₃ ⊗ e₃` -/
theorem static_tt_pair (e : Idx 2 ≃ Fin 4) :
    let k : Idx 2 → ℝ := Pi.single (e.symm 1) 1
    let H : Matrix (Idx 2) (Idx 2) ℝ := Matrix.single (e.symm 2) (e.symm 2) 1 - Matrix.single (e.symm 3) (e.symm 3) 1
    k (e.symm 0) = 0 ∧ (∀ i j, H i j = H j i) ∧ (∀ i, H i (e.symm 0) = 0) ∧ ∑ i, H i i = 0 ∧
      (∀ i, ∑ j, H i j * k j = 0) ∧ Hᵀ = H ∧ 0 < ∑ i, k i ^ 2 ∧ 0 < ∑ i, ∑ j, H i j ^ 2 := by
  intro k H
  have e01 : e.symm 0 ≠ e.symm 1 := fun h => by simpa using e.symm.injective h
  have e02 : e.symm 0 ≠ e.symm 2 := fun h => by simpa using e.symm.injective h
  have e03 : e.symm 0 ≠ e.symm 3 := fun h => by simpa using e.symm.injective h
  have e12 : e.symm 1 ≠ e.symm 2 := fun h => by simpa using e.symm.injective h
  have e13 : e.symm 1 ≠ e.symm 3 := fun h => by simpa using e.symm.injective h
  have e23 : e.symm 2 ≠ e.symm 3 := fun h => by simpa using e.symm.injective h
  have hH : ∀ i j, H i j = (if i = e.symm 2 ∧ j = e.symm 2 then 1 else 0) - (if i = e.symm 3 ∧ j = e.symm 3 then 1 else 0) :=
    fun i j => by simp only [H, Matrix.sub_apply, Matrix.single_apply]; congr 1 <;> simp only [eq_comm]
  have hsym : ∀ i j, H i j = H j i := fun i j => by
    rw [hH, hH]; congr 1 <;> simp only [and_comm]
  refine ⟨?_, hsym, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [k, Pi.single_apply, e01]
  · intro i; rw [hH]; simp [Ne.symm e02, Ne.symm e03]
  · simp only [hH]
    rw [Finset.sum_sub_distrib]
    simp
  · intro i
    rw [Finset.sum_eq_single (e.symm 1) (fun j _ hj => by simp [k, hj]) (by simp)]
    rw [hH]; simp [k, e12.symm, e13.symm]
  · ext i j; rw [transpose_apply]; exact hsym j i
  · have h1 : k (e.symm 1) ^ 2 ≤ ∑ i, k i ^ 2 :=
      Finset.single_le_sum (f := fun i => k i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
    have : k (e.symm 1) = 1 := by simp [k]
    rw [this] at h1; linarith
  · have h1 : H (e.symm 2) (e.symm 2) ^ 2 ≤ ∑ j, H (e.symm 2) j ^ 2 :=
      Finset.single_le_sum (f := fun j => H (e.symm 2) j ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
    have h2 : ∑ j, H (e.symm 2) j ^ 2 ≤ ∑ i, ∑ j, H i j ^ 2 :=
      Finset.single_le_sum (f := fun i => ∑ j, H i j ^ 2) (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)
    have : H (e.symm 2) (e.symm 2) = 1 := by rw [hH]; simp [e23]
    rw [this] at h1; linarith


/-- **The static TT stiffness of the realization is `s c/2`**, from the postulate: on the flat realization of signs
`(s, −s, −s, −s)` the symbol of the realization is `2π²√|G| c` times the Fierz–Pauli form (`modulus`), which on a static
TT pair is `s|k|²|H|²` (`lgen_tt`); the static TT stiffness `z` of Paper I gives `z (2π)²|k|²|H|²`. -/
theorem static_stiffness {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (R : PrimitiveRealization hODE M 2) (e : Idx 2 ≃ Fin 4)
    (J : JointCarrier 𝒲 R.toFlatRealization e) {s c z θ : ℝ} (hs : s = 1 ∨ s = -1)
    (hG : R.G = diagonal fun i => if i = e.symm 0 then s else -s) (hflat : OnSheet s (flatG R.toFlatRealization e))
    (h : Selected J.𝓛 s c z θ) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2)))
    {cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hcd : densitySym cd = R.K) {zz : ℝ} (hS : Stiffness cd e zz) : zz = s * c / 2 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨cd', hcd', hmod⟩ := modulus h𝒲 R e J hs2 hflat h hFFT hU
  obtain ⟨hk0, hsym, hH0, htr, hdiv, hT, hkp, hHp⟩ := static_tt_pair e
  set k : Idx 2 → ℝ := Pi.single (e.symm 1) 1
  set H : Matrix (Idx 2) (Idx 2) ℝ := Matrix.single (e.symm 2) (e.symm 2) 1 - Matrix.single (e.symm 3) (e.symm 3) 1
  set σ : Idx 2 → ℝ := fun i => if i = e.symm 0 then s else -s
  have hσσ : ∀ i, σ i * σ i = 1 := fun i => by
    simp only [σ]; split_ifs <;> nlinarith
  have hinv : R.G⁻¹ = diagonal σ := by
    rw [hG]; exact Matrix.inv_eq_left_inv (by rw [diagonal_mul_diagonal]; ext i j; simp [diagonal_apply, hσσ, Matrix.one_apply])
  have hdet : Real.sqrt |R.G.det| = 1 := by
    rw [hG, det_diagonal, Finset.abs_prod]
    have : ∀ i, |σ i| = 1 := fun i => by
      simp only [σ]; split_ifs <;> rcases hs with rfl | rfl <;> norm_num
    simp [this]
  have e1 := hS k H hk0 hsym hH0 htr hdiv
  have e2 := hmod k H hT
  rw [symbol_density (hcd.trans hcd'.symm), e2, hinv, hdet, lgen_tt hs (e.symm 0) k hk0 H hsym hH0 htr hdiv] at e1
  have hA : 0 < (∑ i, k i ^ 2) * ∑ i, ∑ j, H i j ^ 2 := mul_pos hkp hHp
  have hp := Real.pi_pos
  have : (zz * 4 * Real.pi ^ 2 - 2 * Real.pi ^ 2 * c * s) * ((∑ i, k i ^ 2) * ∑ i, ∑ j, H i j ^ 2) = 0 := by
    linear_combination -e1
  rcases mul_eq_zero.1 this with h1 | h1
  · have : zz = s * c / 2 := by field_simp at h1 ⊢; nlinarith [sq_pos_of_pos hp]
    exact this
  · linarith


/-- **The Newton coefficient of the joint action is the coefficient of the static Green tail**, from the postulate: the
static field of every source of compact support has the tail `φ = Q₀/(8πz r) + O(r⁻²)` (Paper I, `green_tail`) with
`z = |c|/2` (`static_stiffness`), so `|G_N| = (c_l³/4) · 1/(8πz)`: in the unit `c_l` the constant `G_N` of the
Einstein–Hilbert density is the coefficient with which a static source fixes its field at large distance. -/
theorem static_newton (hWL : PaperI.Cited.WeylLiouville) {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate)
    (R : PrimitiveRealization hODE M 2) (e : Idx 2 ≃ Fin 4) (J : JointCarrier 𝒲 R.toFlatRealization e) {s c z θ : ℝ}
    (hs : s = 1 ∨ s = -1) (hG : R.G = diagonal fun i => if i = e.symm 0 then s else -s)
    (hflat : OnSheet s (flatG R.toFlatRealization e)) (h : Selected J.𝓛 s c z θ) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) (cl : ℝ) :
    ∃ cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ, densitySym cd = R.K ∧ ∃ zt : ℝ, 0 < zt ∧ zt = |c| / 2 ∧
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Stiffness cd e (ε * zt) ∧
      (∀ (h : ST → Fin N2 → ℝ) (Rr : ℝ), 0 < Rr → Response cd e h Rr →
        ∃ B : ℝ, ∀ x, 2 * Rr < ‖x‖ → |phi e h x - (∫ y, ε * staticRho cd e h y) / (8 * Real.pi * zt * ‖x‖)| ≤ B / ‖x‖ ^ 2) ∧
      |newtonG s c cl| = |cl| ^ 3 / 4 * (1 / (8 * Real.pi * zt)) := by
  obtain ⟨cd, hcd, zt, hzt, ε, hε, hSt, htail, -⟩ := green_tail hWL R hFFT hU e hs hG
  have hst := static_stiffness h𝒲 R e J hs hG hflat h hFFT hU hcd hSt
  have hzc : zt = |c| / 2 := by
    have : |ε * zt| = |s * c / 2| := by rw [hst]
    rw [abs_mul, abs_div, abs_mul] at this
    have he : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [he, hs1, abs_of_pos hzt] at this
    norm_num at this; linarith
  refine ⟨cd, hcd, zt, hzt, hzc, ε, hε, hSt, htail, ?_⟩
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc : c ≠ 0 := by intro h0; rw [h0] at hzc; simp at hzc; linarith
  have hp := Real.pi_pos
  rw [hzc, newtonG, abs_div, abs_mul, abs_neg, hs1, abs_mul, abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16),
    abs_of_pos hp]
  have : 0 < |c| := abs_pos.2 hc
  field_simp; ring

end QEG.Unification.Chain
