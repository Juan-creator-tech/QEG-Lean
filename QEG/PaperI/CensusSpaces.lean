module

public import QEG.PaperI.SVTBlocks

/-!
# Supplement S17: the three-dimensional census, as dimensions of spaces

Symmetric matrices are functions on unordered pairs (`symEquiv`), so `dim Sym²(ℝ^k) = C(k+1, 2)`;
the traceless ones are the kernel of the trace (`dim = C(k+1,2) − 1`). At `d = 3`:
`dim Sym²(ℝ^{1,3}) = 10`, `Sym²(ℝ³) = ℝ ⊕ Sym²₀(ℝ³)` with `6 = 1 + 5`, and the transverse traceless
block `Sym²₀` of the transverse plane has dimension `2 = ½(d+1)(d−2)` with complement `8`.
-/

@[expose] public section
open Matrix

namespace QEG.PaperI.Census

/-- The symmetric matrices. -/
def symM (k : ℕ) : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) where
  carrier := {M | Mᵀ = M}
  add_mem' := by intro a b ha hb; simp_all [Matrix.transpose_add]
  zero_mem' := by simp
  smul_mem' := by intro c a ha; simp_all [Matrix.transpose_smul]

/-- Symmetric matrices are functions on unordered pairs. -/
noncomputable def symEquiv (k : ℕ) : symM k ≃ₗ[ℝ] (Sym2 (Fin k) → ℝ) where
  toFun M := fun z => Sym2.lift ⟨fun i j => (M : Matrix _ _ ℝ) i j, fun i j => by
    have := congrFun (congrFun M.2 i) j; simpa [Matrix.transpose_apply] using this.symm⟩ z
  invFun f := ⟨Matrix.of fun i j => f s(i, j), by ext i j; rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, Sym2.eq_swap]⟩
  map_add' M N := by funext z; induction z using Sym2.ind; simp
  map_smul' c M := by funext z; induction z using Sym2.ind; simp
  left_inv M := by ext i j; simp
  right_inv f := by funext z; induction z using Sym2.ind; simp

theorem finrank_symM (k : ℕ) : Module.finrank ℝ (symM k) = (k + 1).choose 2 := by
  rw [(symEquiv k).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin]

/-- The traceless symmetric matrices. -/
def symM0 (k : ℕ) : Submodule ℝ (symM k) := LinearMap.ker ((Matrix.traceLinearMap (Fin k) ℝ ℝ).comp (symM k).subtype)

theorem finrank_symM0 (k : ℕ) (hk : 0 < k) : Module.finrank ℝ (symM0 k) + 1 = (k + 1).choose 2 := by
  have hsurj : Function.Surjective ((Matrix.traceLinearMap (Fin k) ℝ ℝ).comp (symM k).subtype) := by
    intro c
    refine ⟨⟨Matrix.single ⟨0, hk⟩ ⟨0, hk⟩ c, by ext i j; simp only [Matrix.single_apply, Matrix.transpose_apply]; exact if_congr and_comm rfl rfl⟩, ?_⟩
    simp [Matrix.trace_single_eq_same]
  have := LinearMap.finrank_range_add_finrank_ker ((Matrix.traceLinearMap (Fin k) ℝ ℝ).comp (symM k).subtype)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, finrank_symM] at this
  unfold symM0; omega

/-- **Three-dimensional census**: `dim Sym²(ℝ^{1,3}) = 10` and `Sym²(ℝ³) = ℝ ⊕ Sym²₀(ℝ³)`, `6 = 1 + 5`. -/
theorem census_three_finrank :
    Module.finrank ℝ (symM 4) = 10 ∧ Module.finrank ℝ (symM 3) = 6 ∧ Module.finrank ℝ (symM0 3) = 5 := by
  refine ⟨by rw [finrank_symM]; decide, by rw [finrank_symM]; decide, ?_⟩
  have := finrank_symM0 3 (by norm_num)
  have h : (3 + 1).choose 2 = 6 := by decide
  omega

/-- **The pole block and its complement at `d = 3`**: the transverse traceless block is
`Sym²₀` of the transverse plane, of dimension `2 = ½(d+1)(d−2)`, and its complement in
`Sym²(ℝ^{1,3})` has dimension `8`. -/
theorem census_TT : Module.finrank ℝ (symM0 2) = 2 ∧ Module.finrank ℝ (symM 4) - Module.finrank ℝ (symM0 2) = 8 := by
  have h2 := finrank_symM0 2 (by norm_num)
  have h3 : (2 + 1).choose 2 = 3 := by decide
  have h4 : Module.finrank ℝ (symM 4) = 10 := census_three_finrank.1
  omega

/-- The transverse traceless dimension in general: `dim Sym²₀(ℝ^{d−1}) = ½(d+1)(d−2)`. -/
theorem dim_TT (d : ℕ) (hd : 2 ≤ d) : Module.finrank ℝ (symM0 (d - 1)) * 2 = (d + 1) * (d - 2) := by
  have h := finrank_symM0 (d - 1) (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have e1 : e + 2 - 1 = e + 1 := by omega
  have e2 : e + 2 - 2 = e := by omega
  rw [e1] at h; rw [e1, e2]
  have hc : (e + 1 + 1).choose 2 * 2 = (e + 2) * (e + 1) := by
    rw [Nat.choose_two_right]
    have : 2 ∣ (e + 1 + 1) * (e + 1 + 1 - 1) := by
      rw [show e + 1 + 1 - 1 = e + 1 by omega]
      exact (Nat.even_mul_pred_self (e + 2)).two_dvd
    rw [Nat.div_mul_cancel this, show e + 1 + 1 - 1 = e + 1 by omega]
  nlinarith [hc, h]

end QEG.PaperI.Census
