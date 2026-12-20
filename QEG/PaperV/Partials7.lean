module

public import Mathlib

/-!
# Paper V: completion of partially formalized statements (seventh batch)

* Exact spatial–temporal factorization (Supp. Lemma `lem:qeguvmixedblockdecoupling`):
  `kronecker_sum_eigen`, `temporal_gap`.
* Unique massless TT representation (Supp. Thm. `thm:qeguniqueTT`): `ePlus`, `eCross`, `rot3`,
  `tt_two_dim`, `tt_helicity_two`, `no_invariant_tt`, `retained_trace_gap`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperV.Partials

/-! ## Exact spatial–temporal factorization (Supp. Lemma `lem:qeguvmixedblockdecoupling`) -/

/-- **Kronecker sum**: with no mixed term, `H_car = H_sp ⊗ 1 + 1 ⊗ H_t` acts on a product of
eigenvectors with the sum of the eigenvalues; the temporal factor contributes its own levels,
`|σ| E_*²` in squared frequency on the character `σ` (`edgeLap_walsh` with edge weight ¼ and
kinetic weight ½), hence the gap `E_*` on every nonzero character. -/
theorem kronecker_sum_eigen {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (v : m → ℝ) (w : n → ℝ) (a b : ℝ)
    (hv : A *ᵥ v = a • v) (hw : B *ᵥ w = b • w) :
    (kroneckerMap (· * ·) A (1 : Matrix n n ℝ) + kroneckerMap (· * ·) (1 : Matrix m m ℝ) B) *ᵥ
      (fun p : m × n => v p.1 * w p.2) = (a + b) • (fun p : m × n => v p.1 * w p.2) := by
  funext ⟨i, j⟩
  have hv' := congrFun hv i
  have hw' := congrFun hw j
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hv' hw' ⊢
  simp only [Matrix.add_apply, kroneckerMap_apply, add_mul, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have e2 : (∑ x, ∑ x_1, if i = x then B j x_1 * (v x * w x_1) else 0) =
      ∑ x_1, B j x_1 * (v i * w x_1) := by
    rw [Finset.sum_comm]; simp
  have e1 : ∑ x, A i x * (v x * w j) = a * (v i * w j) := by
    calc ∑ x, A i x * (v x * w j) = (∑ x, A i x * v x) * w j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = a * (v i * w j) := by rw [hv']; ring
  have e3 : ∑ x_1, B j x_1 * (v i * w x_1) = b * (v i * w j) := by
    calc ∑ x_1, B j x_1 * (v i * w x_1) = v i * ∑ x_1, B j x_1 * w x_1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = b * (v i * w j) := by rw [hw']; ring
  rw [e2, e1, e3]

/-- The temporal factor's gap: with kinetic weight `½` and edge weight `¼`, the squared frequency of
the character `σ` is `¼ · 2|σ| / ½ = |σ|`; the smallest nonzero value is `1`, i.e. the gap `E_*`. -/
theorem temporal_gap (w : ℕ) (hw : 1 ≤ w) : 1 ≤ (1 / 4 * (2 * w)) / (1 / 2 : ℝ) := by
  have : (1:ℝ) ≤ w := by exact_mod_cast hw
  rw [le_div_iff₀ (by norm_num)]; linarith

/-! ## Unique massless TT representation (Supp. Thm. `thm:qeguniqueTT`) -/

/-- The TT basis for `n = e₃`. -/
noncomputable def ePlus : Matrix (Fin 3) (Fin 3) ℝ := !![1 / √2, 0, 0; 0, -1 / √2, 0; 0, 0, 0]
noncomputable def eCross : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / √2, 0; 1 / √2, 0, 0; 0, 0, 0]

/-- The rotation by `θ` about `e₃`. -/
noncomputable def rot3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- **Constraint quotient**: a symmetric traceless strain transverse to `n = e₃` is a combination of
`e⁺` and `e^×`; the TT(n) block has polarization dimension two. -/
theorem tt_two_dim (S : Matrix (Fin 3) (Fin 3) ℝ) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hn : S *ᵥ ![0, 0, 1] = 0) :
    S = (√2 * S 0 0) • ePlus + (√2 * S 0 1) • eCross := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : (√2 : ℝ) ≠ 0 := by positivity
  have n0 := congrFun hn 0; have n1 := congrFun hn 1; have n2 := congrFun hn 2
  simp [mulVec, dotProduct, Fin.sum_univ_three] at n0 n1 n2
  have s10 : S 1 0 = S 0 1 := by have := congrFun (congrFun hs 0) 1; simpa using this
  have s20 : S 2 0 = S 0 2 := by have := congrFun (congrFun hs 0) 2; simpa using this
  have s21 : S 2 1 = S 1 2 := by have := congrFun (congrFun hs 1) 2; simpa using this
  simp [Matrix.trace, Fin.sum_univ_three] at ht
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ePlus, eCross] <;> (try field_simp) <;> (try linarith [s10, s20, s21])

/-- **Helicity two**: the rotation by `θ` about `n` maps `e⁺` to `cos 2θ e⁺ + sin 2θ e^×`. -/
theorem tt_helicity_two (θ : ℝ) :
    rot3 θ * ePlus * (rot3 θ)ᵀ = Real.cos (2 * θ) • ePlus + Real.sin (2 * θ) • eCross := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have hc := Real.sin_sq_add_cos_sq θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot3, ePlus, eCross, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> nlinarith [hc]

/-- **No TT pole from the compact phase block**: the phase block is rotation invariant (helicity
zero), and no nonzero TT strain is fixed by the rotations about `n`; hence no equivariant map carries
the phase block into the TT block. -/
theorem no_invariant_tt (α β : ℝ)
    (hinv : ∀ θ, rot3 θ * (α • ePlus + β • eCross) * (rot3 θ)ᵀ = α • ePlus + β • eCross) :
    α = 0 ∧ β = 0 := by
  have h := hinv (Real.pi / 2)
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [rot3, ePlus, eCross, Matrix.mul_apply, Fin.sum_univ_three] at h00 h01
  have hs2 : (0:ℝ) < √2 := by positivity
  constructor
  · rcases h00 with h | h
    · exfalso
      have e : (-1:ℝ) / √2 = -(√2)⁻¹ := by rw [neg_div, one_div]
      have : (0:ℝ) < (√2)⁻¹ := by positivity
      linarith
    · exact h
  · have : β * (√2)⁻¹ = 0 := by linarith
    simpa [hs2.ne'] using this

/-- **The retained trace gap**: with `ν ∈ [2.1922, 2.1923]·10⁻⁵²`,
`√(3ν) ∈ [2.5644, 2.5646]·10⁻²⁶`. -/
theorem retained_trace_gap (ν : ℝ) (h1 : 2.1922e-52 ≤ ν) (h2 : ν ≤ 2.1923e-52) :
    2.5644e-26 ≤ √(3 * ν) ∧ √(3 * ν) ≤ 2.5646e-26 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  · rw [Real.sqrt_le_left (by norm_num)]; nlinarith

end QEG.PaperV.Partials
