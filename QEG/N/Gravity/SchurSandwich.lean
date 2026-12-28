module

public import Mathlib
public import QEG.FPGeneral

/-!
# Quantum gravity, tanda 13: the Schur sandwich and the irrelevant contraction (Paper V chain)

* `inv_quadratic_antitone`: if `A ≥ A₀ > 0`, then `xᵀ A⁻¹ x ≤ xᵀ A₀⁻¹ x` for every `x`. With
  `A = Q(H - z)Q`, `A₀ = H_{0,Q}` (the quartic is nonnegative and `z ≤ 0`) this bounds the
  omitted Schur term by its free value: `(Wx)ᵀ [Q(H-z)Q]⁻¹ (Wx) ≤ (Wx)ᵀ H_{0,Q}⁻¹ (Wx)`
  (`schur_sandwich`), which is the window bound `Δ₂ B_N²` of Paper V.
* `irrelevant_contraction`: a block map on the irrelevant coordinates whose linear part is
  diagonal with factors of modulus at most `1/4` (the engineering factors `2^{4-2r}`, `r ≥ 3`)
  and whose generated source is `L`-Lipschitz is a contraction of constant `1/4 + L`.
-/

@[expose] public section

namespace QEG.N.Gravity.Sandwich

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem transpose_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) : Mᵀ = M := by
  have := hM.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

omit [DecidableEq n] in
theorem quad_nonneg {M : Matrix n n ℝ} (hM : M.PosSemidef) (z : n → ℝ) : 0 ≤ z ⬝ᵥ (M *ᵥ z) := by
  simpa using hM.dotProduct_mulVec_nonneg z

omit [DecidableEq n] in
/-- Symmetry of the quadratic pairing. -/
theorem pair_symm {M : Matrix n n ℝ} (hM : Mᵀ = M) (v w : n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) :=
  by classical exact QEG.FPGeneral.dot_sym M hM v w

/-- **Variational bound.** For `M > 0` and every `y`: `2 yᵀx - yᵀ M y ≤ xᵀ M⁻¹ x`. -/
theorem variational {M : Matrix n n ℝ} (hM : M.PosDef) (x y : n → ℝ) :
    2 * (y ⬝ᵥ x) - y ⬝ᵥ (M *ᵥ y) ≤ x ⬝ᵥ (M⁻¹ *ᵥ x) := by
  have hT := transpose_of_posDef hM
  have hu : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM.isUnit
  have hMMi : M *ᵥ (M⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv M hu, one_mulVec]
  set w := M⁻¹ *ᵥ x
  have h0 := quad_nonneg hM.posSemidef (y - w)
  have e : (y - w) ⬝ᵥ (M *ᵥ (y - w)) =
      y ⬝ᵥ (M *ᵥ y) - 2 * (y ⬝ᵥ x) + x ⬝ᵥ w := by
    rw [mulVec_sub, hMMi, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have s1 : w ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ x := by rw [pair_symm hT, hMMi]
    rw [s1, dotProduct_comm w x]
    ring
  rw [e] at h0
  linarith

/-- **The inverse is antitone on quadratic forms.** -/
theorem inv_quadratic_antitone {A A₀ : Matrix n n ℝ} (hA : A.PosDef) (hA₀ : A₀.PosDef)
    (hle : (A - A₀).PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A₀⁻¹ *ᵥ x) := by
  have hT := transpose_of_posDef hA
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  set y := A⁻¹ *ᵥ x with hy
  have hAy : A *ᵥ y = x := by rw [hy, mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec]
  have h1 : y ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by rw [hAy, dotProduct_comm]
  have h2 : y ⬝ᵥ (A₀ *ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y) := by
    have := quad_nonneg hle y
    rw [sub_mulVec, dotProduct_sub] at this
    linarith
  have h3 := variational hA₀ x y
  have h4 : y ⬝ᵥ x = x ⬝ᵥ y := dotProduct_comm _ _
  linarith

/-- **The Schur sandwich.** For `A = Q(H-z)Q ≥ A₀ = H_{0,Q} > 0` and any coupling `W = QVP`, the
omitted Schur term is bounded on every retained vector by its free value. -/
theorem schur_sandwich {m : Type*} [Fintype m] {A A₀ : Matrix n n ℝ} (hA : A.PosDef)
    (hA₀ : A₀.PosDef) (hle : (A - A₀).PosSemidef) (W : Matrix n m ℝ) (x : m → ℝ) :
    (W *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ (W *ᵥ x)) ≤ (W *ᵥ x) ⬝ᵥ (A₀⁻¹ *ᵥ (W *ᵥ x)) :=
  inv_quadratic_antitone hA hA₀ hle (W *ᵥ x)

omit [Fintype n] in
/-- `A - A₀` is positive semidefinite when `A = A₀ + V₂ - z` with `V₂ ≥ 0` and `z ≤ 0`. -/
theorem shifted_ge {A₀ V : Matrix n n ℝ} (hV : V.PosSemidef) {z : ℝ} (hz : z ≤ 0) :
    ((A₀ + V - z • (1 : Matrix n n ℝ)) - A₀).PosSemidef := by
  rw [show A₀ + V - z • (1 : Matrix n n ℝ) - A₀ = V + (-z) • (1 : Matrix n n ℝ) by
    rw [neg_smul]; abel]
  exact hV.add (PosSemidef.one.smul (by linarith))

end QEG.N.Gravity.Sandwich

namespace QEG.N.Gravity.Irrelevant

/-- **Contraction of the block map on the irrelevant coordinates.** On the normalized monomial
basis (sup norm), a map `T r = J r + g r` whose linear part is diagonal with factors of modulus at
most `1/4` and whose generated source is `L`-Lipschitz is Lipschitz with constant `1/4 + L`. -/
theorem irrelevant_lipschitz {ι : Type*} [Fintype ι] (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (g : (ι → ℝ) → (ι → ℝ)) (L : NNReal) (hg : LipschitzWith L g) :
    LipschitzWith (1 / 4 + L) (fun r => (fun k => J k * r k) + g r) := by
  have hlin : LipschitzWith (1 / 4 : NNReal) (fun r : ι → ℝ => fun k => J k * r k) := by
    refine LipschitzWith.of_dist_le_mul fun r s => ?_
    rw [dist_pi_le_iff (by positivity)]
    intro k
    have hd : dist (r k) (s k) ≤ dist r s := dist_le_pi_dist r s k
    simp only [Real.dist_eq] at hd ⊢
    rw [← mul_sub, abs_mul]
    push_cast
    calc |J k| * |r k - s k| ≤ 1 / 4 * |r k - s k| := by gcongr; exact hJ k
      _ ≤ 1 / 4 * dist r s := by gcongr
  exact hlin.add hg

/-- **The block map is a contraction** when `1/4 + L < 1`. -/
theorem irrelevant_contracting {ι : Type*} [Fintype ι] (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (g : (ι → ℝ) → (ι → ℝ)) (L : NNReal) (hg : LipschitzWith L g) (hL : (1 / 4 : NNReal) + L < 1) :
    ContractingWith (1 / 4 + L) (fun r => (fun k => J k * r k) + g r) :=
  ⟨hL, irrelevant_lipschitz J hJ g L hg⟩

/-- The engineering factors `2^{4-2r}` of the irrelevant monomials (`r ≥ 3`) have modulus at most
`1/4`. -/
theorem engineering_diag {ι : Type*} (rk : ι → ℕ) (hr : ∀ k, 3 ≤ rk k) :
    ∀ k, |(2 : ℝ) ^ 4 / 2 ^ (2 * rk k)| ≤ 1 / 4 := by
  intro k
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ 6 ≤ 2 ^ (2 * rk k) := pow_le_pow_right₀ (by norm_num) (by have := hr k; omega)
  linarith

end QEG.N.Gravity.Irrelevant

namespace QEG.N.Gravity.Mixing

open Real

/-- The slow second moment of the retained window `U₂(N) = c⁻¹ √(8n(N+1)/g)` for a quartic scale
`g` (Paper V, eq. `qeguvslowmoments`). -/
noncomputable def U2 (c nN g : ℝ) : ℝ := (1 / c) * Real.sqrt (nN / g)

/-- The retained–fast bound `B_N` of Paper V: the quartic prefactor `g_up` (an upper envelope of
the running quartic form) times the fast and slow moments, the slow ones evaluated at a lower
envelope `g_lo`. -/
noncomputable def BN (K Y2 Y3 Y4 c nN g_up g_lo : ℝ) : ℝ :=
  g_up * K * (Y4 / ((4 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * Y2 * U2 c nN g_lo / ((16 : ℕ) : ℝ) +
    Y3 * Real.sqrt (U2 c nN g_lo) / Real.sqrt ((8 : ℕ) : ℝ))

theorem U2_window {c nN g₀ g : ℝ} (hc : 0 < c) (hn : 0 ≤ nN) (hg₀ : 0 < g₀) (hg : g₀ / 2 ≤ g) :
    U2 c nN g ≤ Real.sqrt 2 * U2 c nN g₀ := by
  unfold U2
  have hg0 : 0 < g := by linarith
  have : Real.sqrt (nN / g) ≤ Real.sqrt 2 * Real.sqrt (nN / g₀) := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    calc nN / g ≤ nN / (g₀ / 2) := div_le_div_of_nonneg_left hn (by linarith) hg
      _ = 2 * (nN / g₀) := by field_simp
  have hc' : 0 ≤ 1 / c := by positivity
  calc 1 / c * Real.sqrt (nN / g) ≤ 1 / c * (Real.sqrt 2 * Real.sqrt (nN / g₀)) := by gcongr
    _ = _ := by ring

/-- **The mixing bound under the quartic window.** If the running quartic form stays between
one half and one times its initial scale, then `B_{N,n} ≤ √2 B_{N,0}`. -/
theorem BN_window {K Y2 Y3 Y4 c nN g₀ g_up g_lo : ℝ} (hK : 0 ≤ K) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3)
    (hY4 : 0 ≤ Y4) (hc : 0 < c) (hn : 0 ≤ nN) (hg₀ : 0 < g₀) (_hup0 : 0 ≤ g_up)
    (hup : g_up ≤ g₀) (hlo : g₀ / 2 ≤ g_lo) :
    BN K Y2 Y3 Y4 c nN g_up g_lo ≤ Real.sqrt 2 * BN K Y2 Y3 Y4 c nN g₀ g₀ := by
  unfold BN
  simp only [Nat.cast_ofNat]
  have hu := U2_window hc hn hg₀ hlo
  have hU0 : 0 ≤ U2 c nN g₀ := by unfold U2; positivity
  have hs2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  -- √U₂(g_lo) ≤ √(√2 U₂(g₀)) ≤ √2 √U₂(g₀)
  have h22 : Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    have : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact this
  have hsq : Real.sqrt (U2 c nN g_lo) ≤ Real.sqrt 2 * Real.sqrt (U2 c nN g₀) := by
    calc Real.sqrt (U2 c nN g_lo) ≤ Real.sqrt (Real.sqrt 2 * U2 c nN g₀) :=
          Real.sqrt_le_sqrt hu
      _ = Real.sqrt (Real.sqrt 2) * Real.sqrt (U2 c nN g₀) := Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt 2 * Real.sqrt (U2 c nN g₀) := by gcongr
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hbr : Y4 / 4 + 3 * Y2 * U2 c nN g_lo / 16 + Y3 * Real.sqrt (U2 c nN g_lo) / Real.sqrt 8 ≤
      Real.sqrt 2 * (Y4 / 4 + 3 * Y2 * U2 c nN g₀ / 16 +
        Y3 * Real.sqrt (U2 c nN g₀) / Real.sqrt 8) := by
    have t1 : Y4 / 4 ≤ Real.sqrt 2 * (Y4 / 4) := le_mul_of_one_le_left (by positivity) hs2
    have t2 : 3 * Y2 * U2 c nN g_lo / 16 ≤ Real.sqrt 2 * (3 * Y2 * U2 c nN g₀ / 16) := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 3 * Y2 / 16)
      nlinarith
    have t3 : Y3 * Real.sqrt (U2 c nN g_lo) / Real.sqrt 8 ≤
        Real.sqrt 2 * (Y3 * Real.sqrt (U2 c nN g₀) / Real.sqrt 8) := by
      rw [div_le_iff₀ h8, mul_div_assoc', div_mul_cancel₀ _ h8.ne']
      nlinarith [mul_le_mul_of_nonneg_left hsq hY3]
    nlinarith
  have hbr0 : 0 ≤ Y4 / 4 + 3 * Y2 * U2 c nN g_lo / 16 +
      Y3 * Real.sqrt (U2 c nN g_lo) / Real.sqrt 8 := by unfold U2; positivity
  calc g_up * K * (Y4 / 4 + 3 * Y2 * U2 c nN g_lo / 16 + Y3 * Real.sqrt (U2 c nN g_lo) /
        Real.sqrt 8)
      ≤ g₀ * K * (Real.sqrt 2 * (Y4 / 4 + 3 * Y2 * U2 c nN g₀ / 16 +
          Y3 * Real.sqrt (U2 c nN g₀) / Real.sqrt 8)) := by
        gcongr
    _ = _ := by ring

end QEG.N.Gravity.Mixing
