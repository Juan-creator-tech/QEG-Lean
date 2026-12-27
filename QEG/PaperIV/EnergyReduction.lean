module

public import Mathlib
public import QEG.PaperIV.RotationScalar


/-!
# Paper IV: reduction of the primitive energy, the moving port and the source record

* `trace_powers`, `det_cocycle`, `marked_chart` (Prop. `prop:markedchart`): the affine pullback of the
  scalar-port function agrees with the marked chart to third order;
* `complete_square`, `quartic_feedback`, `pencil_slope` (Thm. `thm:qegIVv32reduction`): Schur
  elimination of the slaved block, the quartic feedback `-⅛⟨r, Sr⟩` and the pencil slope `-TᵀMT`;
* `constrained_hessian`, `port_first`, `port_second`, `fixed_port`
  (Prop. `prop:qegIVv42constrainedMovingPort`): the Hessian in the marked chart is `d²L`, and the
  moving Riesz port `q²/(2a)` has the stated first and second derivatives;
* `effort_matching`, `mixed_response` (Thm. `thm:qegIVv43commonInterface`): boundary efforts match
  and the mixed `x_A`–`x_B` response is one boundary elimination;
* `port_density_pos`, `density_contracts` (Cor. `cor:finiteenergy`): finite energy fixes the
  asymptotic value and the class is star-shaped;
* `equal_record`, `invariant_scalar`, `no_tensorial_occupancy`, `tt_amplitude`
  (Thm. `thm:qegIVfullsourceDoesNotSelectCharged`): the record fixes the radius of the source
  coordinate, never its direction or the TT amplitude.

The implicit-function theorem used to realise the eliminations is cited (CITED.md).
-/

@[expose] public section

namespace QEG.PaperIV.EnergyReduction
open Matrix

/-! ### Affine pullback of the scalar-port function (Prop. `prop:markedchart`) -/

/-- Trace decomposition on `3 × 3` matrices: with `Y = T + (y/3)1`, `tr T = 0`,
`tr Y² = tr T² + y²/3` and `tr Y³ = tr T³ + y tr T² + y³/9`. -/
theorem trace_powers (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.trace = 0) (y : ℝ) :
    ((T + (y / 3) • 1) ^ 2).trace = (T ^ 2).trace + y ^ 2 / 3 ∧
      ((T + (y / 3) • 1) ^ 3).trace = (T ^ 3).trace + y * (T ^ 2).trace + y ^ 3 / 9 := by
  set c := y / 3
  have h2 : (T + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 = T ^ 2 + (2 * c) • T + c ^ 2 • 1 := by
    rw [sq, sq]; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]; module
  have h3 : (T + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 =
      T ^ 3 + (3 * c) • T ^ 2 + (3 * c ^ 2) • T + c ^ 3 • 1 := by
    rw [pow_succ, h2, pow_succ T 2]; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq]; module
  rw [h2, h3]
  simp only [trace_add, trace_smul, hT, trace_one, Fintype.card_fin, smul_eq_mul]
  constructor <;> (push_cast; simp only [c]; ring)

/-- The determinant cocycle `I₁(G_*(1 + Y)) = I₁(G_*) + log det(1 + Y)` for `I₁ = log det`. -/
theorem det_cocycle {n : Type*} [Fintype n] [DecidableEq n] (G Y : Matrix n n ℝ)
    (hG : 0 < G.det) (hY : 0 < (1 + Y).det) :
    Real.log (G * (1 + Y)).det = Real.log G.det + Real.log (1 + Y).det := by
  rw [det_mul, Real.log_mul hG.ne' hY.ne']

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The cubic Taylor chart** (Prop. `prop:markedchart`): inserting
`log det(1 + Y) = y - ½tr Y² + ⅓tr Y³ + O(‖Y‖⁴)`, with the trace decomposition, into the cubic
Taylor polynomial of `f` gives the displayed chart up to terms of weighted order four in
`(y, tr Y_TF², tr Y_TF³)`: along the scaling `(εy, ε²t₂, ε³t₃)` the difference is `ε⁴·P(ε)` with `P`
polynomial. -/
theorem marked_chart (f0 f1 f2 f3 y t2 t3 : ℝ) : ∃ P : ℝ → ℝ, Continuous P ∧ ∀ e : ℝ,
    let L := e * y - 1 / 2 * (e ^ 2 * t2 + (e * y) ^ 2 / 3) +
      1 / 3 * (e ^ 3 * t3 + e * y * (e ^ 2 * t2) + (e * y) ^ 3 / 9)
    (f0 + f1 * L + f2 / 2 * L ^ 2 + f3 / 6 * L ^ 3) -
      (f0 + f1 * (e * y) + 1 / 2 * (f2 - 1 / 3 * f1) * (e * y) ^ 2 - 1 / 2 * f1 * (e ^ 2 * t2) +
        1 / 3 * f1 * (e ^ 3 * t3) + 1 / 2 * (2 / 3 * f1 - f2) * (e * y) * (e ^ 2 * t2) +
        (1 / 27 * f1 - 1 / 6 * f2 + 1 / 6 * f3) * (e * y) ^ 3) = e ^ 4 * P e := by
  refine ⟨fun e => e^5*f3*t2^3*y^3/162 + e^5*f3*t2^2*t3*y^2/54 + e^5*f3*t2^2*y^5/486 + e^5*f3*t2*t3^2*y/54 + e^5*f3*t2*t3*y^4/243 + e^5*f3*t2*y^7/4374 + e^5*f3*t3^3/162 + e^5*f3*t3^2*y^3/486 + e^5*f3*t3*y^6/4374 + e^5*f3*y^9/118098 - e^4*f3*t2^3*y^2/36 - e^4*f3*t2^2*t3*y/18 - 5*e^4*f3*t2^2*y^4/324 - e^4*f3*t2*t3^2/36 - 2*e^4*f3*t2*t3*y^3/81 - 7*e^4*f3*t2*y^6/2916 - e^4*f3*t3^2*y^2/108 - e^4*f3*t3*y^5/486 - e^4*f3*y^8/8748 + e^3*f3*t2^3*y/24 + e^3*f3*t2^2*t3/24 + 19*e^3*f3*t2^2*y^3/216 + 5*e^3*f3*t2*t3*y^2/36 + 13*e^3*f3*t2*y^5/648 + e^3*f3*t3^2*y/18 + 11*e^3*f3*t3*y^4/648 + 7*e^3*f3*y^7/5832 + e^2*f2*t2^2*y^2/18 + e^2*f2*t2*t3*y/9 + e^2*f2*t2*y^4/81 + e^2*f2*t3^2/18 + e^2*f2*t3*y^3/81 + e^2*f2*y^6/1458 - e^2*f3*t2^3/48 - 3*e^2*f3*t2^2*y^2/16 - e^2*f3*t2*t3*y/6 - 35*e^2*f3*t2*y^4/432 - e^2*f3*t3*y^3/18 - e^2*f3*y^6/144 - e*f2*t2^2*y/6 - e*f2*t2*t3/6 - 2*e*f2*t2*y^3/27 - e*f2*t3*y^2/18 - e*f2*y^5/162 + e*f3*t2^2*y/8 + e*f3*t2*y^3/4 + e*f3*t3*y^2/6 + 7*e*f3*y^5/216 + f2*t2^2/8 + 5*f2*t2*y^2/12 + f2*t3*y/3 + 11*f2*y^4/216 - f3*t2*y^2/4 - f3*y^4/12, by fun_prop, fun e => ?_⟩
  simp only
  ring

/-- The shear Hessian of the scalar-port part is `-f'_*` (coefficient `-f'_*/2` of `tr Y_TF²`); for
`f = c₂I₁² + c₄I₁⁴`, `f' = 2c₂I₁ + 4c₄I₁³` has the sign of `I₁` when `c₂, c₄ > 0`. -/
theorem port_derivative_sign {c₂ c₄ I : ℝ} (h2 : 0 < c₂) (h4 : 0 < c₄) (hI : 0 < I) :
    0 < 2 * c₂ * I + 4 * c₄ * I ^ 3 := by positivity

/-! ### Exact stationary and dynamical reduction of a single energy (Thm. `thm:qegIVv32reduction`) -/

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **(i) Completing the square**: for the quadratic energy `Q(x, y) = xᵀAx + 2xᵀBy + yᵀCy` with `C`
symmetric and inverse `S`, the stationary complement is `y_* = -SBᵀx` and
`Q(x, y_* + z) = xᵀ(A - BSBᵀ)x + zᵀCz`: the reduced Hessian is the Schur complement and, for
`C > 0`, `y_*` is the unique minimizer. -/
theorem complete_square (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C S : Matrix n n ℝ)
    (hC : Cᵀ = C) (hCS : C * S = 1) (x : m → ℝ) (z : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ (-(S *ᵥ (Bᵀ *ᵥ x)) + z))) +
        (-(S *ᵥ (Bᵀ *ᵥ x)) + z) ⬝ᵥ (C *ᵥ (-(S *ᵥ (Bᵀ *ᵥ x)) + z)) =
      x ⬝ᵥ ((A - B * S * Bᵀ) *ᵥ x) + z ⬝ᵥ (C *ᵥ z) := by
  set g := Bᵀ *ᵥ x
  set w := S *ᵥ g
  have hCw : C *ᵥ w = g := by rw [mulVec_mulVec, hCS, one_mulVec]
  have hb : ∀ u, x ⬝ᵥ (B *ᵥ u) = g ⬝ᵥ u := fun u => by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hsym : ∀ u v, u ⬝ᵥ (C *ᵥ v) = v ⬝ᵥ (C *ᵥ u) := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hC, dotProduct_comm]
  have hd : x ⬝ᵥ ((B * S * Bᵀ) *ᵥ x) = g ⬝ᵥ w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb]
  have hwz : w ⬝ᵥ (C *ᵥ z) = z ⬝ᵥ g := by rw [hsym w z, hCw]
  have hww : w ⬝ᵥ (C *ᵥ w) = g ⬝ᵥ w := by rw [hCw, dotProduct_comm]
  have hzw : z ⬝ᵥ (C *ᵥ w) = z ⬝ᵥ g := by rw [hCw]
  have hgz : g ⬝ᵥ z = z ⬝ᵥ g := dotProduct_comm _ _
  rw [sub_mulVec, dotProduct_sub, hd, hb]
  simp only [mulVec_add, mulVec_neg, dotProduct_add, dotProduct_neg, add_dotProduct, neg_dotProduct]
  rw [hww, hwz, hzw, hgz]
  ring

/-- **(ii) Quartic feedback of the complement**: reoptimizing the complement at second order,
`w = -½C⁻¹r`, contributes `½⟨w, Cw⟩ + ½⟨r, w⟩ = ⅛⟨r, C⁻¹r⟩ - ¼⟨r, C⁻¹r⟩ = -⅛⟨r, C⁻¹r⟩`, nonpositive
for `C > 0`. -/
theorem quartic_feedback (C S : Matrix n n ℝ) (hCS : C * S = 1) (r : n → ℝ) :
    1 / 2 * ((-(1 / 2 : ℝ) • (S *ᵥ r)) ⬝ᵥ (C *ᵥ (-(1 / 2 : ℝ) • (S *ᵥ r)))) +
        1 / 2 * (r ⬝ᵥ (-(1 / 2 : ℝ) • (S *ᵥ r))) = -(1 / 8) * (r ⬝ᵥ (S *ᵥ r)) := by
  have hC : C *ᵥ (S *ᵥ r) = r := by rw [mulVec_mulVec, hCS, one_mulVec]
  rw [mulVec_smul, hC, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_comm (S *ᵥ r) r]
  simp only [smul_eq_mul]; ring

omit [Fintype m] [DecidableEq n] in
/-- **(iii) Kinetic pullback of the dynamical Schur pencil**: the first-order coefficient of
`F(s) = H_xx - sM_xx - (H_xy - sM_xy)(H_yy - sM_yy)⁻¹(H_yx - sM_yx)` is `-TᵀMT` with
`T = (1, -C⁻¹Bᵀ)`: `-M_xx + M_xyC⁻¹Bᵀ + BC⁻¹M_yx - BC⁻¹M_yyC⁻¹Bᵀ = -TᵀMT`. -/
theorem pencil_slope (B : Matrix m n ℝ) (S : Matrix n n ℝ) (Mxx : Matrix m m ℝ)
    (Mxy : Matrix m n ℝ) (Myy : Matrix n n ℝ) (hS : Sᵀ = S) :
    -Mxx + Mxy * (S * Bᵀ) + B * S * Mxyᵀ - B * S * Myy * (S * Bᵀ) =
      -(Mxx + Mxy * (-(S * Bᵀ)) + (-(S * Bᵀ))ᵀ * Mxyᵀ + (-(S * Bᵀ))ᵀ * Myy * (-(S * Bᵀ))) := by
  rw [transpose_neg, transpose_mul, transpose_transpose, hS]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  abel

/-- **The slaved tangent** (Thm. `thm:qegIVv32reduction`(ii)): for `v_h = (h, -H_yy⁻¹H_yx h)` the
`𝒴`-component of `Hv_h` vanishes, `H_yx h + H_yy(-H_yy⁻¹H_yx h) = 0`, so the cross term between `tv`
and the quadratic correction of the complement drops out. -/
theorem slaved_tangent (Hyx : Matrix n m ℝ) (Hyy S : Matrix n n ℝ) (hCS : Hyy * S = 1) (h : m → ℝ) :
    Hyx *ᵥ h + Hyy *ᵥ (-(S *ᵥ (Hyx *ᵥ h))) = 0 := by
  rw [mulVec_neg, mulVec_mulVec, hCS, one_mulVec, add_neg_cancel]

omit [DecidableEq n] in
/-- **Positivity of the kinetic pullback** (Thm. `thm:qegIVv32reduction`(iii)): with the block kinetic
form `M = [[M_xx, M_xy], [M_xyᵀ, M_yy]] > 0` and `T x = (x, Kx)`, `xᵀ(TᵀMT)x > 0` for `x ≠ 0`, since
`T` is injective. -/
theorem kinetic_pullback_pos (Mxx : Matrix m m ℝ) (Mxy : Matrix m n ℝ) (Myy : Matrix n n ℝ)
    (hM : (Matrix.fromBlocks Mxx Mxy Mxyᵀ Myy).PosDef) (K : Matrix n m ℝ) (x : m → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ ((Mxx + Mxy * K + Kᵀ * Mxyᵀ + Kᵀ * Myy * K) *ᵥ x) := by
  have hne : (Sum.elim x (K *ᵥ x) : m ⊕ n → ℝ) ≠ 0 := by
    intro h; apply hx; funext i; simpa using congrFun h (Sum.inl i)
  have hpos := hM.dotProduct_mulVec_pos hne
  simp only [star_trivial] at hpos
  rw [Matrix.fromBlocks_mulVec] at hpos
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hpos
  rw [sumElim_dotProduct_sumElim] at hpos
  convert hpos using 1
  simp only [add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add]
  rw [dotProduct_mulVec x Kᵀ, vecMul_transpose, dotProduct_mulVec x Kᵀ, vecMul_transpose]
  try simp only [mulVec_add, dotProduct_add]
  ring

end QEG.PaperIV.EnergyReduction

namespace QEG.PaperIV.EnergyReduction

/-- **The constrained Hessian** (Prop. `prop:qegIVv42constrainedMovingPort`): with the chain rule
`d²(E∘Φ)[h,k] = d²E[dΦh, dΦk] + dE[d²Φ(h,k)]`, the twice-differentiated constraints
`dC_j[d²Φ(h,k)] = -d²C_j[dΦh, dΦk]` and stationarity `dE = Σλ_j dC_j`, the Hessian in the marked
chart is `d²L[dΦh, dΦk]` with `L = E - Σλ_j(C_j - c_j)`. -/
theorem constrained_hessian {ι : Type*} [Fintype ι] (d2E dE_Φ2 : ℝ) (lam d2C dC_Φ2 : ι → ℝ)
    (hstat : dE_Φ2 = ∑ j, lam j * dC_Φ2 j) (hcon : ∀ j, dC_Φ2 j = -d2C j) :
    d2E + dE_Φ2 = d2E - ∑ j, lam j * d2C j := by
  rw [hstat]; simp only [hcon, mul_neg, Finset.sum_neg_distrib]; ring

/-- **The moving Riesz port** (Prop. `prop:qegIVv42constrainedMovingPort`): along a marked
variation, `W = q²/(2a)` has first derivative `qq'/a - q²a'/(2a²)`. -/
theorem port_first {q a : ℝ → ℝ} {q' a' t : ℝ} (hq : HasDerivAt q q' t) (ha : HasDerivAt a a' t)
    (ha0 : a t ≠ 0) :
    HasDerivAt (fun s => q s ^ 2 / (2 * a s)) (q t * q' / a t - q t ^ 2 * a' / (2 * a t ^ 2)) t := by
  have h := (hq.pow 2).div (ha.const_mul 2) (by simpa using ha0)
  convert h using 1
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp; ring

/-- and second derivative
`(q'² + qq'')/a - 2qq'a'/a² + q²a'²/a³ - q²a''/(2a²)`, the polarized form of the stated Hessian. -/
theorem port_second {q a dq da : ℝ → ℝ} {q'' a'' t : ℝ} (hq : ∀ s, HasDerivAt q (dq s) s)
    (ha : ∀ s, HasDerivAt a (da s) s) (hq2 : HasDerivAt dq q'' t) (ha2 : HasDerivAt da a'' t)
    (ha0 : ∀ s, a s ≠ 0) :
    HasDerivAt (fun s => q s * dq s / a s - q s ^ 2 * da s / (2 * a s ^ 2))
      ((dq t ^ 2 + q t * q'') / a t - 2 * q t * dq t * da t / a t ^ 2 +
        q t ^ 2 * da t ^ 2 / a t ^ 3 - q t ^ 2 * a'' / (2 * a t ^ 2)) t := by
  have h1 := ((hq t).mul hq2).div (ha t) (ha0 t)
  have h2 := (((hq t).pow 2).mul ha2).div (((ha t).pow 2).const_mul 2) (by simpa using ha0 t)
  have := h1.sub h2
  convert this using 1
  have := ha0 t
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp; ring

/-- For a fixed port `a = (2c₄)⁻¹` the stored quartic `c₄q²` has Hessian `2c₄(q'² + qq'')`, and at a
homogeneous zero record (`q = q' = 0`) it vanishes. -/
theorem fixed_port {c₄ q dq q'' : ℝ} (hc : c₄ ≠ 0) :
    (dq ^ 2 + q * q'') / (2 * c₄)⁻¹ - 2 * q * dq * 0 / ((2 * c₄)⁻¹) ^ 2 +
        q ^ 2 * 0 ^ 2 / ((2 * c₄)⁻¹) ^ 3 - q ^ 2 * 0 / (2 * ((2 * c₄)⁻¹) ^ 2) =
      2 * c₄ * (dq ^ 2 + q * q'') := by
  field_simp; ring

end QEG.PaperIV.EnergyReduction

namespace QEG.PaperIV.EnergyReduction
open Matrix

/-- **(i) Effort matching** (Thm. `thm:qegIVv43commonInterface`): for `L = L_A(x_A, b) + L_B(x_B, b) +
L_Σ(b)` the interface derivative is the sum of the three boundary efforts, and stationarity in `b`
is the matching law `D_bL_A + D_bL_B + D_bL_Σ = 0`. -/
theorem effort_matching {LA LB LS : ℝ → ℝ} {eA eB eS b : ℝ} (hA : HasDerivAt LA eA b)
    (hB : HasDerivAt LB eB b) (hS : HasDerivAt LS eS b)
    (hstat : HasDerivAt (fun c => LA c + LB c + LS c) 0 b) : eA + eB + eS = 0 :=
  ((hA.add hB).add hS).unique hstat

/-- **(ii) No direct bulk coupling; the mixed response is one boundary elimination**: if the exterior
block of the Hessian has no `x_A`–`x_B` entries (local action), the mixed block of the Schur
complement is `(H_red)_{x_Ax_B} = -H_{x_Ab}H_bb⁻¹H_{bx_B}`. -/
theorem mixed_response {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Hxx : Matrix (α ⊕ β) (α ⊕ β) ℝ) (Hxb : Matrix (α ⊕ β) γ ℝ) (S : Matrix γ γ ℝ)
    (hloc : ∀ i j, Hxx (Sum.inl i) (Sum.inr j) = 0) (i : α) (j : β) :
    (Hxx - Hxb * S * Hxbᵀ) (Sum.inl i) (Sum.inr j) =
      -(((Hxb.submatrix Sum.inl id) * S * (Hxb.submatrix Sum.inr id)ᵀ) i j) := by
  simp only [Matrix.sub_apply, hloc, zero_sub, Matrix.mul_apply, Matrix.submatrix_apply, id,
    Matrix.transpose_apply]

end QEG.PaperIV.EnergyReduction

namespace QEG.PaperIV.EnergyReduction
open Matrix

/-! ### Asymptotic values and contractibility (Cor. `cor:finiteenergy`) -/

/-- The scalar-port density `c₂z² + c₄z⁴` is strictly positive off `z = 0`. -/
theorem port_density_pos {c₂ c₄ z : ℝ} (h2 : 0 < c₂) (h4 : 0 < c₄) (hz : z ≠ 0) :
    0 < c₂ * z ^ 2 + c₄ * z ^ 4 := by positivity

/-- **Star-shaped finite-energy class**: along `E ↦ tE`, `0 ≤ t ≤ 1`, the trace `I₁` scales by `t`
and the record `Q_src` by `t²`, so the primitive density `c₂I₁² + c₄Q_src²` does not increase. -/
theorem density_contracts {c₂ c₄ I Q t : ℝ} (h2 : 0 ≤ c₂) (h4 : 0 ≤ c₄) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : c₂ * (t * I) ^ 2 + c₄ * (t ^ 2 * Q) ^ 2 ≤ c₂ * I ^ 2 + c₄ * Q ^ 2 := by
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  have h3 : t ^ 4 ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 (sq_nonneg I))
  have := mul_le_mul_of_nonneg_left h3 (mul_nonneg h4 (sq_nonneg Q))
  nlinarith

/-! ### Source record, tensorial occupancy and TT amplitude
(Thm. `thm:qegIVfullsourceDoesNotSelectCharged`) -/

/-- **(i) Equal record, different occupancy**: the pure-trace strain `(r/3)1` and a charged strain
`rT` (`tr T = 0`, `tr T² = 1`) both have `Q_src = I₁² + tr S² = r²`. -/
theorem equal_record (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.trace = 0) (hT2 : (T * T).trace = 1)
    (r : ℝ) :
    ((r / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace ^ 2 + 0 = r ^ 2 ∧
      (r • T).trace ^ 2 + ((r • T) * (r • T)).trace = r ^ 2 := by
  constructor
  · simp [trace_smul, trace_one]
  · rw [trace_smul, hT, smul_mul_smul, trace_smul, hT2]; simp; ring

/-- **(ii) No equivariant tensorial occupancy**: a matrix fixed by every rotation is scalar, so a
traceless one is zero; an `SO(3)`-equivariant traceless assignment of the invariant `Q_src` vanishes. -/
theorem invariant_scalar (F : Matrix (Fin 3) (Fin 3) ℝ)
    (hinv : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R * F * Rᵀ = F) : F = F 0 0 • 1 := by
  exact QEG.PaperIV.RotationScalar.rotation_invariant_scalar F hinv

theorem no_tensorial_occupancy (F : Matrix (Fin 3) (Fin 3) ℝ)
    (hinv : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R * F * Rᵀ = F) (htr : F.trace = 0) : F = 0 := by
  have h := invariant_scalar F hinv
  rw [h, trace_smul, trace_one] at htr
  simp at htr
  rw [h, htr, zero_smul]

/-- **(iii) TT amplitude**: on the linear TT block `aΘ` is again a solution, its normalized angular
map is unchanged for `a > 0`, and a quadratic orbit action scales by `a²`. -/
theorem tt_amplitude {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : V →L[ℝ] V)
    (J : V → ℝ) (hJ : ∀ (a : ℝ) v, J (a • v) = a ^ 2 * J v) {Θ : V} (hΘ : K Θ = 0) {a : ℝ}
    (ha : 0 < a) :
    K (a • Θ) = 0 ∧ ‖a • Θ‖⁻¹ • (a • Θ) = ‖Θ‖⁻¹ • Θ ∧ J (a • Θ) = a ^ 2 * J Θ := by
  refine ⟨by rw [map_smul, hΘ, smul_zero], ?_, hJ a Θ⟩
  rw [norm_smul, Real.norm_of_nonneg ha.le, smul_smul, mul_inv]
  congr 1
  field_simp

end QEG.PaperIV.EnergyReduction
