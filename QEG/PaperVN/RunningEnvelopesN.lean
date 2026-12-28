module

public import Mathlib
public import QEG.PaperVN.RunningQuarticN
public import QEG.UnifN.QGRemainderCells
public import QEG.PaperVN.HigherOrder

/-!
# Paper V: the running cell quartic, its derivatives along a retained direction, and their envelopes

Supp. Prop. S1.30 (higher-order parts) on `n ≤ n_*`: "the bound uses only the quartic coefficient".
With factors `A, B, C ∈ [0, 1]` relative to a scale `q`, the running quartic
`V₀ = (q/4) Σ_c (A p_c² + 2B p_c s_c + C s_c²)` and its first and second derivatives `H₁`, `H₂` along
a retained direction `e` (weight `1/√8` per cell) obey the same envelopes as the rank-one source quartic
at scale `q`: every term is bounded by the corresponding term of `(p + s)²` with absolute values, and
the absolute directional factor `X = 3|v₀h₀| + κ Σ_{i≥1}|v_i h_i|` satisfies `X² ≤ 9|v|²|h|²` like
`(h·Wv)²`.

* `qcell1`, `qcell2`, `qcell_expand`: the derivatives, read off the exact expansion along `h`.
* `qcell_le`, `qcell1_le`, `qcell2_le`, `Xabs_sq`: the cell envelopes.
* `V0r`, `H1r`, `H2r`; `V0r_sq_pt`, `H1r_sq_pt`, `H2r_sq_pt`, `V0r_nonneg`: the envelopes of the
  running quartic with the constants of `V0_sq_pt`, `H1_sq_pt`, `H2_sq_pt`.
-/

@[expose] public section

open Finset Matrix

namespace QEG.PaperVN.RunningQuartic

open QEG.PaperV.Partials

/-- the trace part `p = 3τ²` and the shear part `s = κ|S|²` of a cell -/
def pp (v : Fin 6 → ℝ) : ℝ := 3 * v 0 ^ 2
def ss (κ : ℝ) (v : Fin 6 → ℝ) : ℝ := κ * shearSq v
/-- their derivatives along `h` -/
def dp (v h : Fin 6 → ℝ) : ℝ := 6 * v 0 * h 0
def ds (κ : ℝ) (v h : Fin 6 → ℝ) : ℝ := 2 * κ * (v 1 * h 1 + v 2 * h 2 + v 3 * h 3 + v 4 * h 4 + v 5 * h 5)

/-- first derivative of the running cell quartic along `h` -/
def qcell1 (A B C κ : ℝ) (v h : Fin 6 → ℝ) : ℝ :=
  2 * A * pp v * dp v h + 2 * B * (dp v h * ss κ v + pp v * ds κ v h) + 2 * C * ss κ v * ds κ v h

/-- second derivative of the running cell quartic along `h` -/
def qcell2 (A B C κ : ℝ) (v h : Fin 6 → ℝ) : ℝ :=
  2 * A * (dp v h ^ 2 + 2 * pp v * pp h) + 4 * B * (pp h * ss κ v + dp v h * ds κ v h + pp v * ss κ h) +
    2 * C * (ds κ v h ^ 2 + 2 * ss κ v * ss κ h)

set_option maxRecDepth 20000 in
/-- **The derivatives are read off the exact expansion along `h`.** -/
theorem qcell_expand (A B C κ X : ℝ) (v h : Fin 6 → ℝ) :
    qcell A B C κ (v + X • h) = qcell A B C κ v + X * qcell1 A B C κ v h + X ^ 2 / 2 * qcell2 A B C κ v h +
      X ^ 3 * (A * (2 * dp v h * pp h) + 2 * B * (dp v h * ss κ h + pp h * ds κ v h) + C * (2 * ds κ v h * ss κ h)) +
      X ^ 4 * (A * pp h ^ 2 + 2 * B * pp h * ss κ h + C * ss κ h ^ 2) := by
  simp only [qcell, qcell1, qcell2, pp, ss, dp, ds, shearSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pp_nonneg (v : Fin 6 → ℝ) : 0 ≤ pp v := by unfold pp; positivity
theorem ss_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin 6 → ℝ) : 0 ≤ ss κ v := by
  unfold ss shearSq; positivity

theorem pp_add_ss (κ : ℝ) (v : Fin 6 → ℝ) : pp v + ss κ v = v ⬝ᵥ (weightC κ *ᵥ v) := by
  rw [weight_form]; rfl

/-- the absolute directional factor -/
noncomputable def Xabs (κ : ℝ) (v h : Fin 6 → ℝ) : ℝ :=
  3 * |v 0 * h 0| + κ * (|v 1 * h 1| + |v 2 * h 2| + |v 3 * h 3| + |v 4 * h 4| + |v 5 * h 5|)

theorem Xabs_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (v h : Fin 6 → ℝ) : 0 ≤ Xabs κ v h := by
  unfold Xabs; positivity

theorem dp_ds_le {κ : ℝ} (hκ : 0 ≤ κ) (v h : Fin 6 → ℝ) : |dp v h| + |ds κ v h| ≤ 2 * Xabs κ v h := by
  have a : |dp v h| = 2 * (3 * |v 0 * h 0|) := by
    unfold dp; rw [show 6 * v 0 * h 0 = 6 * (v 0 * h 0) by ring, abs_mul]; norm_num; ring
  have b : |ds κ v h| ≤ 2 * (κ * (|v 1 * h 1| + |v 2 * h 2| + |v 3 * h 3| + |v 4 * h 4| + |v 5 * h 5|)) := by
    unfold ds
    rw [show 2 * κ * (v 1 * h 1 + v 2 * h 2 + v 3 * h 3 + v 4 * h 4 + v 5 * h 5) =
      (2 * κ) * (v 1 * h 1 + v 2 * h 2 + v 3 * h 3 + v 4 * h 4 + v 5 * h 5) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * κ)]
    have t := (abs_add_le (v 1 * h 1 + v 2 * h 2 + v 3 * h 3 + v 4 * h 4) (v 5 * h 5))
    have t2 := (abs_add_le (v 1 * h 1 + v 2 * h 2 + v 3 * h 3) (v 4 * h 4))
    have t3 := (abs_add_le (v 1 * h 1 + v 2 * h 2) (v 3 * h 3))
    have t4 := (abs_add_le (v 1 * h 1) (v 2 * h 2))
    have : |v 1 * h 1 + v 2 * h 2 + v 3 * h 3 + v 4 * h 4 + v 5 * h 5| ≤
        |v 1 * h 1| + |v 2 * h 2| + |v 3 * h 3| + |v 4 * h 4| + |v 5 * h 5| := by linarith
    nlinarith
  unfold Xabs; linarith

/-- **`X² ≤ 9|v|²|h|²`** for `0 ≤ κ ≤ 3` (Cauchy–Schwarz with weights `(3, κ, …, κ)`). -/
theorem Xabs_sq {κ : ℝ} (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (v h : Fin 6 → ℝ) :
    Xabs κ v h ^ 2 ≤ 9 * (v ⬝ᵥ v) * (h ⬝ᵥ h) := by
  have w : ∀ i : Fin 6, 0 ≤ (![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i := by
    intro i; fin_cases i <;> simp [h0]
  have w3 : ∀ i : Fin 6, (![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i ≤ 3 := by
    intro i; fin_cases i <;> simp [h3]
  have hX : Xabs κ v h = ∑ i, ((![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i * |v i|) * |h i| := by
    unfold Xabs; simp [Fin.sum_univ_six, abs_mul]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i * |v i|) (fun i => |h i|)
  have s1 : ∑ i, ((![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i * |v i|) ^ 2 ≤ 9 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow, sq_abs]
    have : ((![3, κ, κ, κ, κ, κ] : Fin 6 → ℝ) i) ^ 2 ≤ 9 := by nlinarith [w i, w3 i]
    nlinarith [sq_nonneg (v i)]
  have s2 : ∑ i, |h i| ^ 2 = h ⬝ᵥ h := by simp [dotProduct, sq_abs, sq]
  rw [← hX, s2] at cs
  have hB := QEG.PaperVN.FastSector.dot_self_nonneg h
  exact cs.trans (mul_le_mul_of_nonneg_right s1 hB)

/-- **Cell envelope of the quartic**: `0 ≤ qcell ≤ (p + s)²` for factors in `[0, 1]`. -/
theorem qcell_le {A B C κ : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (hκ : 0 ≤ κ) (v : Fin 6 → ℝ) :
    0 ≤ qcell A B C κ v ∧ qcell A B C κ v ≤ (pp v + ss κ v) ^ 2 := by
  have p0 := pp_nonneg v; have s0 := ss_nonneg hκ v
  have e : qcell A B C κ v = A * pp v ^ 2 + 2 * B * pp v * ss κ v + C * ss κ v ^ 2 := by
    unfold qcell pp ss; ring
  rw [e]
  have a := mul_le_mul_of_nonneg_right hA1 (sq_nonneg (pp v))
  have b := mul_le_mul_of_nonneg_right hB1 (mul_nonneg p0 s0)
  have c := mul_le_mul_of_nonneg_right hC1 (sq_nonneg (ss κ v))
  constructor
  · positivity
  · nlinarith

/-- **Cell envelope of the first derivative**: `|qcell₁| ≤ 4 (p + s) X`. -/
theorem qcell1_le {A B C κ : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (hκ : 0 ≤ κ) (v h : Fin 6 → ℝ) :
    |qcell1 A B C κ v h| ≤ 4 * (pp v + ss κ v) * Xabs κ v h := by
  have p0 := pp_nonneg v; have s0 := ss_nonneg hκ v
  have hd := dp_ds_le hκ v h
  have a1 := abs_nonneg (dp v h); have a2 := abs_nonneg (ds κ v h)
  have tri : |qcell1 A B C κ v h| ≤ 2 * A * pp v * |dp v h| + 2 * B * (|dp v h| * ss κ v + pp v * |ds κ v h|) +
      2 * C * ss κ v * |ds κ v h| := by
    have e : qcell1 A B C κ v h = (2 * A * pp v) * dp v h + (2 * B * ss κ v) * dp v h +
        (2 * B * pp v) * ds κ v h + (2 * C * ss κ v) * ds κ v h := by unfold qcell1; ring
    have m : ∀ c x : ℝ, 0 ≤ c → |c * x| = c * |x| := fun c x hc => by rw [abs_mul, abs_of_nonneg hc]
    rw [e]
    have t1 := abs_add_le ((2 * A * pp v) * dp v h + (2 * B * ss κ v) * dp v h + (2 * B * pp v) * ds κ v h)
      ((2 * C * ss κ v) * ds κ v h)
    have t2 := abs_add_le ((2 * A * pp v) * dp v h + (2 * B * ss κ v) * dp v h) ((2 * B * pp v) * ds κ v h)
    have t3 := abs_add_le ((2 * A * pp v) * dp v h) ((2 * B * ss κ v) * dp v h)
    have q1 : |(2 * A * pp v) * dp v h| = 2 * A * pp v * |dp v h| := m _ _ (by positivity)
    have q2 : |(2 * B * ss κ v) * dp v h| = 2 * B * ss κ v * |dp v h| := m _ _ (by positivity)
    have q3 : |(2 * B * pp v) * ds κ v h| = 2 * B * pp v * |ds κ v h| := m _ _ (by positivity)
    have q4 : |(2 * C * ss κ v) * ds κ v h| = 2 * C * ss κ v * |ds κ v h| := m _ _ (by positivity)
    nlinarith
  have k1 : 2 * A * pp v * |dp v h| ≤ 2 * pp v * |dp v h| := by
    have := mul_le_mul_of_nonneg_right hA1 (mul_nonneg p0 a1); nlinarith
  have k2 : 2 * B * (|dp v h| * ss κ v + pp v * |ds κ v h|) ≤ 2 * (|dp v h| * ss κ v + pp v * |ds κ v h|) := by
    have := mul_le_mul_of_nonneg_right hB1 (add_nonneg (mul_nonneg a1 s0) (mul_nonneg p0 a2)); nlinarith
  have k3 : 2 * C * ss κ v * |ds κ v h| ≤ 2 * ss κ v * |ds κ v h| := by
    have := mul_le_mul_of_nonneg_right hC1 (mul_nonneg s0 a2); nlinarith
  have : 2 * (pp v + ss κ v) * (|dp v h| + |ds κ v h|) ≤ 2 * (pp v + ss κ v) * (2 * Xabs κ v h) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  nlinarith

/-- **Cell envelope of the second derivative**: `|qcell₂| ≤ 8X² + 4(p + s)(p(h) + s(h))`. -/
theorem qcell2_le {A B C κ : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (hκ : 0 ≤ κ) (v h : Fin 6 → ℝ) :
    |qcell2 A B C κ v h| ≤ 8 * Xabs κ v h ^ 2 + 4 * (pp v + ss κ v) * (pp h + ss κ h) := by
  have p0 := pp_nonneg v; have s0 := ss_nonneg hκ v
  have ph := pp_nonneg h; have sh := ss_nonneg hκ h
  have hd := dp_ds_le hκ v h
  have a1 := abs_nonneg (dp v h); have a2 := abs_nonneg (ds κ v h)
  have hX := Xabs_nonneg hκ v h
  have tri : |qcell2 A B C κ v h| ≤ 2 * A * (|dp v h| ^ 2 + 2 * pp v * pp h) +
      4 * B * (pp h * ss κ v + |dp v h| * |ds κ v h| + pp v * ss κ h) + 2 * C * (|ds κ v h| ^ 2 + 2 * ss κ v * ss κ h) := by
    unfold qcell2
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * A), abs_of_nonneg (by positivity), sq_abs]
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * B)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_of_nonneg (by positivity)]
      · rw [abs_mul]
      · rw [abs_of_nonneg (by positivity)]
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * C), abs_of_nonneg (by positivity), sq_abs]
  have u1 : 0 ≤ |dp v h| ^ 2 + 2 * pp v * pp h := by positivity
  have u2 : 0 ≤ pp h * ss κ v + |dp v h| * |ds κ v h| + pp v * ss κ h := by positivity
  have u3 : 0 ≤ |ds κ v h| ^ 2 + 2 * ss κ v * ss κ h := by positivity
  have k1 := mul_le_mul_of_nonneg_right hA1 u1
  have k2 := mul_le_mul_of_nonneg_right hB1 u2
  have k3 := mul_le_mul_of_nonneg_right hC1 u3
  have sq2 : (|dp v h| + |ds κ v h|) ^ 2 ≤ (2 * Xabs κ v h) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg a1 a2) hd 2
  nlinarith

/-- The retained direction with the cell weight `1/√8`. -/
noncomputable def dir8 (e : Fin 6 → ℝ) : Fin 6 → ℝ := (1 / √8) • e

theorem dir8_sq (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1) : dir8 e ⬝ᵥ dir8 e = 1 / 8 := by
  unfold dir8; rw [dotProduct_smul, smul_dotProduct, he, smul_eq_mul, smul_eq_mul]
  have : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  field_simp; nlinarith

/-- **The running quartic of the eight cells** at scale `q`, and its derivatives along `e`. -/
noncomputable def V0r (A B C κ q : ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ := q / 4 * ∑ c, qcell A B C κ (y c)
noncomputable def H1r (A B C κ q : ℝ) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  q / 4 * ∑ c, qcell1 A B C κ (y c) (dir8 e)
noncomputable def H2r (A B C κ q : ℝ) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  q / 4 * ∑ c, qcell2 A B C κ (y c) (dir8 e)

/-- At the source ray the running quartic is the source quartic. -/
theorem V0r_one (κ q : ℝ) (y : Fin 8 → Fin 6 → ℝ) : V0r 1 1 1 κ q y = QEG.PaperVN.FastSector.V0 κ q y := by
  unfold V0r QEG.PaperVN.FastSector.V0; simp only [qcell_one]

theorem V0r_nonneg {A B C κ q : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (hκ : 0 ≤ κ) (hq : 0 ≤ q) (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ V0r A B C κ q y := by
  unfold V0r
  have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => (qcell_le hA hA1 hB hB1 hC hC1 hκ (y c)).1
  positivity

theorem cell_Q_le {κ : ℝ} (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (v : Fin 6 → ℝ) :
    0 ≤ pp v + ss κ v ∧ pp v + ss κ v ≤ 3 * QEG.UnifN.cellSq v := by
  rw [pp_add_ss]; exact QEG.PaperVN.FastSector.weightC_diag κ h0 h3 v

/-- **Pointwise envelope of the running quartic**: `V₀² ≤ (81/2) q² Σ_c |y_c|⁸`. -/
theorem V0r_sq_pt {A B C κ q : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (y : Fin 8 → Fin 6 → ℝ) :
    V0r A B C κ q y ^ 2 ≤ 81 / 2 * q ^ 2 * ∑ c, QEG.UnifN.cellSq (y c) ^ 4 := by
  unfold V0r
  set a : Fin 8 → ℝ := fun c => qcell A B C κ (y c)
  have ha : ∀ c, a c ^ 2 ≤ 81 * QEG.UnifN.cellSq (y c) ^ 4 := by
    intro c
    obtain ⟨l, u⟩ := qcell_le hA hA1 hB hB1 hC hC1 h0 (y c)
    obtain ⟨Q0, Q1⟩ := cell_Q_le h0 h3 (y c)
    have h1 : (pp (y c) + ss κ (y c)) ^ 2 ≤ (3 * QEG.UnifN.cellSq (y c)) ^ 2 := pow_le_pow_left₀ Q0 Q1 2
    have h2 : a c ≤ (3 * QEG.UnifN.cellSq (y c)) ^ 2 := u.trans h1
    calc a c ^ 2 ≤ ((3 * QEG.UnifN.cellSq (y c)) ^ 2) ^ 2 := pow_le_pow_left₀ l h2 2
      _ = _ := by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hs : ∑ c, a c ^ 2 ≤ 81 * ∑ c, QEG.UnifN.cellSq (y c) ^ 4 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => ha c
  have hg := sq_nonneg q
  rw [mul_pow, div_pow]
  calc q ^ 2 / 4 ^ 2 * (∑ c, a c) ^ 2 ≤ q ^ 2 / 4 ^ 2 * (8 * ∑ c, a c ^ 2) := by gcongr; exact_mod_cast hcs
    _ ≤ q ^ 2 / 4 ^ 2 * (8 * (81 * ∑ c, QEG.UnifN.cellSq (y c) ^ 4)) := by gcongr
    _ = _ := by ring

/-- **Pointwise envelope of the first derivative**: `H₁² ≤ 81 q² Σ_c |y_c|⁶`. -/
theorem H1r_sq_pt {A B C κ q : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1) (y : Fin 8 → Fin 6 → ℝ) :
    H1r A B C κ q e y ^ 2 ≤ 81 * q ^ 2 * ∑ c, QEG.UnifN.cellSq (y c) ^ 3 := by
  unfold H1r
  set a : Fin 8 → ℝ := fun c => qcell1 A B C κ (y c) (dir8 e)
  have ha : ∀ c, a c ^ 2 ≤ 162 * QEG.UnifN.cellSq (y c) ^ 3 := by
    intro c
    have l := qcell1_le hA hA1 hB hB1 hC hC1 h0 (y c) (dir8 e)
    obtain ⟨Q0, Q1⟩ := cell_Q_le h0 h3 (y c)
    have hX := Xabs_sq h0 h3 (y c) (dir8 e)
    rw [dir8_sq e he] at hX
    have hX0 := Xabs_nonneg h0 (y c) (dir8 e)
    have hv := QEG.UnifN.cellSq_nonneg (y c)
    unfold QEG.UnifN.cellSq at hv ⊢
    unfold QEG.UnifN.cellSq at Q1
    have hA2 : a c ^ 2 ≤ (4 * (pp (y c) + ss κ (y c)) * Xabs κ (y c) (dir8 e)) ^ 2 := by
      rw [← sq_abs (a c)]; exact pow_le_pow_left₀ (abs_nonneg _) l 2
    have : (4 * (pp (y c) + ss κ (y c)) * Xabs κ (y c) (dir8 e)) ^ 2 =
        16 * (pp (y c) + ss κ (y c)) ^ 2 * Xabs κ (y c) (dir8 e) ^ 2 := by ring
    rw [this] at hA2
    have hQ2 : (pp (y c) + ss κ (y c)) ^ 2 ≤ (3 * (y c ⬝ᵥ y c)) ^ 2 := pow_le_pow_left₀ Q0 Q1 2
    calc a c ^ 2 ≤ 16 * (pp (y c) + ss κ (y c)) ^ 2 * Xabs κ (y c) (dir8 e) ^ 2 := hA2
      _ ≤ 16 * (3 * (y c ⬝ᵥ y c)) ^ 2 * (9 * (y c ⬝ᵥ y c) * (1 / 8)) := by
          apply mul_le_mul (by nlinarith) hX (sq_nonneg _) (by positivity)
      _ = 162 * (y c ⬝ᵥ y c) ^ 3 := by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hs : ∑ c, a c ^ 2 ≤ 162 * ∑ c, QEG.UnifN.cellSq (y c) ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => ha c
  have hg := sq_nonneg q
  rw [mul_pow, div_pow]
  calc q ^ 2 / 4 ^ 2 * (∑ c, a c) ^ 2 ≤ q ^ 2 / 4 ^ 2 * (8 * ∑ c, a c ^ 2) := by gcongr; exact_mod_cast hcs
    _ ≤ q ^ 2 / 4 ^ 2 * (8 * (162 * ∑ c, QEG.UnifN.cellSq (y c) ^ 3)) := by gcongr
    _ = _ := by ring

/-- **Pointwise envelope of the second derivative**: `H₂² ≤ (729/8) q² Σ_c |y_c|⁴`. -/
theorem H2r_sq_pt {A B C κ q : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1) (y : Fin 8 → Fin 6 → ℝ) :
    H2r A B C κ q e y ^ 2 ≤ 729 / 8 * q ^ 2 * ∑ c, QEG.UnifN.cellSq (y c) ^ 2 := by
  unfold H2r
  set b : Fin 8 → ℝ := fun c => qcell2 A B C κ (y c) (dir8 e)
  obtain ⟨d0, d1⟩ := cell_Q_le h0 h3 (dir8 e)
  unfold QEG.UnifN.cellSq at d1
  rw [dir8_sq e he] at d1
  have hb : ∀ c, |b c| ≤ 27 / 2 * QEG.UnifN.cellSq (y c) := by
    intro c
    have l := qcell2_le hA hA1 hB hB1 hC hC1 h0 (y c) (dir8 e)
    obtain ⟨Q0, Q1⟩ := cell_Q_le h0 h3 (y c)
    have hX := Xabs_sq h0 h3 (y c) (dir8 e)
    rw [dir8_sq e he] at hX
    have hv := QEG.UnifN.cellSq_nonneg (y c)
    unfold QEG.UnifN.cellSq at hv Q1 ⊢
    have := mul_le_mul Q1 d1 d0 (by positivity)
    nlinarith
  have hb2 : ∀ c, b c ^ 2 ≤ (27 / 2) ^ 2 * QEG.UnifN.cellSq (y c) ^ 2 := fun c => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hb c) 2
    rw [sq_abs] at this; nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := b)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hs : ∑ c, b c ^ 2 ≤ (27 / 2) ^ 2 * ∑ c, QEG.UnifN.cellSq (y c) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hb2 c
  have hg := sq_nonneg q
  rw [mul_pow, div_pow]
  calc q ^ 2 / 4 ^ 2 * (∑ c, b c) ^ 2 ≤ q ^ 2 / 4 ^ 2 * (8 * ∑ c, b c ^ 2) := by gcongr; exact_mod_cast hcs
    _ ≤ q ^ 2 / 4 ^ 2 * (8 * ((27 / 2) ^ 2 * ∑ c, QEG.UnifN.cellSq (y c) ^ 2)) := by gcongr
    _ = _ := by ring

end QEG.PaperVN.RunningQuartic
