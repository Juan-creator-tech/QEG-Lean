module

public import QEG.PaperII.ScalarConditions
public import QEG.PaperII.ScalarChannel
public import QEG.PaperII.SameDatum
public import QEG.PaperI.NormalizationComposite

@[expose] public section

/-!
# Paper II, Section 8, from the postulate

* `common_null_cone`: Lemma 8.4 in every spacetime dimension `m + 1 ≥ 3`: a symmetric form whose
  null cone contains the cone of `diag(1, −1, …, −1)` is `A⁰⁰` times that form (the null covectors
  `e⁰ ± eⁱ` and `e⁰ + (eⁱ + eʲ)/√2`, as in the proof of the text).
* `ScalarChannel`: a regular common-cone scalar eigenchannel (Definition 8.2) with the readings the
  text uses: the mark preserves the stabilizer of the carrier and primitive congruence makes the
  Hessian natural under it (Paper I, Proposition 3.4 and Corollary 4.10), so the presentations
  `A` and `Λ A Λᵀ` of the principal tensor carry one description; the time-kinetic coefficient is
  the block Hessian on the marked direction, and the block Hessian is `κ g_V` by self-calibration
  from the bare port (Paper I, Lemma 5.24, `self_calibration_from_bareness`).
* Definition 8.2 (iii) (version of 26/12/2026): no homogeneous history of the channel grows
  exponentially; `noExpGrowth_iff` proves that this is `H_S ≥ 0` (Proposition 8.3 (b)).
* `ScalarChannel.common_cone` (Proposition 8.3 (a)), `ScalarChannel.stable` (8.3 (b)),
  `ScalarChannel.principal` (Lemma 8.4 on the channel, `Z_S > 0`), `ScalarChannel.klein_gordon`
  (Theorem 8.5: the reduced Lagrangian is the Klein–Gordon one, the dispersion relation and the
  radial equation of the static Yukawa kernel), `envelope_exact` (Theorem 8.7: the exact envelope
  equation) and `ScalarChannel.reduction` (Corollary 8.8).
-/

namespace QEG.PaperII.ScalarBridge

open Matrix QEG.PaperII.SameDatum QEG.PaperI

/-! ### Lemma 8.4 in every dimension -/

/-- the quadratic form of a symmetric array on a covector -/
def qform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ) : ℝ := ∑ μ, ∑ ν, A μ ν * k μ * k ν

/-- the carrier form `diag(1, −1, …, −1)` on a covector -/
def gform {m : ℕ} (k : Fin (m + 1) → ℝ) : ℝ := k 0 ^ 2 - ∑ i : Fin m, k i.succ ^ 2

theorem qform_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j, A i j = A j i) {p q : Fin n}
    (hpq : p ≠ q) (a b : ℝ) :
    qform A (Pi.single p a + Pi.single q b) = a ^ 2 * A p p + 2 * a * b * A p q + b ^ 2 * A q q := by
  simp only [qform, Pi.add_apply, Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib, mul_ite,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hs q p]; ring

theorem qform_triple {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j, A i j = A j i) {p q r : Fin n}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (a b c : ℝ) :
    qform A (Pi.single p a + Pi.single q b + Pi.single r c) =
      a ^ 2 * A p p + b ^ 2 * A q q + c ^ 2 * A r r + 2 * a * b * A p q + 2 * a * c * A p r +
        2 * b * c * A q r := by
  simp only [qform, Pi.add_apply, Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib, mul_ite,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hs q p, hs r p, hs r q]; ring

theorem gform_single_succ {m : ℕ} (i : Fin m) (x : ℝ) (k : Fin (m + 1) → ℝ) (hk : ∀ j, k j.succ = (Pi.single i x : Fin m → ℝ) j) :
    ∑ j : Fin m, k j.succ ^ 2 = x ^ 2 := by
  simp only [hk, Pi.single_apply]; simp [ite_pow, Finset.sum_ite_eq']

/-- **A common scalar null cone fixes the principal form** (Lemma 8.4), in spacetime dimension
`m + 1 ≥ 3`. -/
theorem common_null_cone {m : ℕ} (hm : 2 ≤ m) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hs : ∀ i j, A i j = A j i) (h : ∀ k, gform k = 0 → qform A k = 0) :
    ∀ μ ν, A μ ν = A 0 0 * (if μ = ν then (if μ = 0 then 1 else -1) else 0) := by
  -- the covectors `e⁰ ± eⁱ`
  have hpm : ∀ (i : Fin m) (s : ℝ), s ^ 2 = 1 →
      A 0 0 + 2 * s * A 0 i.succ + A i.succ i.succ = 0 := fun i s hs1 => by
    have hn : gform (Pi.single 0 1 + Pi.single i.succ s) = 0 := by
      unfold gform
      rw [gform_single_succ i s _ fun j => by
        simp [Pi.single_apply, Fin.succ_ne_zero, Fin.succ_inj]]
      simp [Pi.single_apply, (Fin.succ_ne_zero i).symm, hs1]
    have := h _ hn
    rw [qform_pair A hs (Fin.succ_ne_zero i).symm 1 s] at this
    linarith [show s ^ 2 * A i.succ i.succ = A i.succ i.succ by rw [hs1, one_mul]]
  have hdiag : ∀ i : Fin m, A i.succ i.succ = -A 0 0 ∧ A 0 i.succ = 0 := fun i => by
    have h1 := hpm i 1 (by norm_num); have h2 := hpm i (-1) (by norm_num)
    constructor <;> linarith
  -- the covectors `e⁰ + (eⁱ + eʲ)/√2`
  have hoff : ∀ i j : Fin m, i ≠ j → A i.succ j.succ = 0 := fun i j hij => by
    set s := Real.sqrt 2⁻¹ with hsdef
    have hs2 : s ^ 2 = 1 / 2 := by rw [hsdef, Real.sq_sqrt (by norm_num)]; norm_num
    have hij' : i.succ ≠ j.succ := fun e => hij (Fin.succ_injective _ e)
    have hn : gform (Pi.single 0 1 + Pi.single i.succ s + Pi.single j.succ s) = 0 := by
      unfold gform
      have : ∑ l : Fin m, (Pi.single 0 1 + Pi.single i.succ s + Pi.single j.succ s : Fin (m + 1) → ℝ) l.succ ^ 2 =
          s ^ 2 + s ^ 2 := by
        simp only [Pi.add_apply, Pi.single_apply, Fin.succ_ne_zero, if_false, zero_add, Fin.succ_inj]
        rw [Finset.sum_congr rfl fun l _ => show ((if l = i then s else 0) + if l = j then s else 0) ^ 2 =
          (if l = i then s ^ 2 else 0) + (if l = j then s ^ 2 else 0) by
            by_cases hli : l = i <;> by_cases hlj : l = j <;> simp_all]
        simp [Finset.sum_add_distrib]
      rw [this]; simp [Pi.single_apply, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm, hs2]; norm_num
    have := h _ hn
    rw [qform_triple A hs (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm hij' 1 s s] at this
    rw [(hdiag i).1, (hdiag j).1, (hdiag i).2, (hdiag j).2, hs2] at this
    have hsq : s * s = 1 / 2 := by rw [← sq, hs2]
    nlinarith [hsq]
  intro μ ν
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ ν with rfl | ⟨j, rfl⟩
  · simp
  · simp [(Fin.succ_ne_zero j).symm, (hdiag j).2]
  · simp only [Fin.succ_ne_zero i, if_false, mul_zero]; rw [hs]; exact (hdiag i).2
  · by_cases hij : i = j
    · subst hij; simp [Fin.succ_ne_zero, (hdiag i).1]
    · simp [Fin.succ_inj, hij, hoff i j hij]

/-! ### Clause (iii): no exponentially growing homogeneous history -/

/-- `q` grows exponentially forward: `C e^{a t} ≤ |q t|` for `t ≥ 0`, `a, C > 0` -/
def GrowsExp (q : ℝ → ℝ) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ t, 0 ≤ t → C * Real.exp (a * t) ≤ |q t|

/-- a homogeneous history `q̈ = −k q` -/
def IsHomHistory (k : ℝ) (q : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt q (deriv q t) t) ∧ ∀ t, HasDerivAt (deriv q) (-k * q t) t

/-- no homogeneous history grows exponentially in either history direction -/
def NoExpGrowth (k : ℝ) : Prop :=
  ∀ q, IsHomHistory k q → ¬ GrowsExp q ∧ ¬ GrowsExp (fun t => q (-t))

/-- an exponential is not dominated by an affine function on `t ≥ 0` -/
theorem not_exp_le_affine {a C A B : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ¬ ∀ t, 0 ≤ t → C * Real.exp (a * t) ≤ A + B * t := by
  intro h
  set T : ℝ := 1 + 2 * (|A| + |B|) / (C * a ^ 2) with hT
  have hCa : 0 < C * a ^ 2 := by positivity
  have hT1 : 1 ≤ T := by
    have : 0 ≤ 2 * (|A| + |B|) / (C * a ^ 2) := by positivity
    linarith
  have hT0 : 0 ≤ T := by linarith
  have h1 := h T hT0
  have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le hT0)
  have hAB : A + B * T ≤ (|A| + |B|) * T := by
    have := le_abs_self A; have := le_abs_self B
    have : B * T ≤ |B| * T := mul_le_mul_of_nonneg_right (le_abs_self B) hT0
    nlinarith [abs_nonneg A]
  have hkey : (C * a ^ 2) * (T - 1) = 2 * (|A| + |B|) := by
    rw [hT]; field_simp; ring
  have hq : C * ((a * T) ^ 2 / 2) ≤ C * Real.exp (a * T) := by
    have : (a * T) ^ 2 / 2 ≤ Real.exp (a * T) := by nlinarith [sq_nonneg (a * T)]
    exact mul_le_mul_of_nonneg_left this hC.le
  -- `C (aT)²/2 = (C a² T/2) T ≥ (|A| + |B| + C a²/2) T > (|A| + |B|) T`
  have hgt : (|A| + |B|) * T < C * ((a * T) ^ 2 / 2) := by
    have : C * ((a * T) ^ 2 / 2) = ((C * a ^ 2) * (T - 1) / 2 + C * a ^ 2 / 2) * T := by ring
    rw [this, hkey]
    have : 0 < C * a ^ 2 / 2 * T := by positivity
    nlinarith
  linarith

/-- a homogeneous history with `k ≥ 0` is bounded by an affine function of `|t|` -/
theorem history_affine_bound {k : ℝ} (hk : 0 ≤ k) {q : ℝ → ℝ} (hq : IsHomHistory k q) :
    ∃ A B : ℝ, ∀ t, |q t| ≤ A + B * |t| := by
  obtain ⟨h1, h2⟩ := hq
  rcases hk.lt_or_eq with hk | hk
  · -- energy `q'² + k q²` is constant
    have hd : ∀ t, HasDerivAt (fun t => deriv q t ^ 2 + k * q t ^ 2) 0 t := fun t => by
      have := ((h2 t).pow 2).add (((h1 t).pow 2).const_mul k)
      convert this using 1; ring
    have hE : ∀ t, deriv q t ^ 2 + k * q t ^ 2 = deriv q 0 ^ 2 + k * q 0 ^ 2 := fun t =>
      is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    refine ⟨Real.sqrt ((deriv q 0 ^ 2 + k * q 0 ^ 2) / k), 0, fun t => ?_⟩
    rw [zero_mul, add_zero]
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hk]
    nlinarith [hE t, sq_nonneg (deriv q t), sq_abs (q t)]
  · subst hk
    have hc : ∀ t, deriv q t = deriv q 0 := fun t =>
      is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
        (fun t => by simpa using (h2 t).deriv) t 0
    have hd : ∀ t, HasDerivAt (fun t => q t - deriv q 0 * t) 0 t := fun t => by
      have := (h1 t).sub ((hasDerivAt_id' t).const_mul (deriv q 0))
      convert this using 1; rw [hc t]; ring
    have hl : ∀ t, q t - deriv q 0 * t = q 0 := fun t => by
      have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
      simpa using this
    refine ⟨|q 0|, |deriv q 0|, fun t => ?_⟩
    have : q t = q 0 + deriv q 0 * t := by linarith [hl t]
    rw [this]
    calc |q 0 + deriv q 0 * t| ≤ |q 0| + |deriv q 0 * t| := abs_add_le _ _
      _ = |q 0| + |deriv q 0| * |t| := by rw [abs_mul]

/-- the reversed history `t ↦ q(−t)` is a homogeneous history with the same `k` -/
theorem IsHomHistory.reverse {k : ℝ} {q : ℝ → ℝ} (hq : IsHomHistory k q) :
    ∃ q' : ℝ → ℝ, (∀ t, q' t = q (-t)) ∧ IsHomHistory k q' := by
  obtain ⟨h1, h2⟩ := hq
  have hd1 : ∀ t, HasDerivAt (fun s => q (-s)) (-deriv q (-t)) t := fun t => by
    have := (h1 (-t)).comp t (hasDerivAt_neg t)
    convert this using 1
    · rfl
    · ring
  have hderiv : deriv (fun s => q (-s)) = fun t => -deriv q (-t) := funext fun t => (hd1 t).deriv
  refine ⟨fun s => q (-s), fun _ => rfl, fun t => by rw [hderiv]; exact hd1 t, fun t => ?_⟩
  rw [hderiv]
  have := ((h2 (-t)).comp t (hasDerivAt_neg t)).neg
  convert this using 1
  · funext x; simp
  · simp [Function.comp_def]

/-- **Proposition 8.3 (b)**, the equivalence: clause (iii) holds iff `k ≥ 0` (`k = H_S/Z_S`). -/
theorem noExpGrowth_iff (k : ℝ) : NoExpGrowth k ↔ 0 ≤ k := by
  constructor
  · intro h
    by_contra hneg
    push_neg at hneg
    set s := Real.sqrt (-k) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = -k := Real.sq_sqrt (by linarith)
    have hq1 : ∀ t, HasDerivAt (fun t => Real.exp (s * t)) (s * Real.exp (s * t)) t := fun t => by
      have := ((hasDerivAt_id' t).const_mul s).exp
      convert this using 1; ring
    have hderiv : deriv (fun t => Real.exp (s * t)) = fun t => s * Real.exp (s * t) :=
      funext fun t => (hq1 t).deriv
    have hist : IsHomHistory k (fun t => Real.exp (s * t)) := by
      refine ⟨fun t => by rw [hderiv]; exact hq1 t, fun t => ?_⟩
      rw [hderiv]
      have := (hq1 t).const_mul s
      convert this using 1; rw [← hs2]; ring
    refine (h _ hist).1 ⟨s, 1, hs0, one_pos, fun t _ => ?_⟩
    rw [one_mul, abs_of_pos (Real.exp_pos _)]
  · intro hk q hq
    obtain ⟨A, B, hAB⟩ := history_affine_bound hk hq
    constructor
    · rintro ⟨a, C, ha, hC, hg⟩
      exact not_exp_le_affine (A := A) (B := B) ha hC fun t ht => by
        have := hAB t; rw [abs_of_nonneg ht] at this; linarith [hg t ht]
    · rintro ⟨a, C, ha, hC, hg⟩
      exact not_exp_le_affine (A := A) (B := B) ha hC fun t ht => by
        have := hAB (-t); rw [abs_neg, abs_of_nonneg ht] at this; linarith [hg t ht]

/-! ### The scalar eigenchannel -/

/-- **A regular common-cone scalar eigenchannel** (Definition 8.2), with the readings of the proofs
of Proposition 8.3 and Lemma 8.4. `A` is the principal tensor, `H` the projected curvature of the
potential, `κ` the carrier modulus and `gV` the comparison of the marked direction. -/
structure ScalarChannel (𝒲 : World) where
  A : Matrix (Fin 4) (Fin 4) ℝ
  /-- Definition 8.2 (i) -/
  symm : ∀ i j, A i j = A j i
  /-- Definition 8.2 (i) -/
  nondeg : A.det ≠ 0
  /-- the projected curvature of the potential, `H_S = ⟨e_S, D²V e_S⟩` -/
  H : ℝ
  /-- the retained linear block carrying the channel: its Hessian `h_V`, its carrier comparison
  `g_V`, and the marked direction `e_S` -/
  n : ℕ
  hV : Matrix (Fin n) (Fin n) ℝ
  gVm : Matrix (Fin n) (Fin n) ℝ
  e : Fin n → ℝ
  hVu : IsUnit hV.det
  /-- the action-line modulus, positive once the action orientation is fixed (Paper I, Lemma 5.24) -/
  κ : ℝ
  κpos : 0 < κ
  /-- the bare source/determination port of the block (Paper I, Proposition 3.3, static clause):
  bare preparation `Φ` and bare reading `D`, with the prepared state `ĥ⁻¹ (κ g_V) v` of the bare
  source `J_v = −κ g_V v` -/
  Dst : Type
  Hs : Type
  R : Set Dst
  ρ : (Fin n → ℝ) → Dst
  ρinj : Function.Injective ρ
  fresh : ∀ w, ρ w ∉ R
  dat : Hs → Set Dst
  Φ : (Fin n → ℝ) → Hs
  D : Hs → (Fin n → ℝ)
  prep : ∀ v, dat (Φ v) = insert (ρ v) R
  read : ∀ x, ρ (D x) ∈ dat x
  prepared : ∀ v, D (Φ v) = (hV⁻¹ * (κ • gVm)) *ᵥ v
  /-- the time-kinetic coefficient of the channel is the block Hessian on the marked direction -/
  kin : A 0 0 = e ⬝ᵥ (hV *ᵥ e)
  /-- Definition 8.2 (ii): positive carrier comparison of the marked direction -/
  gVpos : 0 < e ⬝ᵥ (gVm *ᵥ e)
  /-- primitive congruence makes the Hessian natural under the stabilizer of the carrier (Paper I,
  Proposition 3.4 and Corollary 4.10), and a scalar mark preserves that stabilizer by the definition
  of a scalar mark (Definition 8.2): `A` and `Λ A Λᵀ` carry one description -/
  natural : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, Λᵀ * eta * Λ = eta → ∀ i j,
    (pairWorld 𝒲.B fun b => if b then A i j else (Λ * A * Λᵀ) i j).Part 𝒲
  /-- Definition 8.2 (iii): the selected homogeneous background is a state of the channel, no
  homogeneous history of `Z q̈ + H q = 0` grows exponentially in either history direction -/
  state : NoExpGrowth (H / A 0 0)

/-- the comparison of the marked direction, `g_V(e_S, e_S)` -/
def ScalarChannel.gV {𝒲 : World} (S : ScalarChannel 𝒲) : ℝ := S.e ⬝ᵥ (S.gVm *ᵥ S.e)


namespace ScalarChannel

variable {𝒲 : World}

/-- **Self-calibration on the channel** (Definition 8.2, time-kinetic orientation): the block
Hessian is `κ g_V` (Paper I, `self_calibration_from_bareness`), so `A⁰⁰ = κ g_V(e_S, e_S)`. -/
theorem calib (S : ScalarChannel 𝒲) : S.A 0 0 = S.κ * S.gV := by
  have h := self_calibration_from_bareness S.R S.ρ S.ρinj S.fresh S.dat S.Φ S.D S.prep S.read
    S.hV S.gVm S.κ S.hVu S.prepared
  rw [S.kin, h, gV, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem invariant (h𝒲 : 𝒲.SingleSubstrate) (S : ScalarChannel 𝒲) {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : Λᵀ * eta * Λ = eta) : Λ * S.A * Λᵀ = S.A := by
  ext i j
  have := pair_eq ((S.natural Λ hΛ i j).single h𝒲)
  simpa using this.symm

/-- the principal tensor is `A⁰⁰ g` (Proposition 8.3 (a)) -/
theorem principal (h𝒲 : 𝒲.SingleSubstrate) (S : ScalarChannel 𝒲) :
    S.A = S.A 0 0 • gmat ∧ 0 < S.A 0 0 := by
  obtain ⟨hz, hx, hb⟩ := gens_lorentz
  refine ⟨scalar_principal_tensor S.A S.symm (S.invariant h𝒲 hz) (S.invariant h𝒲 hx) (S.invariant h𝒲 hb), ?_⟩
  rw [S.calib]; exact mul_pos S.κpos S.gVpos

/-- **Common cone** (Proposition 8.3 (a)): the characteristic cone of `A` is the carrier cone. -/
theorem common_cone (h𝒲 : 𝒲.SingleSubstrate) (S : ScalarChannel 𝒲) (k : Fin 4 → ℝ) :
    qf S.A k = 0 ↔ nullG k := by
  obtain ⟨hA, hpos⟩ := S.principal h𝒲
  have : qf S.A k = S.A 0 0 * (k 0 ^ 2 - k 1 ^ 2 - k 2 ^ 2 - k 3 ^ 2) := by
    conv_lhs => rw [hA]
    simp [qf, gmat, Fin.sum_univ_four, diagonal_apply]; ring
  rw [this, nullG]
  constructor
  · intro h; exact (mul_eq_zero.1 h).resolve_left hpos.ne'
  · intro h; rw [h, mul_zero]

/-- **Scalar stability** (Proposition 8.3 (b)): `H_S ≥ 0`. -/
theorem stable (h𝒲 : 𝒲.SingleSubstrate) (S : ScalarChannel 𝒲) : 0 ≤ S.H := by
  have hZ := (S.principal h𝒲).2
  have := (noExpGrowth_iff _).1 S.state
  exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hZ)

/-- **Proposition 8.3 (b), the equivalence**: for a channel with (i) and (ii), clause (iii) holds
iff `H_S ≥ 0`. -/
theorem state_iff (h𝒲 : 𝒲.SingleSubstrate) (S : ScalarChannel 𝒲) :
    NoExpGrowth (S.H / S.A 0 0) ↔ 0 ≤ S.H := by
  have hZ := (S.principal h𝒲).2
  rw [noExpGrowth_iff]
  exact ⟨fun h => (div_nonneg_iff.1 h).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hZ),
    fun h => div_nonneg h hZ.le⟩

/-- **The Klein–Gordon bridge** (Theorem 8.5). With `Z = A⁰⁰ > 0`, `φ = √Z σ`, `μ² = H/Z`:
(i) the reduced Lagrangian `½(A^{μν} ∂σ ∂σ − H σ²)` is `½(g^{μν} ∂φ ∂φ − μ² φ²)` at every point;
(ii) with `m = ħ μ / c`, the plane wave of energy `E` and momentum `p` is on shell iff
`E² = c²p² + m²c⁴`; (iii) the static kernel `f = e^{−μr}/(4πr)` solves the radial equation away from
the source, in the form `(r f)'' = μ² (r f)` for `r > 0` (equivalent to `f'' + (2/r) f' = μ² f`).
The real mass needs `H ≥ 0`, which `stable` gives from clause (iii). -/
theorem klein_gordon (h𝒲 : 𝒲.SingleSubstrate) (S : ScalarChannel 𝒲) (hH : 0 ≤ S.H) (σ : ℝ) (dσ : Fin 4 → ℝ)
    (ħ c E p : ℝ) (hc : c ≠ 0) (hħ : ħ ≠ 0) :
    let Z := S.A 0 0
    let μ := Real.sqrt (S.H / Z)
    (1 / 2) * (qf S.A dσ - S.H * σ ^ 2) =
        (1 / 2) * (qf gmat (Real.sqrt Z • dσ) - μ ^ 2 * (Real.sqrt Z * σ) ^ 2) ∧
      ((E / (ħ * c)) ^ 2 - (p / ħ) ^ 2 - (ħ * μ / c * c / ħ) ^ 2 = 0 ↔
        E ^ 2 = c ^ 2 * p ^ 2 + (ħ * μ / c) ^ 2 * c ^ 4) ∧
      ∀ r : ℝ, 0 < r →
        deriv (deriv (fun s : ℝ => s * (Real.exp (-μ * s) / (4 * Real.pi * s)))) r =
          μ ^ 2 * (r * (Real.exp (-μ * r) / (4 * Real.pi * r))) := by
  intro Z μ
  obtain ⟨hA, hZ⟩ := S.principal h𝒲
  have hμ : μ ^ 2 = S.H / Z := Real.sq_sqrt (div_nonneg hH hZ.le)
  have hsZ : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hZ.le
  refine ⟨?_, kg_dispersion E p (ħ * μ / c) c ħ hc hħ, fun r hr => ?_⟩
  · have hq : ∀ v, qf S.A v = Z * qf gmat v := fun v => by
      conv_lhs => rw [hA]
      simp only [qf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hq]
    have hqs : qf gmat (Real.sqrt Z • dσ) = Real.sqrt Z ^ 2 * qf gmat dσ := by
      simp only [qf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hqs, mul_pow, hsZ, hμ]
    have hZ0 : Z ≠ 0 := hZ.ne'
    field_simp
  · have hr0 : r ≠ 0 := hr.ne'
    have hπ : (4 * Real.pi) ≠ 0 := by positivity
    have heq : (fun s : ℝ => s * (Real.exp (-μ * s) / (4 * Real.pi * s))) =ᶠ[nhds r]
        fun s => Real.exp (-μ * s) / (4 * Real.pi) := by
      filter_upwards [isOpen_ne.mem_nhds hr0] with s hs
      field_simp
    have hd1 : ∀ s, HasDerivAt (fun s => Real.exp (-μ * s) / (4 * Real.pi)) (-μ * Real.exp (-μ * s) / (4 * Real.pi)) s :=
      fun s => by
        have := (((hasDerivAt_id' s).const_mul (-μ)).exp).div_const (4 * Real.pi)
        convert this using 1; ring
    have hd2 : HasDerivAt (fun s => -μ * Real.exp (-μ * s) / (4 * Real.pi)) (μ ^ 2 * Real.exp (-μ * r) / (4 * Real.pi)) r := by
      have := ((((hasDerivAt_id' r).const_mul (-μ)).exp).const_mul (-μ)).div_const (4 * Real.pi)
      convert this using 1; ring
    have hD : deriv (fun s : ℝ => s * (Real.exp (-μ * s) / (4 * Real.pi * s))) =ᶠ[nhds r]
        fun s => -μ * Real.exp (-μ * s) / (4 * Real.pi) := by
      filter_upwards [isOpen_ne.mem_nhds hr0] with s hs
      have hes : (fun s : ℝ => s * (Real.exp (-μ * s) / (4 * Real.pi * s))) =ᶠ[nhds s]
          fun s => Real.exp (-μ * s) / (4 * Real.pi) := by
        filter_upwards [isOpen_ne.mem_nhds hs] with u hu
        field_simp
      rw [hes.deriv_eq, (hd1 s).deriv]
    rw [hD.deriv_eq, hd2.deriv]
    field_simp

end ScalarChannel

/-- **The exact envelope equation** (Theorem 8.7). If `φ(t) = e^{−iωt} ψ(t)` with `ω = m c²/ħ`, and
`(1/c²) φ̈ + (μ² − Δ + 2m𝒱/ħ²) φ = 0` with `μ = m c/ħ` (the Klein–Gordon equation with the curvature
modulation), then `iħ ψ̇ = −(ħ²/2m) Δψ + 𝒱 ψ + (ħ²/2mc²) ψ̈`. The values `ψ, ψ̇, ψ̈, Δψ` at one point
enter as numbers. -/
theorem envelope_exact (m c ħ 𝒱 t : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (hħ : ħ ≠ 0)
    (ψ ψd ψdd Δψ : ℂ) :
    let ω : ℂ := m * c ^ 2 / ħ
    let e : ℂ := Complex.exp (-Complex.I * ω * t)
    let φ := e * ψ
    let φdd := e * (ψdd - 2 * Complex.I * ω * ψd - ω ^ 2 * ψ)
    let Δφ := e * Δψ
    ((1 / c ^ 2 : ℂ) * φdd + ((m * c / ħ) ^ 2 : ℂ) * φ - Δφ + (2 * m * 𝒱 / ħ ^ 2 : ℂ) * φ = 0 ↔
      Complex.I * ħ * ψd = -(ħ ^ 2 / (2 * m)) * Δψ + 𝒱 * ψ + (ħ ^ 2 / (2 * m * c ^ 2)) * ψdd) := by
  intro ω e φ φdd Δφ
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have key : (1 / c ^ 2 : ℂ) * φdd + ((m * c / ħ) ^ 2 : ℂ) * φ - Δφ + (2 * m * 𝒱 / ħ ^ 2 : ℂ) * φ =
      e * ((2 * m / ħ ^ 2) * (-(Complex.I * ħ * ψd) + (-(ħ ^ 2 / (2 * m)) * Δψ + 𝒱 * ψ +
        (ħ ^ 2 / (2 * m * c ^ 2)) * ψdd))) := by
    simp only [φdd, φ, Δφ, ω]
    field_simp
    ring_nf
  rw [key]
  constructor
  · intro h
    have h2 := (mul_eq_zero.1 h).resolve_left he
    have h3 := (mul_eq_zero.1 h2).resolve_left (by
      have : (2 : ℂ) * m / ħ ^ 2 ≠ 0 := by
        apply div_ne_zero (mul_ne_zero two_ne_zero hm') (pow_ne_zero 2 hħ')
      exact this)
    linear_combination -h3
  · intro h
    linear_combination (-(e * (2 * m / ħ ^ 2))) * h

/-- **Reduction of the scalar eigenchannel** (Corollary 8.8, on a stable channel, `H ≥ 0` as in the
statement): common cone, `Z > 0`, the
Klein–Gordon reduction and the free Schrödinger bound on `|p| ≤ ε m c` (pointwise in the momentum;
Plancherel's theorem, standard, gives the operator form). -/
theorem ScalarChannel.reduction {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : ScalarChannel 𝒲)
    (hH : 0 ≤ S.H)
    (mS c p ε : ℝ) (hm : 0 < mS) (hc : 0 < c) (hp : |p| ≤ ε * mS * c) :
    (∀ k, qf S.A k = 0 ↔ nullG k) ∧ 0 < S.A 0 0 ∧
      p ^ 2 / (2 * mS) - (Real.sqrt (mS ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) - mS * c ^ 2) ≤
        ε ^ 2 / 4 * (p ^ 2 / (2 * mS)) :=
  ⟨S.common_cone h𝒲, (S.principal h𝒲).2, (schrodinger_bound mS c p hm hc ε hp).2.1⟩

/-! ### Nonvacuity -/

theorem lorentz_contra {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λᵀ * eta * Λ = eta) : Λ * eta * Λᵀ = eta := by
  have he : eta * eta = 1 := by
    rw [eta, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> norm_num
  have hl : (eta * Λᵀ * eta) * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Λᵀ, hΛ, he]
  have hr := mul_eq_one_comm.1 hl
  calc Λ * eta * Λᵀ = Λ * (eta * Λᵀ * eta) * eta := by
        rw [Matrix.mul_assoc Λ (eta * Λᵀ * eta), Matrix.mul_assoc (eta * Λᵀ), he, Matrix.mul_one,
          Matrix.mul_assoc]
    _ = eta := by rw [hr, Matrix.one_mul]

/-- every solution of `q̈ = −q` is periodic of period `2π` -/
theorem harmonic_periodic (q : ℝ → ℝ) (h1 : ∀ t, HasDerivAt q (deriv q t) t)
    (h2 : ∀ t, HasDerivAt (deriv q) (-q t) t) : Function.Periodic q (2 * Real.pi) := by
  set w : ℝ → ℝ := fun t => q t - (q 0 * Real.cos t + deriv q 0 * Real.sin t) with hw
  set w' : ℝ → ℝ := fun t => deriv q t - (-q 0 * Real.sin t + deriv q 0 * Real.cos t) with hw'
  have dw : ∀ t, HasDerivAt w (w' t) t := fun t => by
    have := (h1 t).sub (((Real.hasDerivAt_cos t).const_mul (q 0)).add ((Real.hasDerivAt_sin t).const_mul (deriv q 0)))
    convert this using 1; first | (simp [w']; ring) | simp [w']
  have dw' : ∀ t, HasDerivAt w' (-w t) t := fun t => by
    have := (h2 t).sub (((Real.hasDerivAt_sin t).const_mul (-q 0)).add ((Real.hasDerivAt_cos t).const_mul (deriv q 0)))
    convert this using 1; first | (simp [w]; ring) | simp [w]
  have hE : ∀ t, w t ^ 2 + w' t ^ 2 = w 0 ^ 2 + w' 0 ^ 2 := by
    have hd : ∀ t, HasDerivAt (fun t => w t ^ 2 + w' t ^ 2) 0 t := fun t => by
      have := ((dw t).pow 2).add ((dw' t).pow 2)
      convert this using 1; ring
    intro t
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have h0 : w 0 = 0 ∧ w' 0 = 0 := by simp [w, w']
  have hz : ∀ t, w t = 0 := fun t => by
    have := hE t; rw [h0.1, h0.2] at this
    nlinarith [sq_nonneg (w t), sq_nonneg (w' t)]
  intro t
  have a := hz (t + 2 * Real.pi); have b := hz t
  simp only [w] at a b
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi] at a
  linarith

/-- **The structure of Definition 8.2 is not vacuous**: the principal tensor `g` itself, `H = 1`,
a one-dimensional block with `h_V = g_V = 1`, `κ = 1` and the identity bare port, over
`constWorld`; every Lorentz transformation fixes `g`. -/
noncomputable def scalarWitness : ScalarChannel constWorld where
  A := gmat
  symm i j := by fin_cases i <;> fin_cases j <;> simp [gmat]
  nondeg := by simp [gmat, Matrix.det_diagonal, Fin.prod_univ_four]
  H := 1
  n := 1
  hV := 1
  gVm := 1
  e := fun _ => 1
  hVu := by simp
  κ := 1
  κpos := one_pos
  Dst := Fin 1 → ℝ
  Hs := Fin 1 → ℝ
  R := ∅
  ρ := id
  ρinj := Function.injective_id
  fresh _ := Set.notMem_empty _
  dat x := {x}
  Φ := id
  D := id
  prep v := by simp
  read x := rfl
  prepared v := by simp
  kin := by simp [gmat, dotProduct]
  gVpos := by simp [dotProduct]
  natural Λ hΛ i j := constPart _ (by
    have : Λ * gmat * Λᵀ = gmat := lorentz_contra hΛ
    simp [this])
  state := (noExpGrowth_iff _).2 (by simp [gmat])


end QEG.PaperII.ScalarBridge
