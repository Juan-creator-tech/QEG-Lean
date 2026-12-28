module

public import Mathlib
public import QEG.PaperVN.HigherOrder

/-!
# Paper V: the envelope of the running vertex

The retained–fast vertex of the running cell quartic `(1/24)Σ_c Λ(u_n)(ξ_c)`, `ξ_c = u/√8 + y_c`,
is bounded by the same polynomial envelope as the canonical vertex, with prefactor `g_up`:

* `T4`, `Qf_add`: the quadrilinear form of a symmetric four-index tensor and the binomial
  expansion of its quartic;
* `T4_Lam`, `Ppair`: the running chart as three pairing channels;
* `pair_le`, `Ppair_le`, `T4_Lam_le`: with `|u_ττ| ≤ 9g`, `|u_τS| ≤ 6g`, `|u_SS| ≤ g` the chart has
  quadrilinear norm at most `54g`, i.e. `(1/24)Λ` has norm `≤ gC_*²/4`, `C_* = 3`;
* `Frun`, `Frun_eq`, `Frun_envelope`: the non-retained part of the running cell quartic obeys
  `|F| ≤ (g/4)C_*²[|y|⁴ + (3/4)|u|²|y|² + (4/√8)|u||y|³]` (eq. `qeguvpolynomialbound`);
* `master_flow_carrier_running`: the RG closure with the running vertex, its envelope derived from
  the positivity of the running quartics.
-/

open Matrix

@[expose] public section

namespace QEG.PaperVN.FastSector

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticStep

def T4 (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (a b c d : Fin 6 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j k l * a i * b j * c k * d l

variable (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ)

theorem Qf_T4 (X : Fin 6 → ℝ) : Qf T X = T4 T X X X X := rfl

theorem T4_add1 (a a' b c d : Fin 6 → ℝ) : T4 T (a + a') b c d = T4 T a b c d + T4 T a' b c d := by
  simp only [T4, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem T4_add2 (a b b' c d : Fin 6 → ℝ) : T4 T a (b + b') c d = T4 T a b c d + T4 T a b' c d := by
  simp only [T4, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem T4_add3 (a b c c' d : Fin 6 → ℝ) : T4 T a b (c + c') d = T4 T a b c d + T4 T a b c' d := by
  simp only [T4, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem T4_add4 (a b c d d' : Fin 6 → ℝ) : T4 T a b c (d + d') = T4 T a b c d + T4 T a b c d' := by
  simp only [T4, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem T4_smul1 (s : ℝ) (a b c d : Fin 6 → ℝ) : T4 T (s • a) b c d = s * T4 T a b c d := by
  simp only [T4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
theorem T4_smul2 (s : ℝ) (a b c d : Fin 6 → ℝ) : T4 T a (s • b) c d = s * T4 T a b c d := by
  simp only [T4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem T4_sum4 {ι : Type*} (s : Finset ι) (a b c : Fin 6 → ℝ) (y : ι → Fin 6 → ℝ) :
    ∑ m ∈ s, T4 T a b c (y m) = T4 T a b c (∑ m ∈ s, y m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [T4]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, T4_add4]

variable {T}

theorem T4_s12 (hT : Sym4 T) (a b c d : Fin 6 → ℝ) : T4 T a b c d = T4 T b a c d := by
  unfold T4; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hT.s12]; ring
theorem T4_s23 (hT : Sym4 T) (a b c d : Fin 6 → ℝ) : T4 T a b c d = T4 T a c b d := by
  unfold T4
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [hT.s23]; ring
theorem T4_s34 (hT : Sym4 T) (a b c d : Fin 6 → ℝ) : T4 T a b c d = T4 T a b d c := by
  unfold T4
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hT.s34]; ring

/-- Binomial expansion of a symmetric quartic. -/
theorem Qf_add (hT : Sym4 T) (x y : Fin 6 → ℝ) :
    Qf T (x + y) = T4 T x x x x + 4 * T4 T x x x y + 6 * T4 T x x y y + 4 * T4 T x y y y +
      T4 T y y y y := by
  rw [Qf_T4]
  simp only [T4_add1, T4_add2, T4_add3, T4_add4]
  have s12 := T4_s12 hT; have s23 := T4_s23 hT; have s34 := T4_s34 hT
  have h1 : T4 T x x y x = T4 T x x x y := s34 _ _ _ _
  have h2 : T4 T x y x x = T4 T x x x y := (s23 _ _ _ _).trans h1
  have h3 : T4 T y x x x = T4 T x x x y := (s12 _ _ _ _).trans h2
  have h8 : T4 T x y x y = T4 T x x y y := s23 _ _ _ _
  have h7 : T4 T x y y x = T4 T x x y y := (s34 _ _ _ _).trans h8
  have h6 : T4 T y x x y = T4 T x x y y := (s12 _ _ _ _).trans h8
  have h5 : T4 T y x y x = T4 T x x y y := (s12 _ _ _ _).trans h7
  have h4 : T4 T y y x x = T4 T x x y y := (s23 _ _ _ _).trans h5
  have h11 : T4 T y x y y = T4 T x y y y := s12 _ _ _ _
  have h10 : T4 T y y x y = T4 T x y y y := (s23 _ _ _ _).trans h11
  have h9 : T4 T y y y x = T4 T x y y y := (s34 _ _ _ _).trans h10
  linarith [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- Shear part of a dot product. -/
def sh (a b : Fin 6 → ℝ) : ℝ := a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 + a 5 * b 5

/-- One pairing channel of the running chart. -/
def Ppair (utt uts uss : ℝ) (a b c d : Fin 6 → ℝ) : ℝ :=
  2 * utt * (a 0 * b 0 * (c 0 * d 0)) + uts * (a 0 * b 0 * sh c d + sh a b * (c 0 * d 0)) +
    2 * uss * (sh a b * sh c d)

set_option maxHeartbeats 4000000 in
theorem T4_Lam (utt uts uss : ℝ) (a b c d : Fin 6 → ℝ) :
    T4 (Lam utt uts uss) a b c d = Ppair utt uts uss a b c d + Ppair utt uts uss a c b d +
      Ppair utt uts uss a d b c := by
  simp only [T4, Fin.sum_univ_six, Lam, S3, dl, ntr, Ppair, sh]
  norm_num
  ring


theorem T4_smul3 (s : ℝ) (a b c d : Fin 6 → ℝ) : T4 T a b (s • c) d = s * T4 T a b c d := by
  simp only [T4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
theorem T4_smul4 (s : ℝ) (a b c d : Fin 6 → ℝ) : T4 T a b c (s • d) = s * T4 T a b c d := by
  simp only [T4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem sh_sq (a b : Fin 6 → ℝ) : sh a b ^ 2 ≤ sh a a * sh b b := by
  unfold sh
  nlinarith [sq_nonneg (a 1 * b 2 - a 2 * b 1), sq_nonneg (a 1 * b 3 - a 3 * b 1),
    sq_nonneg (a 1 * b 4 - a 4 * b 1), sq_nonneg (a 1 * b 5 - a 5 * b 1),
    sq_nonneg (a 2 * b 3 - a 3 * b 2), sq_nonneg (a 2 * b 4 - a 4 * b 2),
    sq_nonneg (a 2 * b 5 - a 5 * b 2), sq_nonneg (a 3 * b 4 - a 4 * b 3),
    sq_nonneg (a 3 * b 5 - a 5 * b 3), sq_nonneg (a 4 * b 5 - a 5 * b 4)]

theorem sh_self_nonneg (a : Fin 6 → ℝ) : 0 ≤ sh a a := by
  unfold sh; nlinarith [mul_self_nonneg (a 1), mul_self_nonneg (a 2), mul_self_nonneg (a 3),
    mul_self_nonneg (a 4), mul_self_nonneg (a 5)]

theorem dot_split (a : Fin 6 → ℝ) : a ⬝ᵥ a = a 0 ^ 2 + sh a a := by
  simp [dotProduct, Fin.sum_univ_six, sh]; ring

/-- `3|a₀||b₀| + |sh(a,b)| ≤ 3|a||b|`: the chart weights `(3, 1)` are dominated by `C_* = 3`. -/
theorem pair_le (a b : Fin 6 → ℝ) :
    3 * (|a 0| * |b 0|) + |sh a b| ≤ 3 * (√(a ⬝ᵥ a) * √(b ⬝ᵥ b)) := by
  have hs := sh_sq a b
  have ha := sh_self_nonneg a; have hb := sh_self_nonneg b
  set σa := √(sh a a); set σb := √(sh b b)
  have hsh : |sh a b| ≤ σa * σb := by
    rw [← Real.sqrt_mul ha, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt hs
  have hσa : σa ^ 2 = sh a a := Real.sq_sqrt ha
  have hσb : σb ^ 2 = sh b b := Real.sq_sqrt hb
  have h2 : (|a 0| * |b 0| + σa * σb) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
    rw [dot_split, dot_split, ← hσa, ← hσb, ← sq_abs (a 0), ← sq_abs (b 0)]
    nlinarith [sq_nonneg (|a 0| * σb - σa * |b 0|)]
  have h3 : |a 0| * |b 0| + σa * σb ≤ √(a ⬝ᵥ a) * √(b ⬝ᵥ b) := by
    rw [← Real.sqrt_mul (dot_self_nonneg a)]
    calc |a 0| * |b 0| + σa * σb = √((|a 0| * |b 0| + σa * σb) ^ 2) :=
          (Real.sqrt_sq (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).symm
      _ ≤ _ := Real.sqrt_le_sqrt h2
  have : 0 ≤ σa * σb := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith

/-- One pairing channel of the running chart is bounded by `2g(3|a₀||b₀| + |sh(a,b)|)(…)`. -/
theorem Ppair_le {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g)
    (h2 : |uss| ≤ g) (a b c d : Fin 6 → ℝ) :
    |Ppair utt uts uss a b c d| ≤ 18 * g * ((√(a ⬝ᵥ a) * √(b ⬝ᵥ b)) * (√(c ⬝ᵥ c) * √(d ⬝ᵥ d))) := by
  have hab := pair_le a b
  have hcd := pair_le c d
  have key : |Ppair utt uts uss a b c d| ≤
      2 * g * ((3 * (|a 0| * |b 0|) + |sh a b|) * (3 * (|c 0| * |d 0|) + |sh c d|)) := by
    unfold Ppair
    have e1 : |2 * utt * (a 0 * b 0 * (c 0 * d 0))| ≤ 18 * g * (|a 0| * |b 0| * (|c 0| * |d 0|)) := by
      simp only [abs_mul]; norm_num
      have : 0 ≤ |a 0| * |b 0| * (|c 0| * |d 0|) := by positivity
      nlinarith
    have e2 : |uts * (a 0 * b 0 * sh c d + sh a b * (c 0 * d 0))| ≤
        6 * g * (|a 0| * |b 0| * |sh c d| + |sh a b| * (|c 0| * |d 0|)) := by
      rw [abs_mul]
      have : |a 0 * b 0 * sh c d + sh a b * (c 0 * d 0)| ≤
          |a 0| * |b 0| * |sh c d| + |sh a b| * (|c 0| * |d 0|) := by
        refine (abs_add_le _ _).trans (le_of_eq ?_); simp [abs_mul]
      exact mul_le_mul h1 this (abs_nonneg _) (by positivity)
    have e3 : |2 * uss * (sh a b * sh c d)| ≤ 2 * g * (|sh a b| * |sh c d|) := by
      simp only [abs_mul]; norm_num
      have : 0 ≤ |sh a b| * |sh c d| := by positivity
      nlinarith
    calc _ ≤ |2 * utt * (a 0 * b 0 * (c 0 * d 0)) + uts * (a 0 * b 0 * sh c d + sh a b * (c 0 * d 0))| +
          |2 * uss * (sh a b * sh c d)| := abs_add_le _ _
      _ ≤ |2 * utt * (a 0 * b 0 * (c 0 * d 0))| + |uts * (a 0 * b 0 * sh c d + sh a b * (c 0 * d 0))| +
          |2 * uss * (sh a b * sh c d)| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by nlinarith
  refine key.trans ?_
  have p1 : 0 ≤ 3 * (|a 0| * |b 0|) + |sh a b| := by positivity
  have p2 : 0 ≤ 3 * (|c 0| * |d 0|) + |sh c d| := by positivity
  have := mul_le_mul hab hcd p2 (by positivity)
  nlinarith

/-- **Quadrilinear norm of the running chart**: with `|u_ττ| ≤ 9g`, `|u_τS| ≤ 6g`,
`|u_SS| ≤ g`, `|Λ(a,b,c,d)| ≤ 54g|a||b||c||d|`, i.e. the running quartic `(1/24)Λ` has norm at
most `gC_*²/4` with `C_* = 3`. -/
theorem T4_Lam_le {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g)
    (h2 : |uss| ≤ g) (a b c d : Fin 6 → ℝ) :
    |T4 (Lam utt uts uss) a b c d| ≤
      54 * g * ((√(a ⬝ᵥ a) * √(b ⬝ᵥ b)) * (√(c ⬝ᵥ c) * √(d ⬝ᵥ d))) := by
  rw [T4_Lam]
  have q1 := Ppair_le hg h0 h1 h2 a b c d
  have q2 := Ppair_le hg h0 h1 h2 a c b d
  have q3 := Ppair_le hg h0 h1 h2 a d b c
  calc _ ≤ |Ppair utt uts uss a b c d| + |Ppair utt uts uss a c b d| + |Ppair utt uts uss a d b c| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ _ := by
        have e2 : (√(a ⬝ᵥ a) * √(c ⬝ᵥ c)) * (√(b ⬝ᵥ b) * √(d ⬝ᵥ d)) =
            (√(a ⬝ᵥ a) * √(b ⬝ᵥ b)) * (√(c ⬝ᵥ c) * √(d ⬝ᵥ d)) := by ring
        have e3 : (√(a ⬝ᵥ a) * √(d ⬝ᵥ d)) * (√(b ⬝ᵥ b) * √(c ⬝ᵥ c)) =
            (√(a ⬝ᵥ a) * √(b ⬝ᵥ b)) * (√(c ⬝ᵥ c) * √(d ⬝ᵥ d)) := by ring
        rw [e2] at q2; rw [e3] at q3; linarith

/-- The non-retained part of the running cell quartic `(1/24)Σ_c Λ(ξ_c)`, `ξ_c = u/√8 + y_c`. -/
noncomputable def Frun (utt uts uss : ℝ) (u : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  1 / 24 * (∑ c, Qf (Lam utt uts uss) ((1 / √8) • u + y c) - Qf (Lam utt uts uss) u / 8)

theorem T4_zero4 (a b c : Fin 6 → ℝ) : T4 T a b c 0 = 0 := by simp [T4]

/-- The running vertex reduced to its fast-quadratic, -cubic and -quartic parts. -/
theorem Frun_eq (utt uts uss : ℝ) (u : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) (hy : ∑ c, y c = 0) :
    Frun utt uts uss u y = 1 / 24 * ∑ c, (6 / 8 * T4 (Lam utt uts uss) u u (y c) (y c) +
      4 / √8 * T4 (Lam utt uts uss) u (y c) (y c) (y c) +
      T4 (Lam utt uts uss) (y c) (y c) (y c) (y c)) := by
  have hL := Lam_sym4 utt uts uss
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h8p : 0 < √8 := by positivity
  have hs2 : (1 / √8) * (1 / √8) = (1 / 8 : ℝ) := by
    rw [← sq, div_pow, h8]; norm_num
  have hx4 : T4 (Lam utt uts uss) ((1 / √8) • u) ((1 / √8) • u) ((1 / √8) • u) ((1 / √8) • u) =
      1 / 64 * T4 (Lam utt uts uss) u u u u := by
    rw [T4_smul1, T4_smul2, T4_smul3, T4_smul4]
    rw [show (1 / 64 : ℝ) = ((1 / √8) * (1 / √8)) * ((1 / √8) * (1 / √8)) by rw [hs2]; norm_num]
    ring
  have hlin : ∑ c, T4 (Lam utt uts uss) ((1 / √8) • u) ((1 / √8) • u) ((1 / √8) • u) (y c) = 0 := by
    rw [T4_sum4 (Lam utt uts uss) Finset.univ, hy, T4_zero4]
  have hc : ∀ c, Qf (Lam utt uts uss) ((1 / √8) • u + y c) =
      1 / 64 * T4 (Lam utt uts uss) u u u u +
      4 * T4 (Lam utt uts uss) ((1 / √8) • u) ((1 / √8) • u) ((1 / √8) • u) (y c) +
      (6 / 8 * T4 (Lam utt uts uss) u u (y c) (y c) +
        4 / √8 * T4 (Lam utt uts uss) u (y c) (y c) (y c) +
        T4 (Lam utt uts uss) (y c) (y c) (y c) (y c)) := by
    intro c
    have hx2 : T4 (Lam utt uts uss) ((1 / √8) • u) ((1 / √8) • u) (y c) (y c) =
        1 / 8 * T4 (Lam utt uts uss) u u (y c) (y c) := by
      rw [T4_smul1 (Lam utt uts uss) (1 / √8) u ((1 / √8) • u) (y c) (y c),
        T4_smul2 (Lam utt uts uss) (1 / √8) u u (y c) (y c), ← mul_assoc, hs2]
    have hx1 : T4 (Lam utt uts uss) ((1 / √8) • u) (y c) (y c) (y c) =
        1 / √8 * T4 (Lam utt uts uss) u (y c) (y c) (y c) :=
      T4_smul1 (Lam utt uts uss) (1 / √8) u (y c) (y c) (y c)
    rw [Qf_add hL, hx4, hx2, hx1]
    ring
  unfold Frun
  have h4 : ∑ c, 4 * T4 (Lam utt uts uss) ((1 / √8) • u) ((1 / √8) • u) ((1 / √8) • u) (y c) = 0 := by
    rw [← Finset.mul_sum, hlin, mul_zero]
  rw [Finset.sum_congr rfl fun c _ => hc c, Finset.sum_add_distrib, Finset.sum_add_distrib, h4]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Qf_T4]
  ring

/-- **The envelope of the running vertex** (Supp. eq. `qeguvpolynomialbound` for the running
form): if the running quartics obey `|u_ττ| ≤ 9g`, `|u_τS| ≤ 6g`, `|u_SS| ≤ g` (in particular
when `0 ≤ u_i ≤ g_up u_i(0)/γ`), the non-retained part of the running cell quartic satisfies
`|F| ≤ (g/4)C_*²[|y|⁴ + (3/4)|u|²|y|² + (4/√8)|u||y|³]` with `C_* = 3`. -/
theorem Frun_envelope {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g)
    (h2 : |uss| ≤ g) (u : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) (hy : ∑ c, y c = 0) :
    |Frun utt uts uss u y| ≤ g / 4 * 9 * vbound u y := by
  rw [Frun_eq utt uts uss u y hy]
  set U := u ⬝ᵥ u
  have hU : 0 ≤ U := dot_self_nonneg u
  have hNU : √U * √U = U := Real.mul_self_sqrt hU
  have hq : ∀ c, 0 ≤ y c ⬝ᵥ y c := fun c => dot_self_nonneg _
  have hN : ∀ c, √(y c ⬝ᵥ y c) * √(y c ⬝ᵥ y c) = y c ⬝ᵥ y c := fun c => Real.mul_self_sqrt (hq c)
  have h8 : 0 < √8 := by positivity
  -- termwise bound in each cell
  have hcell : ∀ c, |6 / 8 * T4 (Lam utt uts uss) u u (y c) (y c) +
      4 / √8 * T4 (Lam utt uts uss) u (y c) (y c) (y c) + T4 (Lam utt uts uss) (y c) (y c) (y c) (y c)| ≤
      54 * g * (3 / 4 * U * (y c ⬝ᵥ y c) + 4 / √8 * √U * ((y c ⬝ᵥ y c) * √(y c ⬝ᵥ y c)) +
        (y c ⬝ᵥ y c) * (y c ⬝ᵥ y c)) := by
    intro c
    have b2 := T4_Lam_le hg h0 h1 h2 u u (y c) (y c)
    have b3 := T4_Lam_le hg h0 h1 h2 u (y c) (y c) (y c)
    have b4 := T4_Lam_le hg h0 h1 h2 (y c) (y c) (y c) (y c)
    rw [hNU, hN] at b2
    rw [hN] at b4
    have e3 : √U * √(y c ⬝ᵥ y c) * (√(y c ⬝ᵥ y c) * √(y c ⬝ᵥ y c)) =
        √U * ((y c ⬝ᵥ y c) * √(y c ⬝ᵥ y c)) := by rw [hN]; ring
    rw [e3] at b3
    have p : 0 < 4 / √8 := by positivity
    calc _ ≤ |6 / 8 * T4 (Lam utt uts uss) u u (y c) (y c)| +
          |4 / √8 * T4 (Lam utt uts uss) u (y c) (y c) (y c)| +
          |T4 (Lam utt uts uss) (y c) (y c) (y c) (y c)| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 6 / 8 * (54 * g * (U * (y c ⬝ᵥ y c))) + 4 / √8 * (54 * g * (√U * ((y c ⬝ᵥ y c) *
            √(y c ⬝ᵥ y c)))) + 54 * g * ((y c ⬝ᵥ y c) * (y c ⬝ᵥ y c)) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6 / 8), abs_of_pos p]
          gcongr
      _ = _ := by ring
  have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun c _ => hcell c)
  -- sum over the cells
  have hY := Ysq_nonneg y
  have hYc : ∀ c, y c ⬝ᵥ y c ≤ Ysq y := fun c => Finset.single_le_sum (f := fun c => y c ⬝ᵥ y c)
    (fun c _ => hq c) (Finset.mem_univ c)
  have s1 : ∑ c, 3 / 4 * U * (y c ⬝ᵥ y c) = 3 / 4 * U * Ysq y := by rw [← Finset.mul_sum]; rfl
  have s2 : ∑ c, 4 / √8 * √U * ((y c ⬝ᵥ y c) * √(y c ⬝ᵥ y c)) ≤
      4 / √8 * √U * (Ysq y * √(Ysq y)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pow32_le _ hq) (by positivity)
  have s3 : ∑ c, (y c ⬝ᵥ y c) * (y c ⬝ᵥ y c) ≤ Ysq y ^ 2 := by
    calc ∑ c, (y c ⬝ᵥ y c) * (y c ⬝ᵥ y c) ≤ ∑ c, (y c ⬝ᵥ y c) * Ysq y :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hYc c) (hq c)
      _ = Ysq y ^ 2 := by rw [← Finset.sum_mul, sq]; rfl
  have htot : ∑ c, 54 * g * (3 / 4 * U * (y c ⬝ᵥ y c) + 4 / √8 * √U * ((y c ⬝ᵥ y c) *
      √(y c ⬝ᵥ y c)) + (y c ⬝ᵥ y c) * (y c ⬝ᵥ y c)) ≤ 54 * g * vbound u y := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s1]
    unfold vbound
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 24)]
  have := mul_le_mul_of_nonneg_left (hsum.trans htot) (by norm_num : (0:ℝ) ≤ 1 / 24)
  linarith

end QEG.PaperVN.FastSector

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.N.Gravity.QuarticBeta QEG.PaperVN.LadderRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.SchurExtraction

/-- **The RG closure at the carrier point with the running vertex**: as
`master_flow_carrier_final`, with the vertex the non-retained part of the running cell quartic
`(1/24)Σ_c Λ(u_n)(ξ_c)`, whose envelope by `g_up` is derived from the positivity of the running
quartics (`T4_Lam_le`, `Frun_envelope`). -/
theorem master_flow_carrier_running
    (u : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hS14 : ∀ n, |yS n| ≤ 1 / 4)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.N.Principle.gammaQEG *
      (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.N.Gravity.CarrierInputs.nu 299792458)))
    (hzp : ∀ n X, 1 / 24 * Qf (Lam (u 0 (n + 1)) (u 1 (n + 1)) (u 2 (n + 1))) X =
      1 / 24 * Qf (Lam (u 0 n) (u 1 n) (u 2 n)) X + zp (u 0 n) (u 1 n) (u 2 n) (μ n) (μS n) X +
      1 / 24 * Qf (Lam
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 0)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 1)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 2)) X)
    (rS : ℕ → ℝ)
    (hyS : ∀ n, yS (n + 1) = 4 * (yS n + QEG.N.Principle.gammaQEG *
      (QEG.PaperVN.ShearCell.tadShear κ (y n) (yS n) + rS n)))
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n)
    {m nf : Type*} [Fintype m] [Fintype nf] [DecidableEq nf]
    (W : ℕ → Matrix nf m ℝ) (A A₀ : ℕ → Matrix nf nf ℝ) (hA : ∀ n, (A n).PosDef)
    (hle : ∀ n, (A n - A₀ n).PosSemidef) (Δ : ℝ)
    {κs : Type*} [Fintype κs] (ω : ℕ → κs → ℝ) (occ : ℕ → nf → κs → ℕ) (Vq : ℕ → nf → ℝ)
    (hA₀def : ∀ n, A₀ n = diagonal (fun i => ∑ k, ω n k * occ n i k + Vq n i))
    (hω : ∀ n k, Δ ≤ ω n k) (hocc : ∀ n i, occ n i ≠ 0) (hVq : ∀ n i, 0 ≤ Vq n i) (hΔ : (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2 ≤ Δ)
    (eτ eS : Fin 6 → ℝ) (heτ : eτ ⬝ᵥ eτ = 1) (heS : eS ⬝ᵥ eS = 1)
    (hpert : ∀ n, QEG.N.Principle.gammaQEG * |r n| ≤
      (16 * √(∫ ω, FastSector.H1 κ QEG.N.Principle.gammaQEG eτ (Y n ω) ^ 2 ∂(Pn n)) ^ 2 +
        8 * √(∫ ω, FastSector.H2 κ QEG.N.Principle.gammaQEG eτ (Y n ω) ^ 2 ∂(Pn n)) *
          √(∫ ω, FastSector.V0 κ QEG.N.Principle.gammaQEG (Y n ω) ^ 2 ∂(Pn n))) / Δ)
    (hpertS : ∀ n, QEG.N.Principle.gammaQEG * |rS n| ≤
      (16 * √(∫ ω, FastSector.H1 κ QEG.N.Principle.gammaQEG eS (Y n ω) ^ 2 ∂(Pn n)) ^ 2 +
        8 * √(∫ ω, FastSector.H2 κ QEG.N.Principle.gammaQEG eS (Y n ω) ^ 2 ∂(Pn n)) *
          √(∫ ω, FastSector.V0 κ QEG.N.Principle.gammaQEG (Y n ω) ^ 2 ∂(Pn n))) / Δ)
    (Pr : ℕ → Measure (Fin 6 → ℝ)) [hPr : ∀ n, IsFiniteMeasure (Pr n)]
    (hYm : ∀ n, Measurable (Y n))
    (hY2 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 2) (Pn n))
    (hY3 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 3) (Pn n))
    (hY4 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 4) (Pn n))
    (hm2 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 2 ∂(Pn n)) ≤
      (1 / 2) * Real.sqrt (42 * 44) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2)
    (hm3 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 3 ∂(Pn n)) ≤
      Real.sqrt (42 * 44 * 46 / 8) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 3)
    (hm4 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 4 ∂(Pn n)) ≤
      (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 4)
    (hupos : ∀ n i, 0 ≤ u i n)
    (f : ℕ → nf → (Fin 6 → ℝ) × Ω → ℝ) (hfm : ∀ n i, Measurable (f n i))
    (hfi : ∀ n i k, Integrable (fun p => f n i p * f n k p) ((Pr n).prod (Pn n)))
    (hfo : ∀ n i k, ∫ p, f n i p * f n k p ∂((Pr n).prod (Pn n)) = if i = k then 1 else 0)
    [DecidableEq m] (g : ℕ → m → (Fin 6 → ℝ) → ℝ) (hgm : ∀ n j, Measurable (g n j))
    (hg0 : ∀ n j k, Integrable (fun u => g n j u * g n k u * 1) (Pr n))
    (hg1 : ∀ n j k, Integrable (fun u => g n j u * g n k u * (u ⬝ᵥ u)) (Pr n))
    (hg2 : ∀ n j k, Integrable (fun u => g n j u * g n k u * (u ⬝ᵥ u) ^ 2) (Pr n))
    (hgo : ∀ n j k, ∫ u, g n j u * g n k u ∂(Pr n) = if j = k then 1 else 0)
    (hWdef : ∀ n, W n = FastSector.Wmix ((Pr n).prod (Pn n)) (f n) (g n)
      (fun p => FastSector.Frun (u 0 n) (u 1 n) (u 2 n) p.1 (Y n p.2)))
    (ν lam b : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 ≤ b n)
    (hwin8 : ∀ n, 8 * ν n * b n ^ 2 ≤ lam n * 1 ^ 2)
    (Q : ℕ → (Fin 6 → ℝ) → ℝ) (hQ : ∀ n u, 1 * (u ⬝ᵥ u) ≤ Q n u)
    (hgQ : ∀ n j k, Integrable (fun u => g n j u * g n k u * Q n u ^ 2) (Pr n))
    (hE : ∀ n x, ∫ u, FastSector.Gx (g n) x u ^ 2 *
      (ν n * lam n * Q n u ^ 2 / (4 * 8) - ν n * b n / 2 * (u ⬝ᵥ u)) ∂(Pr n) ≤
        (0 + 1 / 2) * ∫ u, FastSector.Gx (g n) x u ^ 2 ∂(Pr n))
    (hγ4 : ∀ n, 0 ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n →
      0 < QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n ∧
        QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n ≤ ν n * lam n)
    [Nonempty m] (Ls : ℕ → Matrix m m ℝ → ℝ) (Ks : ℝ) (cs : ℕ → m → m → ℝ)
    (hLsdef : ∀ n S, Ls n S = ∑ i, ∑ j, cs n i j * ((S i j + S j i) / 2))
    (hcs : ∀ n, ∑ i, ∑ j, |cs n i j| ≤ Ks)
    (hKs0 : 0 ≤ Ks * Δ) (hKs : Ks * Δ ≤ 1e30)
    (hsS : ∀ n, s n = -Ls n ((W n)ᵀ * (A n)⁻¹ * W n))
    (Lg : ℕ → Matrix m m ℝ → (ι → ℝ)) (Cg : ℝ) (cg : ℕ → ι → m → m → ℝ)
    (hLgdef : ∀ n S k, Lg n S k = ∑ i, ∑ j, cg n k i j * ((S i j + S j i) / 2))
    (hcg : ∀ n k, ∑ i, ∑ j, |cg n k i j| ≤ Cg)
    (hCg : 0 ≤ Cg * Δ) (hGS : ∀ n, G n = Lg n ((W n)ᵀ * (A n)⁻¹ * W n)) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun (QEG.PaperVN.ShearCell.kpShear (yS 0)) (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * (Cg * Δ) *
        QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0 ^ 2)  := by
  have hγ := QEG.N.Principle.gammaQEG_pos
  have hV : ∀ n (p : (Fin 6 → ℝ) × Ω), |FastSector.Frun (u 0 n) (u 1 n) (u 2 n) p.1 (Y n p.2)| ≤
      QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n / 4 * 9 *
        FastSector.vbound p.1 (Y n p.2) := by
    intro n p
    have r0 : 0 ≤ QEG.N.Gravity.Master.ratio u 0 n := by
      unfold QEG.N.Gravity.Master.ratio; rw [hu0]; exact div_nonneg (hupos n 0) (by positivity)
    have hm0 : QEG.N.Gravity.Master.ratio u 0 n ≤ max (max (QEG.N.Gravity.Master.ratio u 0 n)
        (QEG.N.Gravity.Master.ratio u 1 n)) (QEG.N.Gravity.Master.ratio u 2 n) :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hm1 : QEG.N.Gravity.Master.ratio u 1 n ≤ max (max (QEG.N.Gravity.Master.ratio u 0 n)
        (QEG.N.Gravity.Master.ratio u 1 n)) (QEG.N.Gravity.Master.ratio u 2 n) :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hm2 : QEG.N.Gravity.Master.ratio u 2 n ≤ max (max (QEG.N.Gravity.Master.ratio u 0 n)
        (QEG.N.Gravity.Master.ratio u 1 n)) (QEG.N.Gravity.Master.ratio u 2 n) := le_max_right _ _
    have hg : 0 ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n := by
      unfold QEG.N.Gravity.Master.gUp; exact mul_nonneg hγ.le (r0.trans hm0)
    have e : ∀ i (c : ℝ), c ≠ 0 → u i 0 = c * QEG.N.Principle.gammaQEG → u i n =
        c * (QEG.N.Principle.gammaQEG * QEG.N.Gravity.Master.ratio u i n) := by
      intro i c h hc
      unfold QEG.N.Gravity.Master.ratio; rw [hc]
      field_simp
    refine FastSector.Frun_envelope hg ?_ ?_ ?_ p.1 (Y n p.2) (hsum n p.2)
    · rw [abs_of_nonneg (hupos n 0), e 0 9 (by norm_num) hu0]; unfold QEG.N.Gravity.Master.gUp
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm0 hγ.le) (by norm_num)
    · rw [abs_of_nonneg (hupos n 1), e 1 6 (by norm_num) hu1]; unfold QEG.N.Gravity.Master.gUp
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 hγ.le) (by norm_num)
    · rw [abs_of_nonneg (hupos n 2), e 2 1 one_ne_zero (by rw [hu2]; ring)]; unfold QEG.N.Gravity.Master.gUp
      rw [one_mul]; exact mul_le_mul_of_nonneg_left hm2 hγ.le
  have hVm : ∀ n, Measurable fun p : (Fin 6 → ℝ) × Ω =>
      FastSector.Frun (u 0 n) (u 1 n) (u 2 n) p.1 (Y n p.2) := by
    intro n
    have hy : Measurable fun p : (Fin 6 → ℝ) × Ω => Y n p.2 := (hYm n).comp measurable_snd
    unfold FastSector.Frun Qf
    fun_prop
  exact master_flow_carrier_final u hu0 hu1 hu2 κ hκ hκ1 μ μS s hm yS r y hy0 hS14 hy hlim
    hzp rS hyS Pn hP Y hsum hW hflowB R J rk hrk hJdef G hR W A A₀ hA hle Δ ω occ Vq hA₀def hω
    hocc hVq hΔ eτ eS heτ heS hpert hpertS Pr hYm hY2 hY3 hY4 hm2 hm3 hm4
    (fun n (p : (Fin 6 → ℝ) × Ω) => FastSector.Frun (u 0 n) (u 1 n) (u 2 n) p.1 (Y n p.2)) hVm hV f hfm hfi hfo g hgm
    hg0 hg1 hg2 hgo hWdef ν lam b hν hlam hb hwin8 Q hQ hgQ hE hγ4 Ls Ks cs hLsdef hcs hKs0 hKs hsS
    Lg Cg cg hLgdef hcg hCg hGS

end QEG.PaperVN.Blocking
