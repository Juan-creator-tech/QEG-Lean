module

public import Mathlib
public import QEG.PaperIII.NeutralMath
public import QEG.N.Gravity.QuarticBeta
public import QEG.N.Gravity.ShellFactors
public import QEG.PaperIII.CubeCochain
public import QEG.PaperIII.CubeWalsh
public import QEG.PaperVN.RGClosure
public import QEG.N.Gravity.LadderChain

/-!
# Paper V: the second-order quartic block beta from the zero-point energy

Supp. Prop. `prop:qeguvquarticbeta` and Def. `def:qeguvrunningcoordinates`: the quartic part of one
block step, `δΛ = -(S + S' + S'')` with the shell factors `𝒥_ab`, is derived as the second-order
shift of the zero-point energy of the fast modes at frozen retained field.

* `zero_point_second`: for the square root `S(t)` of `D² + tG` (`D = diag d > 0`, `G` symmetric),
  the `t²` coefficient of `½ tr S(t)` is `-(1/8) Σ_ij G_ij²/(d_i d_j (d_i + d_j))`, from the first two
  Taylor coefficients of `S(t)² = D² + tG` (the zero-point energy of a positive quadratic
  Hamiltonian is half the trace of the square root of its frequency matrix, standard);
* `propagator_integral`: `∫₀^∞ (e^{-at}/2a)(e^{-bt}/2b) dt = 1/(4ab(a+b))`, the two-propagator
  form of the shell term;
* `haar_overlap`: in the orthonormal Walsh basis of the eight cells the retained pair couples two
  fast characters with amplitude `(1/8) δ_στ`;
* `Lam_pair_symm`, `Lam_swap34`, `shell_symm`, `shellJ_eq`: symmetries of the chart and of the shell
  factors;
* `Gpair`, `Gfast`, `fastFreq`, `fast_shift_shell`: the couplings `G_{(e,σ),(f,σ)} = ⅛ · ½ Σ Λ_abef X_aX_b`
  of the fast modes and their second-order shift `-(1/2) Σ_ef 𝒥_ef G_ef²`: the `1/256` of the shell
  factor is the Haar overlap `(1/8)²` times the `1/4` of the propagator integral;
* `chan_form`, `dLam_form`: the three channels of `δΛ` as a quartic form;
* `block_beta_second_order`, `zero_point_block_beta`: the second-order zero-point shift equals
  `(1/24) Σ δΛ_abcd X_aX_bX_cX_d`.
-/

open Finset Real Matrix MeasureTheory

@[expose] public section

namespace QEG.PaperVN.BlockBeta

/-- **Second-order coefficient of the zero-point energy**: let `S(t) = S₀ + tS₁ + t²S₂ + ⋯` be the
positive square root of `D² + tG` (`D = diag d`, `d > 0`, `G` symmetric), so that its Taylor
coefficients obey `S₀S₁ + S₁S₀ = G` and `S₀S₂ + S₁² + S₂S₀ = 0` with `S₀ = D`. Then the
coefficient of `t²` in the zero-point energy `½ tr S(t)` is
`-(1/8) Σ_{ij} G_ij² / (d_i d_j (d_i + d_j))`. -/
theorem zero_point_second {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (G S₁ S₂ : Matrix ι ι ℝ) (hG : Gᵀ = G)
    (h1 : diagonal d * S₁ + S₁ * diagonal d = G)
    (h2 : diagonal d * S₂ + S₁ * S₁ + S₂ * diagonal d = 0) :
    1 / 2 * trace S₂ = -(1 / 8) * ∑ i, ∑ j, G i j ^ 2 / (d i * d j * (d i + d j)) := by
  have hS1 : ∀ i j, S₁ i j = G i j / (d i + d j) := by
    intro i j
    have := congrArg (fun M : Matrix ι ι ℝ => M i j) h1
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at this
    have hp : 0 < d i + d j := add_pos (hd i) (hd j)
    rw [eq_div_iff hp.ne']; linarith
  have hS2 : ∀ i, S₂ i i = -(∑ k, S₁ i k * S₁ k i) / (2 * d i) := by
    intro i
    have := congrArg (fun M : Matrix ι ι ℝ => M i i) h2
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at this
    rw [Matrix.mul_apply] at this
    rw [eq_div_iff (by linarith [hd i])]; linarith
  have hGs : ∀ i j, G j i = G i j := fun i j => by
    have := congrArg (fun M : Matrix ι ι ℝ => M i j) hG; simpa [transpose_apply] using this
  have htr : trace S₂ = -∑ i, ∑ k, G i k ^ 2 / ((d i + d k) ^ 2 * (2 * d i)) := by
    simp only [Matrix.trace, Matrix.diag, hS2, hS1]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hGs i k, add_comm (d k) (d i)]
    have : 0 < d i := hd i; have : 0 < d k := hd k
    field_simp
  -- symmetrize
  have hsym : ∑ i, ∑ k, G i k ^ 2 / ((d i + d k) ^ 2 * (2 * d i)) =
      ∑ i, ∑ k, G i k ^ 2 / ((d i + d k) ^ 2 * (2 * d k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hGs, add_comm (d k) (d i)]
  have hcomb : ∀ i k, G i k ^ 2 / ((d i + d k) ^ 2 * (2 * d i)) +
      G i k ^ 2 / ((d i + d k) ^ 2 * (2 * d k)) = 2 * (G i k ^ 2 / (d i * d k * (d i + d k))) / 4 := by
    intro i k
    have : 0 < d i := hd i; have : 0 < d k := hd k
    field_simp; ring
  have : 2 * ∑ i, ∑ k, G i k ^ 2 / ((d i + d k) ^ 2 * (2 * d i)) =
      2 * (∑ i, ∑ k, G i k ^ 2 / (d i * d k * (d i + d k))) / 4 := by
    rw [two_mul]; nth_rewrite 2 [hsym]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hcomb]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
  rw [htr]; linarith

/-- **The fast propagators integrate to the shell term**: with ground-state covariances
`G_a(t) = e^{-at}/(2a)`, `∫₀^∞ G_a G_b dt = 1/(4ab(a+b))`. -/
theorem propagator_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), exp (-a * t) / (2 * a) * (exp (-b * t) / (2 * b)) =
      1 / (4 * a * b * (a + b)) := by
  have h : ∀ t : ℝ, exp (-a * t) / (2 * a) * (exp (-b * t) / (2 * b)) =
      1 / (4 * a * b) * exp ((-(a + b)) * t) := by
    intro t
    rw [show (-(a + b)) * t = -a * t + -b * t by ring, Real.exp_add]
    field_simp; ring
  simp_rw [h]
  rw [integral_const_mul]
  have := integral_exp_mul_Ioi (a := -(a + b)) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at this
  rw [this]
  field_simp

/-- **Haar overlap**: in the orthonormal Walsh basis of the eight cells (`w² = 1/8`), the cell sum
of a retained pair `(wX)²` against two fast characters is `(1/8) δ_στ`. -/
theorem haar_overlap (σ τ : Fin 3 → Bool) :
    ∑ c, (1 / 8 : ℝ) * ((1 / 8) * (QEG.Gravity.Alpha.walsh σ c * QEG.Gravity.Alpha.walsh τ c)) =
      if σ = τ then 1 / 8 else 0 := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, QEG.PaperIII.walsh_orthogonal]
  split_ifs <;> norm_num


open QEG.N.Gravity.QuarticBeta QEG.N.Gravity.Shell

theorem dl_symm (a b : Fin 6) : dl a b = dl b a := by
  unfold dl; by_cases h : a = b <;> simp [h, eq_comm]

/-- The quartic chart is symmetric under exchange of its two leg pairs. -/
theorem Lam_pair_symm (utt uts uss : ℝ) (a b c d : Fin 6) :
    Lam utt uts uss a b c d = Lam utt uts uss c d a b := by
  have hn : ntr c d a b = ntr a b c d := by unfold ntr; omega
  have hs : S3 c d a b = S3 a b c d := by
    unfold S3; rw [dl_symm c a, dl_symm d b, dl_symm c b, dl_symm d a]; ring
  unfold Lam; rw [hn, hs]

/-- The quartic chart is symmetric in its last two legs. -/
theorem Lam_swap34 (utt uts uss : ℝ) (a b c d : Fin 6) :
    Lam utt uts uss a b c d = Lam utt uts uss a b d c := by
  have hn : ntr a b d c = ntr a b c d := by unfold ntr; omega
  have hs : S3 a b d c = S3 a b c d := by
    unfold S3; rw [dl_symm d c]; ring
  unfold Lam; rw [hn, hs]

theorem shell_symm (μa μb : ℝ) : shell μa μb = shell μb μa := by
  unfold shell term
  congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- Mass of the fast leg type `e`: trace for `e = 0`, shear otherwise. -/
noncomputable def legMass (μτ μS : ℝ) (e : Fin 6) : ℝ := if e = 0 then μτ else μS

theorem shellJ_eq (μτ μS : ℝ) (e f : Fin 6) :
    shellJ μτ μS e f = shell (legMass μτ μS e) (legMass μτ μS f) := by
  unfold shellJ Jp legMass
  by_cases he : e = 0 <;> by_cases hf : f = 0 <;> simp [he, hf, shell_symm]

/-- The nonzero cube characters, labelling the fast modes of a leg type. -/
abbrev Fast := {σ : Fin 3 → Bool // σ ≠ fun _ => false}

/-- Fast frequencies `ω_{e,σ} = √(|σ| + μ_e)`. -/
noncomputable def fastFreq (μτ μS : ℝ) (i : Fin 6 × Fast) : ℝ := freq (legMass μτ μS i.1) i.2.1

/-- The coupling of two fast leg types induced by the retained field: `½ Σ_ab Λ_abef X_a X_b`. -/
noncomputable def Gpair (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (X : Fin 6 → ℝ) (e f : Fin 6) : ℝ :=
  1 / 2 * ∑ a, ∑ b, L a b e f * X a * X b

/-- The quadratic coupling of the fast modes at frozen retained field: Haar overlap `1/8`, diagonal
in the character (`haar_overlap`). -/
noncomputable def Gfast (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (X : Fin 6 → ℝ) :
    Matrix (Fin 6 × Fast) (Fin 6 × Fast) ℝ :=
  fun i j => if i.2 = j.2 then 1 / 8 * Gpair L X i.1 j.1 else 0

theorem fastFreq_pos (μτ μS : ℝ) (hτ : 0 ≤ μτ) (hS : 0 ≤ μS) (i : Fin 6 × Fast) :
    0 < fastFreq μτ μS i := by
  unfold fastFreq freq
  have h1 : (1 : ℝ) ≤ QEG.N.Gravity.Shell.wt i.2.1 := by exact_mod_cast QEG.N.Gravity.Shell.wt_pos i.2.2
  have h2 : 0 ≤ legMass μτ μS i.1 := by unfold legMass; split_ifs <;> assumption
  exact Real.sqrt_pos.mpr (by linarith)

/-- **The second-order zero-point shift of the fast modes, in the coordinates of the next step, is the
shell-weighted square of the couplings**: the block-level shift `-(1/8) Σ_{ij} G_ij²/(ω_iω_j(ω_i+ω_j))`
times the engineering factor `8` of a quartic coordinate (`ξ' = ξ̄/√2`, `H' = 2H_eff`) is
`-(1/2) Σ_{ef} 𝒥_ef G_ef²`, with `𝒥_ef = (1/32) Σ_{σ≠0} 1/(ω_{e,σ}ω_{f,σ}(ω_{e,σ}+ω_{f,σ}))`: the Haar overlap
`(1/8)²`, the factor `1/4` of the two-propagator integral and the engineering factor `8`. -/
theorem fast_shift_shell (μτ μS : ℝ) (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (X : Fin 6 → ℝ) :
    8 * (-(1 / 8) * ∑ i, ∑ j, Gfast L X i j ^ 2 /
        (fastFreq μτ μS i * fastFreq μτ μS j * (fastFreq μτ μS i + fastFreq μτ μS j))) =
      -(1 / 2) * ∑ e, ∑ f, shellJ μτ μS e f * Gpair L X e f ^ 2 := by
  suffices hk : ∑ i, ∑ j, Gfast L X i j ^ 2 /
        (fastFreq μτ μS i * fastFreq μτ μS j * (fastFreq μτ μS i + fastFreq μτ μS j)) =
      1 / 2 * ∑ e, ∑ f, shellJ μτ μS e f * Gpair L X e f ^ 2 by
    rw [hk]; ring
  have hrow : ∀ i : Fin 6 × Fast, ∑ j, Gfast L X i j ^ 2 /
      (fastFreq μτ μS i * fastFreq μτ μS j * (fastFreq μτ μS i + fastFreq μτ μS j)) =
      ∑ f, (1 / 64) * Gpair L X i.1 f ^ 2 * term (legMass μτ μS i.1) (legMass μτ μS f) i.2.1 := by
    intro i
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_eq_single i.2]
    · simp only [Gfast, ite_true, fastFreq, term]
      ring
    · intro σ _ hσ
      simp [Gfast, Ne.symm hσ]
    · simp
  simp_rw [hrow]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [shellJ_eq]
  simp_rw [mul_assoc (1 / 64 : ℝ)]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  unfold shell
  rw [show (∑ σ : Fast, term (legMass μτ μS e) (legMass μτ μS f) σ.1) =
      ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false),
        term (legMass μτ μS e) (legMass μτ μS f) σ from
    (Finset.sum_subtype _ (by simp) _).symm]
  ring

theorem move2 (F : Fin 6 → Fin 6 → Fin 6 → ℝ) :
    ∑ x, ∑ e, ∑ f, F x e f = ∑ e, ∑ f, ∑ x, F x e f := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_comm]

/-- **The three channels of the quartic form**: for a pair-symmetric chart,
`Σ_{abcd} S_{ab,cd} X_aX_bX_cX_d = 4 Σ_{ef} 𝒥_ef G_ef²` with `G_ef = ½ Σ_ab Λ_abef X_aX_b`. -/
theorem chan_form (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (J : Fin 6 → Fin 6 → ℝ) (X : Fin 6 → ℝ)
    (hL : ∀ a b c d, L a b c d = L c d a b) :
    ∑ a, ∑ b, ∑ c, ∑ d, chan L J a b c d * X a * X b * X c * X d =
      4 * ∑ e, ∑ f, J e f * Gpair L X e f ^ 2 := by
  have hT : ∀ a b c d, chan L J a b c d * X a * X b * X c * X d =
      ∑ e, ∑ f, J e f * ((L a b e f * X a * X b) * (L c d e f * X c * X d)) := by
    intro a b c d
    simp only [chan, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [hL e f c d]; ring
  simp_rw [hT]
  -- move e, f outermost
  have step : ∀ a b c, ∑ d, ∑ e, ∑ f, J e f * ((L a b e f * X a * X b) * (L c d e f * X c * X d))
      = ∑ e, ∑ f, ∑ d, J e f * ((L a b e f * X a * X b) * (L c d e f * X c * X d)) :=
    fun a b c => move2 _
  simp_rw [step]
  have step2 : ∀ a b, ∑ c, ∑ e, ∑ f, ∑ d, J e f * ((L a b e f * X a * X b) * (L c d e f * X c * X d))
      = ∑ e, ∑ f, ∑ c, ∑ d, J e f * ((L a b e f * X a * X b) * (L c d e f * X c * X d)) :=
    fun a b => move2 _
  simp_rw [step2]
  have step3 : ∀ a, ∑ b, ∑ e, ∑ f, ∑ c, ∑ d, J e f * ((L a b e f * X a * X b) * (L c d e f * X c * X d))
      = ∑ e, ∑ f, ∑ b, ∑ c, ∑ d, J e f * ((L a b e f * X a * X b) * (L c d e f * X c * X d)) :=
    fun a => move2 _
  simp_rw [step3]
  rw [move2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold Gpair
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Renaming the summation indices identifies the three channels. -/
theorem dLam_form (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (J : Fin 6 → Fin 6 → ℝ) (X : Fin 6 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, dLam L J a b c d * X a * X b * X c * X d =
      -(3 * ∑ a, ∑ b, ∑ c, ∑ d, chan L J a b c d * X a * X b * X c * X d) := by
  have h2 : ∑ a, ∑ b, ∑ c, ∑ d, chan L J a c b d * X a * X b * X c * X d =
      ∑ a, ∑ b, ∑ c, ∑ d, chan L J a b c d * X a * X b * X c * X d := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by ring
  have h3 : ∑ a, ∑ b, ∑ c, ∑ d, chan L J a d b c * X a * X b * X c * X d =
      ∑ a, ∑ b, ∑ c, ∑ d, chan L J a b c d * X a * X b * X c * X d := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have hsplit : ∀ a b c d, dLam L J a b c d * X a * X b * X c * X d =
      -(chan L J a b c d * X a * X b * X c * X d + chan L J a c b d * X a * X b * X c * X d +
        chan L J a d b c * X a * X b * X c * X d) := by
    intro a b c d; unfold dLam; ring
  simp_rw [hsplit, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [h2, h3]; ring

/-- **The second-order quartic block beta, derived** (Supp. Prop. `prop:qeguvquarticbeta`): the
second-order zero-point shift of the fast modes at frozen retained field `X`, with the couplings
`Gfast` of the quartic chart, is the quartic form of `δΛ = -(S + S' + S'')` with the shell factors
of the two masses; in the coordinates of the next step the block-level shift carries the engineering
factor `8`: `8·(-(1/8) Σ_{ij} G_ij²/(ω_iω_j(ω_i+ω_j))) = (1/24) Σ_{abcd} δΛ_abcd X_aX_bX_cX_d`. -/
theorem block_beta_second_order (utt uts uss μτ μS : ℝ) (X : Fin 6 → ℝ) :
    8 * (-(1 / 8) * ∑ i, ∑ j, Gfast (Lam utt uts uss) X i j ^ 2 /
        (fastFreq μτ μS i * fastFreq μτ μS j * (fastFreq μτ μS i + fastFreq μτ μS j))) =
      1 / 24 * ∑ a, ∑ b, ∑ c, ∑ d,
        dLam (Lam utt uts uss) (shellJ μτ μS) a b c d * X a * X b * X c * X d := by
  rw [fast_shift_shell, dLam_form, chan_form _ _ _ (Lam_pair_symm utt uts uss)]
  ring

/-- **Chain to the zero-point energy**: if `S₁, S₂` are the first two Taylor coefficients of the
square root of `D² + tG` for the fast frequencies `D` and the couplings `G = Gfast` at frozen
retained field, the `t²` coefficient of the zero-point energy `½ tr S`, times the engineering factor `8`
of a quartic coordinate, is the quartic form of `δΛ` (`zero_point_second`, `block_beta_second_order`). -/
theorem zero_point_block_beta (utt uts uss μτ μS : ℝ) (hτ : 0 ≤ μτ) (hS : 0 ≤ μS) (X : Fin 6 → ℝ)
    (S₁ S₂ : Matrix (Fin 6 × Fast) (Fin 6 × Fast) ℝ)
    (h1 : diagonal (fastFreq μτ μS) * S₁ + S₁ * diagonal (fastFreq μτ μS) = Gfast (Lam utt uts uss) X)
    (h2 : diagonal (fastFreq μτ μS) * S₂ + S₁ * S₁ + S₂ * diagonal (fastFreq μτ μS) = 0) :
    8 * (1 / 2 * trace S₂) = 1 / 24 * ∑ a, ∑ b, ∑ c, ∑ d,
        dLam (Lam utt uts uss) (shellJ μτ μS) a b c d * X a * X b * X c * X d := by
  have hG : (Gfast (Lam utt uts uss) X)ᵀ = Gfast (Lam utt uts uss) X := by
    ext i j
    simp only [transpose_apply, Gfast, Gpair]
    by_cases h : j.2 = i.2
    · rw [if_pos h, if_pos h.symm]
      congr 2
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Lam_swap34]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [zero_point_second _ (fastFreq_pos μτ μS hτ hS) _ S₁ S₂ hG h1 h2, block_beta_second_order]

end QEG.PaperVN.BlockBeta
