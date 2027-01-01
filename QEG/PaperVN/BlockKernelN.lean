module

public import QEG.PaperV.KernelSeries
public import QEG.PaperV.SupplementI

/-!
# The exact Gaussian block kernel from the fine lattice (Paper V, Supplement, Prop. S1.28)

The fine retained kernel on the cubic lattice `ℤ³` with one internal quadratic eigenvalue `μ` at frequency
`X = (ω/E'_*)²` is the nearest-neighbour operator
`(K g)(x) = (μ + 3 − X/4) g(x) − ½ Σ_i (g(x + e_i) + g(x − e_i))`, of symbol `μ + Σ_i (1 − cos q_i) − X/4`.
The normalized block average over `2³` cubes is `(B g)(J) = 2^{−3/2} Σ_{a ∈ {0,1}³} g(2J + a)` and its
transpose `(Bᵀ f)(x) = 2^{−3/2} f(⌊x/2⌋)`. The covariance of the retained block variable at coarse momentum `p` is
`B K⁻¹ Bᵀ`, and the canonical rescaling (`ξ' = 2^{−1/2} ξ̄`, `H' = 2 H_eff`) multiplies its inverse by `4`.

* `fineSol`: the solution of `K g = Bᵀ e_p` built from the eight alias plane waves `q = p/2 + π s`;
* `fine_solves`, `block_of_fineSol`: `K g = Bᵀ e_p` and `B g = S(p, X) e_p`, with
  `S = Σ_s ∏_i F_{s_i}(p_i) / (μ + Σ_i (1 − cos q_{s,i}) − X/4)`, `F₀ = cos²(p/4)`, `F₁ = sin²(p/4)`;
* `fine_unique`: for `μ > X/4` a bounded solution of `K h = 0` vanishes, so `fineSol` is the covariance;
* `kernel_massless`: at `μ = 0` the canonical kernel `4/S` is `kernel3` of the expansion;
* `kernel_axis`: along a cubic axis the canonical kernel is the one-dimensional `blockKernel`.
-/

@[expose] public section

open Complex

namespace QEG.PaperVN.BlockKernel

/-- a plane wave on `ℤ` -/
noncomputable def pw (q : ℝ) (n : ℤ) : ℂ := exp (I * q * n)

/-- the alias momentum `p/2 + π s` -/
noncomputable def qa (s : Bool) (p : ℝ) : ℝ := p / 2 + cond s Real.pi 0

/-- the alias amplitude of the transposed block average -/
noncomputable def cc (s : Bool) (p : ℝ) : ℂ := cond s ((1 - exp (-(I * (p / 2)))) / 2) ((1 + exp (-(I * (p / 2)))) / 2)

/-- the fine symbol of an alias triple -/
noncomputable def den (μ X : ℝ) (p₁ p₂ p₃ : ℝ) (a b c : Bool) : ℝ :=
  μ + (1 - Real.cos (qa a p₁)) + (1 - Real.cos (qa b p₂)) + (1 - Real.cos (qa c p₃)) - X / 4

/-- the fine retained kernel -/
noncomputable def Kf (μ X : ℝ) (g : ℤ → ℤ → ℤ → ℂ) (x y z : ℤ) : ℂ :=
  ((μ + 3 - X / 4 : ℝ) : ℂ) * g x y z -
    (1 / 2 : ℂ) * (g (x + 1) y z + g (x - 1) y z + g x (y + 1) z + g x (y - 1) z + g x y (z + 1) + g x y (z - 1))

/-- the coarse plane wave -/
noncomputable def ep (p₁ p₂ p₃ : ℝ) (J₁ J₂ J₃ : ℤ) : ℂ := pw p₁ J₁ * pw p₂ J₂ * pw p₃ J₃

/-- the normalization `2^{−3/2}` -/
noncomputable def nb : ℂ := ((1 / Real.sqrt 8 : ℝ) : ℂ)

/-- the transposed block average `(Bᵀ f)(x) = 2^{−3/2} f(⌊x/2⌋)` -/
noncomputable def blockT (f : ℤ → ℤ → ℤ → ℂ) (x y z : ℤ) : ℂ := nb * f (x / 2) (y / 2) (z / 2)

/-- the normalized block average over `2³` cubes -/
noncomputable def blockB (g : ℤ → ℤ → ℤ → ℂ) (J₁ J₂ J₃ : ℤ) : ℂ :=
  nb * ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    g (2 * J₁ + cond a 1 0) (2 * J₂ + cond b 1 0) (2 * J₃ + cond c 1 0)

/-- the alias solution -/
noncomputable def fineSol (μ X p₁ p₂ p₃ : ℝ) (x y z : ℤ) : ℂ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    nb * (cc a p₁ * cc b p₂ * cc c p₃) / (den μ X p₁ p₂ p₃ a b c : ℂ) *
      (pw (qa a p₁) x * pw (qa b p₂) y * pw (qa c p₃) z)

/-! ## One axis -/

theorem pw_add (q : ℝ) (m n : ℤ) : pw q (m + n) = pw q m * pw q n := by
  unfold pw; rw [← exp_add]; push_cast; ring_nf

theorem pw_neighbours (q : ℝ) (n : ℤ) : pw q (n + 1) + pw q (n - 1) = (2 * Real.cos q : ℝ) * pw q n := by
  have h1 : pw q (n + 1) = pw q n * exp (q * I) := by
    rw [pw_add]; unfold pw; push_cast; ring_nf
  have h2 : pw q (n - 1) = pw q n * exp (-(q * I)) := by
    rw [sub_eq_add_neg, pw_add]; unfold pw; push_cast; ring_nf
  rw [h1, h2]
  push_cast
  rw [Complex.cos]
  ring

theorem exp_two_pi_int (m : ℤ) : exp (I * (2 * Real.pi) * m) = 1 := by
  rw [show I * (2 * Real.pi) * m = (m : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem exp_pi_int (m : ℤ) : exp (I * Real.pi * (2 * m + 1)) = -1 := by
  rw [show I * Real.pi * (2 * m + 1) = I * (2 * Real.pi) * m + Real.pi * I by push_cast; ring, exp_add,
    exp_two_pi_int, exp_pi_mul_I]
  ring

theorem exp_pi_even (m : ℤ) : exp (I * Real.pi * (2 * m)) = 1 := by
  rw [show I * Real.pi * (2 * m) = I * (2 * Real.pi) * m by ring]; exact exp_two_pi_int m

/-- the transposed average on one axis is the sum of the two alias waves -/
theorem floor_wave (p : ℝ) (n : ℤ) : pw p (n / 2) = cc false p * pw (qa false p) n + cc true p * pw (qa true p) n := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · have hd : (2 * m) / 2 = m := by omega
    rw [hd]
    simp only [cc, qa, cond_false, cond_true, pw]
    push_cast
    have e1 : I * (p / 2 + 0) * (2 * m) = I * p * m := by ring
    have e2 : I * (p / 2 + Real.pi) * (2 * m) = I * p * m + I * Real.pi * (2 * m) := by ring
    rw [e1, e2, exp_add, exp_pi_even]
    ring
  · have hd : (2 * m + 1) / 2 = m := by omega
    rw [hd]
    simp only [cc, qa, cond_false, cond_true, pw]
    push_cast
    have e1 : I * (p / 2 + 0) * (2 * m + 1) = I * p * m + I * (p / 2) := by ring
    have e2 : I * (p / 2 + Real.pi) * (2 * m + 1) = I * p * m + I * (p / 2) + I * Real.pi * (2 * m + 1) := by ring
    rw [e1, e2, exp_add, exp_add, exp_add, exp_pi_int]
    have hinv : exp (-(I * (p / 2))) * exp (I * (p / 2)) = 1 := by rw [← exp_add]; simp
    linear_combination (-(exp (I * p * m))) * hinv

/-- the two fine sites of a block on one axis -/
theorem block_wave (s : Bool) (p : ℝ) (m : ℤ) :
    pw (qa s p) (2 * m + cond false 1 0) + pw (qa s p) (2 * m + cond true 1 0) =
      pw p m * (1 + exp (I * qa s p)) := by
  simp only [cond_false, cond_true, add_zero, pw]
  push_cast
  have hq : I * (qa s p) * (2 * m) = I * p * m + I * Real.pi * (2 * m) * cond s 1 0 := by
    cases s <;> simp [qa] <;> ring
  have h2 : I * (qa s p) * (2 * m + 1) = I * (qa s p) * (2 * m) + I * qa s p := by ring
  rw [h2, exp_add, hq, exp_add]
  have hc : exp (I * Real.pi * (2 * m) * cond s 1 0) = 1 := by
    cases s
    · simp
    · simp only [cond_true, mul_one]; exact exp_pi_even m
  rw [hc]
  ring

/-- the form factor of an alias -/
theorem form_factor (s : Bool) (p : ℝ) :
    cc s p * (1 + exp (I * qa s p)) / 2 = (QEG.PaperV.Partials.formFactor s p : ℂ) := by
  have hc : Complex.cos ((p : ℂ) / 2) = (exp (I * (p / 2)) + exp (-(I * (p / 2)))) / 2 := by
    rw [Complex.cos]; ring_nf
  have hinv : exp (-(I * (p / 2))) * exp (I * (p / 2)) = 1 := by rw [← exp_add]; simp
  have hcos : Real.cos (p / 4) ^ 2 = (1 + Real.cos (p / 2)) / 2 := by
    rw [show p / 2 = 2 * (p / 4) by ring, Real.cos_two_mul]; ring
  have hsin : Real.sin (p / 4) ^ 2 = (1 - Real.cos (p / 2)) / 2 := by
    rw [show p / 2 = 2 * (p / 4) by ring, Real.cos_two_mul, Real.sin_sq]; ring
  cases s
  · simp only [cc, qa, QEG.PaperV.Partials.formFactor, cond_false, add_zero]
    rw [hcos]; push_cast; rw [hc]
    linear_combination (1 / 4 : ℂ) * hinv
  · simp only [cc, qa, QEG.PaperV.Partials.formFactor, cond_true]
    rw [hsin]; push_cast; rw [hc]
    rw [show I * ((p : ℂ) / 2 + Real.pi) = I * (p / 2) + Real.pi * I by ring, exp_add, exp_pi_mul_I]
    linear_combination (1 / 4 : ℂ) * hinv

/-! ## The three-dimensional kernel -/

theorem nb_sq : nb * nb * 8 = 1 := by
  unfold nb
  rw [← Complex.ofReal_mul]
  have h : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [h]; push_cast; norm_num

/-- the plane waves of an alias triple are eigenvectors of the fine kernel -/
theorem Kf_wave (μ X p₁ p₂ p₃ : ℝ) (a b c : Bool) (x y z : ℤ) :
    Kf μ X (fun x y z => pw (qa a p₁) x * pw (qa b p₂) y * pw (qa c p₃) z) x y z =
      (den μ X p₁ p₂ p₃ a b c : ℂ) * (pw (qa a p₁) x * pw (qa b p₂) y * pw (qa c p₃) z) := by
  unfold Kf den
  have h1 := pw_neighbours (qa a p₁) x
  have h2 := pw_neighbours (qa b p₂) y
  have h3 := pw_neighbours (qa c p₃) z
  push_cast at h1 h2 h3 ⊢
  linear_combination (-(1 / 2 : ℂ)) * (pw (qa b p₂) y * pw (qa c p₃) z) * h1 +
    (-(1 / 2 : ℂ)) * (pw (qa a p₁) x * pw (qa c p₃) z) * h2 +
    (-(1 / 2 : ℂ)) * (pw (qa a p₁) x * pw (qa b p₂) y) * h3

theorem Kf_sum (μ X : ℝ) (f : Bool → Bool → Bool → ℂ) (w : Bool → Bool → Bool → ℤ → ℤ → ℤ → ℂ) (x y z : ℤ) :
    Kf μ X (fun x y z => ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f a b c * w a b c x y z) x y z =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f a b c * Kf μ X (w a b c) x y z := by
  simp only [Kf, Fintype.sum_bool]
  ring

/-- **The alias solution solves `K g = Bᵀ e_p`** when no alias symbol vanishes. -/
theorem fine_solves (μ X p₁ p₂ p₃ : ℝ) (hD : ∀ a b c, den μ X p₁ p₂ p₃ a b c ≠ 0) (x y z : ℤ) :
    Kf μ X (fineSol μ X p₁ p₂ p₃) x y z = blockT (ep p₁ p₂ p₃) x y z := by
  have e := Kf_sum μ X (fun a b c => nb * (cc a p₁ * cc b p₂ * cc c p₃) / (den μ X p₁ p₂ p₃ a b c : ℂ))
    (fun a b c x y z => pw (qa a p₁) x * pw (qa b p₂) y * pw (qa c p₃) z) x y z
  unfold fineSol
  rw [e]
  simp only [Kf_wave]
  have hne : ∀ a b c, (den μ X p₁ p₂ p₃ a b c : ℂ) ≠ 0 := fun a b c => by exact_mod_cast hD a b c
  have hc : ∀ a b c, nb * (cc a p₁ * cc b p₂ * cc c p₃) / (den μ X p₁ p₂ p₃ a b c : ℂ) *
      ((den μ X p₁ p₂ p₃ a b c : ℂ) * (pw (qa a p₁) x * pw (qa b p₂) y * pw (qa c p₃) z)) =
      nb * ((cc a p₁ * pw (qa a p₁) x) * (cc b p₂ * pw (qa b p₂) y) * (cc c p₃ * pw (qa c p₃) z)) := by
    intro a b c; field_simp [hne a b c]
  simp only [hc]
  unfold blockT ep
  rw [floor_wave p₁ x, floor_wave p₂ y, floor_wave p₃ z]
  simp only [Fintype.sum_bool]
  ring

/-- the canonical alias sum `S(p, X) = Σ_s ∏ F / (fine symbol)` -/
noncomputable def aliasSum (μ X p₁ p₂ p₃ : ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    QEG.PaperV.Partials.formFactor a p₁ * QEG.PaperV.Partials.formFactor b p₂ *
      QEG.PaperV.Partials.formFactor c p₃ / den μ X p₁ p₂ p₃ a b c

/-- **The block average of the alias solution is `S(p, X) e_p`**: the covariance of the retained block variable
at coarse momentum `p` is `S(p, X)`. -/
theorem block_of_fineSol (μ X p₁ p₂ p₃ : ℝ) (J₁ J₂ J₃ : ℤ) :
    blockB (fineSol μ X p₁ p₂ p₃) J₁ J₂ J₃ = (aliasSum μ X p₁ p₂ p₃ : ℂ) * ep p₁ p₂ p₃ J₁ J₂ J₃ := by
  unfold blockB fineSol aliasSum
  have key : ∀ a b c : Bool,
      ∑ α : Bool, ∑ β : Bool, ∑ γ : Bool,
        pw (qa a p₁) (2 * J₁ + cond α 1 0) * pw (qa b p₂) (2 * J₂ + cond β 1 0) *
          pw (qa c p₃) (2 * J₃ + cond γ 1 0) =
        ep p₁ p₂ p₃ J₁ J₂ J₃ * ((1 + exp (I * qa a p₁)) * (1 + exp (I * qa b p₂)) * (1 + exp (I * qa c p₃))) := by
    intro a b c
    have h1 := block_wave a p₁ J₁
    have h2 := block_wave b p₂ J₂
    have h3 := block_wave c p₃ J₃
    unfold ep
    simp only [Fintype.sum_bool] at *
    linear_combination (pw (qa b p₂) (2 * J₂ + cond true 1 0) * pw (qa c p₃) (2 * J₃ + cond true 1 0) +
        pw (qa b p₂) (2 * J₂ + cond true 1 0) * pw (qa c p₃) (2 * J₃ + cond false 1 0) +
        pw (qa b p₂) (2 * J₂ + cond false 1 0) * pw (qa c p₃) (2 * J₃ + cond true 1 0) +
        pw (qa b p₂) (2 * J₂ + cond false 1 0) * pw (qa c p₃) (2 * J₃ + cond false 1 0)) * h1 +
      (pw p₁ J₁ * (1 + exp (I * qa a p₁))) * ((pw (qa c p₃) (2 * J₃ + cond true 1 0) +
        pw (qa c p₃) (2 * J₃ + cond false 1 0)) * h2) +
      (pw p₁ J₁ * (1 + exp (I * qa a p₁)) * (pw p₂ J₂ * (1 + exp (I * qa b p₂)))) * h3
  have swap : ∑ α : Bool, ∑ β : Bool, ∑ γ : Bool, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      nb * (cc a p₁ * cc b p₂ * cc c p₃) / (den μ X p₁ p₂ p₃ a b c : ℂ) *
        (pw (qa a p₁) (2 * J₁ + cond α 1 0) * pw (qa b p₂) (2 * J₂ + cond β 1 0) *
          pw (qa c p₃) (2 * J₃ + cond γ 1 0)) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, nb * (cc a p₁ * cc b p₂ * cc c p₃) / (den μ X p₁ p₂ p₃ a b c : ℂ) *
        (ep p₁ p₂ p₃ J₁ J₂ J₃ * ((1 + exp (I * qa a p₁)) * (1 + exp (I * qa b p₂)) * (1 + exp (I * qa c p₃)))) := by
    simp only [← key, Finset.mul_sum]
    simp only [Fintype.sum_bool]
    ring
  rw [swap]
  have hF : ∀ a b c : Bool, nb * (nb * (cc a p₁ * cc b p₂ * cc c p₃) / (den μ X p₁ p₂ p₃ a b c : ℂ) *
      (ep p₁ p₂ p₃ J₁ J₂ J₃ * ((1 + exp (I * qa a p₁)) * (1 + exp (I * qa b p₂)) * (1 + exp (I * qa c p₃))))) =
      ((QEG.PaperV.Partials.formFactor a p₁ * QEG.PaperV.Partials.formFactor b p₂ *
        QEG.PaperV.Partials.formFactor c p₃ / den μ X p₁ p₂ p₃ a b c : ℝ) : ℂ) * ep p₁ p₂ p₃ J₁ J₂ J₃ := by
    intro a b c
    have f1 := form_factor a p₁
    have f2 := form_factor b p₂
    have f3 := form_factor c p₃
    push_cast
    rw [← f1, ← f2, ← f3]
    have := nb_sq
    by_cases hd : (den μ X p₁ p₂ p₃ a b c : ℂ) = 0
    · rw [hd]; simp
    · field_simp
      linear_combination (cc a p₁ * cc b p₂ * cc c p₃ * ep p₁ p₂ p₃ J₁ J₂ J₃ *
        ((1 + exp (I * qa a p₁)) * (1 + exp (I * qa b p₂)) * (1 + exp (I * qa c p₃)))) * this
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, hF]
  push_cast
  simp only [Fintype.sum_bool]
  ring

/-- **Uniqueness**: for `μ > X/4` a bounded solution of `K h = 0` vanishes, so the alias solution is the
covariance `K⁻¹ Bᵀ e_p` among bounded fields. -/
theorem fine_unique {μ X : ℝ} (hμ : X / 4 < μ) {h : ℤ → ℤ → ℤ → ℂ} {M : ℝ} (hM : ∀ x y z, ‖h x y z‖ ≤ M)
    (hK : ∀ x y z, Kf μ X h x y z = 0) : ∀ x y z, h x y z = 0 := by
  set d : ℝ := μ + 3 - X / 4 with hd
  have hd3 : 3 < d := by rw [hd]; linarith
  -- the least upper bound
  set S : Set ℝ := Set.range (fun t : ℤ × ℤ × ℤ => ‖h t.1 t.2.1 t.2.2‖) with hS
  have hne : S.Nonempty := ⟨_, ⟨(0, 0, 0), rfl⟩⟩
  have hbdd : BddAbove S := ⟨M, by rintro _ ⟨t, rfl⟩; exact hM _ _ _⟩
  set m := sSup S with hm
  have hle : ∀ x y z, ‖h x y z‖ ≤ m := fun x y z => le_csSup hbdd ⟨(x, y, z), rfl⟩
  have hpt : ∀ x y z, d * ‖h x y z‖ ≤ 3 * m := by
    intro x y z
    have e := hK x y z
    unfold Kf at e
    have e' : ((d : ℝ) : ℂ) * h x y z = (1 / 2 : ℂ) * (h (x + 1) y z + h (x - 1) y z + h x (y + 1) z +
        h x (y - 1) z + h x y (z + 1) + h x y (z - 1)) := by rw [hd]; linear_combination e
    have hn := congrArg norm e'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hn
    rw [hn, norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [this]
    have t : ‖h (x + 1) y z + h (x - 1) y z + h x (y + 1) z + h x (y - 1) z + h x y (z + 1) + h x y (z - 1)‖ ≤
        ‖h (x + 1) y z‖ + ‖h (x - 1) y z‖ + ‖h x (y + 1) z‖ + ‖h x (y - 1) z‖ + ‖h x y (z + 1)‖ +
          ‖h x y (z - 1)‖ := by
      have t1 := norm_add_le (h (x + 1) y z + h (x - 1) y z + h x (y + 1) z + h x (y - 1) z + h x y (z + 1))
        (h x y (z - 1))
      have t2 := norm_add_le (h (x + 1) y z + h (x - 1) y z + h x (y + 1) z + h x (y - 1) z) (h x y (z + 1))
      have t3 := norm_add_le (h (x + 1) y z + h (x - 1) y z + h x (y + 1) z) (h x (y - 1) z)
      have t4 := norm_add_le (h (x + 1) y z + h (x - 1) y z) (h x (y + 1) z)
      have t5 := norm_add_le (h (x + 1) y z) (h (x - 1) y z)
      linarith
    nlinarith [hle (x + 1) y z, hle (x - 1) y z, hle x (y + 1) z, hle x (y - 1) z, hle x y (z + 1),
      hle x y (z - 1)]
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hle 0 0 0)
  have hmm : d * m ≤ 3 * m := by
    have : m ≤ 3 * m / d := csSup_le hne (by
      rintro _ ⟨t, rfl⟩
      rw [le_div_iff₀ (by linarith)]; nlinarith [hpt t.1 t.2.1 t.2.2])
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hm00 : m = 0 := by nlinarith
  intro x y z
  have := hle x y z
  rw [hm00] at this
  exact norm_le_zero_iff.1 this

/-! ## The canonical kernel -/

/-- **Massless kernel**: at `μ = 0` the canonical kernel `4/S` is `kernel3` of the expansion
(`kernel3_expansion`). -/
theorem kernel_massless (X p₁ p₂ p₃ : ℝ) :
    4 / aliasSum 0 X p₁ p₂ p₃ = QEG.PaperV.Partials.kernel3 p₁ p₂ p₃ X := by
  unfold aliasSum QEG.PaperV.Partials.kernel3 den QEG.PaperV.Partials.aliasDisp qa
  congr 1
  simp only [Fintype.sum_bool]
  ring_nf

/-- **Along a cubic axis** the canonical kernel is the one-dimensional exact kernel `K'_μ(p, X)`. -/
theorem kernel_axis (μ X p : ℝ) : 4 / aliasSum μ X p 0 0 = QEG.PaperV.blockKernel μ p X := by
  unfold aliasSum QEG.PaperV.blockKernel den qa QEG.PaperV.Partials.formFactor
  simp only [Fintype.sum_bool, cond_true, cond_false]
  have h4 : Real.sin (Real.pi / 4) ^ 2 * 0 = 0 := by ring
  simp only [zero_div, Real.sin_zero, Real.cos_zero, add_zero, zero_add]
  have hc : Real.cos (0 / 2 + Real.pi) = -1 := by simp
  have hc0 : Real.cos (0 / 2) = 1 := by simp
  have hs : Real.sin (0 / 4) = 0 := by simp
  have hcs : Real.cos (0 / 4) = 1 := by simp
  have hcp : Real.cos (p / 2 + Real.pi) = -Real.cos (p / 2) := Real.cos_add_pi _
  simp only [hs, hcs, hc, hcp, zero_div]
  rw [div_eq_mul_inv]
  congr 1
  ring_nf

/-- **Prop. S1.28**: the exact normalized one-step kernel at `p = 0` is `4μ − X` (scaling eigenvalue `4` of a
quadratic mass, exact masslessness of the TT zero). -/
theorem kernel_zero (μ X : ℝ) : 4 / aliasSum μ X 0 0 0 = 4 * μ - X := by
  rw [kernel_axis]; exact QEG.PaperV.blockKernel_zero μ X

end QEG.PaperVN.BlockKernel
