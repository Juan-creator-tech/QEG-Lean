module

public import Mathlib
public import QEG.PaperII.PhaseClosure
public import QEG.ReadingsGrades

/-!
# The grading by derivatives and the selection of the joint action (Section 5, Theorem 5.1)

**The grading.** A local response of `(G, a)` is built from the factors `∇^k f` (grade `k + 1`)
and `∇^k Riem` (grade `k + 2`); the grade of a monomial is its total number of derivatives
(`Factor`, `Mon`, `Mon.grade`). The monomials of grade at most two are the volume density, `f`,
`∇f`, `Riem` and `f f` (`grade_le_two`); `R²`, `R_{μν}R^{μν}`, `R_{μνρσ}R^{μνρσ}`, `R f²`, the
quartic densities in `f`, `(∇f)²` and `□R` lie above two (`grades_high`).

**The factor property.** A change of unit multiplies the coefficient of a monomial by a power of
the unit. Above a closed grade whose response has a nonzero dimensionful coefficient, the only
change of unit fixing it is the identity (`closedStage_trivial`), and the coefficient of any
monomial of a higher grade is a free coordinate taking uncountably many values, so no higher grade
is determined (`factor_property`). This is the closure grading `derivClosure`; a primitive response
vanishes above the closed grade (`primitive_vanishes_above`, `primitive_grade_two`), and the closed
response is primitive (`closed_response_primitive`).

**The grades up to two.** Grade zero is the cosmological density, whose coefficient vanishes on
unit-free records (`PaperII.cosmological_zero_of_unitfree`). No scalar is linear in `f`
(`PaperII.no_linear_invariant`) or in a rank-three tensor such as `∇f`
(`no_linear_invariant_rank3`, proved from the boost `lb` and a half-turn in light-cone
coordinates). Every linear invariant of the curvature is a multiple of the scalar curvature
(`linear_curvature_invariant`, with `eps_contr_zero` from the first Bianchi identity; the reduction
of invariant linear functions to complete contractions is Weyl's first fundamental theorem). The
quadratic invariants of `f` are spanned by `f_{μν}f^{μν}` and `f_{μν}f̃^{μν}`
(`PaperII.phase_quadratic_invariants`), the second a total divergence
(`PaperII.topological_divergence`).
-/

@[expose] public section

namespace QEG.Unification.Grading

open Matrix QEG QEG.Readings QEG.PaperII


/-! ### Grade two: no scalar is linear in a tensor of rank three -/

abbrev T3 := Fin 4 → Fin 4 → Fin 4 → ℝ

/-- A Lorentz transformation acting on the three indices of a tensor. -/
def act3 (Λ : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) : T3 :=
  fun a b c => ∑ p, ∑ q, ∑ r, Λ a p * Λ b q * Λ c r * T p q r

def actA (Λ : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) : T3 := fun a b c => ∑ p, Λ a p * T p b c
def actB (Λ : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) : T3 := fun a b c => ∑ q, Λ b q * T a q c
def actC (Λ : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) : T3 := fun a b c => ∑ r, Λ c r * T a b r

theorem act3_eq (Λ : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) :
    act3 Λ T = actA Λ (actB Λ (actC Λ T)) := by
  funext a b c
  simp only [act3, actA, actB, actC, Finset.mul_sum, mul_assoc]

theorem actA_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) :
    actA (A * B) T = actA A (actA B T) := by
  funext a b c
  simp only [actA, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem actB_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) :
    actB (A * B) T = actB A (actB B T) := by
  funext a b c
  simp only [actB, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem actC_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) :
    actC (A * B) T = actC A (actC B T) := by
  funext a b c
  simp only [actC, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem actA_actB (A B : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) :
    actA A (actB B T) = actB B (actA A T) := by
  funext a b c
  simp only [actA, actB, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem actA_actC (A B : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) :
    actA A (actC B T) = actC B (actA A T) := by
  funext a b c
  simp only [actA, actC, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem actB_actC (A B : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) :
    actB A (actC B T) = actC B (actB A T) := by
  funext a b c
  simp only [actB, actC, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem act3_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) (T : T3) :
    act3 (A * B) T = act3 A (act3 B T) := by
  rw [act3_eq, act3_eq, act3_eq, actA_mul, actB_mul, actC_mul]
  rw [actB_actC B A, actA_actB B A, actA_actC B A]

theorem act3_one (T : T3) : act3 1 T = T := by
  funext a b c
  simp [act3, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

theorem act3_diag (d : Fin 4 → ℝ) (T : T3) (a b c : Fin 4) :
    act3 (diagonal d) T a b c = d a * d b * d c * T a b c := by
  simp [act3, diagonal_apply, ite_mul, Finset.sum_ite_eq, mul_comm, mul_left_comm, mul_assoc]

/-- The action as a linear map. -/
def act3L (Λ : Matrix (Fin 4) (Fin 4) ℝ) : T3 →ₗ[ℝ] T3 where
  toFun := act3 Λ
  map_add' T S := by funext a b c; simp [act3, mul_add, Finset.sum_add_distrib]
  map_smul' k T := by
    funext a b c; simp only [act3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- Light-cone coordinates `u = t + x`, `v = t - x` (the inverse change of basis). -/
def Plc : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
noncomputable def Plc' : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 0, 0; 1/2, -1/2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
/-- The boost `lb` in light-cone coordinates: `u ↦ 2u`, `v ↦ v/2`. -/
noncomputable def dlc : Fin 4 → ℝ := ![2, 1/2, 1, 1]
/-- The half-turn about the first spatial axis. -/
def rlc : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem lb_Plc : lb * Plc = Plc * diagonal dlc := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lb, Plc, dlc, diagonal, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
theorem rot2_Plc : rot2 * Plc = Plc * diagonal rlc := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot2, Plc, rlc, diagonal, Matrix.mul_apply, Fin.sum_univ_four]
theorem Plc_Plc' : Plc * Plc' = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Plc, Plc', Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

/-- The basis tensors. -/
def e3 (a b c : Fin 4) : T3 := fun p q r => if p = a ∧ q = b ∧ r = c then 1 else 0

theorem decomp3 (T : T3) : T = ∑ a, ∑ b, ∑ c, T a b c • e3 a b c := by
  funext p q r
  simp [e3, Finset.sum_apply, ite_and, Finset.sum_ite_eq]

theorem act3_diag_e3 (d : Fin 4 → ℝ) (a b c : Fin 4) :
    act3 (diagonal d) (e3 a b c) = (d a * d b * d c) • e3 a b c := by
  funext p q r
  rw [act3_diag]
  by_cases h : p = a ∧ q = b ∧ r = c
  · obtain ⟨rfl, rfl, rfl⟩ := h; simp [e3]
  · simp [e3, h]

/-- **No Lorentz scalar is linear in a tensor of rank three** (Section 5: a term linear in `∇f`
has an odd number of indices and forms no scalar). A linear function of rank-three tensors
invariant under the boost `lb` and the half-turn `rot2` vanishes. In light-cone coordinates the
boost multiplies a component by `2^{n_u - n_v}` and the half-turn by `(-1)^{n_⊥}`; with three
indices one of the two factors is never one. -/
theorem no_linear_invariant_rank3 (L : T3 →ₗ[ℝ] ℝ)
    (hinv : ∀ Λ, (Λ = rot2 ∨ Λ = lb) → ∀ T, L (act3 Λ T) = L T) : L = 0 := by
  let L' : T3 →ₗ[ℝ] ℝ := L ∘ₗ act3L Plc
  have hconj : ∀ (Λ : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ), (Λ = rot2 ∨ Λ = lb) →
      Λ * Plc = Plc * diagonal d → ∀ T, L' (act3 (diagonal d) T) = L' T := by
    intro Λ d hΛ hc T
    show L (act3 Plc (act3 (diagonal d) T)) = L (act3 Plc T)
    rw [← act3_mul, ← hc, act3_mul, hinv Λ hΛ]
  have hD := hconj lb dlc (Or.inr rfl) lb_Plc
  have hR := hconj rot2 rlc (Or.inl rfl) rot2_Plc
  have key : ∀ (x k₁ k₂ : ℝ), k₁ * x = x → k₂ * x = x → (k₁ ≠ 1 ∨ k₂ ≠ 1) → x = 0 := by
    intro x k₁ k₂ h1 h2 hk
    rcases hk with hk | hk
    · have : (k₁ - 1) * x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hk)
    · have : (k₂ - 1) * x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hk)
  have he : ∀ a b c, L' (e3 a b c) = 0 := by
    intro a b c
    have h1 := hD (e3 a b c)
    have h2 := hR (e3 a b c)
    rw [act3_diag_e3, map_smul, smul_eq_mul] at h1 h2
    refine key _ _ _ h1 h2 ?_
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [dlc, rlc]
  have hL' : L' = 0 := by
    refine LinearMap.ext fun T => ?_
    rw [decomp3 T]
    simp [map_sum, he]
  refine LinearMap.ext fun T => ?_
  have : T = act3 Plc (act3 Plc' T) := by rw [← act3_mul, Plc_Plc', act3_one]
  rw [this]
  exact LinearMap.congr_fun hL' (act3 Plc' T)



/-! ### Grade two: the linear curvature invariant is the scalar curvature -/

abbrev T4 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- The symmetries of an algebraic curvature tensor, first Bianchi identity included. -/
structure AlgCurv (R : T4) : Prop where
  anti₁ : ∀ a b c d, R a b c d = - R b a c d
  anti₂ : ∀ a b c d, R a b c d = - R a b d c
  bianchi : ∀ a b c d, R a b c d + R a c d b + R a d b c = 0

/-- The basis covector `e_a`. -/
def eb (a : Fin 4) : Fin 4 → ℝ := Pi.single a 1

/-- The Levi-Civita symbol, `ε_{abcd} = det(e_a, e_b, e_c, e_d)`. -/
noncomputable def eps (a b c d : Fin 4) : ℝ := Matrix.det (Matrix.of ![eb a, eb b, eb c, eb d])

/-- `ε` is invariant under a cyclic permutation of its last three indices. -/
theorem eps_cycle (a b c d : Fin 4) : eps a c d b = eps a b c d := by
  unfold eps
  have : Matrix.of ![eb a, eb c, eb d, eb b] =
      (Matrix.of ![eb a, eb b, eb c, eb d]).submatrix
        (Equiv.swap (1 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2) id := by
    ext i j; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [this, Matrix.det_permute]
  simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]

/-- The four complete contractions of a rank-four tensor with the Lorentz metric and `ε`. -/
noncomputable def contr₁ (R : T4) : ℝ := ∑ a, ∑ c, eta a a * eta c c * R a a c c
noncomputable def contr₂ (R : T4) : ℝ := ∑ a, ∑ b, eta a a * eta b b * R a b a b
noncomputable def contr₃ (R : T4) : ℝ := ∑ a, ∑ b, eta a a * eta b b * R a b b a
noncomputable def contr₄ (R : T4) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, eps a b c d * R a b c d

/-- The scalar curvature `R = G^{ac} G^{bd} R_{abcd}` at a point of a Lorentz frame. -/
noncomputable def scal (R : T4) : ℝ := ∑ a, ∑ b, eta a a * eta b b * R a b a b

theorem sum_cyc (F : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ b, ∑ c, ∑ d, F c d b = ∑ b, ∑ c, ∑ d, F b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- **The `ε`-contraction of a curvature tensor vanishes** (first Bianchi identity). -/
theorem eps_contr_zero (R : T4) (hR : AlgCurv R) :
    ∑ a, ∑ b, ∑ c, ∑ d, eps a b c d * R a b c d = 0 := by
  have h1 : ∀ a, ∑ b, ∑ c, ∑ d, eps a b c d * R a c d b = ∑ b, ∑ c, ∑ d, eps a b c d * R a b c d := by
    intro a
    have := sum_cyc (fun x y z => eps a x y z * R a x y z)
    rw [← this]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by rw [eps_cycle a b c d]
  have h2 : ∀ a, ∑ b, ∑ c, ∑ d, eps a b c d * R a d b c = ∑ b, ∑ c, ∑ d, eps a b c d * R a b c d := by
    intro a
    have e1 := sum_cyc (fun x y z => eps a z x y * R a z x y)
    calc ∑ b, ∑ c, ∑ d, eps a b c d * R a d b c
        = ∑ b, ∑ c, ∑ d, eps a d b c * R a d b c :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun d _ => by rw [eps_cycle a c d b, eps_cycle a b c d]
      _ = ∑ b, ∑ c, ∑ d, eps a b c d * R a b c d := e1.symm
  have h3 : 3 * ∑ a, ∑ b, ∑ c, ∑ d, eps a b c d * R a b c d = 0 := by
    have : ∀ a, 3 * ∑ b, ∑ c, ∑ d, eps a b c d * R a b c d = 0 := by
      intro a
      have hz : ∑ b, ∑ c, ∑ d, eps a b c d * (R a b c d + R a c d b + R a d b c) = 0 := by
        simp [hR.bianchi]
      simp only [mul_add, Finset.sum_add_distrib] at hz
      rw [h1 a, h2 a] at hz
      linarith
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun a _ => this a
  linarith

/-- **The linear invariants of the curvature** (Section 5: grade two contains the scalar
curvature). Every Lorentz-invariant linear function of a tensor is a combination of its complete
contractions with the metric and `ε` (Weyl's first fundamental theorem); on an algebraic curvature
tensor these are `0`, `R`, `-R` and `0`, so every such function is a multiple of the scalar
curvature. -/
theorem linear_curvature_invariant (R : T4) (hR : AlgCurv R) (x₁ x₂ x₃ x₄ : ℝ) :
    x₁ * contr₁ R + x₂ * contr₂ R + x₃ * contr₃ R + x₄ * contr₄ R = (x₂ - x₃) * scal R := by
  have c0 : contr₁ R = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    have := hR.anti₁ a a c c; rw [show R a a c c = 0 by linarith, mul_zero]
  have c2 : contr₃ R = - scal R := by
    unfold contr₃ scal
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hR.anti₂ a b b a]; ring
  have c4 : contr₄ R = 0 := eps_contr_zero R hR
  rw [c0, c2, c4, show contr₂ R = scal R from rfl]
  ring



/-! ### The grading by derivatives -/

/-- The factors of a local density of the joint configuration `(G, a)`: the phase curvature with
`k` covariant derivatives, `∇^k f` (grade `k + 1`), and the metric curvature with `k` covariant
derivatives, `∇^k Riem` (grade `k + 2`). The connection enters only through `f` (invariance under
changes of phase origin). -/
inductive Factor where
  | phase (k : ℕ)
  | curv (k : ℕ)
  deriving DecidableEq

/-- The canonical grade of a factor: its number of derivatives of the independent fields. -/
def Factor.grade : Factor → ℕ
  | .phase k => k + 1
  | .curv k => k + 2

theorem Factor.one_le_grade (x : Factor) : 1 ≤ x.grade := by cases x <;> simp [Factor.grade]

/-- A monomial: a product of factors with a pattern of contraction of its indices; the empty
product is the volume density `μ_G`. -/
structure Mon where
  factors : List Factor
  pattern : ℕ
  deriving DecidableEq

/-- **The canonical grade of a monomial**: the total number of derivatives. -/
def Mon.grade (m : Mon) : ℕ := (m.factors.map Factor.grade).sum

theorem sum_grade_eq_zero {l : List Factor} (h : (l.map Factor.grade).sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons x l =>
    have := x.one_le_grade
    simp only [List.map_cons, List.sum_cons] at h
    omega

/-- **The monomials of grade at most two**: the volume density, one phase curvature, one
derivative of the phase curvature, one metric curvature, two phase curvatures. -/
theorem grade_le_two (m : Mon) (h : m.grade ≤ 2) :
    m.factors = [] ∨ m.factors = [.phase 0] ∨ m.factors = [.phase 1] ∨ m.factors = [.curv 0] ∨
      m.factors = [.phase 0, .phase 0] := by
  obtain ⟨l, p⟩ := m
  simp only [Mon.grade] at h ⊢
  rcases l with _ | ⟨x, l⟩
  · simp
  · simp only [List.map_cons, List.sum_cons] at h
    rcases x with k | k <;> simp only [Factor.grade] at h
    · rcases l with _ | ⟨y, l⟩
      · have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> simp
      · simp only [List.map_cons, List.sum_cons] at h
        have hy := y.one_le_grade
        have hk : k = 0 := by omega
        subst hk
        have hl : l = [] := sum_grade_eq_zero (by omega)
        subst hl
        rcases y with j | j <;> simp only [Factor.grade] at h hy
        · have : j = 0 := by omega
          subst this; simp
        · omega
    · have hk : k = 0 := by omega
      subst hk
      have hl : l = [] := sum_grade_eq_zero (by omega)
      subst hl; simp

/-- The volume density (grade zero, the cosmological term). -/
def mVol : Mon := ⟨[], 0⟩
/-- The scalar curvature `R` and the two quadratic invariants `f_{μν}f^{μν}`, `f_{μν}f̃^{μν}`. -/
def mR : Mon := ⟨[.curv 0], 0⟩
def mFF : Mon := ⟨[.phase 0, .phase 0], 0⟩
def mFFdual : Mon := ⟨[.phase 0, .phase 0], 1⟩
/-- `R²`, `R_{μν}R^{μν}`, `R_{μνρσ}R^{μνρσ}`, `R f_{μν}f^{μν}`, the quartic densities in `f`, the
square of `∇f` and `□R`. -/
def mR2 : Mon := ⟨[.curv 0, .curv 0], 0⟩
def mRic2 : Mon := ⟨[.curv 0, .curv 0], 1⟩
def mRiem2 : Mon := ⟨[.curv 0, .curv 0], 2⟩
def mRFF : Mon := ⟨[.curv 0, .phase 0, .phase 0], 0⟩
def mF4 : Mon := ⟨[.phase 0, .phase 0, .phase 0, .phase 0], 0⟩
def mF4' : Mon := ⟨[.phase 0, .phase 0, .phase 0, .phase 0], 1⟩
def mDF2 : Mon := ⟨[.phase 1, .phase 1], 0⟩
def mBoxR : Mon := ⟨[.curv 2], 0⟩

theorem grades_low : mVol.grade = 0 ∧ mR.grade = 2 ∧ mFF.grade = 2 ∧ mFFdual.grade = 2 := by
  decide

/-- **Every other density lies in a grade above two.** -/
theorem grades_high : 2 < mR2.grade ∧ 2 < mRic2.grade ∧ 2 < mRiem2.grade ∧ 2 < mRFF.grade ∧
    2 < mF4.grade ∧ 2 < mF4'.grade ∧ 2 < mDF2.grade ∧ 2 < mBoxR.grade := by
  decide

/-! ### Responses, units and the factor property -/

/-- A candidate response: a coefficient for each monomial. The type is tagged by the unit weights
`w` of the coefficients. -/
def Resp (_w : Mon → ℤ) := Mon → ℝ

instance (w : Mon → ℤ) : Nonempty (Resp w) := ⟨fun _ => 0⟩

/-- A change of unit by `u` multiplies the coefficient of `m` by `u ^ w m`. -/
noncomputable instance instRespAction (w : Mon → ℤ) : MulAction ℝˣ (Resp w) where
  smul u L := fun m => (u : ℝ) ^ (w m) * L m
  one_smul L := by funext m; show ((1 : ℝˣ) : ℝ) ^ (w m) * L m = L m; simp
  mul_smul u v L := by
    funext m
    show ((u * v : ℝˣ) : ℝ) ^ (w m) * L m = (u : ℝ) ^ (w m) * ((v : ℝ) ^ (w m) * L m)
    rw [Units.val_mul, mul_zpow, mul_assoc]

theorem resp_smul_apply {w : Mon → ℤ} (u : ℝˣ) (L : Resp w) (m : Mon) :
    (u • L) m = (u : ℝ) ^ (w m) * L m := rfl

/-- The stage above a closed grade: the positive changes of unit that leave the closed response
`L₀` unchanged. -/
noncomputable def closedStage {w : Mon → ℤ} (L₀ : Resp w) : Stage ℝˣ :=
  ⟨MulAction.stabilizer ℝˣ L₀ ⊓ Units.posSubgroup ℝ⟩

/-- The candidates of grade `n` above the closed grade `k`: responses that agree with the closed
response `L₀` on the grades up to `k`, vanish above `n`, and have a nonzero monomial of grade
`n`. -/
def Cand {w : Mon → ℤ} (k n : ℕ) (L₀ : Resp w) : Set (Resp w) :=
  {L | (∀ m : Mon, m.grade ≤ k → L m = L₀ m) ∧ (∀ m : Mon, n < m.grade → L m = 0) ∧
    ∃ m : Mon, m.grade = n ∧ L m ≠ 0}

/-- **The closed grade fixes the unit.** If the closed response has a nonzero dimensionful
coefficient, the only positive change of unit leaving it unchanged is the identity. -/
theorem closedStage_trivial {w : Mon → ℤ} {L₀ : Resp w} {m₀ : Mon} (h0 : L₀ m₀ ≠ 0)
    (hw : w m₀ ≠ 0) : ∀ g ∈ (closedStage L₀).Aut, g = 1 := by
  rintro g ⟨hstab, hpos⟩
  have hfix : g • L₀ = L₀ := hstab
  have h1 := congrFun hfix m₀
  rw [resp_smul_apply] at h1
  have hgw : (g : ℝ) ^ (w m₀) = 1 := by
    have : ((g : ℝ) ^ (w m₀) - 1) * L₀ m₀ = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hg0 : (0 : ℝ) < g := hpos
  have hlog : Real.log (g : ℝ) = 0 := by
    have := congrArg Real.log hgw
    rw [Real.log_zpow, Real.log_one] at this
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hw)
  ext
  exact Real.eq_one_of_pos_of_log_eq_zero hg0 hlog

theorem real_ne_zero_not_countable : ¬ ({t : ℝ | t ≠ 0}).Countable := by
  intro h
  apply Cardinal.not_countable_real
  have : (Set.univ : Set ℝ) ⊆ {t : ℝ | t ≠ 0} ∪ {0} := by
    intro t _; by_cases ht : t = 0 <;> simp [ht]
  exact (h.union (Set.countable_singleton 0)).mono this

/-- **The factor property of the grading by derivatives** (Section 5). Above a closed grade whose
response has a nonzero dimensionful coefficient, no grade is determined: the coefficient of a
monomial of the higher grade is a coordinate that the lower grades leave free, on which the
remaining changes of unit act trivially, and it takes uncountably many values. -/
theorem factor_property {w : Mon → ℤ} {L₀ : Resp w} {m₀ : Mon} (h0 : L₀ m₀ ≠ 0)
    (hw : w m₀ ≠ 0) {k n : ℕ} (hkn : k < n) :
    ¬ DeterminedByRecords (closedStage L₀) (Cand k n L₀) := by
  intro hdet
  obtain ⟨⟨L, hL1, hL2, m, hm, -⟩, -⟩ := id hdet
  refine undetermined_of_invariant (closedStage L₀) (fun L : Resp w => L m) ?_
    real_ne_zero_not_countable ?_ hdet
  · intro g hg a _
    rw [closedStage_trivial h0 hw g hg, one_smul]
  · intro t ht
    let L' : Mon → ℝ := L
    refine ⟨(Function.update L' m t : Resp w), ⟨fun m' hm' => ?_, fun m' hm' => ?_, m, hm, ?_⟩, ?_⟩
    · have : m' ≠ m := by rintro rfl; omega
      show Function.update L' m t m' = L₀ m'
      rw [Function.update_of_ne this]; exact hL1 m' hm'
    · have : m' ≠ m := by rintro rfl; omega
      show Function.update L' m t m' = 0
      rw [Function.update_of_ne this]; exact hL2 m' hm'
    · show Function.update L' m t m ≠ 0
      simpa using ht
    · show Function.update L' m t m = t
      simp

/-- The top grade of a response: the least `n` above which every coefficient vanishes. -/
noncomputable def topGrade {w : Mon → ℤ} (L : Resp w) : ℕ :=
  open Classical in
  if h : ∃ n, ∀ m : Mon, n < m.grade → L m = 0 then Nat.find h else 0

/-- **The grading by derivatives as a closure grading** (Section 5). The closed grades are given
by a predicate `closedP` that holds only at grades `≥ k`; a grade is determined when the records
fix its candidates above `k`; the factor property is proved (`factor_property`). The predicate is
made intrinsic in `QEG.Principle.GradeAdm` (a grade carrying an admissible invariant density),
which holds at `2` and at no lower grade. -/
noncomputable def derivClosure {w : Mon → ℤ} (k : ℕ) (closedP : ℕ → Prop)
    (hcl : ∀ n, closedP n → k ≤ n) (L₀ : Resp w) {m₀ : Mon} (h0 : L₀ m₀ ≠ 0)
    (hw : w m₀ ≠ 0) : ClosureGrading (Resp w) where
  grade := topGrade
  closed := closedP
  determined n := DeterminedByRecords (closedStage L₀) (Cand k n L₀)
  factor := by
    intro k' n hk' hlt
    exact factor_property h0 hw (lt_of_le_of_lt (hcl k' hk') hlt)

/-- **Minimal closure selects the closed grade** (Theorem 5.1): by the minimal-closure rule
(`ClosureGrading.primitive_le`, which uses the factor property), a primitive response has no
monomial above a closed grade `k`. -/
theorem primitive_vanishes_above {w : Mon → ℤ} {k : ℕ} (hk0 : 0 < k) {closedP : ℕ → Prop}
    {hcl : ∀ n, closedP n → k ≤ n} (hk : closedP k) {L₀ : Resp w} {m₀ : Mon} {h0 : L₀ m₀ ≠ 0}
    {hw : w m₀ ≠ 0} {L : Resp w} (hL : (derivClosure k closedP hcl L₀ h0 hw).Primitive L) :
    ∀ m : Mon, k < m.grade → L m = 0 := by
  classical
  have hle : topGrade L ≤ k := (derivClosure k closedP hcl L₀ h0 hw).primitive_le hL hk
  have hge : k ≤ topGrade L := hcl _ hL.1
  intro m hm
  unfold topGrade at hle hge
  split_ifs at hle hge with h
  · exact Nat.find_spec h m (by omega)
  · omega

/-- **The primitive response has grade at most two** (Theorem 5.1): with the closed grade two, a
primitive response is a combination of the monomials of grade at most two — the volume density,
one phase curvature, one derivative of it, one metric curvature, two phase curvatures — and every
other monomial (`R²`, `R_{μν}R^{μν}`, `R_{μνρσ}R^{μνρσ}`, `R f²`, `f⁴`, `(∇f)²`, `□R`, …) has
coefficient zero. -/
theorem primitive_grade_two {w : Mon → ℤ} {closedP : ℕ → Prop} {hcl : ∀ n, closedP n → 2 ≤ n}
    (h2 : closedP 2) {L₀ : Resp w} {m₀ : Mon} {h0 : L₀ m₀ ≠ 0} {hw : w m₀ ≠ 0} {L : Resp w}
    (hL : (derivClosure 2 closedP hcl L₀ h0 hw).Primitive L) (m : Mon) (hm : L m ≠ 0) :
    m.factors = [] ∨ m.factors = [.phase 0] ∨ m.factors = [.phase 1] ∨ m.factors = [.curv 0] ∨
      m.factors = [.phase 0, .phase 0] := by
  apply grade_le_two
  by_contra h
  exact hm (primitive_vanishes_above (by norm_num) h2 hL m (by omega))

/-- **A closed response is primitive** (non-vacuity): a response that vanishes above the closed
grade and has a nonzero monomial of that grade is the only candidate of its grade, so it is closed
and determined. -/
theorem closed_response_primitive {w : Mon → ℤ} {k : ℕ} {closedP : ℕ → Prop}
    {hcl : ∀ n, closedP n → k ≤ n} (hk : closedP k) {L₀ : Resp w} {m₀ : Mon}
    (h0 : L₀ m₀ ≠ 0) (hw : w m₀ ≠ 0) (habove : ∀ m : Mon, k < m.grade → L₀ m = 0)
    (htop : ∃ m : Mon, m.grade = k ∧ L₀ m ≠ 0) :
    (derivClosure k closedP hcl L₀ h0 hw).Primitive L₀ := by
  classical
  have hcand : Cand k k L₀ = {L₀} := by
    ext L
    constructor
    · rintro ⟨h1, h2, -⟩
      funext m
      by_cases hm : m.grade ≤ k
      · exact h1 m hm
      · rw [h2 m (by omega), habove m (by omega)]
    · rintro rfl
      exact ⟨fun _ _ => rfl, habove, htop⟩
  have htopg : topGrade L₀ = k := by
    unfold topGrade
    have hex : ∃ n, ∀ m : Mon, n < m.grade → L₀ m = 0 := ⟨k, habove⟩
    rw [dite_cond_eq_true (eq_true hex)]
    apply le_antisymm (Nat.find_min' hex habove)
    obtain ⟨m, hm, hne⟩ := htop
    by_contra hlt
    exact hne (Nat.find_spec hex m (by omega))
  refine ⟨by show closedP (topGrade L₀); rw [htopg]; exact hk, ?_⟩
  show DeterminedByRecords (closedStage L₀) (Cand k (topGrade L₀) L₀)
  rw [htopg, hcand]
  refine ⟨⟨L₀, rfl⟩, (fixedByRecords_iff_countable _ _).mpr ⟨{L₀}, Set.countable_singleton _, ?_⟩⟩
  rintro a rfl
  exact ⟨a, rfl, 1, Subgroup.one_mem _, one_smul _ _⟩

end QEG.Unification.Grading
