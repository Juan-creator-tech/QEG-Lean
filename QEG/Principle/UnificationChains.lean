module

public import Mathlib
public import QEG.Principle.FrameSectors
public import QEG.Principle.PaperIForced
public import QEG.Unification.DerivativeGrading

/-!
# Theorem 5.1 of the unification paper from the principle

Third-rank tensors relabelled by the frame changes (`Tensor3`); at a stage of spacetime frames
after the first change no invariant is linear in a third-rank tensor such as `∇f`
(`frame_no_linear_invariant_rank3`). `einstein_maxwell_selected` collects the selection of the
joint action: minimal closure in the grading by derivatives, the forced vanishing of the
cosmological coefficient, the absence of invariants linear in `f` and `∇f`, the quadratic
invariants of `f` and the linear invariants of the curvature.
-/

@[expose] public section

namespace QEG.Principle

open Matrix QEG.PaperII QEG.Readings QEG.Unification.Grading

/-- Third-rank tensors, relabelled on each index by the frame change. -/
@[ext] structure Tensor3 where
  T : T3

noncomputable instance : MulAction M4ˣ Tensor3 where
  smul g t := ⟨act3 (g : M4) t.T⟩
  one_smul t := Tensor3.ext (by change act3 ((1 : M4ˣ) : M4) t.T = t.T; simp [act3_one])
  mul_smul g h t := Tensor3.ext (by
    change act3 ((g * h : M4ˣ) : M4) t.T = act3 (g : M4) (act3 (h : M4) t.T)
    rw [Units.val_mul, act3_mul])

theorem tensor3_smul_T (g : M4ˣ) (t : Tensor3) : (g • t).T = act3 (g : M4) t.T := rfl

/-- **No scalar linear in `∇f` at a stage of spacetime frames** (Section 5, grade two). A linear
function of third-rank tensors invariant at a stage after the first change vanishes. -/
theorem frame_no_linear_invariant_rank3 {n : ℕ} (hn : 1 ≤ n) (L : T3 →ₗ[ℝ] ℝ)
    (hinv : InvariantFun (frameSubstrate.stage n) (fun t : Tensor3 => L t.T)) : L = 0 := by
  refine no_linear_invariant_rank3 L (fun Λ hΛ T => ?_)
  rcases hΛ with rfl | rfl
  · have h1 := hinv _ (mem_frame_stage hn rot2 rot2_lorentz) ⟨T⟩
    simpa only [tensor3_smul_T, lorentzUnit_val] using h1
  · have h1 := hinv _ (mem_frame_stage hn lb lb_lorentz) ⟨T⟩
    simpa only [tensor3_smul_T, lorentzUnit_val] using h1


/-! ### Tensors of any rank under the frame changes -/

/-- Tensors of rank `n`, indexed by `Fin n → Fin 4`. -/
abbrev TN (n : ℕ) := (Fin n → Fin 4) → ℝ

/-- A frame change acting on every index. -/
def actN {n : ℕ} (Λ : M4) (T : TN n) : TN n :=
  fun I => ∑ J : Fin n → Fin 4, (∏ i, Λ (I i) (J i)) * T J

theorem actN_mul {n : ℕ} (A B : M4) (T : TN n) : actN (A * B) T = actN A (actN B T) := by
  funext I
  simp only [actN, Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem actN_one {n : ℕ} (T : TN n) : actN 1 T = T := by
  funext I
  have h : ∀ J : Fin n → Fin 4, (∏ i, (1 : M4) (I i) (J i)) = if J = I then 1 else 0 := by
    intro J
    by_cases hJ : J = I
    · subst hJ; simp
    · rw [if_neg hJ]
      obtain ⟨i, hi⟩ : ∃ i, J i ≠ I i := by
        by_contra hc; push_neg at hc; exact hJ (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply, Ne.symm hi])
  simp only [actN, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Tensors of rank `n`, relabelled on every index by the frame change. -/
@[ext] structure TensorN (n : ℕ) where
  T : TN n

noncomputable instance (n : ℕ) : MulAction M4ˣ (TensorN n) where
  smul g t := ⟨actN (g : M4) t.T⟩
  one_smul t := TensorN.ext (by change actN ((1 : M4ˣ) : M4) t.T = t.T; simp [actN_one])
  mul_smul g h t := TensorN.ext (by
    change actN ((g * h : M4ˣ) : M4) t.T = actN (g : M4) (actN (h : M4) t.T)
    rw [Units.val_mul, actN_mul])

/-- A rank-four tensor as a function of its four indices. -/
def toN (R : T4) : TN 4 := fun I => R (I 0) (I 1) (I 2) (I 3)

/-! ### Invariance under the Lorentz automorphisms of a frame stage -/

/-- A function is invariant under the proper orthochronous Lorentz automorphisms of the stage:
the automorphisms of the recorded light cone that preserve its metric exactly, its orientation and
its time orientation (the remaining automorphisms, the dilations, are changes of unit, carried by
the unit weights of the coefficients). -/
def LorentzStageInv {X Y : Type*} [MulAction M4ˣ X] (n : ℕ) (F : X → Y) : Prop :=
  ∀ g ∈ (frameSubstrate.stage n).Aut, (g : M4) * gmat * (g : M4)ᵀ = gmat →
    (g : M4).det = 1 → 0 < (g : M4) 0 0 → ∀ x, F (g • x) = F x


/-- Invariance of a function of two-tensors under the proper orthochronous Lorentz automorphisms of
the stage, on the antisymmetric two-tensors (the field strengths), which these automorphisms
preserve. -/
def LorentzStageInv2 {Y : Type*} (n : ℕ) (F : Tensor2 → Y) : Prop :=
  ∀ g ∈ (frameSubstrate.stage n).Aut, (g : M4) * gmat * (g : M4)ᵀ = gmat →
    (g : M4).det = 1 → 0 < (g : M4) 0 0 → ∀ t : Tensor2, t.Aᵀ = -t.A → F (g • t) = F t

theorem lorentzStageInv_apply {X Y : Type*} [MulAction M4ˣ X] {n : ℕ} (hn : 1 ≤ n) {F : X → Y}
    (hF : LorentzStageInv n F) (L : M4) (h : L * gmat * Lᵀ = gmat) (hd : L.det = 1)
    (h0 : 0 < L 0 0) (x : X) : F (lorentzUnit L h • x) = F x :=
  hF _ (mem_frame_stage hn L h) (by rw [lorentzUnit_val]; exact h) (by rw [lorentzUnit_val]; exact hd)
    (by rw [lorentzUnit_val]; exact h0) x

theorem lz_det : lz.det = 1 := by simp [lz, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
theorem lx_det : lx.det = 1 := by simp [lx, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
theorem lb_det : lb.det = 1 := by
  simp [lb, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; norm_num
theorem lz_00 : (0 : ℝ) < lz 0 0 := by simp [lz]
theorem lx_00 : (0 : ℝ) < lx 0 0 := by simp [lx]
theorem lb_00 : (0 : ℝ) < lb 0 0 := by simp [lb]
theorem rot_det_00 (R : M4) (hR : R = rot1 ∨ R = rot2 ∨ R = rot3) : R.det = 1 ∧ (0 : ℝ) < R 0 0 := by
  obtain ⟨-, hd, h0⟩ := rot_lorentz R hR
  exact ⟨hd, by rw [h0]; norm_num⟩

/-- **Weyl's first fundamental theorem for rank four**, as a cited statement: every linear
function of rank-four tensors invariant under the Lorentz automorphisms is a combination of the
complete contractions with the metric and `ε`. -/
def WeylFFT4 (n : ℕ) : Prop :=
  ∀ L : TN 4 →ₗ[ℝ] ℝ, LorentzStageInv n (fun t : TensorN 4 => L t.T) →
    ∃ x₁ x₂ x₃ x₄ : ℝ, ∀ R : T4,
      L (toN R) = x₁ * contr₁ R + x₂ * contr₂ R + x₃ * contr₃ R + x₄ * contr₄ R

/-- **The linear invariants of the curvature at a stage of spacetime frames** (Section 5, grade
two): with Weyl's theorem, an invariant linear function of the curvature is a multiple of the
scalar curvature on every algebraic curvature tensor. -/
theorem frame_linear_curvature {n : ℕ} (hW : WeylFFT4 n) (L : TN 4 →ₗ[ℝ] ℝ)
    (hinv : LorentzStageInv n (fun t : TensorN 4 => L t.T)) :
    ∃ c : ℝ, ∀ R : T4, AlgCurv R → L (toN R) = c * scal R := by
  obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := hW L hinv
  exact ⟨x₂ - x₃, fun R hR => by rw [hx, linear_curvature_invariant R hR]⟩

/-! ### The Maxwell invariant -/

/-- `f_{μν} f^{μν}` for the phase two-form relabelled as `A ↦ g A gᵀ`. -/
noncomputable def phaseInv (A : M4) : ℝ := trace (Aᵀ * gmat * A * gmat)

theorem gmat_lorentz_transpose (L : M4) (h : L * gmat * Lᵀ = gmat) : Lᵀ * gmat * L = gmat := by
  have h1 : L * (gmat * Lᵀ * gmat) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, gmat_sq]
  have h2 : (gmat * Lᵀ * gmat) * L = 1 := mul_eq_one_comm.mp h1
  calc Lᵀ * gmat * L = gmat * (gmat * Lᵀ * gmat * L) := by
        simp only [← Matrix.mul_assoc, gmat_sq, Matrix.one_mul]
    _ = gmat := by rw [h2, Matrix.mul_one]

theorem phaseInv_invariant (L : M4) (h : L * gmat * Lᵀ = gmat) (A : M4) :
    phaseInv (L * A * Lᵀ) = phaseInv A := by
  have hT := gmat_lorentz_transpose L h
  unfold phaseInv
  rw [transpose_mul, transpose_mul, transpose_transpose]
  calc trace (L * (Aᵀ * Lᵀ) * gmat * (L * A * Lᵀ) * gmat)
      = trace (L * (Aᵀ * (Lᵀ * gmat * L) * A * Lᵀ * gmat)) := by simp only [Matrix.mul_assoc]
    _ = trace ((Aᵀ * (Lᵀ * gmat * L) * A * Lᵀ * gmat) * L) := trace_mul_comm _ _
    _ = trace (Aᵀ * gmat * A * gmat) := by
        rw [hT]; simp only [Matrix.mul_assoc, hT]

theorem phaseInv_lorentz (n : ℕ) : LorentzStageInv n (fun t : Tensor2 => phaseInv t.A) := by
  intro g _ hg _ _ t
  show phaseInv ((g : M4) * t.A * (g : M4)ᵀ) = phaseInv t.A
  exact phaseInv_invariant _ hg _

theorem phaseInv_smul (c : ℝ) (A : M4) : phaseInv (c • A) = c ^ 2 * phaseInv A := by
  unfold phaseInv
  rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, Matrix.smul_mul, trace_smul, smul_smul, smul_eq_mul]
  ring

/-- The unit electric field `f₀₁ = 1`. -/
def fE : M4 := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem fE_antisymm : fEᵀ = -fE := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fE]

theorem phaseInv_fE : phaseInv fE = -2 := by
  simp [phaseInv, fE, gmat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, diagonal]
  norm_num

/-! ### Admissible monomials and the first closed grade -/

/-- **Admissible shapes of grade at most two.** The volume density is admissible when a nonzero
cosmological coefficient is generated by unit-free records; a linear function of `f`, of `∇f` or
of the curvature, or a quadratic function of `f`, is admissible when it is invariant under the
Lorentz automorphisms of the stage and nonzero. Higher shapes are left to the grading. -/
def ShapeAdm (n : ℕ) : List Factor → Prop
  | [] => ∃ (R : Type) (_ : MulAction ℝˣ R) (r : R), (∀ k ∈ Units.posSubgroup ℝ, k • r = r) ∧
      ∃ Λ : ℝ, Λ ≠ 0 ∧ Generated ℝˣ r (⟨Λ⟩ : Cosmo)
  | [.phase 0] => ∃ L : M4 →ₗ[ℝ] ℝ, LorentzStageInv n (fun t : Tensor2 => L t.A) ∧
      ∃ f : M4, fᵀ = -f ∧ L f ≠ 0
  | [.phase 1] => ∃ L : T3 →ₗ[ℝ] ℝ, LorentzStageInv n (fun t : Tensor3 => L t.T) ∧ L ≠ 0
  | [.curv 0] => ∃ L : TN 4 →ₗ[ℝ] ℝ, LorentzStageInv n (fun t : TensorN 4 => L t.T) ∧
      ∃ R : T4, AlgCurv R ∧ L (toN R) ≠ 0
  | [.phase 0, .phase 0] => ∃ φ : M4 → ℝ, LorentzStageInv n (fun t : Tensor2 => φ t.A) ∧
      (∀ (c : ℝ) f, φ (c • f) = c ^ 2 * φ f) ∧ ∃ f : M4, fᵀ = -f ∧ φ f ≠ 0
  | _ => True

/-- An admissible monomial. -/
def MonAdm (n : ℕ) (m : Mon) : Prop := ShapeAdm n m.factors

theorem not_adm_vol (n : ℕ) : ¬ ShapeAdm n [] := by
  rintro ⟨R, _, r, hr, Λ, hΛ, hgen⟩
  exact hΛ (QEG.PaperII.cosmological_zero_of_unitfree hr Λ hgen)

theorem not_adm_f {n : ℕ} (hn : 1 ≤ n) : ¬ ShapeAdm n [.phase 0] := by
  rintro ⟨L, hL, f, hf, hne⟩
  apply hne
  refine no_linear_invariant L (fun R hR g _ => ?_) f hf
  rcases hR with rfl | rfl | rfl
  · exact lorentzStageInv_apply hn hL rot1 rot1_lorentz (rot_det_00 _ (Or.inl rfl)).1
      (rot_det_00 _ (Or.inl rfl)).2 ⟨g⟩
  · exact lorentzStageInv_apply hn hL rot2 rot2_lorentz (rot_det_00 _ (Or.inr (Or.inl rfl))).1
      (rot_det_00 _ (Or.inr (Or.inl rfl))).2 ⟨g⟩
  · exact lorentzStageInv_apply hn hL rot3 rot3_lorentz (rot_det_00 _ (Or.inr (Or.inr rfl))).1
      (rot_det_00 _ (Or.inr (Or.inr rfl))).2 ⟨g⟩

theorem not_adm_df {n : ℕ} (hn : 1 ≤ n) : ¬ ShapeAdm n [.phase 1] := by
  rintro ⟨L, hL, hne⟩
  apply hne
  refine no_linear_invariant_rank3 L (fun Λ hΛ T => ?_)
  rcases hΛ with rfl | rfl
  · exact lorentzStageInv_apply hn hL rot2 rot2_lorentz (rot_det_00 _ (Or.inr (Or.inl rfl))).1
      (rot_det_00 _ (Or.inr (Or.inl rfl))).2 ⟨T⟩
  · exact lorentzStageInv_apply hn hL lb lb_lorentz lb_det lb_00 ⟨T⟩

theorem adm_ff (n : ℕ) : ShapeAdm n [.phase 0, .phase 0] :=
  ⟨phaseInv, phaseInv_lorentz n, phaseInv_smul, fE, fE_antisymm, by rw [phaseInv_fE]; norm_num⟩

/-- The monomials of grade below two are the volume density and one phase curvature. -/
theorem grade_lt_two (m : Mon) (h : m.grade < 2) : m.factors = [] ∨ m.factors = [.phase 0] := by
  rcases grade_le_two m (by omega) with h0 | h0 | h0 | h0 | h0
  · exact Or.inl h0
  · exact Or.inr h0
  all_goals (exfalso; simp [Mon.grade, h0, Factor.grade] at h)

/-- **The first closed grade**: the least grade carrying an admissible invariant density. -/
def FirstAdmissible (n k : ℕ) : Prop :=
  (∃ m : Mon, m.grade = k ∧ MonAdm n m) ∧ ∀ m : Mon, m.grade < k → ¬ MonAdm n m

/-- **Grade two is the first closed grade** (Section 5): grade zero carries only the cosmological
density, which unit-free records do not generate; grade one carries no invariant linear in `f`;
grade two carries the Maxwell invariant. -/
theorem firstAdmissible_two {n : ℕ} (hn : 1 ≤ n) : FirstAdmissible n 2 := by
  refine ⟨⟨mFF, rfl, adm_ff n⟩, fun m hm hadm => ?_⟩
  rcases grade_lt_two m hm with h | h <;> unfold MonAdm at hadm <;> rw [h] at hadm
  · exact not_adm_vol n hadm
  · exact not_adm_f hn hadm

theorem firstAdmissible_unique {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : FirstAdmissible n k) : k = 2 := by
  obtain ⟨⟨m, hm, hadm⟩, hlow⟩ := hk
  obtain ⟨⟨m₂, hm₂, hadm₂⟩, hlow₂⟩ := firstAdmissible_two hn
  rcases lt_trichotomy k 2 with h | h | h
  · exact absurd hadm (hlow₂ m (by omega))
  · exact h
  · exact absurd hadm₂ (hlow m₂ (by omega))

/-- **A closed grade**: a grade carrying an admissible invariant density. -/
def GradeAdm (n k : ℕ) : Prop := ∃ m : Mon, m.grade = k ∧ MonAdm n m

theorem gradeAdm_two (n : ℕ) : GradeAdm n 2 := ⟨mFF, rfl, adm_ff n⟩

theorem gradeAdm_ge_two {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : GradeAdm n k) : 2 ≤ k := by
  obtain ⟨m, rfl, hadm⟩ := hk
  by_contra h
  exact (firstAdmissible_two hn).2 m (by omega) hadm

/-- **The grading by derivatives with its intrinsic closed grades** (Section 5): a grade is closed
when it carries an admissible invariant density; grade two is the first. -/
noncomputable def derivClosureFrame {w : Mon → ℤ} {n : ℕ} (hn : 1 ≤ n) (L₀ : Resp w) {m₀ : Mon}
    (h0 : L₀ m₀ ≠ 0) (hw : w m₀ ≠ 0) : ClosureGrading (Resp w) :=
  derivClosure 2 (GradeAdm n) (gradeAdm_ge_two hn) L₀ h0 hw

/-- An admissible response: every monomial with a nonzero coefficient is admissible. -/
def AdmResp {w : Mon → ℤ} (n : ℕ) (L : Resp w) : Prop := ∀ m : Mon, L m ≠ 0 → MonAdm n m

/-- **Theorem 5.1, the selection of the joint action.** At a stage of spacetime frames after the
first change, a primitive admissible response of the grading by derivatives has nonzero
coefficients only on the monomials `R` (one metric curvature) and `f f` (two phase curvatures):
no cosmological term, nothing linear in `f` or in `∇f`, nothing above grade two. On these the
invariants are `c R` (`frame_linear_curvature`, with Weyl's theorem) and the Maxwell–pseudoscalar
pair (`frame_phase_quadratic`), the second a total divergence. -/
theorem primitive_einstein_maxwell {w : Mon → ℤ} {n : ℕ} (hn : 1 ≤ n) {L₀ : Resp w} {m₀ : Mon}
    {h0 : L₀ m₀ ≠ 0} {hw : w m₀ ≠ 0} {L : Resp w}
    (hL : (derivClosureFrame hn L₀ h0 hw).Primitive L) (hadm : AdmResp n L) (m : Mon)
    (hm : L m ≠ 0) : m.factors = [.curv 0] ∨ m.factors = [.phase 0, .phase 0] := by
  have ha := hadm m hm
  unfold MonAdm at ha
  rcases primitive_grade_two (gradeAdm_two n) hL m hm with h | h | h | h | h
  · rw [h] at ha; exact absurd ha (not_adm_vol n)
  · rw [h] at ha; exact absurd ha (not_adm_f hn)
  · rw [h] at ha; exact absurd ha (not_adm_df hn)
  · exact Or.inl h
  · exact Or.inr h

/-- **The Maxwell response is primitive and admissible** (non-vacuity): a response with only the
coefficient of `f f`, of nonzero unit weight, is primitive for the intrinsic grading and
admissible. -/
theorem maxwell_response_primitive {w : Mon → ℤ} {n : ℕ} (hn : 1 ≤ n) (hw : w mFF ≠ 0) :
    let L₀ : Resp w := fun m => if m = mFF then 1 else 0
    ∃ h0 : L₀ mFF ≠ 0, (derivClosureFrame hn L₀ h0 hw).Primitive L₀ ∧ AdmResp n L₀ := by
  intro L₀
  have h0 : L₀ mFF ≠ 0 := by simp [L₀]
  refine ⟨h0, closed_response_primitive (gradeAdm_two n) h0 hw ?_ ⟨mFF, rfl, h0⟩, ?_⟩
  · intro m hm
    have : m ≠ mFF := by rintro rfl; exact absurd hm (by decide)
    simp [L₀, this]
  · intro m hm
    have : m = mFF := by by_contra h; exact hm (by simp [L₀, h])
    subst this; exact adm_ff n


/-- **The quadratic invariants of the phase two-form under the Lorentz automorphisms.** -/
theorem lorentz_phase_quadratic {n : ℕ} (hn : 1 ≤ n) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A))) (f : M4) (hf : fᵀ = -f) :
    quad q (coords f) = q 3 3 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2
      - f 0 3 ^ 2) + 2 * q 0 3 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2) := by
  refine phase_quadratic_invariants q hs (fun Λ hΛ g hg => ?_) f hf
  have hap : ∀ (L : M4) (h : L * gmat * Lᵀ = gmat), L.det = 1 → 0 < L 0 0 →
      quad q (coords (L * g * Lᵀ)) = quad q (coords g) := by
    intro L h hd h0
    have := hinv (lorentzUnit L h) (mem_frame_stage hn L h) (by rw [lorentzUnit_val]; exact h)
      (by rw [lorentzUnit_val]; exact hd) (by rw [lorentzUnit_val]; exact h0) ⟨g⟩ hg
    simpa [tensor_smul_A, lorentzUnit_val] using this
  rcases hΛ with rfl | rfl | rfl
  · exact hap lz lz_lorentz lz_det lz_00
  · exact hap lx lx_lorentz lx_det lx_00
  · exact hap lb lb_lorentz lb_det lb_00

/-- **No invariant linear in `∇f` under the Lorentz automorphisms.** -/
theorem lorentz_no_linear_invariant_rank3 {n : ℕ} (hn : 1 ≤ n) (L : T3 →ₗ[ℝ] ℝ)
    (hinv : LorentzStageInv n (fun t : Tensor3 => L t.T)) : L = 0 := by
  by_contra hne
  exact not_adm_df hn ⟨L, hinv, hne⟩

/-- **No invariant linear in `f` under the Lorentz automorphisms.** -/
theorem lorentz_no_linear_invariant {n : ℕ} (hn : 1 ≤ n) (L : M4 →ₗ[ℝ] ℝ)
    (hinv : LorentzStageInv n (fun t : Tensor2 => L t.A)) (f : M4) (hf : fᵀ = -f) : L f = 0 := by
  by_contra hne
  exact not_adm_f hn ⟨L, hinv, f, hf, hne⟩

/-- **Theorem 5.1 from the principle.** At a stage of spacetime frames after the first change:
grade two is the first closed grade, intrinsically (the least grade carrying an admissible
invariant density); a primitive admissible response of the grading by derivatives has nonzero
coefficients only on `R` and `f f`; on unit-free records the cosmological coefficient is forced to
zero; the linear invariants of the curvature are multiples of `R` (with Weyl's theorem); the
quadratic invariants of `f` are spanned by `f_{μν}f^{μν}` and `f_{μν}f̃^{μν}`; and the Maxwell
response is primitive and admissible. -/
theorem einstein_maxwell_selected {n : ℕ} (hn : 1 ≤ n) :
    FirstAdmissible n 2 ∧ (∀ k, FirstAdmissible n k → k = 2) ∧
    (∀ (w : Mon → ℤ) (L₀ : Resp w) (m₀ : Mon) (h0 : L₀ m₀ ≠ 0) (hw : w m₀ ≠ 0) (L : Resp w),
      (derivClosureFrame hn L₀ h0 hw).Primitive L → AdmResp n L → ∀ m : Mon, L m ≠ 0 →
        m.factors = [.curv 0] ∨ m.factors = [.phase 0, .phase 0]) ∧
    (∀ (R : Type) [MulAction ℝˣ R] (r : R), (∀ k ∈ Units.posSubgroup ℝ, k • r = r) →
      Forced (stageOf ℝˣ r) (fun _ : Cosmo => True) (⟨0⟩ : Cosmo)) ∧
    (WeylFFT4 n → ∀ L : TN 4 →ₗ[ℝ] ℝ, LorentzStageInv n (fun t : TensorN 4 => L t.T) →
      ∃ c : ℝ, ∀ R : T4, AlgCurv R → L (toN R) = c * scal R) ∧
    (∀ q : Matrix (Fin 6) (Fin 6) ℝ, (∀ a b, q a b = q b a) →
      LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)) → ∀ f : M4, fᵀ = -f →
        quad q (coords f) = q 3 3 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2
          - f 0 3 ^ 2) + 2 * q 0 3 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2)) ∧
    (∀ (w : Mon → ℤ) (hw : w mFF ≠ 0),
      let L₀ : Resp w := fun m => if m = mFF then 1 else 0
      ∃ h0 : L₀ mFF ≠ 0, (derivClosureFrame hn L₀ h0 hw).Primitive L₀ ∧ AdmResp n L₀) :=
  ⟨firstAdmissible_two hn, firstAdmissible_unique hn,
   fun _ _ _ _ _ _ hL hadm m hm => primitive_einstein_maxwell hn hL hadm m hm,
   fun _ _ _ hr => cosmological_forced hr,
   fun hW L hinv => frame_linear_curvature hW L hinv,
   fun q hs hinv f hf => lorentz_phase_quadratic hn q hs hinv f hf,
   fun _ hw => maxwell_response_primitive hn hw⟩

end QEG.Principle
