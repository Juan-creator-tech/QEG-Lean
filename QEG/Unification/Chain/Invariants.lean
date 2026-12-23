module

public import QEG.Unification.Chain.GradeTwo

/-!
# The invariants of the second grade

**Starting points**: `dens_natural` (`JointDensity`) and `grade_two` (`GradeTwo`). At a metric `s η`, `s = ±1`, the isometries that preserve
the orientation leave the response fixed. Hence (`flat_form`): nothing is linear in `∇f`; the part linear in the curvature is a multiple of the
scalar curvature (with Weyl's theorem for rank four, proved in `WeylFour`); the part quadratic in `f` is spanned by `f_{μν}f^{μν}` and `f_{μν}f̃^{μν}`.
`joint_form` carries the result to every metric of the same signature by naturality.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperII QEG.Unification.Grading

variable {N : ℕ}

/-! ### the three slots -/

/-- the lowest order -/
def k0 : Fin (N + 2) := ⟨0, by omega⟩
/-- the first order -/
def k1 : Fin (N + 2) := ⟨1, by omega⟩

theorem k0_iff {k : Fin (N + 2)} : (k : ℕ) = 0 ↔ k = k0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
theorem k1_iff {k : Fin (N + 2)} : (k : ℕ) = 1 ↔ k = k1 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
theorem k1_ne : (k1 : Fin (N + 2)) ≠ k0 := fun h => by have := congrArg Fin.val h; exact absurd this (by show ¬ (1 = 0); norm_num)

def inF (f : Ten 2) : Jets N := (Pi.single k0 f, 0)
def inDF (T : Ten 3) : Jets N := (Pi.single k1 T, 0)
def inR (R : Ten 4) : Jets N := (0, Pi.single k0 R)

/-- `f`, `∇f` and the curvature of a jet. -/
def jF (j : Jets N) : Ten 2 := j.1 k0
def jDF (j : Jets N) : Ten 3 := j.1 k1
def jR (j : Jets N) : Ten 4 := j.2 k0

theorem ite_single {F : Fin (N + 2) → ℕ} (x : ∀ k, Ten (F k)) (k₀ : Fin (N + 2)) (c : Fin (N + 2) → Prop) [DecidablePred c]
    (hc : ∀ k, c k ↔ k = k₀) : (fun k => (if c k then (1 : ℝ) else 0) • x k) = Pi.single k₀ (x k₀) := by
  funext k
  by_cases h : k = k₀
  · subst h; rw [ite_eq_left ((hc _).2 rfl), one_smul, Pi.single_eq_same]
  · rw [ite_eq_right fun h1 => h ((hc _).1 h1), zero_smul, Pi.single_eq_of_ne h]

theorem P1_eq (j : Jets N) : P1 j = inF (jF j) :=
  Prod.ext (ite_single (F := fun k => (k : ℕ) + 2) j.1 k0 _ fun _ => k0_iff) rfl

theorem P2_eq (j : Jets N) : P2 j = inDF (jDF j) + inR (jR j) := by
  refine Prod.ext ?_ ?_
  · refine (ite_single (F := fun k => (k : ℕ) + 2) j.1 k1 _ fun _ => k1_iff).trans ?_
    exact (add_zero _).symm
  · refine (ite_single (F := fun k => (k : ℕ) + 4) j.2 k0 _ fun _ => k0_iff).trans ?_
    exact (zero_add _).symm

theorem single_pb {F : Fin (N + 2) → ℕ} (B : M4) (k₀ : Fin (N + 2)) (T : Ten (F k₀)) :
    (fun k => pb B ((Pi.single k₀ T : ∀ k, Ten (F k)) k)) = Pi.single k₀ (pb B T) := by
  funext k
  by_cases h : k = k₀
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

theorem pbJ_inF (B : M4) (f : Ten 2) : pbJ B (inF f : Jets N) = inF (pb B f) :=
  Prod.ext (single_pb (F := fun k : Fin (N + 2) => (k : ℕ) + 2) B k0 f) (funext fun _ => map_zero (pb B))
theorem pbJ_inDF (B : M4) (T : Ten 3) : pbJ B (inDF T : Jets N) = inDF (pb B T) :=
  Prod.ext (single_pb (F := fun k : Fin (N + 2) => (k : ℕ) + 2) B k1 T) (funext fun _ => map_zero (pb B))
theorem pbJ_inR (B : M4) (R : Ten 4) : pbJ B (inR R : Jets N) = inR (pb B R) :=
  Prod.ext (funext fun _ => map_zero (pb B)) (single_pb (F := fun k : Fin (N + 2) => (k : ℕ) + 4) B k0 R)

@[simp] theorem jF_inF (f : Ten 2) : jF (inF f : Jets N) = f := Pi.single_eq_same (M := fun k : Fin (N + 2) => Ten ((k : ℕ) + 2)) k0 f
@[simp] theorem jDF_inF (f : Ten 2) : jDF (inF f : Jets N) = 0 :=
  Pi.single_eq_of_ne (M := fun k : Fin (N + 2) => Ten ((k : ℕ) + 2)) k1_ne f
@[simp] theorem jR_inF (f : Ten 2) : jR (inF f : Jets N) = 0 := rfl
@[simp] theorem jF_inDF (f : Ten 3) : jF (inDF f : Jets N) = 0 :=
  Pi.single_eq_of_ne (M := fun k : Fin (N + 2) => Ten ((k : ℕ) + 2)) k1_ne.symm f
@[simp] theorem jDF_inDF (f : Ten 3) : jDF (inDF f : Jets N) = f := Pi.single_eq_same (M := fun k : Fin (N + 2) => Ten ((k : ℕ) + 2)) k1 f
@[simp] theorem jR_inDF (f : Ten 3) : jR (inDF f : Jets N) = 0 := rfl
@[simp] theorem jF_inR (f : Ten 4) : jF (inR f : Jets N) = 0 := rfl
@[simp] theorem jDF_inR (f : Ten 4) : jDF (inR f : Jets N) = 0 := rfl
@[simp] theorem jR_inR (f : Ten 4) : jR (inR f : Jets N) = f := Pi.single_eq_same (M := fun k : Fin (N + 2) => Ten ((k : ℕ) + 4)) k0 f

/-- the slots are linear -/
def inFL : Ten 2 →ₗ[ℝ] Jets N :=
  LinearMap.prod (LinearMap.single ℝ (fun k : Fin (N + 2) => Ten ((k : ℕ) + 2)) k0) 0
def inDFL : Ten 3 →ₗ[ℝ] Jets N :=
  LinearMap.prod (LinearMap.single ℝ (fun k : Fin (N + 2) => Ten ((k : ℕ) + 2)) k1) 0
def inRL : Ten 4 →ₗ[ℝ] Jets N :=
  LinearMap.prod 0 (LinearMap.single ℝ (fun k : Fin (N + 2) => Ten ((k : ℕ) + 4)) k0)

theorem inFL_apply (f : Ten 2) : (inFL f : Jets N) = inF f := rfl
theorem inDFL_apply (f : Ten 3) : (inDFL f : Jets N) = inDF f := rfl
theorem inRL_apply (f : Ten 4) : (inRL f : Jets N) = inR f := rfl

/-! ### tensors by their components -/

/-- a rank-three tensor from its components -/
def un3 : T3 →ₗ[ℝ] Ten 3 where
  toFun T := fun I => T (I 0) (I 1) (I 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- the components of a rank-four tensor -/
def cur4 (R : Ten 4) : T4 := fun a b c d => R ![a, b, c, d]
/-- the two-form as a tensor -/
def un2 : M4 →ₗ[ℝ] Ten 2 where
  toFun f := fun I => f (I 0) (I 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- the matrix of a rank-two tensor -/
def cur2 (f : Ten 2) : M4 := fun a b => f ![a, b]

theorem vec2 (I : Fin 2 → Fin 4) : I = ![I 0, I 1] := by funext i; fin_cases i <;> rfl
theorem vec3 (I : Fin 3 → Fin 4) : I = ![I 0, I 1, I 2] := by funext i; fin_cases i <;> rfl
theorem vec4 (I : Fin 4 → Fin 4) : I = ![I 0, I 1, I 2, I 3] := by funext i; fin_cases i <;> rfl

theorem un2_cur2 (f : Ten 2) : un2 (cur2 f) = f := by funext I; exact congrArg f (vec2 I).symm
theorem un3_surj (T : Ten 3) : ∃ S, un3 S = T := ⟨fun a b c => T ![a, b, c], by funext I; exact congrArg T (vec3 I).symm⟩

theorem pb_un3 (Λ : M4) (T : T3) : pb Λᵀ (un3 T) = un3 (act3 Λ T) := by
  funext I
  rw [vec3 I, pb_three]
  rfl

theorem pb_un2 (Λ : M4) (f : M4) : pb Λᵀ (un2 f) = un2 (Λ * f * Λᵀ) := by
  funext I
  rw [vec2 I, pb_two]
  show ∑ a, ∑ b, Λ (I 0) a * Λ (I 1) b * f a b = (Λ * f * Λᵀ) (I 0) (I 1)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem cur2_pb (B : M4) (f : Ten 2) : cur2 (pb B f) = Bᵀ * cur2 f * B := by
  have h := pb_un2 Bᵀ (cur2 f)
  rw [transpose_transpose, un2_cur2] at h
  rw [h]; rfl

/-! ### the invariants -/

/-- `W^{ac} W^{bd} T_{abcd}`. -/
def Con (W : M4) (T : Ten 4) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, W a c * W b d * T ![a, b, c, d]

/-- `f_{ab} f_{cd}`. -/
def ff (f : Ten 2) : Ten 4 := fun I => f ![I 0, I 1] * f ![I 2, I 3]

/-- `ε^{abcd} T_{abcd}`. -/
noncomputable def Eps (T : Ten 4) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, eps a b c d * T ![a, b, c, d]

/-- The orientation-preserving isometries of `s η`. -/
theorem iso_smul {s : ℝ} {Λ : M4} (h : Λᵀ * eta * Λ = eta) : Λᵀ * (s • eta) * Λ = s • eta := by
  rw [Matrix.mul_smul, Matrix.smul_mul, h]

/-- **Weyl's first fundamental theorem in rank four**, proved in `WeylFour` (`weyl_rank_four`): a linear function of the rank-four tensors that is
invariant under the proper orthochronous isometries of `η` is a combination of the complete contractions with `η` and `ε`. -/
def WeylRankFour : Prop :=
  ∀ L : Ten 4 →ₗ[ℝ] ℝ, (∀ Λ : M4, Λᵀ * eta * Λ = eta → Λ.det = 1 → 0 < Λ 0 0 → ∀ T, L (pb Λ T) = L T) →
    ∃ x₁ x₂ x₃ x₄ : ℝ, ∀ T, L T = x₁ * contr₁ (cur4 T) + x₂ * contr₂ (cur4 T) + x₃ * contr₃ (cur4 T) + x₄ * contr₄ (cur4 T)

theorem gens (Λ : M4) (h : Λ = rot2 ∨ Λ = lb ∨ Λ = lz ∨ Λ = lx) : (Λᵀ)ᵀ * eta * Λᵀ = eta ∧ (Λᵀ).det = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rot2, eta, Matrix.mul_apply, Matrix.diagonal_apply]
  · rw [det_transpose]; simp [rot2, det_diagonal, Fin.prod_univ_four]
  · rw [transpose_transpose]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lb, eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct, Matrix.diagonal_apply] <;> norm_num
  · rw [det_transpose]; simp [lb, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; norm_num
  · rw [transpose_transpose]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lz, eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
  · rw [det_transpose]; simp [lz, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  · rw [transpose_transpose]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lx, eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
  · rw [det_transpose]; simp [lx, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-- the six components of a two-form -/
def Ec (a : Fin 6) : M4 :=
  ![!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], !![0, 0, 1, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0], !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 1, 0, 0], !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0]] a

theorem coords_expand (f : M4) (hf : fᵀ = -f) : f = ∑ a, coords f a • Ec a := by
  have e : ∀ i j, f j i = -f i j := fun i j => congrFun (congrFun hf i) j
  have d : ∀ i, f i i = 0 := fun i => by have := e i i; linarith
  ext i j
  simp only [Fin.sum_univ_six, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [coords, Ec, d, e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3]

/-- the values of `ε` -/
noncomputable def TopE (a b c d : Fin 4) : ℝ :=
  ((b : ℝ) - a) * ((c : ℝ) - a) * ((d : ℝ) - a) * ((c : ℝ) - b) * ((d : ℝ) - b) * ((d : ℝ) - c) / 12

/-- the determinant in dimension four -/
def det4 {R : Type*} [CommRing R] (r : Fin 4 → Fin 4 → R) : R :=
  r 0 0 * (r 1 1 * (r 2 2 * r 3 3 - r 2 3 * r 3 2) - r 1 2 * (r 2 1 * r 3 3 - r 2 3 * r 3 1) + r 1 3 * (r 2 1 * r 3 2 - r 2 2 * r 3 1)) -
  r 0 1 * (r 1 0 * (r 2 2 * r 3 3 - r 2 3 * r 3 2) - r 1 2 * (r 2 0 * r 3 3 - r 2 3 * r 3 0) + r 1 3 * (r 2 0 * r 3 2 - r 2 2 * r 3 0)) +
  r 0 2 * (r 1 0 * (r 2 1 * r 3 3 - r 2 3 * r 3 1) - r 1 1 * (r 2 0 * r 3 3 - r 2 3 * r 3 0) + r 1 3 * (r 2 0 * r 3 1 - r 2 1 * r 3 0)) -
  r 0 3 * (r 1 0 * (r 2 1 * r 3 2 - r 2 2 * r 3 1) - r 1 1 * (r 2 0 * r 3 2 - r 2 2 * r 3 0) + r 1 2 * (r 2 0 * r 3 1 - r 2 1 * r 3 0))

theorem det_eq_det4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : A.det = det4 A := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Fin.sum_univ_four, Matrix.submatrix_apply, det4]
  simp [Fin.succAbove]
  ring

/-- the determinant that defines `ε`, on the integers -/
def epsZ (a b c d : Fin 4) : ℤ :=
  let r : Fin 4 → Fin 4 → ℤ := fun i j => if ![a, b, c, d] i = j then 1 else 0
  det4 r

theorem epsZ_eq : ∀ a b c d : Fin 4, 12 * epsZ a b c d =
    ((b : ℤ) - a) * ((c : ℤ) - a) * ((d : ℤ) - a) * ((c : ℤ) - b) * ((d : ℤ) - b) * ((d : ℤ) - c) := by decide +kernel

theorem eps_eq (a b c d : Fin 4) : eps a b c d = TopE a b c d := by
  have h : eps a b c d = (epsZ a b c d : ℝ) := by
    let M : Matrix (Fin 4) (Fin 4) ℤ := fun i j => if ![a, b, c, d] i = j then 1 else 0
    have hr : (Matrix.of ![eb a, eb b, eb c, eb d] : M4) = M.map (Int.castRingHom ℝ) := by
      ext i j
      rw [Matrix.map_apply]
      show _ = (Int.castRingHom ℝ) (if ![a, b, c, d] i = j then 1 else 0)
      by_cases h : ![a, b, c, d] i = j
      · subst h; fin_cases i <;> simp [eb]
      · rw [ite_eq_right h, map_zero]
        fin_cases i <;> exact Pi.single_eq_of_ne (Ne.symm h) _
    rw [eps, hr, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_det4]
    rfl
  have h1 := congrArg (fun z : ℤ => (z : ℝ)) (epsZ_eq a b c d)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] at h1
  rw [h, TopE, eq_div_iff (by norm_num), mul_comm, h1]

@[simp] theorem un2_apply (f : M4) (a b : Fin 4) : un2 f ![a, b] = f a b := rfl

/-- the quadratic invariant of `f` as a contraction -/
theorem Con_ff_eta (f : M4) (hf : fᵀ = -f) :
    Con eta (ff (un2 f)) = 2 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2 - f 0 3 ^ 2) := by
  have e : ∀ i j, f j i = -f i j := fun i j => congrFun (congrFun hf i) j
  have d : ∀ i, f i i = 0 := fun i => by have := e i i; linarith
  simp [Con, ff, eta, Matrix.diagonal_apply, Fin.sum_univ_four, d, e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3]
  ring

/-- the pseudoscalar invariant of `f` as a contraction -/
theorem Eps_ff (f : M4) (hf : fᵀ = -f) :
    Eps (ff (un2 f)) = 8 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2) := by
  have e : ∀ i j, f j i = -f i j := fun i j => congrFun (congrFun hf i) j
  have d : ∀ i, f i i = 0 := fun i => by have := e i i; linarith
  have hE : ∀ a b c d, eps a b c d = TopE a b c d := eps_eq
  simp [Eps, ff, hE, TopE, Fin.sum_univ_four, d, e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3]
  ring

/-! ### the form of the response at `s η` -/

section flat

variable {φ : Jets N → ℝ} (hφ : ContDiffAt ℝ 2 φ 0) (h2 : ∀ t, 0 < t → ∀ j, φ (wt t j) = t ^ 2 * φ j)
include hφ h2

theorem slot_DF (T : Ten 3) : φ (inDF T) = fderiv ℝ φ 0 (inDF T) := by
  rw [grade_two hφ h2, P1_eq, P2_eq]
  simp only [jF_inDF, jDF_inDF, jR_inDF, ← inFL_apply, ← inRL_apply, map_zero, add_zero, mul_zero]

theorem slot_R (T : Ten 4) : φ (inR T) = fderiv ℝ φ 0 (inR T) := by
  rw [grade_two hφ h2, P1_eq, P2_eq]
  simp only [jF_inR, jDF_inR, jR_inR, ← inFL_apply, ← inDFL_apply, map_zero, zero_add, add_zero, mul_zero]

theorem slot_F (f : Ten 2) : φ (inF f) = 1 / 2 * fderiv ℝ (fderiv ℝ φ) 0 (inF f) (inF f) := by
  rw [grade_two hφ h2, P1_eq, P2_eq]
  simp only [jF_inF, jDF_inF, jR_inF, ← inRL_apply, ← inDFL_apply, map_zero, zero_add]

/-- the response is the sum of its three slots -/
theorem slots (j : Jets N) : φ j = φ (inR (jR j)) + φ (inDF (jDF j)) + φ (inF (jF j)) := by
  rw [slot_R hφ h2, slot_DF hφ h2, slot_F hφ h2, grade_two hφ h2 j, P1_eq, P2_eq, map_add]
  ring

variable (hinv : ∀ Λ : M4, Λᵀ * eta * Λ = eta → Λ.det = 1 → ∀ j, φ (pbJ Λ j) = φ j)
include hinv

/-- **Nothing is linear in `∇f`.** -/
theorem no_DF (T : Ten 3) : φ (inDF T) = 0 := by
  obtain ⟨S, rfl⟩ := un3_surj T
  let L : T3 →ₗ[ℝ] ℝ := (fderiv ℝ φ 0 : Jets N →ₗ[ℝ] ℝ) ∘ₗ inDFL ∘ₗ un3
  have hL : L = 0 := no_linear_invariant_rank3 L fun Λ hΛ T => by
    obtain ⟨h3, h4⟩ := gens Λ (by rcases hΛ with h | h <;> simp [h])
    have := hinv Λᵀ h3 h4 (inDF (un3 T))
    rw [pbJ_inDF, pb_un3, slot_DF hφ h2, slot_DF hφ h2] at this
    exact this
  rw [slot_DF hφ h2]
  exact LinearMap.congr_fun hL S

/-- **The part linear in the curvature is a multiple of the scalar curvature.** -/
theorem R_form (hW : WeylRankFour) : ∃ c : ℝ, ∀ R : Ten 4, AlgCurv (cur4 R) → φ (inR R) = c * Con eta R := by
  let L : Ten 4 →ₗ[ℝ] ℝ := (fderiv ℝ φ 0 : Jets N →ₗ[ℝ] ℝ) ∘ₗ inRL
  obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := hW L fun Λ h3 h4 _ T => by
    have := hinv Λ h3 h4 (inR T)
    rw [pbJ_inR, slot_R hφ h2, slot_R hφ h2] at this
    exact this
  refine ⟨x₂ - x₃, fun R hR => ?_⟩
  rw [slot_R hφ h2, show fderiv ℝ φ 0 (inR R) = L R from rfl, hx, linear_curvature_invariant _ hR]
  congr 1
  unfold scal Con cur4
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · intro d _ hd; rw [show eta b d = 0 from Matrix.diagonal_apply_ne _ hd.symm]; ring
  · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [show eta a c = 0 from Matrix.diagonal_apply_ne _ hc.symm]; ring
  · simp

/-- **The part quadratic in `f`** is spanned by `f_{μν}f^{μν}` and `f_{μν}f̃^{μν}`. -/
theorem F_form : ∃ z θ : ℝ, ∀ f : M4, fᵀ = -f → φ (inF (un2 f)) = z * Con eta (ff (un2 f)) + θ * Eps (ff (un2 f)) := by
  let D := fderiv ℝ (fderiv ℝ φ) 0
  let e : Fin 6 → Jets N := fun a => inFL (un2 (Ec a))
  let q : Matrix (Fin 6) (Fin 6) ℝ := fun a b => (D (e a) (e b) + D (e b) (e a)) / 4
  have hq : ∀ f : M4, fᵀ = -f → φ (inF (un2 f)) = quad q (coords f) := by
    intro f hf
    have h1 : (inF (un2 f) : Jets N) = ∑ a, coords f a • e a := by
      rw [← inFL_apply]
      conv_lhs => rw [coords_expand f hf]
      simp only [map_sum, map_smul, e]
    rw [slot_F hφ h2, h1]
    change 1 / 2 * D _ _ = _
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, quad, Finset.mul_sum, q]
    have h3 : ∑ a, ∑ b, 1 / 2 * (coords f a * (coords f b * D (e b) (e a))) =
        ∑ a, ∑ b, 1 / 2 * (coords f b * (coords f a * D (e a) (e b))) := Finset.sum_comm
    have h4 : ∀ x y : ℝ, x = y → x = (x + y) / 2 := fun x y h => by linarith
    refine (h4 _ _ h3).trans ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine ⟨q 3 3 / 2, q 0 3 / 4, fun f hf => ?_⟩
  rw [hq f hf, phase_quadratic_invariants q (fun a b => by simp only [q]; ring) (fun Λ hΛ g hg => ?_) f hf,
    Con_ff_eta f hf, Eps_ff f hf]
  · ring
  · obtain ⟨h3, h4⟩ := gens Λ (by rcases hΛ with h | h | h <;> simp [h])
    have h5 := hinv Λᵀ h3 h4 (inF (un2 g))
    rw [pbJ_inF, pb_un2, hq _ (by rw [transpose_mul, transpose_mul, transpose_transpose, hg]; simp [Matrix.mul_assoc]), hq _ hg] at h5
    exact h5

/-- **The response of the second grade at `s η`.** -/
theorem flat_form (hW : WeylRankFour) : ∃ c z θ : ℝ, ∀ j : Jets N, (cur2 (jF j))ᵀ = -cur2 (jF j) → AlgCurv (cur4 (jR j)) →
    φ j = c * Con eta (jR j) + z * Con eta (ff (jF j)) + θ * Eps (ff (jF j)) := by
  obtain ⟨c, hc⟩ := R_form hφ h2 hinv hW
  obtain ⟨z, θ, hz⟩ := F_form hφ h2 hinv
  refine ⟨c, z, θ, fun j h3 h4 => ?_⟩
  have h5 := hz _ h3
  rw [un2_cur2] at h5
  rw [slots hφ h2 j, hc _ h4, no_DF hφ h2 hinv, h5]; ring

end flat

end QEG.Unification.Chain
