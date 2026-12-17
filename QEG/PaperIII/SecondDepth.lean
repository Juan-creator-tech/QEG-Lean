module

public import QEG.PaperIII.CubeSpectra
public import QEG.PaperIII.ConstitutiveClosure

/-!
# Paper III, Thm. 8.28 with Lemma S.endpoint-Green and Thm. S.second-depth: the second-depth
constitutive operators

On the oriented cube complex of `CubeSpectra` this module derives the two second-depth factors of
the completed masters instead of taking them as inputs.

* Endpoint Green Gram: the face-normal embedding `U_F` is an isometry with `d₁d₁ᵀU_F = 4U_F`;
  `U_dip = ½d₁ᵀU_F` is an isometry onto the eigenvalue-`2` shell of `A_E = ½d₁ᵀd₁`;
  `J_∂ = √(4π) U_dipᵀ` satisfies `J_∂ᵀ G_Δ J_∂ = Π_dip` with `G_Δ = (4π)⁻¹I` and
  `J_∂ᵀJ_∂ = 4πΠ_dip`, kills the quadrupole shell (`quadrupole_kernel`), and is the unique
  equivariant positive Green-normalized determination (`endpoint_unique`).
* Shell algebra: the coexact operators `S(a,b) = d₁ᵀ(a NNᵀ + bQ)d₁` compose as
  `S(a,b)S(c,e) = S(8ac, 72be)`; `K = S(1/2,1/12)`, `Π_dip = S(1/8,0)`, `Π_q = S(0,1/72)`,
  `A_E = 2Π_dip + 3Π_q`, `tr Π_dip = 3`, `tr Π_q = 2`.
* Rotor: the Gaussian covariance `Σ = S(1/32, 1/(144√6))` satisfies `(2Σ)²K = Π_coex`, so
  `Σ = ½K^{-1/2}`; every plaquette has variance `(3+√6)/6`; the quartic Wilson Hessian and its
  Gaussian contraction give `B_rot = -π(3+√6)/3 · A_E`.
* Census: `B_rot + B_∂ = (4π - 2π(3+√6)/3)Π_dip - π(3+√6)Π_q`, whose electric-trace/dipole
  readout is `-d_Z = -π(15+√6)/15`.
* Torsional line: `T_g = I/4` has the dilation `D_g = (√15/4)I` and every conservative completion
  has aggregate Gram `15/16`.
* Bookkeeping: a first correction to a shell eigenvalue enters the Schur response at `α²`, and a
  correction entering only at `α²` reaches it at `α³`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII.Cube

/-- Real lift of an integer matrix. -/
def toR {m n : Type*} (A : Matrix m n ℤ) : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)

theorem toR_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem toR_transpose {m n : Type*} (A : Matrix m n ℤ) : toR Aᵀ = (toR A)ᵀ := rfl

theorem toR_smul {m n : Type*} (k : ℤ) (A : Matrix m n ℤ) : toR (k • A) = (k : ℝ) • toR A := by
  ext i j; simp [toR]

theorem toR_add {m n : Type*} (A B : Matrix m n ℤ) : toR (A + B) = toR A + toR B := by
  ext i j; simp [toR]

theorem toR_one {n : Type*} [DecidableEq n] : toR (1 : Matrix n n ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

/-- Face-normal embedding `ℝ³ → C²` in the oriented face basis (columns `e₀, e₁, e₂`, before the
factor `1/√2`). -/
def faceNormal : Matrix (Fin 6) (Fin 3) ℤ :=
  !![0, 0, 1; 0, 0, 1; 0, -1, 0; 0, -1, 0; 1, 0, 0; 1, 0, 0]

theorem faceNormal_gram : faceNormalᵀ * faceNormal = (2 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  decide

theorem faceNormal_eigen : d1 * d1ᵀ * faceNormal = (4 : ℤ) • faceNormal := by decide

/-- The quadrupole shell lies in the kernel of the dipole determination. -/
theorem faceNormal_quadrupole :
    faceNormalᵀ *ᵥ (d1 *ᵥ (d1ᵀ *ᵥ faceVec 4)) = 0 ∧
      faceNormalᵀ *ᵥ (d1 *ᵥ (d1ᵀ *ᵥ faceVec 5)) = 0 := by decide

/-- The dipole projector fixes the three dipole eigenvectors. -/
theorem dipole_projector_fixes (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (d1ᵀ * faceNormal * faceNormalᵀ * d1) *ᵥ (d1ᵀ *ᵥ faceVec k) = 8 • (d1ᵀ *ᵥ faceVec k) := by
  rcases hk with rfl | rfl | rfl <;> decide


/-- `U_F = 2^{-1/2}` times the face-normal embedding. -/
noncomputable def Uf : Matrix (Fin 6) (Fin 3) ℝ := (Real.sqrt 2)⁻¹ • toR faceNormal

/-- `U_dip = ½ d₁ᵀ U_F`. -/
noncomputable def Udip : Matrix (Fin 12) (Fin 3) ℝ := (1 / 2 : ℝ) • (toR d1ᵀ * Uf)

/-- The coexact electric generator `A_E = ½ d₁ᵀ d₁`. -/
noncomputable def AE : Matrix (Fin 12) (Fin 12) ℝ := (1 / 2 : ℝ) • (toR d1ᵀ * toR d1)

/-- The dipole-shell projector `Π_dip = U_dip U_dipᵀ`. -/
noncomputable def Pdip : Matrix (Fin 12) (Fin 12) ℝ := Udip * Udipᵀ

/-- The endpoint determination `J_∂ = √(4π) U_dipᵀ`. -/
noncomputable def Jend : Matrix (Fin 3) (Fin 12) ℝ := Real.sqrt (4 * Real.pi) • Udipᵀ

theorem sqrt2_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Lemma S.endpoint: `U_F` is an isometry and an eigenvector block of `d₁d₁ᵀ` with
eigenvalue `4`. -/
theorem Uf_isometry : Ufᵀ * Uf = 1 ∧ toR d1 * (toR d1)ᵀ * Uf = (4 : ℝ) • Uf := by
  constructor
  · have h := congrArg toR faceNormal_gram
    rw [toR_mul, toR_transpose, toR_smul, toR_one] at h
    simp only [Uf, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
    push_cast
    rw [← mul_assoc, sqrt2_inv_sq]; norm_num
  · have h := congrArg toR faceNormal_eigen
    rw [toR_mul, toR_mul, toR_transpose, toR_smul] at h
    simp only [Uf, Matrix.mul_smul, h, smul_smul]
    push_cast; rw [mul_comm]

/-- `U_dip` is an isometry into the eigenvalue-`2` shell of `A_E`. -/
theorem Udip_isometry : Udipᵀ * Udip = 1 ∧ AE * Udip = (2 : ℝ) • Udip := by
  obtain ⟨h1, h2⟩ := Uf_isometry
  have e : Udipᵀ * Udip = (1 / 4 : ℝ) • (Ufᵀ * (toR d1 * (toR d1)ᵀ * Uf)) := by
    simp only [Udip, toR_transpose, transpose_smul, Matrix.transpose_mul, transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    norm_num
  have e' : AE * Udip = (1 / 4 : ℝ) • ((toR d1)ᵀ * (toR d1 * (toR d1)ᵀ * Uf)) := by
    simp only [AE, Udip, toR_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    norm_num
  constructor
  · rw [e, h2, Matrix.mul_smul, h1, smul_smul]; norm_num
  · rw [e', h2, Matrix.mul_smul, smul_smul, Udip, toR_transpose, smul_smul]; norm_num

/-- `Π_dip` is the orthogonal projector onto the dipole shell. -/
theorem Pdip_projector : Pdip * Pdip = Pdip ∧ Pdipᵀ = Pdip ∧ AE * Pdip = (2 : ℝ) • Pdip := by
  obtain ⟨h1, h2⟩ := Udip_isometry
  refine ⟨?_, ?_, ?_⟩
  · rw [Pdip, Matrix.mul_assoc, ← Matrix.mul_assoc Udipᵀ, h1, Matrix.one_mul]
  · rw [Pdip, Matrix.transpose_mul, transpose_transpose]
  · rw [Pdip, ← Matrix.mul_assoc, h2, Matrix.smul_mul]

/-- Lemma S.endpoint-Green: `J_∂ᵀ G_Δ J_∂ = Π_dip` with `G_Δ = (4π)⁻¹ I`, and the amputated
generator is `B_∂ = J_∂ᵀJ_∂ = 4π Π_dip`. -/
theorem endpoint_green :
    Jendᵀ * ((4 * Real.pi)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Jend = Pdip ∧
      Jendᵀ * Jend = (4 * Real.pi) • Pdip := by
  have hs : Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi) = 4 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  constructor
  · simp only [Jend, transpose_smul, transpose_transpose, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, smul_smul, Pdip]
    rw [show Real.sqrt (4 * Real.pi) * ((4 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi)) = 1 by
      rw [mul_left_comm, hs, inv_mul_cancel₀ hpi], one_smul]
  · simp only [Jend, transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hs, Pdip]


/-! ## The quadrupole face projector and the Gaussian covariance of the rotor -/

/-- `12 Π_q` on faces: `3 f₄f₄ᵀ + f₅f₅ᵀ`. -/
def quadFace : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, -4, 2, -2, -2, 2; -4, 4, -2, 2, 2, -2; 2, -2, 4, -4, 2, -2;
    -2, 2, -4, 4, -2, 2; -2, 2, 2, -2, 4, -4; 2, -2, -2, 2, -4, 4]

theorem quadFace_facts :
    quadFace * quadFace = (12 : ℤ) • quadFace ∧ d1 * d1ᵀ * quadFace = (6 : ℤ) • quadFace ∧
      faceNormalᵀ * quadFace = 0 ∧ quadFaceᵀ = quadFace ∧
      (2 : ℤ) • (d1 * d1ᵀ) = (4 : ℤ) • (faceNormal * faceNormalᵀ) + quadFace ∧
      d1ᵀ * ((6 : ℤ) • (faceNormal * faceNormalᵀ) + quadFace) * d1 = (12 : ℤ) • (d1ᵀ * d1) ∧
      (∀ p, (faceNormal * faceNormalᵀ) p p = 1) ∧ (∀ p, quadFace p p = 4) := by
  decide

/-- The quadrupole eigenvectors are in the kernel of `U_dipᵀ`. -/
theorem quadrupole_kernel : Jend * ((toR d1)ᵀ * toR quadFace) = 0 := by
  have h : faceNormalᵀ * d1 * d1ᵀ * quadFace = 0 := by decide
  have h' := congrArg toR h
  rw [toR_mul, toR_mul, toR_mul, toR_transpose, toR_transpose] at h'
  simp only [Jend, Udip, Uf, transpose_smul, Matrix.transpose_mul, transpose_transpose,
    toR_transpose, Matrix.smul_mul, Matrix.mul_assoc] at h' ⊢
  simp only [← Matrix.mul_assoc] at h' ⊢
  rw [h']; simp [toR]


section Sandwich

/-- Shorthands for the real incidence data. -/
noncomputable def nR : Matrix (Fin 6) (Fin 3) ℝ := toR faceNormal
noncomputable def qR : Matrix (Fin 6) (Fin 6) ℝ := toR quadFace
noncomputable def DR : Matrix (Fin 6) (Fin 12) ℝ := toR d1

/-- Coexact shell operators `d₁ᵀ (a·N Nᵀ + b·Q) d₁`: the dipole part carries `a`, the quadrupole
part `b`. -/
noncomputable def sandwich (a b : ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  DRᵀ * (a • (nR * nRᵀ) + b • qR) * DR

variable {κ : Type*}

private theorem lift_eq {m n : Type*} {A B : Matrix m n ℤ} (h : A = B) : toR A = toR B := by rw [h]

theorem rel_nn (X : Matrix (Fin 3) κ ℝ) : nRᵀ * (nR * X) = (2 : ℝ) • X := by
  have h := lift_eq faceNormal_gram
  rw [toR_mul, toR_transpose, toR_smul, toR_one] at h
  rw [← Matrix.mul_assoc, nR, h]; push_cast; simp

theorem rel_fn (X : Matrix (Fin 3) κ ℝ) : DR * (DRᵀ * (nR * X)) = (4 : ℝ) • (nR * X) := by
  have h := lift_eq faceNormal_eigen
  rw [toR_mul, toR_mul, toR_transpose, toR_smul] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, DR, nR, h]; push_cast; simp

theorem rel_nf (X : Matrix (Fin 6) κ ℝ) : nRᵀ * (DR * (DRᵀ * X)) = (4 : ℝ) • (nRᵀ * X) := by
  have h := congrArg transpose (lift_eq faceNormal_eigen)
  rw [toR_mul, toR_mul, toR_transpose, toR_smul] at h
  simp only [Matrix.transpose_mul, transpose_transpose, transpose_smul] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, DR, nR, Matrix.mul_assoc (toR faceNormal)ᵀ, h]
  push_cast; simp

theorem rel_nq (X : Matrix (Fin 6) κ ℝ) : nRᵀ * (qR * X) = 0 := by
  have h := lift_eq quadFace_facts.2.2.1
  rw [toR_mul, toR_transpose] at h
  rw [← Matrix.mul_assoc, nR, qR, h]; simp [toR]

theorem rel_qn (X : Matrix (Fin 3) κ ℝ) : qR * (nR * X) = 0 := by
  have h := congrArg transpose (lift_eq quadFace_facts.2.2.1)
  rw [toR_mul, toR_transpose] at h
  simp only [Matrix.transpose_mul, transpose_transpose] at h
  have hs : (toR quadFace)ᵀ = toR quadFace := by rw [← toR_transpose, quadFace_facts.2.2.2.1]
  rw [hs] at h
  rw [← Matrix.mul_assoc, nR, qR, h]; simp [toR]

theorem rel_fq (X : Matrix (Fin 6) κ ℝ) : DR * (DRᵀ * (qR * X)) = (6 : ℝ) • (qR * X) := by
  have h := lift_eq quadFace_facts.2.1
  rw [toR_mul, toR_mul, toR_transpose, toR_smul] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, DR, qR, h]; push_cast; simp

theorem rel_qf (X : Matrix (Fin 6) κ ℝ) : qR * (DR * (DRᵀ * X)) = (6 : ℝ) • (qR * X) := by
  have h := congrArg transpose (lift_eq quadFace_facts.2.1)
  rw [toR_mul, toR_mul, toR_transpose, toR_smul] at h
  simp only [Matrix.transpose_mul, transpose_transpose, transpose_smul] at h
  have hs : (toR quadFace)ᵀ = toR quadFace := by rw [← toR_transpose, quadFace_facts.2.2.2.1]
  rw [hs] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, DR, qR, Matrix.mul_assoc (toR quadFace), h]
  push_cast; simp

theorem rel_qq (X : Matrix (Fin 6) κ ℝ) : qR * (qR * X) = (12 : ℝ) • (qR * X) := by
  have h := lift_eq quadFace_facts.1
  rw [toR_mul, toR_smul] at h
  rw [← Matrix.mul_assoc, qR, h]; push_cast; simp

/-- Shell operators compose shell by shell: `S(a,b) S(c,e) = S(8ac, 72be)`. -/
theorem sandwich_mul (a b c e : ℝ) :
    sandwich a b * sandwich c e = sandwich (8 * a * c) (72 * b * e) := by
  simp only [sandwich, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, rel_nf, rel_qf, rel_nn, rel_nq, rel_qn, rel_qq, smul_smul, smul_zero]
  simp only [Matrix.mul_zero, smul_zero, add_zero, zero_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem rel_nf' : nRᵀ * (DR * DRᵀ) = (4 : ℝ) • nRᵀ := by
  simpa using rel_nf (κ := Fin 6) 1

theorem rel_qf' : qR * (DR * DRᵀ) = (6 : ℝ) • qR := by
  simpa using rel_qf (κ := Fin 6) 1

theorem rel_fq' : DR * (DRᵀ * qR) = (6 : ℝ) • qR := by
  simpa using rel_fq (κ := Fin 6) 1

theorem sandwich_smul (k a b : ℝ) : k • sandwich a b = sandwich (k * a) (k * b) := by
  simp only [sandwich, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_smul]

theorem sandwich_add (a b c e : ℝ) : sandwich a b + sandwich c e = sandwich (a + c) (b + e) := by
  simp only [sandwich, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    add_smul]
  abel

/-- `K = d₁ᵀd₁` is the shell operator `S(1/2, 1/12)`; hence `A_E = S(1/4, 1/24)`. -/
theorem K_sandwich : DRᵀ * DR = sandwich (1 / 2) (1 / 12) := by
  have h := lift_eq quadFace_facts.2.2.2.2.2.1
  rw [toR_mul, toR_mul, toR_transpose, toR_add, toR_smul, toR_smul, toR_mul, toR_mul,
    toR_transpose, toR_transpose] at h
  have : sandwich (1 / 2) (1 / 12) = (1 / 12 : ℝ) • (DRᵀ * ((6 : ℝ) • (nR * nRᵀ) + qR) * DR) := by
    simp only [sandwich, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_smul]; norm_num
  rw [this, DR, nR, qR]
  push_cast at h
  rw [h, smul_smul]; norm_num

/-- The coexact projectors: `Π_dip = S(1/8, 0)`, `Π_q = S(0, 1/72)`. -/
noncomputable def Pq : Matrix (Fin 12) (Fin 12) ℝ := sandwich 0 (1 / 72)

theorem Pdip_sandwich : Pdip = sandwich (1 / 8) 0 := by
  simp only [Pdip, Udip, Uf, sandwich, transpose_smul, Matrix.transpose_mul, toR_transpose,
    transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zero_smul, add_zero,
    Matrix.mul_assoc, DR, nR]
  rw [show (1 / 2 * (√2)⁻¹ * (1 / 2 * (√2)⁻¹) : ℝ) = 1 / 8 by
    rw [mul_mul_mul_comm, sqrt2_inv_sq]; norm_num]

theorem AE_shells : AE = (2 : ℝ) • Pdip + (3 : ℝ) • Pq := by
  rw [Pdip_sandwich, Pq, sandwich_smul, sandwich_smul, sandwich_add, AE, ← DR, toR_transpose,
    ← DR, K_sandwich, sandwich_smul]
  norm_num

theorem trace_sandwich (a b : ℝ) : (sandwich a b).trace = 24 * a + 144 * b := by
  have hn : (nRᵀ * nR).trace = 6 := by
    rw [show nRᵀ * nR = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) by
      simpa using rel_nn (κ := Fin 3) 1]
    simp; norm_num
  have hq : qR.trace = 24 := by
    simp [Matrix.trace, Fin.sum_univ_succ, qR, toR, quadFace]; norm_num
  rw [sandwich, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_assoc DR DRᵀ, Matrix.mul_assoc DR DRᵀ, rel_fn, rel_fq', smul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm nR, hn, hq]
  simp only [smul_eq_mul]; ring

/-- `tr Π_dip = 3`, `tr Π_q = 2`: the normalized electric trace of a shell operator
`b_d Π_dip + b_q Π_q` is `(3b_d + 2b_q)/5`. -/
theorem shell_traces : Pdip.trace = 3 ∧ Pq.trace = 2 := by
  rw [Pdip_sandwich, Pq, trace_sandwich, trace_sandwich]; norm_num

/-- The Gaussian ground-state covariance of the harmonic rotor, `Σ = ½ K^{-1/2}` on the coexact
space, is the shell operator `S(1/32, 1/(144√6))`. -/
noncomputable def covariance : Matrix (Fin 12) (Fin 12) ℝ :=
  sandwich (1 / 32) (1 / (144 * Real.sqrt 6))

/-- The coexact projector `E = Π_dip + Π_q`. -/
noncomputable def Pcoex : Matrix (Fin 12) (Fin 12) ℝ := sandwich (1 / 8) (1 / 72)

theorem covariance_inverse_sqrt :
    (2 • covariance) * (2 • covariance) * (DRᵀ * DR) = Pcoex ∧ Pcoex * Pcoex = Pcoex ∧
      Pcoex * (DRᵀ * DR) = DRᵀ * DR ∧ Pcoex = Pdip + Pq := by
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h6' : Real.sqrt 6 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [covariance, two_smul, sandwich_add, sandwich_mul, K_sandwich, sandwich_mul, Pcoex]
    congr 1
    · norm_num
    · field_simp; rw [show Real.sqrt 6 ^ 2 = 6 by rw [sq]; exact h6]; norm_num
  · rw [Pcoex, sandwich_mul]; norm_num
  · rw [Pcoex, K_sandwich, sandwich_mul]; norm_num
  · rw [Pcoex, Pdip_sandwich, Pq, sandwich_add]; norm_num

theorem face_sandwich (a b : ℝ) :
    DR * sandwich a b * DRᵀ = (16 * a) • (nR * nRᵀ) + (36 * b) • qR := by
  simp only [sandwich, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, rel_fn, rel_fq, rel_nf', rel_qf', smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Lemma S.rotor, plaquette variance: every plaquette of the cube has the same Gaussian variance
`c_□ = r_pᵀ Σ r_p = (3+√6)/6`, so `6 c_□ = ½ tr K^{1/2} = 3 + √6`. -/
theorem plaquette_variance (p : Fin 6) :
    (DR * covariance * DRᵀ) p p = (3 + Real.sqrt 6) / 6 := by
  have hn : (nR * nRᵀ) p p = 1 := by
    have h := quadFace_facts.2.2.2.2.2.2.1 p
    have : nR * nRᵀ = toR (faceNormal * faceNormalᵀ) := by rw [toR_mul, toR_transpose, nR]
    rw [this, toR, Matrix.map_apply, h]; norm_num
  have hq : qR p p = 4 := by
    rw [qR, toR, Matrix.map_apply, quadFace_facts.2.2.2.2.2.2.2 p]; norm_num
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h6' : Real.sqrt 6 ≠ 0 := by positivity
  rw [covariance, face_sandwich, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hn, hq]
  have hk : (1 : ℝ) / Real.sqrt 6 = Real.sqrt 6 / 6 := by
    field_simp; linarith [h6]
  simp only [smul_eq_mul]
  calc (16 * (1 / 32) * 1 + 36 * (1 / (144 * Real.sqrt 6)) * 4 : ℝ)
      = 1 / 2 + 1 / Real.sqrt 6 := by field_simp; ring
    _ = (3 + Real.sqrt 6) / 6 := by rw [hk]; ring

end Sandwich


/-! ## The second-depth operator census -/

/-- The magnetic dipole readout `U_dipᵀ (·) U_dip` sees `Π_dip` as `1` and `Π_q` as `0`. -/
theorem dipole_readout : Udipᵀ * Pdip * Udip = 1 ∧ Udipᵀ * Pq * Udip = 0 := by
  obtain ⟨h1, -⟩ := Udip_isometry
  constructor
  · rw [Pdip, ← Matrix.mul_assoc, h1, Matrix.one_mul, h1]
  · have hk : Udipᵀ * DRᵀ * qR = 0 := by
      have h := quadrupole_kernel
      simp only [Jend, Matrix.smul_mul] at h
      have hs : Real.sqrt (4 * Real.pi) ≠ 0 := by positivity
      rw [← Matrix.mul_assoc] at h
      exact (smul_eq_zero.mp h).resolve_left hs
    rw [Pq, sandwich, zero_smul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hk]
    simp

/-- Lemma S.rotor, Hessian: the second derivative of `s ↦ (u + s v)⁴` at `0` is `12u²v²`, so the
quartic Wilson term `-(g²/24)(r·x)⁴` has Hessian `-(g²/2)(r·x)² r rᵀ`. -/
theorem quartic_second_derivative (u v : ℝ) :
    (∀ s, HasDerivAt (fun s => (u + s * v) ^ 4) (4 * v * (u + s * v) ^ 3) s) ∧
      HasDerivAt (fun s => 4 * v * (u + s * v) ^ 3) (12 * u ^ 2 * v ^ 2) 0 := by
  have hl : ∀ s, HasDerivAt (fun s => u + s * v) v s := fun s => by
    simpa using ((hasDerivAt_id s).mul_const v).const_add u
  constructor
  · intro s
    convert (hl s).pow 4 using 1; ring
  · convert ((hl 0).pow 3).const_mul (4 * v) using 1; ring

/-- The sum of the squared plaquette holonomies is the quadratic form of `K = d₁ᵀd₁`. -/
theorem plaquette_sum (h : Fin 12 → ℝ) :
    ∑ p, (DR *ᵥ h) p ^ 2 = h ⬝ᵥ ((DRᵀ * DR) *ᵥ h) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
    dotProduct_comm]
  simp [dotProduct, sq]

/-- Gaussian contraction of the quartic rotor term: with every plaquette variance equal to `c`,
the averaged Hessian is `-(g² c/2) K`. -/
theorem rotor_hessian_shift (g2 c : ℝ) (h : Fin 12 → ℝ) :
    ∑ p, (-(g2 / 2) * c * (DR *ᵥ h) p ^ 2) = -(g2 * c / 2) * (h ⬝ᵥ ((DRᵀ * DR) *ᵥ h)) := by
  rw [← plaquette_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- `B_rot`: with `g² = 4πα`, `c_□ = (3+√6)/6` and `A_E = K/2`, the rotor shift of `A_E` per unit
`α` is `-π(3+√6)/3 · A_E`. -/
theorem rotor_coefficient :
    4 * Real.pi * ((3 + Real.sqrt 6) / 6) / 2 = Real.pi * (3 + Real.sqrt 6) / 3 := by ring

/-- Thm. S.second-depth census on the coexact block: `B_E = B_rot + B_∂` with
`B_rot = -π(3+√6)/3 · A_E` and `B_∂ = J_∂ᵀJ_∂` is the shell operator `b_d Π_dip + b_q Π_q`
with the displayed coefficients; the electric-trace/magnetic-dipole readout
`½[τ_E(B) - τ_B(B)] = (b_q - b_d)/5` is `-d_Z = -π(15+√6)/15`. -/
theorem second_depth_census :
    (-(Real.pi * (3 + Real.sqrt 6) / 3)) • AE + Jendᵀ * Jend =
        (4 * Real.pi - 2 * (Real.pi * (3 + Real.sqrt 6) / 3)) • Pdip +
          (-(Real.pi * (3 + Real.sqrt 6))) • Pq ∧
      ∀ bd bq : ℝ, bd = 4 * Real.pi - 2 * (Real.pi * (3 + Real.sqrt 6) / 3) →
        bq = -(Real.pi * (3 + Real.sqrt 6)) →
        (bd • Pdip + bq • Pq).trace / 5 = (3 * bd + 2 * bq) / 5 ∧
        Udipᵀ * (bd • Pdip + bq • Pq) * Udip = bd • 1 ∧
        (1 / 2) * ((3 * bd + 2 * bq) / 5 - bd) = -dZ := by
  obtain ⟨-, hJ⟩ := endpoint_green
  obtain ⟨hd, hq⟩ := dipole_readout
  obtain ⟨t1, t2⟩ := shell_traces
  refine ⟨?_, fun bd bq hbd hbq => ⟨?_, ?_, ?_⟩⟩
  · rw [AE_shells, hJ, smul_add, smul_smul, smul_smul]
    rw [show ∀ x y z w : Matrix (Fin 12) (Fin 12) ℝ, x + y + z = w → x + y + z = w from
      fun _ _ _ _ h => h]
    rw [add_comm (_ • Pdip) (_ • Pq), add_assoc, ← add_smul, add_comm]
    congr 2 <;> ring
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, t1, t2]; simp; ring
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, hd, hq, smul_zero, add_zero]
  · rw [hbd, hbq, dZ]; ring


/-! ## Uniqueness of the endpoint determination -/

/-- The quarter-turns of the cube about the `x` and `z` axes on `ℝ³`. -/
def Rx : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
def Rz : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- The commutant of the cube rotations on the vector representation is the scalars. -/
theorem cube_commutant (M : Matrix (Fin 3) (Fin 3) ℝ) (hx : M * Rx = Rx * M)
    (hz : M * Rz = Rz * M) : M = M 0 0 • 1 := by
  have ex00 := congrFun (congrFun hx 0) 0
  have ex01 := congrFun (congrFun hx 0) 1
  have ex02 := congrFun (congrFun hx 0) 2
  have ex10 := congrFun (congrFun hx 1) 0
  have ex11 := congrFun (congrFun hx 1) 1
  have ex12 := congrFun (congrFun hx 1) 2
  have ex20 := congrFun (congrFun hx 2) 0
  have ex21 := congrFun (congrFun hx 2) 1
  have ex22 := congrFun (congrFun hx 2) 2
  have ez00 := congrFun (congrFun hz 0) 0
  have ez01 := congrFun (congrFun hz 0) 1
  have ez02 := congrFun (congrFun hz 0) 2
  have ez10 := congrFun (congrFun hz 1) 0
  have ez11 := congrFun (congrFun hz 1) 1
  have ez12 := congrFun (congrFun hz 1) 2
  have ez20 := congrFun (congrFun hz 2) 0
  have ez21 := congrFun (congrFun hz 2) 1
  have ez22 := congrFun (congrFun hz 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Rx] at ex00 ex01 ex02 ex10 ex11 ex12 ex20 ex21
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Rx, Rz] at ex22 ez00 ez01 ez02 ez10 ez11 ez12 ez20
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Rz] at ez21 ez22
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Lemma S.endpoint-Green, uniqueness: an endpoint determination `J = M U_dipᵀ` that is
equivariant on the dipole shell, positive, and Green-normalized (`Jᵀ G_Δ J = Π_dip`) is `J_∂`. -/
theorem endpoint_unique (M : Matrix (Fin 3) (Fin 3) ℝ) (hx : M * Rx = Rx * M)
    (hz : M * Rz = Rz * M) (hpos : 0 < M 0 0)
    (hnorm : (M * Udipᵀ)ᵀ * ((4 * Real.pi)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (M * Udipᵀ) =
      Pdip) :
    M * Udipᵀ = Jend := by
  have hM := cube_commutant M hx hz
  set m := M 0 0
  have key : (m * ((4 * Real.pi)⁻¹ * m)) • Pdip = Pdip := by
    conv_rhs => rw [← hnorm, hM]
    simp only [Matrix.smul_mul, Matrix.one_mul, transpose_smul, Matrix.mul_smul, smul_smul,
      Matrix.mul_one, Pdip, transpose_transpose]
  have ht := congrArg Matrix.trace key
  rw [Matrix.trace_smul, shell_traces.1, smul_eq_mul] at ht
  have hm2 : m * m = 4 * Real.pi := by
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    field_simp at ht; linarith
  have hm : m = Real.sqrt (4 * Real.pi) := by
    rw [← Real.sqrt_mul_self hpos.le, hm2]
  rw [hM, Matrix.smul_mul, Matrix.one_mul, Jend, hm]

/-! ## Torsional second depth and the bookkeeping of returned insertions -/

/-- Thm. S.second-depth, torsional line: the quarter contraction `T_g = I/4` has the minimal
conservative dilation `D_g = (√15/4) I`, and every conservative completion carries the same
aggregate Gram `15/16`. -/
theorem quarter_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    ‖(1 / 4 : ℝ) • x‖ ^ 2 + ‖(Real.sqrt 15 / 4) • x‖ ^ 2 = ‖x‖ ^ 2 ∧
      ∀ D : E → E, (∀ y : E, ‖(1 / 4 : ℝ) • y‖ ^ 2 + ‖D y‖ ^ 2 = ‖y‖ ^ 2) →
        ‖D x‖ ^ 2 = 15 / 16 * ‖x‖ ^ 2 := by
  have hq : ‖(1 / 4 : ℝ) • x‖ ^ 2 = 1 / 16 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; norm_num
  refine ⟨?_, fun D hD => ?_⟩
  · rw [hq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
    ring
  · have := hD x; rw [hq] at this; linarith

/-- Second-depth bookkeeping on a shell: for a first-Haar eigenvalue `a(α) = a + αb + α²c`,
the Schur response `1 + α a(α)/(1 + α a(α))` is `1 + αa + α²(b - a²) + O(α³)`, with the explicit
remainder; a correction entering `a(α)` only at `α²` reaches the response at `α³`. -/
theorem second_depth_bookkeeping (a b c x : ℝ) (hx : 1 + x * (a + x * b + x ^ 2 * c) ≠ 0) :
    1 + x * ((a + x * b + x ^ 2 * c) / (1 + x * (a + x * b + x ^ 2 * c))) =
      1 + x * a + x ^ 2 * (b - a ^ 2) +
        x ^ 3 * ((c - a * b - x * a * c - (a + x * b + x ^ 2 * c) * (b - a ^ 2)) /
          (1 + x * (a + x * b + x ^ 2 * c))) := by
  field_simp
  ring

end QEG.PaperIII.Cube
