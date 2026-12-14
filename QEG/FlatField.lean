module

public import QEG.Compat
public import QEG.Preservation

@[expose] public section

/-!
# QEG, Paper I, Section 6.2: flatness of the primitive stationary substrate, assembled

* `act4_comp`, `act4_one`: the action of linear maps on `(0,4)` tensors composes.
* `act4_pairAntisymm`: it preserves antisymmetry in each pair.
* `isotropic_transport`: a tensor isotropic for `g = Pᵀ D P` has frame components
  isotropic for `D`.
* `isotropic_const_curv_general`: an isotropic tensor, antisymmetric in each pair, for any
  `g` congruent to `diag(ε)`, is `K (g_{ac} g_{bd} - g_{ad} g_{bc})`.
* `stationary_flat_field`: for a `C²` field of nondegenerate symmetric comparisons whose
  lowered curvature distinguishes no direction (isotropic for `g` at each point), whose
  data distinguish no position and record no length, the curvature vanishes. The
  remaining inputs are an orthonormal frame at each point (Sylvester) and the scalar
  character of the scalar curvature under relabellings (standard).
-/

namespace QEG.Connection

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Composition of the action -/

def s1 (A : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ := ∑ p, A p a * R p b c d
def s2 (A : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ := ∑ q, A q b * R a q c d
def s3 (A : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ := ∑ r, A r c * R a b r d
def s4 (A : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ := ∑ s, A s d * R a b c s

theorem act4_eq_slots (A : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) :
    act4 A R = s1 A (s2 A (s3 A (s4 A R))) := by
  funext a b c d
  simp only [act4, s1, s2, s3, s4, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  ring

theorem s1_s1 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s1 A (s1 B R) = s1 (B * A) R := by
  funext a b c d
  simp only [s1, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _; ring
theorem s2_s2 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s2 A (s2 B R) = s2 (B * A) R := by
  funext a b c d
  simp only [s2, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _; ring
theorem s3_s3 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s3 A (s3 B R) = s3 (B * A) R := by
  funext a b c d
  simp only [s3, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _; ring
theorem s4_s4 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s4 A (s4 B R) = s4 (B * A) R := by
  funext a b c d
  simp only [s4, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _; ring

theorem s2_s1 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s2 A (s1 B R) = s1 B (s2 A R) := by
  funext a b c d; simp only [s1, s2, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
theorem s3_s1 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s3 A (s1 B R) = s1 B (s3 A R) := by
  funext a b c d; simp only [s1, s3, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
theorem s4_s1 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s4 A (s1 B R) = s1 B (s4 A R) := by
  funext a b c d; simp only [s1, s4, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
theorem s3_s2 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s3 A (s2 B R) = s2 B (s3 A R) := by
  funext a b c d; simp only [s2, s3, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
theorem s4_s2 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s4 A (s2 B R) = s2 B (s4 A R) := by
  funext a b c d; simp only [s2, s4, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
theorem s4_s3 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : s4 A (s3 B R) = s3 B (s4 A R) := by
  funext a b c d; simp only [s3, s4, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring

/-- **The action composes.** -/
theorem act4_comp (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) :
    act4 A (act4 B R) = act4 (B * A) R := by
  rw [act4_eq_slots A, act4_eq_slots B, act4_eq_slots (B * A)]
  rw [s4_s1, s3_s1, s2_s1, s1_s1, s4_s2, s3_s2, s2_s2, s4_s3, s3_s3, s4_s4]

theorem act4_one (R : ι → ι → ι → ι → ℝ) : act4 (1 : Matrix ι ι ℝ) R = R := by
  funext a b c d
  simp [act4, Matrix.one_apply, ite_mul, Finset.sum_ite_eq']

/-- The action preserves antisymmetry in each pair. -/
theorem act4_pairAntisymm (A : Matrix ι ι ℝ) {R : ι → ι → ι → ι → ℝ} (hR : PairAntisymm R) :
    PairAntisymm (act4 A R) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_⟩
  · simp only [act4, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _
    rw [hR.1 q p r s]; ring
  · simp only [act4, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _
    rw [hR.2 p q s r]; ring

/-- **Isotropy transported to a frame.** -/
theorem isotropic_transport (P D : Matrix ι ι ℝ) (hP : P.det ≠ 0) (R : ι → ι → ι → ι → ℝ)
    (hR : Isotropic (Pᵀ * D * P) R) : Isotropic D (act4 P⁻¹ R) := by
  have hPu : IsUnit P.det := Ne.isUnit hP
  intro A hA a b c d
  set A'' := P⁻¹ * A * P
  have hA'' : A''ᵀ * (Pᵀ * D * P) * A'' = Pᵀ * D * P := by
    simp only [A'', Matrix.transpose_mul]
    have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
    have h2 : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc Pᵀ * (Aᵀ * (P⁻¹)ᵀ) * (Pᵀ * D * P) * (P⁻¹ * A * P)
        = Pᵀ * Aᵀ * ((P⁻¹)ᵀ * Pᵀ) * D * (P * P⁻¹) * A * P := by
          simp only [Matrix.mul_assoc]
      _ = Pᵀ * (Aᵀ * D * A) * P := by rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Pᵀ * D * P := by rw [hA]
  have key : P⁻¹ * A = A'' * P⁻¹ := by
    simp only [A'', Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPu, Matrix.mul_one]
  rw [act4_comp, key, ← act4_comp]
  have hinv : act4 A'' R = R := funext fun a => funext fun b => funext fun c => funext fun d =>
    hR A'' hA'' a b c d
  rw [hinv]

/-- **Isotropy forces constant sectional type, for any `g ≅ diag(ε)`.** -/
theorem isotropic_const_curv_general (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (P : Matrix ι ι ℝ) (hP : P.det ≠ 0) (R : ι → ι → ι → ι → ℝ) (hA : PairAntisymm R)
    (hI : Isotropic (Pᵀ * diagonal ε * P) R) :
    ∃ K : ℝ, ∀ a b c d, R a b c d =
      K * ((Pᵀ * diagonal ε * P) a c * (Pᵀ * diagonal ε * P) b d -
        (Pᵀ * diagonal ε * P) a d * (Pᵀ * diagonal ε * P) b c) := by
  have hPu : IsUnit P.det := Ne.isUnit hP
  obtain ⟨K, hK⟩ := frame_const_curv ε hε P (act4 P⁻¹ R) (act4_pairAntisymm _ hA)
    (isotropic_transport P _ hP R hI)
  refine ⟨K, fun a b c d => ?_⟩
  rw [← hK, act4_comp, Matrix.nonsing_inv_mul P hPu, act4_one]

/-- **Sylvester frame.** A symmetric real matrix is `Pᵀ diag(ε) P` with `ε_i = ±1`
(spectral theorem). -/
theorem sylvester_frame (g : Matrix ι ι ℝ) (hsym : gᵀ = g) :
    ∃ (P : Matrix ι ι ℝ) (ε : ι → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ g = Pᵀ * diagonal ε * P := by
  have hH : g.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  set lam := hH.eigenvalues
  have hspec : g = U * diagonal lam * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  refine ⟨diagonal (fun i => Real.sqrt |lam i|) * Uᵀ, fun i => if 0 ≤ lam i then 1 else -1,
    fun i => by by_cases h : 0 ≤ lam i <;> simp [h], ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, hspec]
  have hd : diagonal (fun i => Real.sqrt |lam i|) * diagonal (fun i => if 0 ≤ lam i then (1:ℝ) else -1) *
      diagonal (fun i => Real.sqrt |lam i|) = diagonal lam := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    have hs := Real.mul_self_sqrt (abs_nonneg (lam i))
    split_ifs with h
    · rw [mul_one, hs, abs_of_nonneg h]
    · push Not at h
      rw [mul_neg_one, neg_mul, hs, abs_of_neg h, neg_neg]
  calc U * diagonal lam * Uᵀ
      = U * (diagonal (fun i => Real.sqrt |lam i|) * diagonal (fun i => if 0 ≤ lam i then (1:ℝ) else -1) *
      diagonal (fun i => Real.sqrt |lam i|)) * Uᵀ := by rw [hd]
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ## The field theorem -/

/-- **The primitive stationary substrate is flat.** Hypotheses: a `C²` field of
nondegenerate symmetric comparisons; at each point an orthonormal frame (Sylvester) and
a lowered curvature that distinguishes no direction; data that distinguish no position
and record no length; the scalar character of the scalar curvature (standard). -/
theorem stationary_flat_field (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ a b, ContDiff ℝ 2 (fun y => G y a b)) (hsym : ∀ y, (G y)ᵀ = G y)
    (hdet : ∀ y, (G y).det ≠ 0)
    (hframe : ∀ x, ∃ (P : Matrix ι ι ℝ) (ε : ι → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      G x = Pᵀ * diagonal ε * P)
    (hisotropic : ∀ x, Isotropic (G x) (fun a b c d => ∑ α, G x a α * riemann G x α b c d))
    (Rel : ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → (ι → ℝ)) → Prop)
    (hiso : ∀ G₁ G₂ φ, Rel G₁ G₂ φ → ∀ x, scalar G₂ (φ x) = scalar G₁ x)
    (hunmarked : ∀ x y, ∃ φ, Rel G G φ ∧ φ x = y)
    (hfree : ∀ c : ℝ, 0 < c → ∃ φ, Rel G (fun y => c • G y) φ)
    (hn : 2 ≤ Fintype.card ι) (x : ι → ℝ) : riemann G x = 0 := by
  apply stationary_flat_unmarked G hdet hsym Rel hiso hunmarked hfree _ hn x
  intro y
  obtain ⟨P, ε, hε, hGP⟩ := hframe y
  have hPdet : P.det ≠ 0 := by
    intro h
    apply hdet y
    rw [hGP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h]; ring
  set Rl : ι → ι → ι → ι → ℝ := fun a b c d => ∑ α, G y a α * riemann G y α b c d
  have hI : Isotropic (Pᵀ * diagonal ε * P) Rl := by rw [← hGP]; exact hisotropic y
  obtain ⟨K, hK⟩ := isotropic_const_curv_general ε hε P hPdet Rl
    (pairAntisymm_lowered G hG hsym hdet y) hI
  rw [← hGP] at hK
  refine ⟨K, ?_⟩
  have hcc := constCurv_of_lowered (G y) (hdet y) K Rl hK
  have hraise : (fun ρ σ μ ν => ∑ α, (G y)⁻¹ ρ α * Rl α σ μ ν) = riemann G y := by
    have hinv : (G y)⁻¹ * G y = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (hdet y))
    funext ρ σ μ ν
    simp only [Rl, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ β, ∑ α, (G y)⁻¹ ρ α * (G y α β * riemann G y β σ μ ν) =
        ((G y)⁻¹ * G y) ρ β * riemann G y β σ μ ν := by
      intro β; rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro α _; ring
    simp only [this, hinv, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [hraise] at hcc
  exact hcc

/-- **The primitive stationary substrate is flat, with the frame derived.** -/
theorem stationary_flat_field' (G : (ι → ℝ) → Matrix ι ι ℝ)
    (hG : ∀ a b, ContDiff ℝ 2 (fun y => G y a b)) (hsym : ∀ y, (G y)ᵀ = G y)
    (hdet : ∀ y, (G y).det ≠ 0)
    (hisotropic : ∀ x, Isotropic (G x) (fun a b c d => ∑ α, G x a α * riemann G x α b c d))
    (Rel : ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → (ι → ℝ)) → Prop)
    (hiso : ∀ G₁ G₂ φ, Rel G₁ G₂ φ → ∀ x, scalar G₂ (φ x) = scalar G₁ x)
    (hunmarked : ∀ x y, ∃ φ, Rel G G φ ∧ φ x = y)
    (hfree : ∀ c : ℝ, 0 < c → ∃ φ, Rel G (fun y => c • G y) φ)
    (hn : 2 ≤ Fintype.card ι) (x : ι → ℝ) : riemann G x = 0 :=
  stationary_flat_field G hG hsym hdet (fun y => sylvester_frame (G y) (hsym y)) hisotropic
    Rel hiso hunmarked hfree hn x

end QEG.Connection
