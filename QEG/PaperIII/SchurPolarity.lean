module

public import QEG.PaperIII.Polarity

/-!
# Paper III, Lemma 8.13: polarity of the static Schur responses

* `push_through`: `Dᵀ(I + αDDᵀ)⁻¹D = DᵀD(I + αDᵀD)⁻¹` for `α ≥ 0` (the direct incidence response, whose source
  enters through the incidence map `D` itself).
* `root_coupling`: for a symmetric `S` with `SᵀS = A` commuting with `A` (the positive square root, `V_dir = A^{1/2}`),
  `Sᵀ(I + αA)⁻¹S = A(I + αA)⁻¹`, the same value.
* `modulus_schur`: eliminating the fast block of `[[K_R, √α Vᵀ], [√α V, I + αA]]` gives `K_R − αVᵀ(I + αA)⁻¹V`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

theorem one_add_pd {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α) (M : Matrix n n ℝ)
    (hM : M.PosSemidef) : IsUnit (1 + α • M).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (PosDef.one.add_posSemidef (hM.smul hα)).isUnit

theorem push_through {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α)
    (D : Matrix m n ℝ) :
    Dᵀ * (1 + α • (D * Dᵀ))⁻¹ * D = Dᵀ * D * (1 + α • (Dᵀ * D))⁻¹ := by
  have h1 := one_add_pd hα (D * Dᵀ) (by simpa using posSemidef_self_mul_conjTranspose D)
  have h2 := one_add_pd hα (Dᵀ * D) (by simpa using posSemidef_conjTranspose_mul_self D)
  have hc : (1 + α • (D * Dᵀ)) * D = D * (1 + α • (Dᵀ * D)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have hc' : (1 + α • (D * Dᵀ))⁻¹ * D = D * (1 + α • (Dᵀ * D))⁻¹ := by
    calc (1 + α • (D * Dᵀ))⁻¹ * D
        = (1 + α • (D * Dᵀ))⁻¹ * (D * (1 + α • (Dᵀ * D))) * (1 + α • (Dᵀ * D))⁻¹ := by
          rw [Matrix.mul_assoc _ (D * _), Matrix.mul_assoc D, Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]
      _ = (1 + α • (D * Dᵀ))⁻¹ * ((1 + α • (D * Dᵀ)) * D) * (1 + α • (Dᵀ * D))⁻¹ := by rw [hc]
      _ = D * (1 + α • (Dᵀ * D))⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, hc', ← Matrix.mul_assoc]

theorem root_coupling {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α) (A S : Matrix n n ℝ)
    (hA : A.PosSemidef) (hS : Sᵀ = S) (hSS : Sᵀ * S = A) (hcomm : S * A = A * S) :
    Sᵀ * (1 + α • A)⁻¹ * S = A * (1 + α • A)⁻¹ := by
  have hu := one_add_pd hα A hA
  have hc1 : S * (1 + α • A) = (1 + α • A) * S := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
  have hc2 : (1 + α • A)⁻¹ * S = S * (1 + α • A)⁻¹ := by
    calc (1 + α • A)⁻¹ * S = (1 + α • A)⁻¹ * (S * (1 + α • A)) * (1 + α • A)⁻¹ := by
          rw [Matrix.mul_assoc _ (S * _), Matrix.mul_assoc S, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = (1 + α • A)⁻¹ * ((1 + α • A) * S) * (1 + α • A)⁻¹ := by rw [hc1]
      _ = S * (1 + α • A)⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [Matrix.mul_assoc, hc2, ← Matrix.mul_assoc, hSS]

theorem modulus_schur {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (α : ℝ) (hα : 0 ≤ α)
    (KR : Matrix m m ℝ) (V : Matrix n m ℝ) (A : Matrix n n ℝ) :
    KR - (Real.sqrt α • Vᵀ) * (1 + α • A)⁻¹ * (Real.sqrt α • V) = KR - α • (Vᵀ * (1 + α • A)⁻¹ * V) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hα]

/-- **Schur restriction of downstream cochains** (Supp. Lemma S9.6, Theorem 8.19): pulling the reduced phase Hessian
`K_aa − K_aq K_qq⁻¹ K_qa` back by a cochain determination `J` keeps every raw cochain–complement coupling `K_qa J` in the
single Schur term; the eliminated variable `q` is not in the domain of the pullback. -/
theorem schur_pullback {a q x : Type*} [Fintype a] [Fintype q] [Fintype x] [DecidableEq q]
    (Kaa : Matrix a a ℝ) (Kqa : Matrix q a ℝ) (Kqq : Matrix q q ℝ) (J : Matrix a x ℝ) :
    Jᵀ * (Kaa - Kqaᵀ * Kqq⁻¹ * Kqa) * J = Jᵀ * Kaa * J - (Kqa * J)ᵀ * Kqq⁻¹ * (Kqa * J) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, transpose_mul, Matrix.mul_assoc]

/-- **The direct response** (Lemma 8.13, Equation `F_dir`): with the Hessian `½x² + ½⟨y,(I+αA)y⟩` (no retained–fast
cross term) and the source `J` on `x` and `J √α s` on the fast block, the dual energy is `½J²(1 + α⟨s,(I+αA)⁻¹s⟩)`;
the fast block is a parallel channel. -/
theorem direct_response {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α) (A : Matrix n n ℝ)
    (hA : A.PosSemidef) (s : n → ℝ) (J : ℝ) :
    IsGreatest (Set.range fun p : ℝ × (n → ℝ) =>
        J * p.1 + (J * Real.sqrt α) • s ⬝ᵥ p.2 - 1 / 2 * (p.1 * p.1 + p.2 ⬝ᵥ ((1 + α • A) *ᵥ p.2)))
      (1 / 2 * J ^ 2 * (1 + α * (s ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ s)))) := by
  have hM : (1 + α • A).PosDef := PosDef.one.add_posSemidef (hA.smul hα)
  obtain ⟨⟨y0, hy0⟩, hub⟩ := legendre_dual (1 + α • A) hM ((J * Real.sqrt α) • s)
  have hval : 1 / 2 * ((J * Real.sqrt α) • s ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ (J * Real.sqrt α) • s)) =
      1 / 2 * J ^ 2 * (α * (s ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ s))) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (1 / 2 * J ^ 2 * (s ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ s))) * Real.mul_self_sqrt hα
  refine ⟨⟨(J, y0), ?_⟩, ?_⟩
  · simp only at hy0 ⊢
    rw [show 1 / 2 * J ^ 2 * (1 + α * (s ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ s))) =
        1 / 2 * J ^ 2 + 1 / 2 * J ^ 2 * (α * (s ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ s))) by ring, ← hval, ← hy0]
    ring
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    have h1 := hub ⟨y, rfl⟩
    simp only at h1 ⊢
    rw [hval] at h1
    nlinarith [sq_nonneg (x - J)]

/-- **The modulus response** (Lemma 8.13, Equation `F_mod`): with the Hessian
`½(x² + 2√α x ⟨v,y⟩ + ⟨y,(I+αA)y⟩)` (retained–fast cross term) and the source `J` on the retained coordinate only,
the dual energy is `½J²/(1 − α⟨v,(I+αA)⁻¹v⟩)`, the inverse of the softened retained kernel; `c > 0` is the positivity
of the block operator. -/
theorem modulus_response {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α) (A : Matrix n n ℝ)
    (hA : A.PosSemidef) (v : n → ℝ) (J : ℝ) (hc : 0 < 1 - α * (v ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ v))) :
    IsGreatest (Set.range fun p : ℝ × (n → ℝ) =>
        J * p.1 - 1 / 2 * (p.1 * p.1 + 2 * Real.sqrt α * p.1 * (v ⬝ᵥ p.2) + p.2 ⬝ᵥ ((1 + α • A) *ᵥ p.2)))
      (1 / 2 * J ^ 2 / (1 - α * (v ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ v)))) := by
  have hM : (1 + α • A).PosDef := PosDef.one.add_posSemidef (hA.smul hα)
  set w := v ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ v)
  set c := 1 - α * w
  have hsq := Real.mul_self_sqrt hα
  have inner : ∀ x : ℝ, IsGreatest (Set.range fun y : n → ℝ =>
      (-(Real.sqrt α * x)) • v ⬝ᵥ y - 1 / 2 * (y ⬝ᵥ ((1 + α • A) *ᵥ y))) (1 / 2 * (α * x ^ 2 * w)) := fun x => by
    have h := legendre_dual (1 + α • A) hM ((-(Real.sqrt α * x)) • v)
    have e : 1 / 2 * ((-(Real.sqrt α * x)) • v ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ (-(Real.sqrt α * x)) • v)) =
        1 / 2 * (α * x ^ 2 * w) := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      simp only [w]; linear_combination (1 / 2 * x ^ 2 * (v ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ v))) * hsq
    rwa [e] at h
  have form : ∀ x y, J * x - 1 / 2 * (x * x + 2 * Real.sqrt α * x * (v ⬝ᵥ y) + y ⬝ᵥ ((1 + α • A) *ᵥ y)) =
      J * x - 1 / 2 * (x * x) + ((-(Real.sqrt α * x)) • v ⬝ᵥ y - 1 / 2 * (y ⬝ᵥ ((1 + α • A) *ᵥ y))) := by
    intro x y; rw [smul_dotProduct, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨y0, hy0⟩, -⟩ := inner (J / c)
    refine ⟨(J / c, y0), ?_⟩
    simp only at hy0 ⊢
    rw [form, hy0]
    field_simp
    ring
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    have h1 := (inner x).2 ⟨y, rfl⟩
    simp only at h1 ⊢
    rw [form]
    have key : J * x - 1 / 2 * (x * x) + 1 / 2 * (α * x ^ 2 * w) ≤ 1 / 2 * J ^ 2 / c := by
      rw [le_div_iff₀ hc]
      nlinarith [sq_nonneg (c * x - J)]
    linarith

/-- **`F_dir = 1 + α τ[A(I+αA)⁻¹]`**: with the direct coupling `s = A^{1/2} τ` (`root_coupling`), the fast term of
`direct_response` is `τ[A(I+αA)⁻¹]`. -/
theorem direct_root_term {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α) (A S : Matrix n n ℝ)
    (hA : A.PosSemidef) (hS : Sᵀ = S) (hSS : Sᵀ * S = A) (hcomm : S * A = A * S) (τ : n → ℝ) :
    (S *ᵥ τ) ⬝ᵥ ((1 + α • A)⁻¹ *ᵥ (S *ᵥ τ)) = τ ⬝ᵥ ((A * (1 + α • A)⁻¹) *ᵥ τ) := by
  rw [← root_coupling hα A S hA hS hSS hcomm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec τ Sᵀ,
    vecMul_transpose]

end QEG.PaperIII
