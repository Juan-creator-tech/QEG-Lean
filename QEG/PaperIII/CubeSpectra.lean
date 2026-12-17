module

public import Mathlib

/-!
# Paper III, Prop. 8.18: the oriented cube complex and its spectra

The primitive cube `{0,1}³` with vertices `c = c₀ + 2c₁ + 4c₂`, edges `(c, i)` with
`cᵢ = 0` (ordered by direction) and faces `(c, i, j)` with `cᵢ = c_j = 0`, `i < j`, oriented by
`∂(c,i,j) = (c,i) + (c+eᵢ, j) - (c+e_j, i) - (c, j)`.

* `cochain_complex`: `d₁ d₀ = 0`.
* `vertex_spectrum`: the eight Walsh vectors are pairwise orthogonal eigenvectors of `d₀ᵀd₀`
  with eigenvalues `2|σ|`, i.e. `spec(d₀ᵀd₀) = {0,2,2,2,4,4,4,6}`; the kernel is the constant
  line, so `rank d₀ = 7`.
* `face_spectrum`: six pairwise orthogonal eigenvectors of `d₁d₁ᵀ` with eigenvalues
  `0,4,4,4,6,6`; the kernel is the oriented boundary of the cube, so `rank d₁ = 5`.
* `coexact_spectrum`: their images under `d₁ᵀ` are pairwise orthogonal coexact eigenvectors of
  `d₁ᵀd₁` with eigenvalues `4,4,4,6,6` (the zero mode maps to `0`), so
  `spec'(d₁ᵀd₁) = {4,4,4,6,6}` and `A_E = ½ d₁ᵀd₁` on the coexact space has spectrum
  `{2,2,2,3,3}`, normalized trace `12/5`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII.Cube

/-- Vertex-to-edge incidence. -/
def d0 : Matrix (Fin 12) (Fin 8) ℤ :=
  !![-1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 1;
    -1, 0, 1, 0, 0, 0, 0, 0;
    0, -1, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 1, 0;
    0, 0, 0, 0, 0, -1, 0, 1;
    -1, 0, 0, 0, 1, 0, 0, 0;
    0, -1, 0, 0, 0, 1, 0, 0;
    0, 0, -1, 0, 0, 0, 1, 0;
    0, 0, 0, -1, 0, 0, 0, 1]

/-- Edge-to-face incidence. -/
def d1 : Matrix (Fin 6) (Fin 12) ℤ :=
  !![1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0;
    1, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0;
    0, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 1;
    0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1]

theorem cochain_complex : d1 * d0 = 0 := by decide

/-- Walsh vectors in the vertex order. -/
def walshVec : Fin 8 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, 1, -1, 1, -1],
    ![1, 1, -1, -1, 1, 1, -1, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1],
    ![1, 1, 1, 1, -1, -1, -1, -1],
    ![1, -1, 1, -1, -1, 1, -1, 1],
    ![1, 1, -1, -1, -1, -1, 1, 1],
    ![1, -1, -1, 1, -1, 1, 1, -1]]

/-- Their eigenvalues `2|σ|`. -/
def walshEig : Fin 8 → ℤ := ![0, 2, 2, 4, 2, 4, 4, 6]

theorem vertex_spectrum :
    (∀ k, (d0ᵀ * d0) *ᵥ walshVec k = walshEig k • walshVec k) ∧
    (∀ k l, k ≠ l → walshVec k ⬝ᵥ walshVec l = 0) ∧
    (∀ k, walshVec k ≠ 0) := by
  decide

/-- Face eigenvectors. -/
def faceVec : Fin 6 → Fin 6 → ℤ :=
  ![![-1, 1, 1, -1, -1, 1], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1],
    ![-1, 1, -1, 1, 0, 0], ![1, -1, -1, 1, -2, 2]]

/-- Their eigenvalues. -/
def faceEig : Fin 6 → ℤ := ![0, 4, 4, 4, 6, 6]

theorem face_spectrum :
    (∀ k, (d1 * d1ᵀ) *ᵥ faceVec k = faceEig k • faceVec k) ∧
    (∀ k l, k ≠ l → faceVec k ⬝ᵥ faceVec l = 0) ∧
    (∀ k, faceVec k ≠ 0) := by
  decide

theorem coexact_spectrum :
    (∀ k, (d1ᵀ * d1) *ᵥ (d1ᵀ *ᵥ faceVec k) = faceEig k • (d1ᵀ *ᵥ faceVec k)) ∧
    (∀ k l, k ≠ l → (d1ᵀ *ᵥ faceVec k) ⬝ᵥ (d1ᵀ *ᵥ faceVec l) = 0) ∧
    d1ᵀ *ᵥ faceVec 0 = 0 ∧ (∀ k, k ≠ 0 → d1ᵀ *ᵥ faceVec k ≠ 0) := by
  decide

/-- The coexact electric generator `A_E = ½ d₁ᵀd₁` has spectrum `{2,2,2,3,3}` and normalized
trace `12/5`. -/
theorem electric_generator :
    (List.map (fun k : Fin 6 => (faceEig k : ℚ) / 2) [1, 2, 3, 4, 5]) = [2, 2, 2, 3, 3] ∧
    ((2 + 2 + 2 + 3 + 3 : ℚ) / 5) = 12 / 5 := by
  norm_num [faceEig]

/-! ## Ranks over `ℚ` -/

/-- Pairwise orthogonal nonzero vectors in the range bound the rank from below. -/
theorem rank_ge_of_orthogonal {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) {k : ℕ} (w : Fin k → n → ℤ) (hne : ∀ i, A *ᵥ w i ≠ 0)
    (horth : ∀ i j, i ≠ j → (A *ᵥ w i) ⬝ᵥ (A *ᵥ w j) = 0) :
    k ≤ (A.map (Int.cast : ℤ → ℚ)).rank := by
  classical
  set f := Int.castRingHom ℚ
  set u : Fin k → m → ℚ := fun i => f ∘ (A *ᵥ w i)
  have hrange : ∀ i, u i = (A.map f) *ᵥ (f ∘ w i) := by
    intro i; funext j; exact RingHom.map_mulVec f A (w i) j
  have hdot : ∀ i j, u i ⬝ᵥ u j = f ((A *ᵥ w i) ⬝ᵥ (A *ᵥ w j)) := by
    intro i j; exact (RingHom.map_dotProduct f _ _).symm
  have hself : ∀ i, u i ⬝ᵥ u i ≠ 0 := by
    intro i h
    apply hne i
    have h' := dotProduct_self_eq_zero.mp h
    funext j
    have := congrFun h' j
    simpa [u, f] using this
  have li : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun v => v ⬝ᵥ u j) hc
    simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [hdot, horth i j hij, map_zero, mul_zero])
      (by simp)] at h
    exact (mul_eq_zero.mp h).resolve_right (hself j)
  have hspan : Submodule.span ℚ (Set.range u) ≤ LinearMap.range (A.map f).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨f ∘ w i, (hrange i).symm⟩
  have h1 := finrank_span_eq_card li
  rw [Fintype.card_fin] at h1
  rw [← h1, ← finrank_range_mulVecLin]
  exact Submodule.finrank_mono hspan

/-- A nonzero kernel vector bounds the rank from above. -/
theorem rank_lt_of_kernel {m n : Type*} [Fintype n]
    (A : Matrix m n ℤ) (x : n → ℤ) (hx : x ≠ 0) (hAx : A *ᵥ x = 0) :
    (A.map (Int.cast : ℤ → ℚ)).rank + 1 ≤ Fintype.card n := by
  classical
  set f := Int.castRingHom ℚ
  have hrn := LinearMap.finrank_range_add_finrank_ker (A.map f).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hker : f ∘ x ∈ LinearMap.ker (A.map f).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    funext j
    rw [← RingHom.map_mulVec, hAx]; simp
  have hne : f ∘ x ≠ 0 := by
    intro h; apply hx; funext j; have := congrFun h j; simpa [f] using this
  have hpos : 1 ≤ Module.finrank ℚ (LinearMap.ker (A.map f).mulVecLin) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    exact hne (by rw [h0] at hker; exact (Submodule.mem_bot ℚ).mp hker)
  change (A.map f).rank + 1 ≤ Fintype.card n
  rw [← finrank_range_mulVecLin]
  omega

theorem rank_d0 : (d0.map (Int.cast : ℤ → ℚ)).rank = 7 := by
  have hv := vertex_spectrum
  have hge : 7 ≤ (d0.map (Int.cast : ℤ → ℚ)).rank := by
    apply rank_ge_of_orthogonal d0 (fun i : Fin 7 => walshVec i.succ) <;> decide
  have hle := rank_lt_of_kernel d0 (walshVec 0) (by decide) (by decide)
  rw [Fintype.card_fin] at hle
  omega

theorem rank_d1 : (d1.map (Int.cast : ℤ → ℚ)).rank = 5 := by
  have hge : 5 ≤ (d1.map (Int.cast : ℤ → ℚ)).rank := by
    apply rank_ge_of_orthogonal d1 (fun i : Fin 5 => d1ᵀ *ᵥ faceVec i.succ) <;> decide
  have hle := rank_lt_of_kernel d1ᵀ (faceVec 0) (by decide) (by decide)
  rw [Fintype.card_fin, transpose_map, rank_transpose] at hle
  omega

end QEG.PaperIII.Cube
