module

public import Mathlib

/-!
# Paper IV: algebraic quadratic terms on the literal carrier are volumetric

Corollary `cor:volumetric`. An `O(3)`-invariant quadratic form `Q(E) = B(E, E)` on symmetric
strains whose Hessian vanishes on a transverse–traceless plane is a multiple of the squared trace,
`Q = q_V I₁²` (`invariant_quadratic_volumetric`). The proof diagonalizes `E` orthogonally (Mathlib's
spectral theorem), uses the two transposition matrices `P01`, `P12` to make the diagonal form
symmetric, and evaluates it on the TT strain `diag(1, -1, 0)`.
-/

@[expose] public section

namespace QEG.PaperIV.Volumetric

open Matrix

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The quadratic form on diagonal strains. -/
def fd (B : LinearMap.BilinForm ℝ M3) (a b c : ℝ) : ℝ :=
  B (diagonal ![a, b, c]) (diagonal ![a, b, c])

def P01 : M3 := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
def P12 : M3 := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

theorem P01_mem : P01 ∈ unitaryGroup (Fin 3) ℝ := by
  rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
    simp [P01]
theorem P12_mem : P12 ∈ unitaryGroup (Fin 3) ℝ := by
  rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
    simp [P12]

theorem conj01 (a b c : ℝ) : P01 * diagonal ![a, b, c] * star P01 = diagonal ![b, a, c] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
    simp [P01]
theorem conj12 (a b c : ℝ) : P12 * diagonal ![a, b, c] * star P12 = diagonal ![a, c, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
    simp [P12]

/-- The diagonal unit strains. -/
def ee (i : Fin 3) : M3 := diagonal (Pi.single i 1)

/-- Bilinear expansion on diagonal strains. -/
theorem fd_expand (B : LinearMap.BilinForm ℝ M3) (hB : ∀ E F, B E F = B F E) (a b c : ℝ) :
    let e := ee
    fd B a b c = a ^ 2 * B (e 0) (e 0) + b ^ 2 * B (e 1) (e 1) + c ^ 2 * B (e 2) (e 2)
      + 2 * a * b * B (e 0) (e 1) + 2 * b * c * B (e 1) (e 2) + 2 * a * c * B (e 0) (e 2) := by
  intro e
  have hd : diagonal ![a, b, c] = a • e 0 + b • e 1 + c • e 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, ee, diagonal, Pi.single_apply]
  unfold fd
  rw [hd]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hB (e 1) (e 0), hB (e 2) (e 1), hB (e 2) (e 0)]
  ring

/-- **Algebraic quadratic terms are volumetric** (Cor. `cor:volumetric`): an `O(3)`-invariant
quadratic form `Q(E) = B(E, E)` on symmetric strains that vanishes on a transverse–traceless
strain (`diag(1, -1, 0)`, TT with respect to `e₃`) is a multiple of the squared trace:
`Q(E) = q_V I₁²`. -/
theorem invariant_quadratic_volumetric (B : LinearMap.BilinForm ℝ M3)
    (hB : ∀ E F, B E F = B F E)
    (hinv : ∀ U ∈ unitaryGroup (Fin 3) ℝ, ∀ E : M3, Eᵀ = E →
      B (U * E * star U) (U * E * star U) = B E E)
    (hTT : fd B 1 (-1) 0 = 0) :
    ∃ q : ℝ, ∀ E : M3, E.IsHermitian → B E E = q * E.trace ^ 2 := by
  have hx : ∀ a b c, fd B a b c = a ^ 2 * B (ee 0) (ee 0) + b ^ 2 * B (ee 1) (ee 1)
      + c ^ 2 * B (ee 2) (ee 2) + 2 * a * b * B (ee 0) (ee 1) + 2 * b * c * B (ee 1) (ee 2)
      + 2 * a * c * B (ee 0) (ee 2) := fun a b c => fd_expand B hB a b c
  -- permutation symmetry of the diagonal form
  have s01 : ∀ a b c, fd B a b c = fd B b a c := fun a b c => by
    unfold fd; rw [← conj01, hinv _ P01_mem _ (diagonal_transpose _)]
  have s12 : ∀ a b c, fd B a b c = fd B a c b := fun a b c => by
    unfold fd; rw [← conj12, hinv _ P12_mem _ (diagonal_transpose _)]
  have h1 := s01 1 0 0; have h2 := s12 0 1 0
  have h3 := s01 0 1 1; have h4 := s12 1 1 0
  rw [hx, hx] at h1 h2 h3 h4
  rw [hx] at hTT
  norm_num at h1 h2 h3 h4 hTT
  refine ⟨B (ee 0) (ee 0), fun E hE => ?_⟩
  have hsp := hE.spectral_theorem
  set ev := hE.eigenvalues
  set U := hE.eigenvectorUnitary
  have hEq : E = (U : M3) * diagonal (RCLike.ofReal ∘ ev) * star (U : M3) := by
    rw [Unitary.conjStarAlgAut_apply] at hsp; exact hsp
  have hD : diagonal (RCLike.ofReal ∘ ev : Fin 3 → ℝ) = diagonal ![ev 0, ev 1, ev 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal]
  have htr : E.trace = ev 0 + ev 1 + ev 2 := by
    rw [hEq, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, hD]
    simp [Matrix.trace, Fin.sum_univ_three]
  have hBE : B E E = fd B (ev 0) (ev 1) (ev 2) := by
    rw [hEq, hinv _ U.2 _ (diagonal_transpose _), hD]; rfl
  rw [hBE, hx, htr]
  have e1 : B (ee 1) (ee 1) = B (ee 0) (ee 0) := by linarith
  have e2 : B (ee 2) (ee 2) = B (ee 0) (ee 0) := by linarith
  have e3 : B (ee 0) (ee 1) = B (ee 0) (ee 0) := by linarith
  have e4 : B (ee 1) (ee 2) = B (ee 0) (ee 0) := by linarith
  have e5 : B (ee 0) (ee 2) = B (ee 0) (ee 0) := by linarith
  rw [e1, e2, e3, e4, e5]; ring


/-- Invariance under rotations gives invariance under the full orthogonal group: `-1` acts
trivially on strains, and `-U ∈ SO(3)` when `det U = -1`. -/
theorem orthogonal_of_special (B : LinearMap.BilinForm ℝ M3)
    (hinv : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ E : M3, Eᵀ = E →
      B (R * E * Rᵀ) (R * E * Rᵀ) = B E E) :
    ∀ U ∈ unitaryGroup (Fin 3) ℝ, ∀ E : M3, Eᵀ = E →
      B (U * E * star U) (U * E * star U) = B E E := by
  intro U hU E hE
  have hst : star U = Uᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hO : U ∈ orthogonalGroup (Fin 3) ℝ := hU
  have hdet : U.det = 1 ∨ U.det = -1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp hO)
    rw [det_mul, det_transpose, det_one] at h
    rcases mul_self_eq_one_iff.mp h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  rw [hst]
  rcases hdet with h1 | h1
  · exact hinv U (mem_specialOrthogonalGroup_iff.mpr ⟨hO, h1⟩) E hE
  · have hm : -U ∈ specialOrthogonalGroup (Fin 3) ℝ := by
      refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_, ?_⟩
      · have := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hO
        simpa [transpose_neg] using this
      · rw [det_neg]; simp [h1]; norm_num
    have := hinv (-U) hm E hE
    simpa [transpose_neg] using this

/-- **Volumetric form under rotations**: an `SO(3)`-invariant quadratic form on strains vanishing
on the TT strain `diag(1, -1, 0)` is `q_V I₁²`. -/
theorem so3_invariant_volumetric (B : LinearMap.BilinForm ℝ M3) (hB : ∀ E F, B E F = B F E)
    (hinv : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ E : M3, Eᵀ = E →
      B (R * E * Rᵀ) (R * E * Rᵀ) = B E E)
    (hTT : fd B 1 (-1) 0 = 0) :
    ∃ q : ℝ, ∀ E : M3, E.IsHermitian → B E E = q * E.trace ^ 2 :=
  invariant_quadratic_volumetric B hB (orthogonal_of_special B hinv) hTT

end QEG.PaperIV.Volumetric
