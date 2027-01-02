module

public import Mathlib
public import QEG.PaperI.PoleContent

/-!
# Paper I, Definition «Pole content», general form

A completely reduced block `E = ⊕ᵢ Eᵢ`, `Eᵢ ≅ Vᵢ^{rᵢ}`, has on each isotypic component the real
matrix symbol `𝕂_E(z)|_{Eᵢ}` (a real matrix polynomial in `z = ω²`). Its pole content is

  `ν(E) = Σᵢ (dim_ℝ Vᵢ)⁻¹ Σ_{z_j} ord_{z_j} det_ℝ(𝕂_E(z)|_{Eᵢ})`.

* `poleContent`: the definition, with the inner sum the number of complex zeros of the determinant
  counted with multiplicity (`total_order`: it equals the degree);
* `smith_order`: at a zero `z_j`, a local Smith form `H = E·diag((z − z_j)^{κ_a})·F` with `E`, `F`
  invertible at `z_j` gives `ord_{z_j} det H = Σ_a κ_a` (derived);
* `form_change`: a change of invariant form (a constant invertible factor) does not change `ν`;
* `kron_component`: on `Eᵢ = Vᵢ ⊗ ℝ^{rᵢ}` with `𝕂 = I_{Vᵢ} ⊗ Hᵢ` the summand is `deg det Hᵢ`;
* `scalar_case`, `block_case`: the scalar symbol gives `deg Φ` (the grading `genGrading`), and `N`
  summands of one symbol give `N·deg Φ` (the grading `blockGrading`).
-/

@[expose] public section
namespace QEG.PaperI.PoleContentGeneral
open Polynomial Matrix

/-- An isotypic component: the real dimension `d` of its irreducible, the size `n` of its real
block, and the real matrix symbol `K(z)` on it, with nonzero determinant. -/
structure IsoComponent where
  d : ℕ
  hd : 0 < d
  n : ℕ
  K : Matrix (Fin n) (Fin n) ℝ[X]
  hK : K.det ≠ 0

/-- Sum of the orders of the complex zeros of the (analytically continued) determinant. -/
noncomputable def totalOrder (c : IsoComponent) : ℕ :=
  Multiset.card ((c.K.det).map (algebraMap ℝ ℂ)).roots

/-- **Pole content** of a completely reduced block given by its isotypic components. -/
noncomputable def poleContent {ι : Type*} (s : Finset ι) (c : ι → IsoComponent) : ℝ :=
  ∑ i ∈ s, (totalOrder (c i) : ℝ) / (c i).d

/-- The sum of the orders of the zeros of the determinant is its degree. -/
theorem total_order (c : IsoComponent) : totalOrder c = c.K.det.natDegree := by
  unfold totalOrder
  rw [← natDegree_map (algebraMap ℝ ℂ)]
  exact ((IsAlgClosed.splits _).natDegree_eq_card_roots).symm

/-- **Smith form count** (derived): if `H = E·D·F` with `D` diagonal of powers `(X − z)^{κ_a}` and
`det E`, `det F` nonzero at `z`, then `ord_z det H = Σ_a κ_a`. -/
theorem smith_order {n : ℕ} (H E F : Matrix (Fin n) (Fin n) ℂ[X]) (z : ℂ) (κ : Fin n → ℕ)
    (hH : H = E * diagonal (fun a => (X - C z) ^ κ a) * F)
    (hE : (E.det).eval z ≠ 0) (hF : (F.det).eval z ≠ 0) :
    rootMultiplicity z H.det = ∑ a, κ a := by
  have hE0 : E.det ≠ 0 := fun h => hE (by rw [h, eval_zero])
  have hF0 : F.det ≠ 0 := fun h => hF (by rw [h, eval_zero])
  have hD : (diagonal (fun a => (X - C z) ^ κ a)).det = (X - C z) ^ (∑ a, κ a) := by
    rw [det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hD0 : (X - C z) ^ (∑ a, κ a) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero z)
  rw [hH, det_mul, det_mul, hD]
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hE0 hD0) hF0),
    rootMultiplicity_mul (mul_ne_zero hE0 hD0), rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero (by simpa [IsRoot] using hE),
    rootMultiplicity_eq_zero (by simpa [IsRoot] using hF)]
  simp

/-- **Independence of the invariant form**: a constant invertible factor leaves the count. -/
theorem form_change (c : IsoComponent) (M : Matrix (Fin c.n) (Fin c.n) ℝ) (hM : M.det ≠ 0) :
    ((M.map C * c.K).det).natDegree = c.K.det.natDegree := by
  have h : (M.map C).det = C M.det := by rw [RingHom.map_det]; rfl
  rw [det_mul, h, natDegree_C_mul hM]

/-- **Isotypic summand**: for `𝕂|_{Eᵢ} = I_{Vᵢ} ⊗ Hᵢ` the summand of `ν` is `deg det Hᵢ`. -/
theorem kron_component {d r : ℕ} (hd : 0 < d) (H : Matrix (Fin r) (Fin r) ℝ[X]) :
    ((kroneckerMap (· * ·) (1 : Matrix (Fin d) (Fin d) ℝ[X]) H).det.natDegree : ℝ) / d =
      H.det.natDegree := by
  rw [det_kronecker, det_one, one_pow, one_mul, Fintype.card_fin, natDegree_pow]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast; field_simp

/-- **Scalar block**: one component with trivial irreducible and symbol `Φ` has `ν = deg Φ`. -/
theorem scalar_case (Φ : ℝ[X]) (hΦ : Φ ≠ 0) :
    poleContent {()} (fun _ => ⟨1, one_pos, 1, Matrix.of fun _ _ => Φ,
      by rw [det_unique]; exact hΦ⟩) = Φ.natDegree := by
  simp [poleContent, total_order, det_unique]

/-- **Repeated block**: `N` summands of one symbol `Φ` give `ν = N·deg Φ`, the grade of
`blockGrading`. -/
theorem block_case (N : ℕ) (Φ : ℝ[X]) (hΦ : Φ ≠ 0) :
    poleContent {()} (fun _ => ⟨1, one_pos, N, diagonal (fun _ => Φ),
      by rw [det_diagonal]; simpa using pow_ne_zero N hΦ⟩) = N * Φ.natDegree := by
  simp [poleContent, total_order, det_diagonal, natDegree_pow]

end QEG.PaperI.PoleContentGeneral
