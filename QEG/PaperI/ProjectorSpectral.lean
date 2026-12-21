module

public import QEG.PaperI.CensusSpaces

/-!
# Supplement S18: projector provenance, spectral form

A matrix commuting with every orthogonal automorphism of a symmetric datum `H` is a polynomial in
`H` (`natural_is_spectral`: diagonalize `H`, the axis reflections force a diagonal form and the
transpositions inside an eigenspace force equal entries, then Lagrange interpolation). A projector
natural under the automorphisms of recorded data is thus a spectral projector of constructed data.
-/

@[expose] public section
open Matrix Polynomial Unitary

namespace QEG.PaperI.Provenance

variable {k : ℕ}

theorem swap_conj (i j : Fin k) (M : Matrix (Fin k) (Fin k) ℝ) :
    SVT.swapM i j * M * (SVT.swapM i j)ᵀ = M.submatrix (Equiv.swap i j) (Equiv.swap i j) := by
  rw [SVT.swapM, Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp [Equiv.Perm.inv_def]

theorem commute_of_conj {Q M : Matrix (Fin k) (Fin k) ℝ} (hQ : Q * Qᵀ = 1) (h : Q * M * Qᵀ = M) :
    Commute Q M := by
  have hQ' : Qᵀ * Q = 1 := Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _) |>.1 hQ
  show Q * M = M * Q
  calc Q * M = Q * M * (Qᵀ * Q) := by rw [hQ', Matrix.mul_one]
    _ = M * Q := by rw [← Matrix.mul_assoc, h]

theorem conj_of_commute {Q M : Matrix (Fin k) (Fin k) ℝ} (hQ : Q * Qᵀ = 1) (h : Commute Q M) :
    Q * M * Qᵀ = M := by
  rw [h.eq, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- A matrix commuting with every orthogonal matrix that commutes with a diagonal `D` is diagonal,
with equal entries on equal eigenvalues. -/
theorem commutant_diag (lam : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    (hc : ∀ Q : Matrix (Fin k) (Fin k) ℝ, Q * Qᵀ = 1 → Commute Q (diagonal lam) → Commute Q P) :
    (∀ i j, i ≠ j → P i j = 0) ∧ ∀ i j, lam i = lam j → P i i = P j j := by
  constructor
  · intro i j hij
    have hcd : Commute (SVT.refl i) (diagonal lam) := by
      show _ * _ = _ * _
      simp only [SVT.refl, diagonal_mul_diagonal, mul_comm]
    have h := conj_of_commute (SVT.refl_orth i) (hc _ (SVT.refl_orth i) hcd)
    have := congrFun (congrFun h i) j
    simp only [SVT.refl, diagonal_transpose, diagonal_mul, mul_diagonal] at this
    simp [Ne.symm hij] at this
    linarith
  · intro i j hl
    have hcd : Commute (SVT.swapM i j) (diagonal lam) := by
      refine commute_of_conj (SVT.swap_orth i j) ?_
      rw [swap_conj, submatrix_diagonal_equiv]
      congr 1; funext a
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2 <;> simp_all
    have h := conj_of_commute (SVT.swap_orth i j) (hc _ (SVT.swap_orth i j) hcd)
    rw [swap_conj] at h
    have := congrFun (congrFun h i) i
    simpa [Equiv.swap_apply_left] using this.symm

/-- **Cor. «Projector provenance» (S18), spectral form.** A matrix commuting with every orthogonal
automorphism of a symmetric datum `H` is a polynomial in `H`: it is a function of the spectral
projectors of the constructed datum. An admissible projector (natural under the automorphisms of
the recorded data) is therefore a spectral projector of constructed carrier data. -/
theorem natural_is_spectral (H P : Matrix (Fin k) (Fin k) ℝ) (hH : H.IsHermitian)
    (hc : ∀ Q : Matrix (Fin k) (Fin k) ℝ, Q * Qᵀ = 1 → Commute Q H → Commute Q P) :
    ∃ p : ℝ[X], P = aeval H p := by
  classical
  set u := hH.eigenvectorUnitary
  set lam := hH.eigenvalues
  have hspec : H = conjStarAlgAut ℝ _ u (diagonal (RCLike.ofReal ∘ lam)) := hH.spectral_theorem
  have hD : (diagonal (RCLike.ofReal ∘ lam) : Matrix (Fin k) (Fin k) ℝ) = diagonal lam := by
    congr 1
  rw [hD] at hspec
  have hut : (star (u : Matrix (Fin k) (Fin k) ℝ)) = (u : Matrix (Fin k) (Fin k) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have huu : (u : Matrix (Fin k) (Fin k) ℝ) * (u : Matrix (Fin k) (Fin k) ℝ)ᵀ = 1 := by
    rw [← hut]; exact Unitary.mul_star_self_of_mem u.2
  have huu' : (u : Matrix (Fin k) (Fin k) ℝ)ᵀ * (u : Matrix (Fin k) (Fin k) ℝ) = 1 := by
    rw [← hut]; exact Unitary.star_mul_self_of_mem u.2
  set P' := (u : Matrix (Fin k) (Fin k) ℝ)ᵀ * P * u
  have hc' : ∀ Q : Matrix (Fin k) (Fin k) ℝ, Q * Qᵀ = 1 → Commute Q (diagonal lam) → Commute Q P' := by
    intro Q hQ hQD
    set Q₁ := (u : Matrix (Fin k) (Fin k) ℝ) * Q * (u : Matrix (Fin k) (Fin k) ℝ)ᵀ
    have hQ₁ : Q₁ * Q₁ᵀ = 1 := by
      simp only [Q₁, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (u : Matrix (Fin k) (Fin k) ℝ) * Q * (↑u)ᵀ * (↑u * (Qᵀ * (↑u)ᵀ))
          = ↑u * Q * ((↑u)ᵀ * ↑u) * Qᵀ * (↑u)ᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [huu', Matrix.mul_one, Matrix.mul_assoc _ Q Qᵀ, hQ, Matrix.mul_one, huu]
    have hQ₁H : Commute Q₁ H := by
      rw [hspec, conjStarAlgAut_apply, hut]
      show Q₁ * _ = _ * Q₁
      simp only [Q₁]
      calc (u : Matrix (Fin k) (Fin k) ℝ) * Q * (↑u)ᵀ * (↑u * diagonal lam * (↑u)ᵀ)
          = ↑u * (Q * ((↑u)ᵀ * ↑u) * diagonal lam) * (↑u)ᵀ := by simp only [Matrix.mul_assoc]
        _ = ↑u * (diagonal lam * ((↑u)ᵀ * ↑u) * Q) * (↑u)ᵀ := by rw [huu', Matrix.mul_one,
            Matrix.mul_one, hQD.eq]
        _ = ↑u * diagonal lam * (↑u)ᵀ * (↑u * Q * (↑u)ᵀ) := by simp only [Matrix.mul_assoc]
    have h := (hc Q₁ hQ₁ hQ₁H).eq
    show Q * P' = P' * Q
    simp only [P', Q₁] at h ⊢
    calc Q * ((↑u)ᵀ * P * ↑u) = (↑u)ᵀ * (↑u * Q * (↑u)ᵀ * P) * ↑u := by
          simp only [← Matrix.mul_assoc, huu', Matrix.one_mul]
      _ = (↑u)ᵀ * (P * (↑u * Q * (↑u)ᵀ)) * ↑u := by rw [h]
      _ = (↑u)ᵀ * P * ↑u * Q := by simp only [Matrix.mul_assoc, huu', Matrix.mul_one]
  obtain ⟨hoff, hlev⟩ := commutant_diag lam P' hc'
  -- interpolate the diagonal
  set S : Finset ℝ := Finset.univ.image lam
  set g : ℝ → ℝ := fun x => if h : ∃ i, lam i = x then P' h.choose h.choose else 0
  have hg : ∀ i, g (lam i) = P' i i := by
    intro i
    have hex : ∃ j, lam j = lam i := ⟨i, rfl⟩
    simp only [g, dif_pos hex]
    exact hlev _ _ hex.choose_spec
  set p := Lagrange.interpolate S id g
  have hp : ∀ i, eval (lam i) p = P' i i := by
    intro i
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) (r := g)
      (Set.injOn_id _) (Finset.mem_image_of_mem lam (Finset.mem_univ i))
    rw [id, hg] at this; exact this
  refine ⟨p, ?_⟩
  have hdiag : aeval (diagonal lam) p = P' := by
    have e : aeval (diagonal lam) p = diagonal (fun i => eval (lam i) p) := by
      rw [show diagonal lam = Matrix.diagonalAlgHom ℝ lam from rfl, Polynomial.aeval_algHom_apply,
        Polynomial.aeval_pi_apply]
      rfl
    rw [e]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hp]
    · simp [hij, hoff i j hij]
  have hconj : aeval H p = (u : Matrix (Fin k) (Fin k) ℝ) * aeval (diagonal lam) p * (↑u)ᵀ := by
    rw [hspec]
    have := Polynomial.aeval_algEquiv
      (conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) u).toAlgEquiv (diagonal lam)
    have e2 := congrArg (fun F => F p) this
    simp only [AlgHom.comp_apply] at e2
    rw [show (conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) u) (diagonal lam) =
      (conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) u).toAlgEquiv (diagonal lam) from rfl, e2]
    simp [hut]
  rw [hconj, hdiag]
  simp only [P']
  simp only [← Matrix.mul_assoc, huu, Matrix.one_mul]
  simp only [Matrix.mul_assoc, huu, Matrix.mul_one]

end QEG.PaperI.Provenance
