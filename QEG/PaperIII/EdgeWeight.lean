module

public import QEG.PaperIII.WalshTensor

/-!
# Paper III, Supplementary Lemma S5.3 (unit edge weight) and Corollary S5.5 (gap without homogeneous shear mass)

* `edge_polarization`: a symmetric weight `𝖠` whose quadratic form equals the primitive comparison on every relative
  increment is the identity (polarization).
* `unit_rate`: a scale `𝖠 = λI` gives the relative mode the rate `√λ`; read against the unit carrier rate as one
  quantity (`factorWorld`, Paper I Cor. 3.6), `λ = 1`.
* `zero_character_massless`: the edge term vanishes on the zero character (`walsh_tensor` at `σ = 0`): no algebraic
  Hessian is added to the retained zero character.
* `gapped_complement`: on the complement, a lower bound `H ≥ E₀ + Δ` gives `H − z` positive definite for every
  `z < E₀ + Δ` (admissibility of the Feshbach triple).
* `quartic_hessian_zero`: a quartic `c Q(x)²` with `Q` quadratic has vanishing second derivative at the origin.
-/

@[expose] public section

open Matrix QEG.PaperI QEG.Unification.Chain QEG.Gravity.Alpha

namespace QEG.PaperIII

theorem edge_polarization {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : Aᵀ = A)
    (h : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v) : A = 1 := by
  have hsym : ∀ v w : n → ℝ, v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := fun v w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have hp : ∀ v w : n → ℝ, v ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := fun v w => by
    have h1 := h (v + w)
    simp only [mulVec_add, dotProduct_add, add_dotProduct, h v, h w, hsym w v, dotProduct_comm w v] at h1
    linarith
  ext i j
  have := hp (Pi.single i 1) (Pi.single j 1)
  simp only [single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one] at this
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem unit_rate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (lam : ℝ) (hlam : 0 ≤ lam)
    (hread : (factorWorld 𝒲.B fun b : Bool => if b then Real.sqrt lam else 1).Part 𝒲) : lam = 1 := by
  have h := one_factor (hread.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h
  have := Real.sq_sqrt hlam
  rw [h] at this; linarith

theorem zero_character_massless {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (v : m → ℝ) (c : Fin 3 → Bool) :
    tensorOp I A (fun c => walsh (fun _ => false) c • v) c = 0 := by
  rw [walsh_tensor h𝒲 I A]
  have : QEG.Gravity.Alpha.wt (fun _ : Fin 3 => false) = 0 := by decide
  simp [this]

theorem gapped_complement {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (hH : Hᵀ = H) {c z : ℝ}
    (hz : z < c) (hgap : ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)) : (H - z • 1).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · show (H - z • 1)ᴴ = H - z • 1
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, transpose_one, hH]
  · have hvv : 0 < v ⬝ᵥ v := by
      have := Matrix.dotProduct_self_star_pos_iff.2 hv
      simpa using this
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith [hgap v]

theorem quartic_hessian_zero (c : ℝ) {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (v : n → ℝ) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => c * ((s • v) ⬝ᵥ (Q *ᵥ (s • v))) ^ 2) t) 0 0 := by
  have e : ∀ s : ℝ, c * ((s • v) ⬝ᵥ (Q *ᵥ (s • v))) ^ 2 = (c * (v ⬝ᵥ (Q *ᵥ v)) ^ 2) * s ^ 4 := fun s => by
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  simp_rw [e]
  have hd : ∀ t : ℝ, deriv (fun s : ℝ => (c * (v ⬝ᵥ (Q *ᵥ v)) ^ 2) * s ^ 4) t =
      (c * (v ⬝ᵥ (Q *ᵥ v)) ^ 2) * (4 * t ^ 3) := fun t => by
    rw [deriv_const_mul _ (by fun_prop)]; simp
  simp_rw [hd]
  have := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).const_mul (c * (v ⬝ᵥ (Q *ᵥ v)) ^ 2)
  simpa using this

end QEG.PaperIII
