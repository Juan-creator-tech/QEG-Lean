module

public import QEG.PaperII.PhaseClosure

@[expose] public section

/-!
# Paper II, Section 5: Maxwell's equations are the Euler–Lagrange equations of `S_EM`

On a plane wave of covector `k` the Maxwell action density with source `j` is
`L(a) = -(Z/2)((k·k)(a·a) - (k·a)²) - a·j`, with the carrier pairing `η = diag(1,-1,-1,-1)`.

* `maxL_line`: along `a + s δ` the density is a quadratic polynomial in `s`.
* `maxL_hasDerivAt`: its first variation is `-η(Z M(k,a) + j, δ)`, where
  `M(k,a) = (k·k) a - (k·a) k` is the Maxwell operator.
* `maxwell_EL_iff`: the action is stationary in every direction exactly when
  `Z M(k,a) + j = 0`: Maxwell's equations with source.
* `stationary_conserves`: on those equations the source is conserved, `η(k,j) = 0`.
-/

namespace QEG.PaperII

/-- The Maxwell density on a plane wave. -/
noncomputable def maxL (Z : ℝ) (k j a : Fin 4 → ℝ) : ℝ :=
  -(Z / 2) * (etaPair k k * etaPair a a - (etaPair k a) ^ 2) - etaPair a j

theorem etaPair_comm (a b : Fin 4 → ℝ) : etaPair a b = etaPair b a := by
  simp [etaPair]; ring

theorem maxL_line (Z : ℝ) (k j a δ : Fin 4 → ℝ) (s : ℝ) :
    maxL Z k j (a + s • δ) = maxL Z k j a
      + s * (-etaPair (fun ν => Z * maxwellOp k a ν + j ν) δ)
      + s ^ 2 * (-(Z / 2) * (etaPair k k * etaPair δ δ - (etaPair k δ) ^ 2)) := by
  simp only [maxL, maxwellOp, etaPair, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **First variation of the Maxwell density.** -/
theorem maxL_hasDerivAt (Z : ℝ) (k j a δ : Fin 4 → ℝ) :
    HasDerivAt (fun s : ℝ => maxL Z k j (a + s • δ))
      (-etaPair (fun ν => Z * maxwellOp k a ν + j ν) δ) 0 := by
  have hf : (fun s : ℝ => maxL Z k j (a + s • δ)) = fun s => maxL Z k j a
      + s * (-etaPair (fun ν => Z * maxwellOp k a ν + j ν) δ)
      + s ^ 2 * (-(Z / 2) * (etaPair k k * etaPair δ δ - (etaPair k δ) ^ 2)) :=
    funext (maxL_line Z k j a δ)
  rw [hf]
  have h1 := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const
    (-etaPair (fun ν => Z * maxwellOp k a ν + j ν) δ)).const_add (maxL Z k j a)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const
    (-(Z / 2) * (etaPair k k * etaPair δ δ - (etaPair k δ) ^ 2))
  convert h1.add h2 using 1
  simp

theorem etaPair_nondeg (w : Fin 4 → ℝ) (h : ∀ δ, etaPair w δ = 0) : w = 0 := by
  funext i
  have := h (Pi.single i 1)
  fin_cases i <;> simp [etaPair] at this ⊢ <;> linarith

/-- **Maxwell's equations are the Euler–Lagrange equations.** -/
theorem maxwell_EL_iff (Z : ℝ) (k j a : Fin 4 → ℝ) :
    (∀ δ, deriv (fun s : ℝ => maxL Z k j (a + s • δ)) 0 = 0) ↔
      ∀ ν, Z * maxwellOp k a ν + j ν = 0 := by
  simp_rw [fun δ => (maxL_hasDerivAt Z k j a δ).deriv, neg_eq_zero]
  constructor
  · intro h ν
    exact congrFun (etaPair_nondeg _ h) ν
  · intro h δ
    have : (fun ν => Z * maxwellOp k a ν + j ν) = 0 := funext h
    rw [this]; simp [etaPair]

/-- **On the Euler–Lagrange equations the source is conserved.** -/
theorem stationary_conserves (Z : ℝ) (k j a : Fin 4 → ℝ)
    (h : ∀ δ, deriv (fun s : ℝ => maxL Z k j (a + s • δ)) 0 = 0) : etaPair k j = 0 := by
  have hj := (maxwell_EL_iff Z k j a).mp h
  have hj' : j = fun ν => -(Z * maxwellOp k a ν) := funext fun ν => by linarith [hj ν]
  rw [hj']
  simp only [etaPair, maxwellOp, LinearMap.coe_mk, AddHom.coe_mk]
  ring

end QEG.PaperII
