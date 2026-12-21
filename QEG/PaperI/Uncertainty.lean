module

public import Mathlib

/-!
# Paper I, Theorem «Full TT Fock representation»: the uncertainty relation

* `robertson`: from `[Q, P] = iħ` and the symmetry of `Q` and `P`, `ΔQ ΔP ≥ |ħ|/2` in every unit
  state, by Cauchy–Schwarz on the imaginary part of `⟨(Q − a)ψ, (P − b)ψ⟩`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace QEG.PaperI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


/-- **The uncertainty relation** (Theorem «Full TT Fock representation»): for symmetric `Q, P` with
`[Q, P] = iħ` on a complex inner-product space, every unit state `ψ` and every reference values
`a, b` (in particular the means `⟨ψ, Qψ⟩`, `⟨ψ, Pψ⟩`) satisfy
`|ħ| ≤ 2 ‖(Q − a)ψ‖ ‖(P − b)ψ‖`, i.e. `ΔQ ΔP ≥ |ħ|/2` (Robertson). -/
theorem robertson (A B : H →ₗ[ℂ] H) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ħ : ℝ)
    (hcomm : ∀ v, A (B v) - B (A v) = (Complex.I * ħ) • v) (ψ : H) (hψ : ‖ψ‖ = 1) (a b : ℝ) :
    |ħ| ≤ 2 * (‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖) := by
  set A' := A - (a : ℂ) • LinearMap.id
  set B' := B - (b : ℂ) • LinearMap.id
  have hA' : A'.IsSymmetric := by
    intro u v; simp [A', inner_sub_left, inner_sub_right, hA u v]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hB' : B'.IsSymmetric := by
    intro u v; simp [B', inner_sub_left, inner_sub_right, hB u v]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hc' : ∀ v, A' (B' v) - B' (A' v) = (Complex.I * ħ) • v := by
    intro v
    have := hcomm v
    simp only [A', B', LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul]
    rw [← this]; module
  have hx : A ψ - (a : ℂ) • ψ = A' ψ := by simp [A']
  have hy : B ψ - (b : ℂ) • ψ = B' ψ := by simp [B']
  rw [hx, hy]
  set x := A' ψ; set y := B' ψ
  have hkey : ⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ = Complex.I * ħ := by
    have e1 : ⟪x, y⟫_ℂ = ⟪ψ, A' (B' ψ)⟫_ℂ := hA' ψ (B' ψ)
    have e2 : ⟪y, x⟫_ℂ = ⟪ψ, B' (A' ψ)⟫_ℂ := hB' ψ (A' ψ)
    rw [e1, e2, ← inner_sub_right, hc', inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp
  have hconj : ⟪y, x⟫_ℂ = conj ⟪x, y⟫_ℂ := (inner_conj_symm y x).symm
  rw [hconj] at hkey
  have him : ħ = 2 * (⟪x, y⟫_ℂ).im := by
    have := congrArg Complex.im hkey
    rw [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] at this
    linarith
  calc |ħ| = 2 * |(⟪x, y⟫_ℂ).im| := by rw [him, abs_mul]; norm_num
    _ ≤ 2 * ‖⟪x, y⟫_ℂ‖ := by gcongr; exact Complex.abs_im_le_norm _
    _ ≤ 2 * (‖x‖ * ‖y‖) := by gcongr; exact norm_inner_le_norm x y

end QEG.PaperI
