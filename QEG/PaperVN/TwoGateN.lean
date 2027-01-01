module

public import Mathlib
public import QEG.PaperIII.ReturnClockCell
public import QEG.PaperIII.StorageChain

/-!
# Paper V, Supplement Thm S5.1: two-invariant longitudinal attenuation

The downstream longitudinal source is a quadratic stress `B(u, u)` of the carrier amplitude `u`,
read by the longitudinal response `L`. Each amplitude reaching the dissipative longitudinal block
is `u = x + α·Jx`: the coherent part `x` plus its transported part, with the carrier intertwiner `J`
and one amplitude factor `α` per primitive passage. Orthogonality of the modal projectors (Schur,
CITED) means that any stress with an untransported coherent argument has no longitudinal response.

* `two_gate`: `L(B(u, u)) = α²·L(B(Jx, Jx))`; the orders `1` and `α` vanish;
* `attenuation_unique`: with `b₀ = L(B(Jx, Jx)) ≠ 0`, the normalized attenuation is `α²`, and the
  coefficients of `α⁰` and `α¹` of the transfer polynomial are zero;
* `passage_amplitude`: the amplitude factor per passage is the primitive damping `ζω₀τ_* = z`
  (Paper III Prop S14.1, `damping_chart`), the primitive coupling `z = α_prim` (Paper III
  Thm 10.15, `alpha_prim_seed`);
* `two_gate_prim`: hence `χ_att⁽⁰⁾ = α_prim²`, and the static reading `N_C C_L⁽⁰⁾ = b₀χ_att⁽⁰⁾`.
-/

@[expose] public section
namespace QEG.PaperVN.TwoGate
open QEG.PaperI QEG.Unification.Chain

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Two transported amplitudes** (Thm S5.1): if the longitudinal response of the quadratic
stress vanishes whenever one argument is the untransported coherent amplitude (orthogonal modal
projectors), then only the doubly transported term survives, `L(B(u,u)) = α²L(B(Jx,Jx))`. -/
theorem two_gate (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (L : W →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (x : V) (α : ℝ)
    (hl : ∀ y, L (B x y) = 0) (hr : ∀ y, L (B y x) = 0) :
    L (B (x + α • J x) (x + α • J x)) = α ^ 2 * L (B (J x) (J x)) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hl, hr]
  ring

/-- **Uniqueness of the first admissible order**: as a polynomial in the passage amplitude the
transfer is `c₀ + c₁α + c₂α²` with `c₀ = L(B(x,x)) = 0` and `c₁ = L(B(x,Jx)) + L(B(Jx,x)) = 0`;
the normalized attenuation is `α²`. -/
theorem attenuation_unique (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (L : W →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (x : V)
    (hl : ∀ y, L (B x y) = 0) (hr : ∀ y, L (B y x) = 0) (hb : L (B (J x) (J x)) ≠ 0) :
    L (B x x) = 0 ∧ L (B x (J x)) + L (B (J x) x) = 0 ∧
      ∀ α : ℝ, L (B (x + α • J x) (x + α • J x)) / L (B (J x) (J x)) = α ^ 2 := by
  refine ⟨hl x, by rw [hl, hr]; ring, fun α => ?_⟩
  rw [two_gate B L J x α hl hr]; field_simp

/-- **The amplitude factor per primitive passage** (Paper III Prop S14.1 and Eq. (140)): the
underdamped envelope over one passage `s = τ_*` with `ω₀ = 1/τ_*` gives `ζω₀τ_* = z`, and the
storage seed is the primitive coupling `α_prim = z = 1/(16π√(12π/5))`. -/
theorem passage_amplitude {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate)
    (τ ζ : ℝ) (hτ : 0 < τ) (henv : ∀ s : ℝ, Real.exp (-(ζ * (1 / τ) * s)) = Real.exp (-(P.z * s / τ)))
    (hζ : ζ ≠ 0) : ζ * (1 / τ) * τ = P.z ∧ P.z = 1 / (16 * Real.pi * Real.sqrt (12 * Real.pi / 5)) := by
  have h := (QEG.PaperIII.damping_chart P h𝒲 τ ζ hτ henv hζ).1
  exact ⟨by rw [h]; field_simp, QEG.PaperIII.alpha_prim_seed P h𝒲⟩

/-- **Thm S5.1 with its static reading**: the normalized longitudinal attenuation is
`χ_att⁽⁰⁾ = α_prim²`, the projected response is `b₀χ_att⁽⁰⁾`, and a static compliance equal to the
same projected response (Paper III Thm 10.9) satisfies `N_C C_L⁽⁰⁾ = b₀α_prim²`. -/
theorem two_gate_prim {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate)
    (τ ζ : ℝ) (hτ : 0 < τ) (henv : ∀ s : ℝ, Real.exp (-(ζ * (1 / τ) * s)) = Real.exp (-(P.z * s / τ)))
    (hζ : ζ ≠ 0) (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (L : W →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (x : V)
    (hl : ∀ y, L (B x y) = 0) (hr : ∀ y, L (B y x) = 0) (hb : L (B (J x) (J x)) ≠ 0)
    (NC CL : ℝ) (hstat : NC * CL = L (B (x + (ζ * (1 / τ) * τ) • J x) (x + (ζ * (1 / τ) * τ) • J x))) :
    L (B (x + (ζ * (1 / τ) * τ) • J x) (x + (ζ * (1 / τ) * τ) • J x)) / L (B (J x) (J x)) =
        P.z ^ 2 ∧
      NC * CL = L (B (J x) (J x)) * P.z ^ 2 := by
  have ha := (passage_amplitude P h𝒲 τ ζ hτ henv hζ).1
  refine ⟨by rw [(attenuation_unique B L J x hl hr hb).2.2, ha], ?_⟩
  rw [hstat, two_gate B L J x _ hl hr, ha]; ring

end QEG.PaperVN.TwoGate
