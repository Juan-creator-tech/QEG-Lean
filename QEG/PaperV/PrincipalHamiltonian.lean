module

public import Mathlib
public import QEG.PaperIV.LiteralCarrier

/-!
# Paper V, Supplement: the fixed principal Hamiltonian, kernel composition and no-signalling

* `onsite_term` (Supp. Thm. `thm:qeguvminimaljetnecessity`): the only on-site quadratic term is the
  forced `c₂I₁² = ρ_vac·½I₁²` (from Paper IV `onsite_weight_forced`, a `Forced` identification of the
  principle);
* `incidence_coefficient`: the incidence coefficient `1/4` is the one that puts the first character
  at the cell frequency;
* `homogeneous_potential`: `ρ_vac[I₁²/2 + λ_QEG Q²/4]`;
* `transfer_semigroup`, `kernel_gluing` (Supp. Prop. `prop:qeguvkernelcomposition`): `U(T₂)U(T₁) =
  U(T₁ + T₂)` and the composed kernel sums over the intermediate sector;
* `no_signalling` (Supp. Prop. `prop:qeguvnosignalling`).
-/

@[expose] public section
namespace QEG.PaperV.PrincipalHamiltonian
open Matrix QEG.Principle QEG.PaperIV.LiteralCarrier

/-- **The only on-site quadratic term is the vacuum-cell trace weight** (Supp. Thm.
`thm:qeguvminimaljetnecessity`, from Paper IV `onsite_weight_forced`): at every stage of the rotation
substrate the forced on-site term is `c₂I₁²` with `c₂ = ρ_vac/2`, the term `ρ_vac·½I₁²` of the
minimal jet. -/
theorem onsite_term (D : TraceData) (ρ : ℝ) (hρ : D.c₂ = ρ / 2) (k : ℕ) :
    Forced ((transverseSubstrate 3).stage k) (OnSiteCompatGen D) (volForm D.c₂) ∧
      ∀ E : Sym3, (volForm D.c₂).q E = ρ * (1 / 2 * E.1.trace ^ 2) := by
  refine ⟨onsite_weight_forced D k, fun E => ?_⟩
  simp only [volForm, hρ]; ring

/-- **The incidence coefficient** (proof of Supp. Thm. `thm:qeguvminimaljetnecessity`): with
`B*B = L_{Γ₂}` and `L_{Γ₂}w_σ = 2|σ|w_σ`, an edge coefficient `κ_e` gives the squared character
frequencies `4κ_e|σ|`; the first nonzero character carries the cell frequency `1` (in units of
`c/ℓ_UV`) exactly when `κ_e = 1/4`. -/
theorem incidence_coefficient {κ : ℝ} : Real.sqrt (4 * κ * 1) = 1 ↔ κ = 1 / 4 := by
  rw [Real.sqrt_eq_one]; constructor <;> intro h <;> linarith

/-- The normalized homogeneous potential: with `c₂ = ρ_vac/2` and the quartic `c₄ = ρ_vacλ_QEG/4`,
`c₂I₁² + c₄Q² = ρ_vac[I₁²/2 + λ_QEG Q²/4]`. -/
theorem homogeneous_potential (ρ lq I₁ Q : ℝ) :
    ρ / 2 * I₁ ^ 2 + ρ * lq / 4 * Q ^ 2 = ρ * (1 / 2 * I₁ ^ 2 + lq / 4 * Q ^ 2) := by ring

/-! ### Kernel composition and no-signalling (Supp. Props. `prop:qeguvkernelcomposition`,
`prop:qeguvnosignalling`) -/

/-- **Kernel composition**: exponentials of one operator compose, `U(T₂)U(T₁) = U(T₁ + T₂)`, and in a
finite resolution of the identity the composed kernel is the sum over the intermediate sector. -/
theorem transfer_semigroup {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp (t • H) * NormedSpace.exp (s • H) = NormedSpace.exp ((s + t) • H) := by
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left t |>.smul_right s), add_smul,
    add_comm]

theorem kernel_gluing {n : Type*} [Fintype n] (K₁ K₂ : Matrix n n ℝ) (q₂ q₀ : n) :
    (K₂ * K₁) q₂ q₀ = ∑ q₁, K₂ q₂ q₁ * K₁ q₁ q₀ := Matrix.mul_apply

/-- **No-signalling**: a local operation whose Heisenberg map fixes every observable of the other
region leaves every state's expectation of those observables unchanged. -/
theorem no_signalling {𝔄 : Type*} (ω : 𝔄 → ℂ) (Φ : 𝔄 → 𝔄) (inY : 𝔄 → Prop)
    (hloc : ∀ B, inY B → Φ B = B) (B : 𝔄) (hB : inY B) : ω (Φ B) = ω B := by
  rw [hloc B hB]

end QEG.PaperV.PrincipalHamiltonian
