module

public import QEG.Unification.MixedBlocks
public import QEG.Principle.UnificationChains

/-!
# From the selected phase shape to the Maxwell density

The selection by minimal closure (`Principle.primitive_einstein_maxwell`) keeps, among the phase
monomials, the shape of two undifferentiated field strengths: a quadratic form `q` in the six
components of `f`, invariant under the Lorentz automorphisms of the stage. By
`Principle.lorentz_phase_quadratic` such a form is `q₃₃ (|B|² - |E|²) + 2 q₀₃ E·B`.

This module turns that statement into the concrete density used by the field equations.

* `selected_phase_density`: the selected form equals `-(Z/4) f_{μν} f^{μν} + (θ/8) f_{μν} f̃^{μν}`
  pointwise, with `Z = -2 q₃₃` and `θ = 8 q₀₃`; the second term is the total divergence of
  `PaperII.topological_divergence`.
* `selected_plane_wave`: on a plane wave `f = k ∧ a` the pseudoscalar vanishes and the selected form
  is the Maxwell density `maxL Z k 0 a`.
* `radiative_joint_selected`: Theorem 4.3 with the phase action given as the selected quadratic
  form; the homogeneity of the phase action and its Maxwell form are derived, not assumed.
-/

@[expose] public section

namespace QEG.Unification.Joint

open Module Matrix QEG.Unification QEG.PaperII QEG.TT QEG.Principle

/-- `f_{μν} f^{μν}` in signature `(+,-,-,-)`, in terms of the six components of an antisymmetric
`f`: twice `|B|² - |E|²`. -/
def ffEta (f : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  2 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2 - f 0 3 ^ 2)

/-- `E·B`, a quarter of `f_{μν} f̃^{μν}` up to sign. -/
def eDotB (f : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2

/-- **The selected phase density.** A symmetric quadratic form in the components of `f`, invariant
under the Lorentz automorphisms of the stage, is the Maxwell density `-(Z/4) f_{μν}f^{μν}` with
`Z = -2 q₃₃` plus a multiple of `E·B`. -/
theorem selected_phase_density {n : ℕ} (hn : 1 ≤ n) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)))
    (f : Matrix (Fin 4) (Fin 4) ℝ) (hf : fᵀ = -f) :
    quad q (coords f) = -((-2 * q 3 3) / 4) * ffEta f + 2 * q 0 3 * eDotB f := by
  rw [lorentz_phase_quadratic hn q hs hinv f hf]
  simp only [ffEta, eDotB]
  ring

/-- The plane wave `f^{μν} = k^μ a^ν - k^ν a^μ`. -/
def wedge (k a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => k i * a j - k j * a i

theorem wedge_antisymm (k a : Fin 4 → ℝ) : (wedge k a)ᵀ = -wedge k a := by
  ext i j; simp only [wedge, Matrix.transpose_apply, Matrix.neg_apply]; ring

/-- On a plane wave `E·B = 0`. -/
theorem eDotB_wedge (k a : Fin 4 → ℝ) : eDotB (wedge k a) = 0 := by
  simp only [eDotB, wedge]; ring

/-- On a plane wave `-(1/4) f_{μν} f^{μν} = -(1/2) ((k·k)(a·a) - (k·a)²)`. -/
theorem ffEta_wedge (k a : Fin 4 → ℝ) :
    ffEta (wedge k a) = 2 * (etaPair k k * etaPair a a - (etaPair k a) ^ 2) := by
  simp only [ffEta, wedge, etaPair, LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- **The selected form on a plane wave is the Maxwell density.** -/
theorem selected_plane_wave {n : ℕ} (hn : 1 ≤ n) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A))) (k a : Fin 4 → ℝ) :
    quad q (coords (wedge k a)) = maxL (-2 * q 3 3) k 0 a := by
  rw [selected_phase_density hn q hs hinv _ (wedge_antisymm k a), eDotB_wedge, ffEta_wedge]
  simp only [maxL, map_zero]
  ring

/-- A quadratic form in the components of `f` is homogeneous of degree two in the potential. -/
theorem quad_wedge_smul (q : Matrix (Fin 6) (Fin 6) ℝ) (k a : Fin 4 → ℝ) (t : ℝ) :
    quad q (coords (wedge k (t • a))) = t ^ 2 * quad q (coords (wedge k a)) := by
  have hc : coords (wedge k (t • a)) = t • coords (wedge k a) := by
    ext i; fin_cases i <;> simp [coords, wedge] <;> ring
  rw [hc]
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Theorem 4.3 from the selected action.** The phase action at every metric is a quadratic form
in the field strength of the plane wave of momentum `k₀` (the selected shape of two
undifferentiated field strengths); at the vacuum metric `G` the form is invariant under the Lorentz
automorphisms of the stage, with nonzero Maxwell coefficient. Then the homogeneity of the phase
action and its Maxwell form are derived, and the joint radiative content is `2 + 2`. -/
theorem radiative_joint_selected {n : ℕ} (hn : 1 ≤ n)
    (S₀ : (Idx 2 → Idx 2 → ℝ) → ℝ) (S₂ : (Idx 2 → Idx 2 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (hquad : ∀ G', ∃ q' : Matrix (Fin 6) (Fin 6) ℝ, ∀ v, S₂ G' v = quad q' (coords (wedge k₀ v)))
    (G : Idx 2 → Idx 2 → ℝ) (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)))
    (hG : ∀ v, S₂ G v = quad q (coords (wedge k₀ v))) (hq : q 3 3 ≠ 0)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : (Idx 2 → Idx 2 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] (Idx 2 → Idx 2 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] ℝ}
    (hB : IsHessian (totalAction S₀ S₂) (G, 0) B)
    (hFP : LinearMap.ker (blk₁ B) = KerFP 1) :
    LinearMap.ker B = (KerFP 1).prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  have hS : ∀ G' v (t : ℝ), S₂ G' (t • v) = t ^ 2 * S₂ G' v := by
    intro G' v t
    obtain ⟨q', hq'⟩ := hquad G'
    rw [hq', hq', quad_wedge_smul]
  have hS₂ : S₂ G = maxL (-2 * q 3 3) k₀ 0 := by
    funext v; rw [hG, selected_plane_wave hn q hs hinv]
  have hZ : (-2 * q 3 3) ≠ 0 := by
    intro h; apply hq; linarith
  exact radiative_joint_maxwell S₀ S₂ hS G h₀ h₂ hB hFP hZ hS₂

/-- **The Maxwell coefficient of the selected form is nonzero** when the selected form does not vanish
on the plane waves of momentum `k₀`: otherwise the form would be `maxL 0`, identically zero. -/
theorem q33_ne_zero {n : ℕ} (hn : 1 ≤ n) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)))
    (k : Fin 4 → ℝ) (hne : ∃ v, quad q (coords (wedge k v)) ≠ 0) : q 3 3 ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := hne
  apply hv
  rw [selected_plane_wave hn q hs hinv, h0]
  simp [maxL]

/-- **A nonzero modulus gives a nonvanishing phase block.** If the phase action at the vacuum is the
restriction of the carrier form, `κ` times a reference block that does not vanish identically,
with `κ ≠ 0`, it does not vanish identically. -/
theorem phase_block_ne_zero (S : (Fin 4 → ℝ) → ℝ) (κ : ℝ) (Kph : (Fin 4 → ℝ) → ℝ) (hκ : κ ≠ 0)
    (hK : ∃ v, Kph v ≠ 0) (hS : ∀ v, S v = κ * Kph v) : ∃ v, S v ≠ 0 := by
  obtain ⟨v, hv⟩ := hK
  exact ⟨v, by rw [hS]; exact mul_ne_zero hκ hv⟩

/-- **A bare return with modulus `κ` on a nonzero space has `κ ≠ 0`.** -/
theorem modulus_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V]
    (h g : V ≃ₗ[ℝ] V) (κ : ℝ) (hret : ∀ v, h.symm (κ • g v) = v) : κ ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv
  rw [← hret v, h0, zero_smul, map_zero]

/-- **Theorem 4.3 from the selected action and the common modulus.** As `radiative_joint_selected`,
with the Maxwell coefficient `q₃₃ ≠ 0` derived: the phase action at the vacuum is the restriction of
the carrier form, `κ` times a reference phase block that does not vanish identically, and `κ ≠ 0`
by the bare return. -/
theorem radiative_joint_carrier {n : ℕ} (hn : 1 ≤ n)
    (S₀ : (Idx 2 → Idx 2 → ℝ) → ℝ) (S₂ : (Idx 2 → Idx 2 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (hquad : ∀ G', ∃ q' : Matrix (Fin 6) (Fin 6) ℝ, ∀ v, S₂ G' v = quad q' (coords (wedge k₀ v)))
    (G : Idx 2 → Idx 2 → ℝ) (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)))
    (hG : ∀ v, S₂ G v = quad q (coords (wedge k₀ v)))
    (κ : ℝ) (hκ : κ ≠ 0) (Kph : (Fin 4 → ℝ) → ℝ) (hK : ∃ v, Kph v ≠ 0)
    (hblock : ∀ v, S₂ G v = κ * Kph v)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : (Idx 2 → Idx 2 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] (Idx 2 → Idx 2 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] ℝ}
    (hB : IsHessian (totalAction S₀ S₂) (G, 0) B)
    (hFP : LinearMap.ker (blk₁ B) = KerFP 1) :
    LinearMap.ker B = (KerFP 1).prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  have hne := phase_block_ne_zero (S₂ G) κ Kph hκ hK hblock
  have hq : q 3 3 ≠ 0 := q33_ne_zero hn q hs hinv k₀ (by
    obtain ⟨v, hv⟩ := hne; exact ⟨v, by rw [← hG]; exact hv⟩)
  exact radiative_joint_selected hn S₀ S₂ hquad G q hs hinv hG hq h₀ h₂ hB hFP

end QEG.Unification.Joint
