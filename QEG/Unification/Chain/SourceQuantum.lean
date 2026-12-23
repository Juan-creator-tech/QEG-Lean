module

public import QEG.Unification.Chain.CarrierFlux
public import QEG.Unification.Chain.Einstein
public import QEG.Unification.Chain.ReturnCircle
public import QEG.PaperI.OnePostulate
public import QEG.Unification.SectorSource

/-!
# One source, one symplectic form, one quantum (Theorem 6.1)

**Starting points**: `total_variation` and `phase_source` (`Einstein`, `FieldEquations`), `carrierOmega_nondeg` (`CarrierFlux`), and the postulate, in the
forms `World.bearer_unique` and `internal_return_of_world` of Paper I.

* `one_coupling` (i): along `G + ε κ_g h` every populated sector enters with the same coefficient `κ_g`, and the total source is the sum.
* `carrier_quantum` (iv): a representation of the waves of the carrier (`carrierOmega` in `CarrierFlux`), read in the world, has one `ħ ≠ 0` for every momentum and
  for the two sectors, and the operators of the two sectors commute.
* `one_quantum` (iv): there is one `ħ ≠ 0` for the representations of all the bearers, and the restriction to any sector has the same one.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperII Filter Topology

/-! ### (i) one coupling -/

section coupling
variable {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ}
local notation "X" => (Fin 4 → ℝ)

/-- **One coupling for every sector** (Theorem 6.1 (i)). The populated sectors are the phase sector of the joint action and any finite family of further
functionals `S i` of the same metric, each with its Hilbert source `T i`. Along `G + ε κ_g h` they enter with the same coefficient `κ_g`, and the total
source is the sum of the sources. -/
theorem one_coupling (hS : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {G h : X → M4} (hG : SheetField s G) {a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hh : ∀ i j, ContDiff ℝ 2 fun x => h x i j) (hhs : ∀ x, (h x)ᵀ = h x) (hhc : HasCompactSupport h) (κg : ℝ)
    {κ : Type*} (I : Finset κ) (S : κ → (X → M4) → ℝ) (T : κ → X → Fin 4 × Fin 4 → ℝ) (hT : ∀ i ∈ I, ∀ b, Continuous fun x => T i x b)
    (hvar : ∀ i ∈ I, ∀ δ : X → M4, (∀ i j, ContDiff ℝ 2 fun x => δ x i j) → (∀ x, (δ x)ᵀ = δ x) → HasCompactSupport δ →
      HasDerivAt (fun ε : ℝ => S i fun x => G x + ε • δ x) (∫ x, ∑ b, δ x b.1 b.2 * T i x b) 0) :
    HasDerivAt (fun ε : ℝ => metricVar 𝓛 G (fun x => κg • h x) a ε + ∑ i ∈ I, S i fun x => G x + ε • (κg • h x))
      (κg * ∫ x, ∑ b : Fin 4 × Fin 4, h x b.1 b.2 * (phaseSource (-4 * z) (G x) (fMat a x) b + ∑ i ∈ I, T i x b)) 0 := by
  have hd : ∀ x, (G x).det ≠ 0 := fun x => (hG.sheet x).det_ne hs
  have k1 : ∀ i j, ContDiff ℝ 2 fun x => (κg • h x) i j := fun i j => contDiff_const.mul (hh i j)
  have k2 : ∀ x, (κg • h x)ᵀ = κg • h x := fun x => by rw [transpose_smul, hhs]
  have k3 : HasCompactSupport fun x => κg • h x := hhc.smul_left (f := fun _ => κg)
  have h0 : ∀ x, x ∉ tsupport h → h x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have ch : ∀ i j, Continuous fun x => h x i j := fun i j => (hh i j).continuous
  have h1 := (phase_source hS hs hG ha k1 k2 k3).add (HasDerivAt.fun_sum (u := I) fun i hi => hvar i hi _ k1 k2 k3)
  refine h1.congr_deriv ?_
  have i1 : Integrable fun x => ∑ b : Fin 4 × Fin 4, (κg • h x) b.1 b.2 * phaseSource (-4 * z) (G x) (fMat a x) b :=
    (continuous_finsetSum _ fun b _ => (continuous_const.mul (ch _ _)).mul (source_cont _ hG.smooth hd ha b)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hhc.isCompact fun x hx => by simp [h0 x hx])
  have i2 : ∀ i ∈ I, Integrable fun x => ∑ b : Fin 4 × Fin 4, (κg • h x) b.1 b.2 * T i x b := fun i hi =>
    (continuous_finsetSum _ fun b _ => (continuous_const.mul (ch _ _)).mul (hT i hi b)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hhc.isCompact fun x hx => by simp [h0 x hx])
  rw [← integral_finsetSum I i2, ← integral_add i1 (integrable_finsetSum _ i2), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ∑ b : Fin 4 × Fin 4, κg * h x b.1 b.2 * _ + ∑ i ∈ I, ∑ b : Fin 4 × Fin 4, κg * h x b.1 b.2 * T i x b =
    κg * ∑ b : Fin 4 × Fin 4, h x b.1 b.2 * (phaseSource (-4 * z) (G x) (fMat a x) b + ∑ i ∈ I, T i x b)
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]; ring

end coupling

/-! ### (iv) one quantum -/

/-- **One quantum of action** (Theorem 6.1 (iv)). Each bearer of the world has a representation of the increments with its central character; Paper I gives
`exp(iA/ħ)` for one, and the postulate has one bearer. The restriction to any subspace of increments has the same central character. -/
theorem one_quantum {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {Z H : Type} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : 𝒲.B → Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ} (hRC : PaperI.Cited.RealCharacters) (ρ : ∀ b, Heisenberg.Rep (Ω b) H)
    (hanti : ∀ b x y, Ω b y x = -Ω b x y) (hΩ : ∀ b, ∃ x y, Ω b x y ≠ 0) (hχ : ∀ b, Continuous (ρ b).χ) (P : ∀ b, (Heisenberg.formWorld 𝒲.B (ρ b)).Part 𝒲) (bG bA : 𝒲.B) :
    Ω bG = Ω bA ∧ ∃ ħ : ℝ, ħ ≠ 0 ∧ (∀ A, (ρ bG).χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) ∧ (∀ A, (ρ bA).χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) ∧
      ∀ (V : Type) [AddCommGroup V] (ι : V →+ Z) (A : ℝ), (ρ bA).π (ι 0) A = Complex.exp (Complex.I * (A / ħ : ℝ)) • (1 : H →L[ℂ] H) := by
  obtain rfl : bG = bA := World.bearer_unique h𝒲 _ _
  obtain ⟨ħ, h0, h1⟩ := internal_return_of_world h𝒲 hRC (ρ bG) (hanti bG) (hΩ bG) (hχ bG) (P bG)
  exact ⟨rfl, ħ, h0, h1, h1, fun V _ ι A => by rw [map_zero, (ρ bG).central, h1]⟩

/-- **The quantum of the carrier** (Theorem 6.1 (iv)). The increments are the waves at a finite family of momenta with the form `carrierOmega`, for any nonzero weights; those of the joint action are `actionOmega`, and `alpha_quantum`
(`Master`) takes them. The existence of one `ħ` for the two sectors does not depend on the weights: it comes from there being one representation. A representation of them, read in the world, has one `ħ ≠ 0`: the same for every momentum and for the strain and the phase, whose operators commute with each other. -/
theorem carrier_quantum {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (hRC : PaperI.Cited.RealCharacters) {κ : Type} [Fintype κ] [Nonempty κ] {w c₂ c₁ : κ → ℝ} (hw : ∀ i, w i ≠ 0) (h₂ : ∀ i, c₂ i ≠ 0)
    (h₁ : ∀ i, c₁ i ≠ 0) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Heisenberg.Rep (carrierOmega w c₂ c₁) H) (hχ : Continuous ρ.χ) (P : (Heisenberg.formWorld 𝒲.B ρ).Part 𝒲) :
    ∃ ħ : ℝ, ħ ≠ 0 ∧ (∀ A, ρ.χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) ∧
      (∀ x y, ρ.π x 0 * ρ.π y 0 = Complex.exp (Complex.I * (carrierOmega w c₂ c₁ x y / ħ : ℝ)) • (ρ.π y 0 * ρ.π x 0)) ∧
      ∀ x y : Waves κ, (∀ i, (x i).1.2 = 0 ∧ (x i).2.2 = 0) → (∀ i, (y i).1.1 = 0 ∧ (y i).2.1 = 0) → ρ.π x 0 * ρ.π y 0 = ρ.π y 0 * ρ.π x 0 := by
  classical
  have hne : ∃ x y, carrierOmega w c₂ c₁ x y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i⟩ := ‹Nonempty κ›
    have h := carrierOmega_nondeg hw h₂ h₁ (Pi.single i ((0, fun _ => 1), 0)) fun y => hcon _ y
    have h2 := congrFun (congrArg (fun v : Waves κ => (v i).1.2) h) 0
    simp at h2
  obtain ⟨ħ, h0, h3⟩ := internal_return_of_world h𝒲 hRC ρ (carrierOmega_anti w c₂ c₁) hne hχ P
  have hc : ∀ x y, ρ.π x 0 * ρ.π y 0 = Complex.exp (Complex.I * (carrierOmega w c₂ c₁ x y / ħ : ℝ)) • (ρ.π y 0 * ρ.π x 0) := fun x y => by rw [ρ.commutation (carrierOmega_anti w c₂ c₁), h3]
  refine ⟨ħ, h0, h3, hc, fun x y hx hy => ?_⟩
  rw [hc, carrierOmega_sectors w c₂ c₁ hx hy]; simp

end QEG.Unification.Chain
