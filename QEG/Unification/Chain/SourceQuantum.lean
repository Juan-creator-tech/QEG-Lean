module

public import QEG.Unification.Chain.Radiative
public import QEG.Unification.Chain.Einstein
public import QEG.Unification.Chain.ReturnCircle
public import QEG.PaperI.OnePostulate
public import QEG.Unification.SectorSource

/-!
# One source, one symplectic form, one quantum (Theorem 6.1)

**Starting points**: `total_variation` and `phase_source` (`Einstein`, `FieldEquations`), `radiative_content` (`Radiative`), and the postulate, in the
forms `World.no_uncaused_difference`, `World.bearer_unique` and `symmetry_all` of Paper I.

* `one_coupling` (i): along `G + ε κ_g h` every populated sector enters with the same coefficient `κ_g`, and the total source is the sum.
* `form_split` (iv): a bilinear form of the carrier, read in the world at the configurations of one momentum, is invariant under the rotations about the
  ray and does not see the relabellings and the changes of phase origin; hence it pairs no strain with a phase polarization, and each sector carries its
  restriction.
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

/-! ### (iv) one symplectic form -/

/-- **A bilinear form of the carrier read up to relabellings and changes of phase origin.** -/
def classWorld (Bearer : Type) (k : Fin 4 → ℝ) (ω : LinearMap.BilinForm ℝ (Conf (Fin 4))) : World where
  B := Bearer
  ι := Conf (Fin 4) × Bool
  X _ := Conf (Fin 4)
  D _ := Conf (Fin 4) ⧸ Origins k
  desc _ := Submodule.Quotient.mk
  O i x := if i.2 then ω x i.1 else ω i.1 x

/-- **The form of the carrier at one momentum**: its two readings, by the automorphisms of the recorded data `(G⁻¹, k)` and by the classes of configurations. -/
structure CarrierForm (𝒲 : World) (M : M4) (k : Fin 4 → ℝ) where
  ω : LinearMap.BilinForm ℝ (Conf (Fin 4))
  frames : (symmetryWorld 𝒲.B (fun L : M4 => (L * M * Lᵀ, Lᵀ *ᵥ k)) fun L => ∀ x y, ω (act L x) (act L y) = ω x y).Part 𝒲
  classes : (classWorld 𝒲.B k ω).Part 𝒲

namespace CarrierForm
variable {𝒲 : World} {M : M4} {k : Fin 4 → ℝ}

theorem act_one (x : Conf (Fin 4)) : act 1 x = x := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show (1 : M4)ᵀ * x.1.1 * 1 = x.1.1; simp
  · show (1 : M4)ᵀ *ᵥ x.2 = x.2; simp

/-- it is invariant under the frames that preserve the metric and the momentum -/
theorem invariant (F : CarrierForm 𝒲 M k) (h𝒲 : 𝒲.SingleSubstrate) (L : M4) (h1 : L * M * Lᵀ = M) (h2 : Lᵀ *ᵥ k = k) (x y : Conf (Fin 4)) :
    F.ω (act L x) (act L y) = F.ω x y :=
  symmetry_all (F.frames.single h𝒲) (e := (1 : M4)) (fun x y => by rw [act_one, act_one]) L (by simp [h1, h2]) x y

/-- it does not see the relabellings and the changes of phase origin -/
theorem origin_left (F : CarrierForm 𝒲 M k) (h𝒲 : 𝒲.SingleSubstrate) {x x' : Conf (Fin 4)} (h : x - x' ∈ Origins k) (y : Conf (Fin 4)) : F.ω x y = F.ω x' y :=
  World.no_uncaused_difference (F.classes.single h𝒲) (y, true) (x := x) (y := x') ((Submodule.Quotient.eq _).2 h)

theorem origin_right (F : CarrierForm 𝒲 M k) (h𝒲 : 𝒲.SingleSubstrate) {x x' : Conf (Fin 4)} (h : x - x' ∈ Origins k) (y : Conf (Fin 4)) : F.ω y x = F.ω y x' :=
  World.no_uncaused_difference (F.classes.single h𝒲) (y, false) (x := x) (y := x') ((Submodule.Quotient.eq _).2 h)

end CarrierForm

theorem rotS_pi (s : sym0) : rotS Real.pi s = s := by
  rw [rotation_double]; exact circ2_period s

theorem rotV_pi (v : Fin 2 → ℝ) : rotV Real.pi v = -v := by
  funext a; fin_cases a <;> simp [rotV, rotM, Fin.sum_univ_two]

/-- **The form of the carrier splits into its restrictions to the two sectors** (Theorem 6.1 (iv)). `K`, `T`, `L` are the radiative kernel, its transverse
part and the rotations about the ray of `radiative_content`. -/
theorem form_split {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {M : M4} {k : Fin 4 → ℝ} (F : CarrierForm 𝒲 M k)
    {K : Submodule ℝ (Conf (Fin 4))} {T : K →ₗ[ℝ] sym0 × (Fin 2 → ℝ)} {L : ℝ → M4} (hL : ∀ θ, ∀ x ∈ K, act (L θ) x ∈ K)
    (hT0 : ∀ x : K, T x = 0 ↔ x.1 ∈ Origins k) (hdata : ∀ θ, L θ * M * (L θ)ᵀ = M ∧ (L θ)ᵀ *ᵥ k = k)
    (hrot : ∀ (θ : ℝ) (x : K), T ⟨act (L θ) x.1, hL θ x.1 x.2⟩ = (rotS θ (T x).1, rotV θ (T x).2)) :
    (∀ x y : K, (T x).2 = 0 → (T y).1 = 0 → F.ω x.1 y.1 = 0 ∧ F.ω y.1 x.1 = 0) ∧
      ∀ x₂ x₁ y₂ y₁ : K, (T x₂).2 = 0 → (T x₁).1 = 0 → (T y₂).2 = 0 → (T y₁).1 = 0 →
        F.ω (x₂.1 + x₁.1) (y₂.1 + y₁.1) = F.ω x₂.1 y₂.1 + F.ω x₁.1 y₁.1 := by
  have key : ∀ x y : K, (T x).2 = 0 → (T y).1 = 0 → F.ω x.1 y.1 = 0 ∧ F.ω y.1 x.1 = 0 := by
    intro x y hx hy
    have e1 : act (L Real.pi) x.1 - x.1 ∈ Origins k := by
      refine (hT0 (⟨act (L Real.pi) x.1, hL _ _ x.2⟩ - x)).1 ?_
      rw [map_sub, hrot, rotS_pi, hx, map_zero, ← hx, sub_self]
    have e2 : act (L Real.pi) y.1 - (-y.1) ∈ Origins k := by
      refine (hT0 (⟨act (L Real.pi) y.1, hL _ _ y.2⟩ - (-y))).1 ?_
      rw [map_sub, map_neg, hrot, hy, map_zero, rotV_pi]
      refine Prod.ext ?_ ?_
      · show (0 : sym0) - (-(T y).1) = 0; rw [hy]; simp
      · show -(T y).2 - (-(T y).2) = 0; simp
    obtain ⟨d1, d2⟩ := hdata Real.pi
    constructor
    · have h1 := F.invariant h𝒲 _ d1 d2 x.1 y.1
      rw [F.origin_left h𝒲 e1, F.origin_right h𝒲 e2, map_neg] at h1
      linarith
    · have h1 := F.invariant h𝒲 _ d1 d2 y.1 x.1
      rw [F.origin_left h𝒲 e2, F.origin_right h𝒲 e1, map_neg, LinearMap.neg_apply] at h1
      linarith
  refine ⟨key, fun x₂ x₁ y₂ y₁ h1 h2 h3 h4 => ?_⟩
  simp only [map_add, LinearMap.add_apply]
  rw [(key x₂ y₁ h1 h4).1, (key y₂ x₁ h3 h2).2]; ring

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

end QEG.Unification.Chain
