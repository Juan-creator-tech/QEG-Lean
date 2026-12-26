module

public import QEG.PaperIII.WalshTensor
public import QEG.PaperI.NormalizationComposite

/-!
# Paper III, Supplementary Lemma S5.3 (unit edge weight) and Corollary S5.5 (gap without homogeneous shear mass)

* `edge_polarization`: a symmetric weight `𝖠` whose quadratic form equals the primitive comparison on every relative
  increment is the identity (polarization).
* `EdgePort.A_eq`: the edge port of the carrier is a bare port, so `𝖠 = κI` (self-calibration), and `κ = 1` by
  the declared exclusion `oneScale`.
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

/-- **The edge port of the carrier** (Lemma S5.3): the relative increment of an endpoint pair, a bare port of the one
carrier Hessian (the datum prepared by its bare source and read, as in Paper I Lemma 5.24), with edge weight `𝖠` and
carrier modulus `κ`. Declared exclusion `oneScale`: a scale `κ ≠ 1` would give the relative mode the rate `√κ ω_*`,
a second rate recorded by no carrier datum (Paper I Cor. 3.6), as `BoundaryTransfer.oneWeight`. -/
structure EdgePort (𝒲 : World) (m : ℕ) where
  A : Matrix (Fin m) (Fin m) ℝ
  Au : IsUnit A.det
  κ : ℝ
  Dst : Type
  Hs : Type
  R : Set Dst
  ρ : (Fin m → ℝ) → Dst
  ρinj : Function.Injective ρ
  fresh : ∀ w, ρ w ∉ R
  dat : Hs → Set Dst
  Φ : (Fin m → ℝ) → Hs
  D : Hs → (Fin m → ℝ)
  prep : ∀ v, dat (Φ v) = insert (ρ v) R
  read : ∀ x, ρ (D x) ∈ dat x
  prepared : ∀ v, D (Φ v) = (A⁻¹ * (κ • (1 : Matrix (Fin m) (Fin m) ℝ))) *ᵥ v
  oneScale : (factorWorld 𝒲.B fun b : Bool => if b then κ else 1).Part 𝒲

/-- **`𝖠 = I`** (Lemma S5.3): self-calibration of the bare edge port gives `𝖠 = κI`
(`self_calibration_from_bareness`), and the declared exclusion `oneScale` gives `κ = 1`. -/
theorem EdgePort.A_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {m : ℕ} (E : EdgePort 𝒲 m) :
    E.A = 1 := by
  have h1 := self_calibration_from_bareness E.R E.ρ E.ρinj E.fresh E.dat E.Φ E.D E.prep E.read E.A 1 E.κ E.Au
    E.prepared
  have h2 := one_factor (E.oneScale.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h2
  rw [h1, h2, one_smul]

/-- the reading world of the witness -/
def edgeWitnessWorld : World := factorWorld Unit fun b : Bool => if b then (1 : ℝ) else 1

/-- a witness of `EdgePort` -/
noncomputable def edgeWitness (m : ℕ) : EdgePort edgeWitnessWorld m where
  A := 1
  Au := by simp
  κ := 1
  Dst := Fin m → ℝ
  Hs := Fin m → ℝ
  R := ∅
  ρ := id
  ρinj := Function.injective_id
  fresh _ := Set.notMem_empty _
  dat x := {x}
  Φ := id
  D := id
  prep v := by simp
  read x := rfl
  prepared v := by simp
  oneScale := ⟨Equiv.refl _, id, fun _ => id, fun _ _ _ h => h, fun _ _ => rfl⟩

/-- the hypotheses of `EdgePort` are met -/
theorem edge_port_nonvacuous (m : ℕ) : ∃ (𝒲 : World) (_ : 𝒲.SingleSubstrate), Nonempty (EdgePort 𝒲 m) :=
  ⟨edgeWitnessWorld, World.singleSubstrate_iff.2 ⟨⟨(), fun _ => rfl⟩, fun _ x y _ => by
    cases x <;> cases y <;> rfl⟩, ⟨edgeWitness m⟩⟩

end QEG.PaperIII
