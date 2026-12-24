module

public import QEG.Unification.Chain.SourceQuantum
public import QEG.Unification.Chain.NewtonIdentification
public import QEG.Unification.Chain.WaveOrthogonality
public import QEG.Gravity.CoherentModes

/-!
# Quantum gravity from one carrier: one action element, quantum evolution, the quantum-gravitational length

**Starting points**: `carrier_quantum` (`SourceQuantum`: from the postulate, the representation of the waves of the
carrier has one `ħ ≠ 0`), `carrierOmega_sectors`, `PaperII.hbar_unique`, `newton_fixed` (`NewtonIdentification`).

* `repRestrict`, `restrict_chi`: the restriction of a representation of the carrier waves to a block of data (the
  tensor block) is a representation of the restricted form with the same character.
* `tensor_one_hbar` (Proposition «One action element for the tensor block»): from the postulate, the restriction to
  the strain sector carries the action element `ħ ≠ 0` of the carrier, its commutation factor is `exp(iΩ/ħ)`, and a
  sector whose action character agrees with the carrier's on the action line has the same `ħ`.
* `repTransport`, `tensor_evolution` (Theorem «Quantum evolution of the tensor sector»): for a linear flow that
  preserves the form, `W_t(z) = W(S_t z)` is a representation with the same character, hence the same `ħ`.
* `symplectic_identity` (Theorem «Carrier–Einstein symplectic identity»): from `carrier_form` and `newton_fixed`, on the
  tensor block the form of the joint action is the Einstein form with coefficient `ζ = c_l³/(16πG_N)`, it descends to the
  quotient by the relabellings and changes of origin, and these are its only null directions.
* `waveRot`, `waveFlow`, `waveFlow_preserves`: the free (Fierz–Pauli) flow of the waves preserves the carrier form.
* `heis_labels`, `modeLabels_deriv`: the Heisenberg derivative of `H_ω` acts on the labels of the linear observables as
  the classical generator, and the classical flow of the labels solves it (Theorem 5.2, checked on the generators).
* `qg_length` (Eq. `lqg`): with `ζ = c_l³/(16πG_N)` the coefficient of the Einstein–Hilbert density of the joint
  action, `ħ/(16πζ) = ħG_N/c_l³`, and `G_N` is the one of `newton_fixed`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix Module QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperII QEG.Unification.Joint

variable {Z : Type} [AddCommGroup Z] [Module ℝ Z] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ}

/-- **The restriction of a representation to a block of data.** -/
noncomputable def repRestrict (ρ : Heisenberg.Rep Ω H) (V : Submodule ℝ Z) : Heisenberg.Rep (Ω.compl₁₂ V.subtype V.subtype) H where
  π v A := ρ.π v A
  mul v A w B := by simpa using ρ.mul v A w B
  unit v A := ρ.unit v A
  χ := ρ.χ
  central A := by simpa using ρ.central A
  faithful v w h := Subtype.ext (ρ.faithful v w h)

theorem restrict_chi (ρ : Heisenberg.Rep Ω H) (V : Submodule ℝ Z) : (repRestrict ρ V).χ = ρ.χ := rfl

/-- **Transport by a linear flow that preserves the form.** -/
noncomputable def repTransport (ρ : Heisenberg.Rep Ω H) (S : Z ≃ₗ[ℝ] Z) (hS : ∀ x y, Ω (S x) (S y) = Ω x y) : Heisenberg.Rep Ω H where
  π x A := ρ.π (S x) A
  mul x A y B := by rw [ρ.mul, map_add, hS]
  unit x A := ρ.unit (S x) A
  χ := ρ.χ
  central A := by simpa using ρ.central A
  faithful x y h := S.injective (ρ.faithful _ _ h)

theorem transport_chi (ρ : Heisenberg.Rep Ω H) (S : Z ≃ₗ[ℝ] Z) (hS : ∀ x y, Ω (S x) (S y) = Ω x y) :
    (repTransport ρ S hS).χ = ρ.χ := rfl

/-- the strain sector of the carrier waves: the phase parts vanish -/
def strainSector (κ : Type) : Submodule ℝ (Waves κ) where
  carrier := {x | ∀ i, (x i).1.2 = 0 ∧ (x i).2.2 = 0}
  add_mem' hx hy i := ⟨by simp [(hx i).1, (hy i).1], by simp [(hx i).2, (hy i).2]⟩
  zero_mem' i := ⟨rfl, rfl⟩
  smul_mem' c x hx i := ⟨by simp [(hx i).1], by simp [(hx i).2]⟩

/-- **One action element for the tensor block** (Proposition 5.1), from the postulate: the restriction of the
representation of the carrier waves to the strain sector is a representation of the restricted form with the action
element `ħ ≠ 0` of the carrier and commutation factor `exp(iΩ/ħ)`; a sector whose action character agrees with the
carrier's on the action line has the same `ħ`. -/
theorem tensor_one_hbar {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (hRC : Cited.RealCharacters) {κ : Type} [Fintype κ]
    [Nonempty κ] {w c₂ c₁ : κ → ℝ} (hw : ∀ i, w i ≠ 0) (h₂ : ∀ i, c₂ i ≠ 0) (h₁ : ∀ i, c₁ i ≠ 0)
    (ρ : Heisenberg.Rep (carrierOmega w c₂ c₁) H) (hχ : Continuous ρ.χ) (P : (Heisenberg.formWorld 𝒲.B ρ).Part 𝒲) :
    ∃ ħ : ℝ, ħ ≠ 0 ∧ (∀ A, (repRestrict ρ (strainSector κ)).χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) ∧
      (∀ x y : strainSector κ, (repRestrict ρ (strainSector κ)).π x 0 * (repRestrict ρ (strainSector κ)).π y 0 =
        Complex.exp (Complex.I * (carrierOmega w c₂ c₁ x y / ħ : ℝ)) •
          ((repRestrict ρ (strainSector κ)).π y 0 * (repRestrict ρ (strainSector κ)).π x 0)) ∧
      ∀ ħ' : ℝ, 0 < ħ' → 0 < ħ → (∀ A : ℝ, (repRestrict ρ (strainSector κ)).χ A =
        Complex.exp (Complex.I * ((A / ħ' : ℝ) : ℂ))) → ħ' = ħ := by
  obtain ⟨ħ, h0, hχA, hc, -⟩ := carrier_quantum h𝒲 hRC hw h₂ h₁ ρ hχ P
  refine ⟨ħ, h0, hχA, fun x y => hc x y, fun ħ' hħ' hħ hagree => ?_⟩
  exact (PaperII.hbar_unique ħ ħ' hħ hħ' fun A => by rw [← hχA A, ← restrict_chi ρ, hagree A]).symm

/-- **Quantum evolution of the tensor sector** (Theorem 5.2), from the postulate: a linear flow `S_t` of the carrier
waves that preserves the form (the Fierz–Pauli flow, `fp_symplectic_conserved`) gives the representation
`W_t(z) = W(S_t z)`, with the same character and hence the same action element `ħ ≠ 0`. -/
theorem tensor_evolution {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (hRC : Cited.RealCharacters) {κ : Type} [Fintype κ]
    [Nonempty κ] {w c₂ c₁ : κ → ℝ} (hw : ∀ i, w i ≠ 0) (h₂ : ∀ i, c₂ i ≠ 0) (h₁ : ∀ i, c₁ i ≠ 0)
    (ρ : Heisenberg.Rep (carrierOmega w c₂ c₁) H) (hχ : Continuous ρ.χ) (P : (Heisenberg.formWorld 𝒲.B ρ).Part 𝒲)
    (S : Waves κ ≃ₗ[ℝ] Waves κ) (hS : ∀ x y, carrierOmega w c₂ c₁ (S x) (S y) = carrierOmega w c₂ c₁ x y) :
    ∃ ħ : ℝ, ħ ≠ 0 ∧ (∀ A, (repTransport ρ S hS).χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) ∧
      (∀ x, (repTransport ρ S hS).π x 0 = ρ.π (S x) 0) ∧
      ∀ x y, (repTransport ρ S hS).π x 0 * (repTransport ρ S hS).π y 0 =
        Complex.exp (Complex.I * (carrierOmega w c₂ c₁ x y / ħ : ℝ)) • ((repTransport ρ S hS).π y 0 * (repTransport ρ S hS).π x 0) := by
  obtain ⟨ħ, h0, hχA, hc, -⟩ := carrier_quantum h𝒲 hRC hw h₂ h₁ ρ hχ P
  refine ⟨ħ, h0, hχA, fun x => rfl, fun x y => ?_⟩
  show ρ.π (S x) 0 * ρ.π (S y) 0 = _ • (ρ.π (S y) 0 * ρ.π (S x) 0)
  rw [hc, hS]

/-- **The quantum-gravitational length** (Eq. `lqg`): the coefficient of the Einstein–Hilbert density of the joint
action is `ζ = c_l³/(16πG_N)`, with `G_N` that of `newton_fixed`; the ratio of the action element to it is
`ħ/(16πζ) = ħG_N/c_l³`, unchanged when `ħ` and `ζ` are rescaled together. -/
theorem qg_length {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {S : StaticCell 𝒲} {s c cl ħ : ℝ}
    (hs : s ^ 2 = 1) (hc : c ≠ 0) (hcl : 0 < cl) (ha : A.returned ^ 2 < 3) (R : GravityReading 𝒲 A S s c cl) :
    0 < newtonG s c cl ∧ ħ / (16 * Real.pi * (cl ^ 3 / (16 * Real.pi * newtonG s c cl))) = ħ * newtonG s c cl / cl ^ 3 ∧
      ∀ t : ℝ, t ≠ 0 → (t * ħ) / (16 * Real.pi * (t * (cl ^ 3 / (16 * Real.pi * newtonG s c cl)))) =
        ħ / (16 * Real.pi * (cl ^ 3 / (16 * Real.pi * newtonG s c cl))) := by
  obtain ⟨-, -, hpos, -⟩ := newton_fixed h𝒲 hs hc hcl.ne' R
  have hG := hpos hcl ha
  have hπ := Real.pi_pos
  refine ⟨hG, ?_, fun t ht => ?_⟩
  · field_simp
  · field_simp

/-- **Carrier–Einstein symplectic identity** (Theorem 4.1), from the postulate through `carrier_form` and `newton_fixed`:
at every null momentum `k`, on the radiative kernel `V`, the form of the joint action through the conormal `m` restricted
to the tensor block (the configurations without phase polarization) is the Einstein symplectic form with coefficient
`ζ = c_l³/(16πG_N)`: `D (k·G⁻¹m) s ζ ⟨T₂x, T₂y⟩`; it does not see the relabellings and changes of origin (it descends to
the quotient); and for `k·m ≠ 0` these are its only null directions. -/
theorem symplectic_identity {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel} {𝒲 : World}
    (h𝒲 : 𝒲.SingleSubstrate) (R : HistoryRealization hODE M n) (e : Idx n ≃ Fin 4) (J : JointCarrier 𝒲 R.toFlatRealization e)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    {s c z θ cl : ℝ} (hs2 : s ^ 2 = 1) (hflat : OnSheet s (flatG R.toFlatRealization e)) (hsel : Selected J.𝓛 s c z θ)
    (hc : c ≠ 0) (hz : z ≠ 0) (hcl : cl ≠ 0) {A : PhaseCarrier 𝒲} {S : StaticCell 𝒲} (Rd : GravityReading 𝒲 A S s c cl) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K ∧
      ∀ k : Fin 4 → ℝ, k ≠ 0 → k2 (flatG R.toFlatRealization e)⁻¹ k = 0 →
        ∃ (V : Submodule ℝ (Conf (Fin 4))) (T : V →ₗ[ℝ] Rad), Function.Surjective T ∧
          (∀ x : V, T x = 0 ↔ x.1 ∈ Origins k) ∧ ∀ m : Fin 4 → ℝ,
          (∀ x y : V, (T x).2 = 0 → (T y).2 = 0 →
            fluxOf (carrierSym R.toFlatRealization e cd z) k m x.1 y.1 =
              Real.sqrt |(flatG R.toFlatRealization e).det| * (k ⬝ᵥ (flatG R.toFlatRealization e)⁻¹ *ᵥ m) * s *
                (cl ^ 3 / (16 * Real.pi * newtonG s c cl)) * ∑ a, ∑ b, (T x).1.1 a b * (T y).1.1 a b) ∧
          (∀ x x' y : V, x.1 - x'.1 ∈ Origins k →
            fluxOf (carrierSym R.toFlatRealization e cd z) k m x.1 y.1 = fluxOf (carrierSym R.toFlatRealization e cd z) k m x'.1 y.1) ∧
          (k ⬝ᵥ (flatG R.toFlatRealization e)⁻¹ *ᵥ m ≠ 0 → ∀ x : V,
            (∀ y : V, fluxOf (carrierSym R.toFlatRealization e cd z) k m x.1 y.1 = 0) → x.1 ∈ Origins k) := by
  obtain ⟨cd, hcd, hk⟩ := carrier_form h𝒲 R e J hFFT hU hs2 hflat hsel hc hz
  have hζ := (newton_coeff hs2 hc hcl).2
  refine ⟨cd, hcd, fun k hk0 hnull => ?_⟩
  obtain ⟨V, T, L, hL, -, hT, hT0, -, -, hrot, hform⟩ := hk k hk0 hnull
  refine ⟨V, T, hT, hT0, fun m => ?_⟩
  have h8 : 8 * s * z ≠ 0 := by
    have : s ≠ 0 := by rintro rfl; norm_num at hs2
    exact mul_ne_zero (mul_ne_zero (by norm_num) this) hz
  have hD : Real.sqrt |(flatG R.toFlatRealization e).det| ≠ 0 :=
    (Real.sqrt_pos.2 (abs_pos.2 (hflat.det_ne hs2))).ne'
  obtain ⟨p1, -, -, -, -, p6⟩ := carrier_form_properties hT hT0 hrot hc h8 (hω := hform m)
  refine ⟨fun x y hx hy => ?_, p1, fun hkm x hx => p6 (neg_ne_zero.2 (mul_ne_zero hD hkm)) x hx⟩
  rw [hform m x y, radForm_apply, hx, hy, hζ]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hs' : s * s = 1 := by nlinarith [hs2]
  linear_combination (Real.sqrt |(flatG R.toFlatRealization e).det| * (k ⬝ᵥ (flatG R.toFlatRealization e)⁻¹ *ᵥ m) * c *
    ∑ a, ∑ b, (T x).1.1 a b * (T y).1.1 a b) * hs'

/-! ### the Fierz–Pauli flow of the carrier waves -/

/-- the free flow of one wave by the phase `θ`: `(a₁, a₂) ↦ (cos θ a₁ + sin θ a₂, −sin θ a₁ + cos θ a₂)`, the wave of
`wavePos`, `waveVel` advanced by `θ` -/
noncomputable def waveRot (θ : ℝ) (a : Rad × Rad) : Rad × Rad :=
  (Real.cos θ • a.1 + Real.sin θ • a.2, -Real.sin θ • a.1 + Real.cos θ • a.2)

theorem waveRot_add (θ φ : ℝ) (a : Rad × Rad) : waveRot θ (waveRot φ a) = waveRot (θ + φ) a := by
  simp only [waveRot, Real.cos_add, Real.sin_add, Prod.mk.injEq]
  constructor <;> module

theorem waveRot_zero (a : Rad × Rad) : waveRot 0 a = a := by simp [waveRot]

/-- **The free flow of the carrier waves**: each wave of the family turns by `ωᵢ t`. -/
noncomputable def waveFlow {κ : Type} (ω : κ → ℝ) (t : ℝ) : Waves κ ≃ₗ[ℝ] Waves κ where
  toFun x i := waveRot (ω i * t) (x i)
  invFun x i := waveRot (-(ω i * t)) (x i)
  map_add' x y := by
    funext i
    show waveRot _ (x i + y i) = waveRot _ (x i) + waveRot _ (y i)
    simp only [waveRot, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, smul_add]
    congr 1 <;> abel
  map_smul' c x := by
    funext i
    show waveRot _ (c • x i) = c • waveRot _ (x i)
    simp only [waveRot, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_add, smul_comm c]
  left_inv x := by funext i; simp only [waveRot_add, neg_add_cancel, waveRot_zero]
  right_inv x := by funext i; simp only [waveRot_add, add_neg_cancel, waveRot_zero]

/-- **The free flow preserves the form of the carrier** (Corollary «Conservation of the graviton symplectic current»,
on the waves of a finite family): `Ω(S_t x, S_t y) = Ω(x, y)`. -/
theorem waveFlow_preserves {κ : Type} [Fintype κ] (w c₂ c₁ ω : κ → ℝ) (t : ℝ) (x y : Waves κ) :
    carrierOmega w c₂ c₁ (waveFlow ω t x) (waveFlow ω t y) = carrierOmega w c₂ c₁ x y := by
  rw [carrierOmega_apply, carrierOmega_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show w i * (radForm (c₂ i) (c₁ i) (waveRot (ω i * t) (x i)).1 (waveRot (ω i * t) (y i)).2 -
    radForm (c₂ i) (c₁ i) (waveRot (ω i * t) (x i)).2 (waveRot (ω i * t) (y i)).1) = _
  simp only [waveRot, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_neg,
    LinearMap.neg_apply, neg_smul]
  have hc := Real.sin_sq_add_cos_sq (ω i * t)
  have s1 := radForm_symm (c₂ i) (c₁ i) (x i).1 (y i).1
  have s2 := radForm_symm (c₂ i) (c₁ i) (x i).2 (y i).2
  linear_combination (w i * (radForm (c₂ i) (c₁ i) (x i).1 (y i).2 - radForm (c₂ i) (c₁ i) (x i).2 (y i).1)) * hc

/-! ### the Heisenberg equations on the labels -/

/-- the classical flow of the labels of the linear observable `a₁ q + a₂ p` of a mode of frequency `ω ≠ 0` -/
noncomputable def modeLabels (ω : ℝ) (a : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (a.1 * Real.cos (ω * t) - ω * a.2 * Real.sin (ω * t), a.2 * Real.cos (ω * t) + a.1 / ω * Real.sin (ω * t))

/-- **The Heisenberg derivative acts on the labels as the classical generator**: `D(a₁q + a₂p) = −ω²a₂ q + a₁ p`. -/
theorem heis_labels {R : Type*} [Ring R] [Algebra ℂ R] (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) (a : ℝ × ℝ) :
    QEG.Gravity.heisD ħ ω q p ((a.1 : ℂ) • q + (a.2 : ℂ) • p) = ((-(ω ^ 2 * a.2) : ℝ) : ℂ) • q + (a.1 : ℂ) • p := by
  have hq := QEG.Gravity.heis_q ħ ω hħ hcomm
  have hp := QEG.Gravity.heis_p ħ ω hħ hcomm
  unfold QEG.Gravity.heisD at hq hp ⊢
  have e : QEG.Gravity.modeH ω q p * ((a.1 : ℂ) • q + (a.2 : ℂ) • p) - ((a.1 : ℂ) • q + (a.2 : ℂ) • p) * QEG.Gravity.modeH ω q p =
      (a.1 : ℂ) • (QEG.Gravity.modeH ω q p * q - q * QEG.Gravity.modeH ω q p) +
        (a.2 : ℂ) • (QEG.Gravity.modeH ω q p * p - p * QEG.Gravity.modeH ω q p) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
  rw [e, smul_add, smul_comm _ (a.1 : ℂ), smul_comm _ (a.2 : ℂ), hq, hp]
  push_cast; simp only [smul_neg, smul_smul]; module

/-- **The classical flow of the labels solves the Heisenberg equations** (Theorem 5.2, second sentence, checked on the
generators as the text does): the labels of `modeLabels` move by the classical generator `(a₁, a₂) ↦ (−ω²a₂, a₁)`, the
action of the Heisenberg derivative on the labels (`heis_labels`). -/
theorem modeLabels_deriv {ω : ℝ} (hω : ω ≠ 0) (a : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (modeLabels ω a) (-(ω ^ 2 * (modeLabels ω a t).2), (modeLabels ω a t).1) t := by
  have hc : HasDerivAt (fun t => Real.cos (ω * t)) (-Real.sin (ω * t) * ω) t := by
    have := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
    simp only [mul_one] at this; exact this
  have hs : HasDerivAt (fun t => Real.sin (ω * t)) (Real.cos (ω * t) * ω) t := by
    have := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
    simp only [mul_one] at this; exact this
  have h1 := (hc.const_mul a.1).sub (hs.const_mul (ω * a.2))
  have h2 := (hc.const_mul a.2).add (hs.const_mul (a.1 / ω))
  have := h1.prodMk h2
  convert this using 1
  · rfl
  · simp only [modeLabels, Prod.mk.injEq]
    constructor <;> field_simp <;> ring

theorem modeLabels_zero (ω : ℝ) (a : ℝ × ℝ) : modeLabels ω a 0 = a := by simp [modeLabels]

/-- **Quantum evolution of the tensor sector** (Theorem 5.2), with the Fierz–Pauli flow: from the postulate, the
operators `W_t(z) = W(S_t z)`, `S_t` the free flow of the waves (`waveFlow`, which preserves the form by
`waveFlow_preserves`), form a representation with the same action element `ħ ≠ 0` and the same commutation factor. -/
theorem tensor_evolution_fp {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (hRC : Cited.RealCharacters) {κ : Type} [Fintype κ]
    [Nonempty κ] {w c₂ c₁ : κ → ℝ} (hw : ∀ i, w i ≠ 0) (h₂ : ∀ i, c₂ i ≠ 0) (h₁ : ∀ i, c₁ i ≠ 0)
    (ρ : Heisenberg.Rep (carrierOmega w c₂ c₁) H) (hχ : Continuous ρ.χ) (P : (Heisenberg.formWorld 𝒲.B ρ).Part 𝒲)
    (ω : κ → ℝ) (t : ℝ) :
    ∃ ħ : ℝ, ħ ≠ 0 ∧ (∀ A, (repTransport ρ (waveFlow ω t) (waveFlow_preserves w c₂ c₁ ω t)).χ A =
        Complex.exp (Complex.I * (A / ħ : ℝ))) ∧
      (∀ x, (repTransport ρ (waveFlow ω t) (waveFlow_preserves w c₂ c₁ ω t)).π x 0 = ρ.π (waveFlow ω t x) 0) ∧
      ∀ x y, (repTransport ρ (waveFlow ω t) (waveFlow_preserves w c₂ c₁ ω t)).π x 0 *
          (repTransport ρ (waveFlow ω t) (waveFlow_preserves w c₂ c₁ ω t)).π y 0 =
        Complex.exp (Complex.I * (carrierOmega w c₂ c₁ x y / ħ : ℝ)) •
          ((repTransport ρ (waveFlow ω t) (waveFlow_preserves w c₂ c₁ ω t)).π y 0 *
            (repTransport ρ (waveFlow ω t) (waveFlow_preserves w c₂ c₁ ω t)).π x 0) :=
  tensor_evolution h𝒲 hRC hw h₂ h₁ ρ hχ P (waveFlow ω t) (waveFlow_preserves w c₂ c₁ ω t)

/-- the labels `(q, p)` of a mode read from the cosine and sine amplitudes `(b₁, b₂)` of a wave of frequency `ω` -/
noncomputable def modeChart (ω : ℝ) (b : ℝ × ℝ) : ℝ × ℝ := (b.1, -b.2 / ω)

/-- **The two presentations of the free flow are one** (Theorem 5.2): on every coordinate `ℓ` of the transverse
parts, the free flow of the waves by the phase `ωt` (`waveRot`) is, in the labels of the mode (`modeChart`), the classical
flow of the labels (`modeLabels`), which solves the Heisenberg equations (`heis_labels`, `modeLabels_deriv`); and the
chart carries the form of the wave to `−ω` times the canonical form of the labels. -/
theorem waveRot_modeLabels {ω : ℝ} (hω : ω ≠ 0) (ℓ : Rad →ₗ[ℝ] ℝ) (a : Rad × Rad) (t : ℝ) :
    modeChart ω (ℓ (waveRot (ω * t) a).1, ℓ (waveRot (ω * t) a).2) = modeLabels ω (modeChart ω (ℓ a.1, ℓ a.2)) t ∧
      ∀ b b' : ℝ × ℝ, b.1 * b'.2 - b.2 * b'.1 =
        -ω * ((modeChart ω b).1 * (modeChart ω b').2 - (modeChart ω b).2 * (modeChart ω b').1) := by
  refine ⟨?_, fun b b' => ?_⟩
  · simp only [waveRot, map_add, map_smul, smul_eq_mul, map_neg, neg_smul, modeChart, modeLabels, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  · simp only [modeChart]; field_simp; ring

end QEG.Unification.Chain
