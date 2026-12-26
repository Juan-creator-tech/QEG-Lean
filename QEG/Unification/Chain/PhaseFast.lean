module

public import QEG.Unification.Chain.PhaseHistory
public import QEG.Gravity.AtlasDerivation
public import QEG.PaperIII.TraceShear
public import QEG.Unification.DirectionalComparison
public import QEG.Principle.AlphaChains

/-!
# The fast block and the return of the phase (Paper III, Sections 7 and 8)

**Starting points**: the postulate (`one_factor`), the load `ε` of `PhaseHistory`, the Walsh characters of the cell (`walsh_orthogonal`, `walsh_eigen`).

* `atlas_spectrum`: the three incidences of the cell carry one coefficient (from the postulate); the incidence operator has the eigenvalue `2κ|σ|` on the character `σ`, so the frequencies are `√|σ|` in the unit `2κ`.
* `pair_state`: for `−½∂² + ½ω²y²` the state `(y² − ⟨y²⟩)ψ₀` is the eigenvector of energy `E₀ + 2ω`, and its square norm is `1/(2ω²)`.
* `stored_quartic`: the stored energy `c₄ Σ_c Q₂²`, `Q₂ = (tr E)² + |S|²`, of a retained trace plus a fast field; the coefficient of two retained and two fast legs is `c₄(54 τ₀²|y|² + 6 τ₀²|S|²)/8`.
* `fast_gram`: the square norm of the fast image of the unit retained trace, in the unit removed by the normalization of the trace source `s₀ = tr E₀`, is `(86/9) R(ε)`.
* `phase_return`: the return of the phase line, resummed over all its passes, `α_ret⁻¹ = z⁻¹ − 1 + 2z/(1 + z q(ε))`, and its window.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperI Real Finset QEG.Gravity.Alpha InnerProductSpace

local notation "wt" => QEG.Gravity.Alpha.wt

/-! ### the atlas -/

/-- **The incidence operator of the cell of the world `𝒲`**: one relation for each spatial direction, with its coefficient. -/
structure Incidence (𝒲 : World) where
  κ : Fin 3 → ℝ
  /-- declared exclusion, not a datum: `κ_i = 0` would be a relation with a zero-energy odd mode carrying no recorded
  datum (a further zero of the reduced static Hessian, Paper I rows 2141, 2176), and `κ_i < 0` contradicts the
  positivity of the static response in the orientation of the action (`constants_positive`) -/
  positive : ∀ i, 0 < κ i
  /-- no recorded datum distinguishes the three directions -/
  directions : (factorWorld 𝒲.B κ).Part 𝒲

/-- the energy operator of the relations: `κ_i` times the difference of the two ends -/
noncomputable def Incidence.op {𝒲 : World} (I : Incidence 𝒲) (f : (Fin 3 → Bool) → ℝ) (c : Fin 3 → Bool) : ℝ := ∑ i, I.κ i * (f c - f (flipAt c i))

/-- **The spectrum of the atlas**, from the postulate: `2κ|σ|` on the character `σ`. -/
theorem atlas_spectrum {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (σ c : Fin 3 → Bool) : I.op (walsh σ) c = 2 * I.κ 0 * (wt σ : ℝ) * walsh σ c := by
  have h1 : ∀ i, I.κ i = I.κ 0 := fun i => one_factor (I.directions.single h𝒲) i 0
  have h2 := walsh_eigen σ c
  unfold Incidence.op
  calc _ = 2 * I.κ 0 * ∑ i, (walsh σ c - walsh σ (flipAt c i)) / 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [h1 i]; ring
    _ = _ := by rw [h2]; ring

/-- the character of one single relation -/
def oneRel : Fin 3 → Bool := ![true, false, false]

/-- **The frequency of the character `σ`**, in the unit of one relation: its square is the eigenvalue of `σ` over that of the character of a single relation. -/
noncomputable def Incidence.freq {𝒲 : World} (I : Incidence 𝒲) (σ : Fin 3 → Bool) : ℝ := √(I.op (walsh σ) (fun _ => false) / I.op (walsh oneRel) (fun _ => false))

theorem freq_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (σ : Fin 3 → Bool) : I.freq σ = √(wt σ) := by
  have h1 : ∀ σ : Fin 3 → Bool, walsh σ (fun _ => false) = 1 := fun σ => by simp [walsh]
  have h2 : wt oneRel = 1 := by decide
  have h3 := I.positive 0
  unfold Incidence.freq
  rw [atlas_spectrum h𝒲, atlas_spectrum h𝒲, h1, h1, h2]
  congr 1
  push_cast; field_simp

/-- the eliminated characters -/
abbrev Fast : Type := {σ : Fin 3 → Bool // wt σ ≠ 0}

theorem freq_pos (σ : Fast) : 1 ≤ √(wt σ.1 : ℝ) := by
  have : (1 : ℝ) ≤ wt σ.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 σ.2
  exact Real.one_le_sqrt.2 this

/-! ### the pair state of an oscillator -/

/-- the ground state of `−½∂² + ½ω²y²` -/
noncomputable def ground (ω y : ℝ) : ℝ := exp (-(ω * y ^ 2) / 2)
/-- the part of `y²ψ₀` orthogonal to `ψ₀` -/
noncomputable def pairSt (ω y : ℝ) : ℝ := (y ^ 2 - 1 / (2 * ω)) * ground ω y

theorem ground_deriv (ω y : ℝ) : HasDerivAt (ground ω) (-(ω * y) * ground ω y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -(ω * y ^ 2) / 2) (-(ω * y)) y := by
    have := (((hasDerivAt_pow 2 y).const_mul ω).neg).div_const 2
    refine this.congr_deriv ?_; simp; ring
  refine h1.exp.congr_deriv ?_
  unfold ground; ring

theorem poly_integrable {ω : ℝ} (hω : 0 < ω) (k : ℕ) : Integrable fun y : ℝ => y ^ k * exp (-(ω * y ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hω (s := k) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Real.rpow_natCast, neg_mul]

theorem gauss_deriv (ω y : ℝ) : HasDerivAt (fun y : ℝ => exp (-(ω * y ^ 2))) (-(2 * ω * y) * exp (-(ω * y ^ 2))) y := by
  have h1 : HasDerivAt (fun y : ℝ => -(ω * y ^ 2)) (-(2 * ω * y)) y := by
    have := ((hasDerivAt_pow 2 y).const_mul ω).neg
    refine this.congr_deriv ?_; simp; ring
  refine h1.exp.congr_deriv ?_; ring

/-- **The pair state**: it is orthogonal to the ground state, it is the eigenvector of energy `ω/2 + 2ω`, and its square norm over that of the ground state is `1/(2ω²)`. -/
theorem pair_state {ω : ℝ} (hω : 0 < ω) :
    (∫ y, pairSt ω y * ground ω y = 0) ∧ (∫ y, pairSt ω y ^ 2 = 1 / (2 * ω ^ 2) * ∫ y, ground ω y ^ 2) ∧ 0 < ∫ y, ground ω y ^ 2 ∧
      (∀ y, -(1 / 2) * deriv (deriv (ground ω)) y + 1 / 2 * ω ^ 2 * y ^ 2 * ground ω y = ω / 2 * ground ω y) ∧
      ∀ y, -(1 / 2) * deriv (deriv (pairSt ω)) y + 1 / 2 * ω ^ 2 * y ^ 2 * pairSt ω y = (ω / 2 + 2 * ω) * pairSt ω y := by
  have hω0 := hω.ne'
  have sq : ∀ y, ground ω y ^ 2 = exp (-(ω * y ^ 2)) := fun y => by
    unfold ground; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have i0 : Integrable fun y : ℝ => exp (-(ω * y ^ 2)) := by simpa using poly_integrable hω 0
  have i1 : Integrable fun y : ℝ => y * exp (-(ω * y ^ 2)) := by simpa using poly_integrable hω 1
  have i2 := poly_integrable hω 2
  have i3 := poly_integrable hω 3
  have i4 := poly_integrable hω 4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hF : ∀ y, HasDerivAt (fun y => -(1 / (2 * ω)) * (y * exp (-(ω * y ^ 2)))) (pairSt ω y * ground ω y) y := fun y => by
      refine (((hasDerivAt_id y).mul (gauss_deriv ω y)).const_mul (-(1 / (2 * ω)))).congr_deriv ?_
      have : pairSt ω y * ground ω y = (y ^ 2 - 1 / (2 * ω)) * exp (-(ω * y ^ 2)) := by rw [← sq]; unfold pairSt; ring
      rw [this]; simp; field_simp; ring
    refine integral_eq_zero_of_hasDerivAt_of_integrable hF ?_ (i1.const_mul _)
    refine (i2.sub (i0.const_mul (1 / (2 * ω)))).congr (Filter.Eventually.of_forall fun y => ?_)
    have : pairSt ω y * ground ω y = (y ^ 2 - 1 / (2 * ω)) * exp (-(ω * y ^ 2)) := by rw [← sq]; unfold pairSt; ring
    show _ = pairSt ω y * ground ω y
    rw [this]; simp; ring
  · have e : ∀ y, pairSt ω y ^ 2 = (y ^ 4 - y ^ 2 / ω + 1 / (4 * ω ^ 2)) * exp (-(ω * y ^ 2)) := fun y => by
      rw [← sq]; unfold pairSt; field_simp; ring
    have hF : ∀ y, HasDerivAt (fun y => -(1 / (2 * ω)) * (y ^ 3 * exp (-(ω * y ^ 2))) - 1 / (4 * ω ^ 2) * (y * exp (-(ω * y ^ 2))))
        (pairSt ω y ^ 2 - 1 / (2 * ω ^ 2) * ground ω y ^ 2) y := fun y => by
      refine ((((hasDerivAt_pow 3 y).mul (gauss_deriv ω y)).const_mul (-(1 / (2 * ω)))).sub (((hasDerivAt_id y).mul (gauss_deriv ω y)).const_mul (1 / (4 * ω ^ 2)))).congr_deriv ?_
      rw [e, sq]; simp; field_simp; ring
    have iP : Integrable fun y => pairSt ω y ^ 2 := by
      refine ((i4.sub (i2.const_mul (1 / ω))).add (i0.const_mul (1 / (4 * ω ^ 2)))).congr (Filter.Eventually.of_forall fun y => ?_)
      show _ = pairSt ω y ^ 2
      rw [e]; simp; ring
    have iG : Integrable fun y => 1 / (2 * ω ^ 2) * ground ω y ^ 2 := by simp_rw [sq]; exact i0.const_mul _
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hF (iP.sub iG) ((i3.const_mul _).sub (i1.const_mul _))
    rw [integral_sub iP iG, integral_const_mul] at h
    linarith
  · simp_rw [sq]
    have := integral_gaussian ω
    simp_rw [neg_mul] at this
    rw [this]; exact Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  · intro y
    have h1 : deriv (ground ω) = fun y => -(ω * y) * ground ω y := funext fun y => (ground_deriv ω y).deriv
    have h2 : HasDerivAt (fun y => -(ω * y) * ground ω y) ((-ω + ω ^ 2 * y ^ 2) * ground ω y) y := by
      refine ((((hasDerivAt_id y).const_mul ω).neg).mul (ground_deriv ω y)).congr_deriv ?_; simp; ring
    rw [h1, h2.deriv]; ring
  · intro y
    have h0 : ∀ y, HasDerivAt (pairSt ω) ((2 * y - ω * y * (y ^ 2 - 1 / (2 * ω))) * ground ω y) y := fun y => by
      refine (((hasDerivAt_pow 2 y).sub_const (1 / (2 * ω))).mul (ground_deriv ω y)).congr_deriv ?_; simp; ring
    have h1 : deriv (pairSt ω) = fun y => (2 * y - ω * y * (y ^ 2 - 1 / (2 * ω))) * ground ω y := funext fun y => (h0 y).deriv
    have h2 : HasDerivAt (fun y => (2 * y - ω * y * (y ^ 2 - 1 / (2 * ω))) * ground ω y)
        (((2 - ω * (y ^ 2 - 1 / (2 * ω)) - ω * y * (2 * y)) - ω * y * (2 * y - ω * y * (y ^ 2 - 1 / (2 * ω)))) * ground ω y) y := by
      have a1 : HasDerivAt (fun y : ℝ => 2 * y - ω * y * (y ^ 2 - 1 / (2 * ω))) (2 - ω * (y ^ 2 - 1 / (2 * ω)) - ω * y * (2 * y)) y := by
        refine (((hasDerivAt_id y).const_mul 2).sub (((hasDerivAt_id y).const_mul ω).mul ((hasDerivAt_pow 2 y).sub_const (1 / (2 * ω))))).congr_deriv ?_
        simp; ring
      refine (a1.mul (ground_deriv ω y)).congr_deriv ?_; ring
    rw [h1, h2.deriv]
    unfold pairSt; field_simp; ring

/-- the energy of an eigenvector `ψ` of `−½∂² + ½ω²y²` that does not vanish at the origin, read there -/
noncomputable def energyAt (ψ : ℝ → ℝ) : ℝ := -(1 / 2) * deriv (deriv ψ) 0 / ψ 0

theorem energy_ground {ω : ℝ} (hω : 0 < ω) : energyAt (ground ω) = ω / 2 := by
  have h := (pair_state hω).2.2.2.1 0
  have h0 : ground ω 0 ≠ 0 := (Real.exp_pos _).ne'
  unfold energyAt; rw [div_eq_iff h0]; linarith

theorem energy_pair {ω : ℝ} (hω : 0 < ω) : energyAt (pairSt ω) = ω / 2 + 2 * ω := by
  have h := (pair_state hω).2.2.2.2 0
  have h0 : pairSt ω 0 ≠ 0 := by
    unfold pairSt; refine mul_ne_zero ?_ (Real.exp_pos _).ne'
    have : 0 < 1 / (2 * ω) := by positivity
    rw [zero_pow two_ne_zero, zero_sub]; exact (neg_neg_of_pos this).ne
  unfold energyAt; rw [div_eq_iff h0]; linarith

/-- the resolved weight of the pair state of frequency `ω`, `‖Qy²ψ₀‖²/((E₂ − E₀) − ε)`, below the pair threshold -/
noncomputable def pairWeight (ω ε : ℝ) : ℝ := (∫ y, pairSt ω y ^ 2) / (∫ y, ground ω y ^ 2) / (energyAt (pairSt ω) - energyAt (ground ω) - ε)

theorem pairWeight_eq {ω : ℝ} (hω : 0 < ω) (ε : ℝ) : pairWeight ω ε = 1 / 2 * (1 / (ω ^ 2 * (2 * ω - ε))) := by
  obtain ⟨-, h1, h2, -⟩ := pair_state hω
  unfold pairWeight
  rw [energy_ground hω, energy_pair hω, h1, mul_div_assoc, div_self h2.ne', show ω / 2 + 2 * ω - ω / 2 - ε = 2 * ω - ε by ring, mul_one, div_div, one_div_mul_one_div]
  congr 1; ring

/-! ### the stored quartic of the trace–shear record -/

/-- the unit vector of the homogeneous trace line -/
noncomputable def traceB : Matrix (Fin 3) (Fin 3) ℝ := (1 / √3) • 1
/-- the coupling of the trace channel: the injection `⟨b, E⟩` against the natural volume `½ tr E` -/
noncomputable def traceQ (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := trace (traceB * E) * (1 / 2 * trace E)

/-- **The source of the trace channel is the differential of its coupling**, `tr E`. -/
theorem trace_source (E : Matrix (Fin 3) (Fin 3) ℝ) : HasDerivAt (fun t : ℝ => traceQ (E + t • traceB)) (trace E) 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : √3 ≠ 0 := by positivity
  have e : ∀ t : ℝ, traceQ (E + t • traceB) = trace E ^ 2 / (2 * √3) + t * trace E + t ^ 2 * (√3 / 2) := fun t => by
    unfold traceQ traceB
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp; push_cast
    linear_combination (-(2 * √3 * t * trace E) - t ^ 2 * (√3 ^ 2 + 3)) * h3
  simp_rw [e]
  have := (((hasDerivAt_id (0 : ℝ)).mul_const (trace E)).const_add (trace E ^ 2 / (2 * √3))).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (√3 / 2))
  refine this.congr_deriv ?_; simp

/-- the trace–shear record with the shear weight `w`: the square of the source of the trace channel, the differential
of its coupling along the retained line, plus `w` times the square norm of the shear. By Schur's lemma an
`O(3)`-invariant record on `Sym²(ℝ³) = 𝟏 ⊕ 𝟓` is a combination of the square of the trace slot and of the shear norm
(cited); the weight of the shear is the factor of the Riesz map of the comparison on `𝟓` (`CellStorage.oneShear`). -/
noncomputable def recordQ (w : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  deriv (fun t : ℝ => traceQ (E + t • traceB)) 0 ^ 2 + w * trace (traceFree E * (traceFree E)ᵀ)

theorem recordQ_eq (E : Matrix (Fin 3) (Fin 3) ℝ) :
    recordQ 1 E = trace E ^ 2 + trace (traceFree E * (traceFree E)ᵀ) := by
  rw [recordQ, (trace_source E).deriv, one_mul]

/-- **The least storage of a scalar datum** `q` on a port with the determination `u ↦ ⟨d, u⟩` is `q²/(2‖d‖²)`. -/
theorem least_storage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : H} (hd : d ≠ 0) (q : ℝ) :
    IsLeast ((fun u : H => 1 / 2 * ‖u‖ ^ 2) '' {u | inner ℝ d u = q}) (1 / (2 * ‖d‖ ^ 2) * q ^ 2) := by
  have h0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  constructor
  · refine ⟨(q / ‖d‖ ^ 2) • d, ?_, ?_⟩
    · show inner ℝ d ((q / ‖d‖ ^ 2) • d) = q
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    · show 1 / 2 * ‖(q / ‖d‖ ^ 2) • d‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp
  · rintro _ ⟨u, hu, rfl⟩
    have h1 := abs_real_inner_le_norm d u
    rw [show inner ℝ d u = q from hu] at h1
    have h2 : q ^ 2 ≤ (‖d‖ * ‖u‖) ^ 2 := by rw [← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    show _ ≤ 1 / 2 * ‖u‖ ^ 2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- the least energy that stores the datum `q` on the port `d` -/
noncomputable def leastE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : H) (q : ℝ) : ℝ := sInf ((fun u : H => 1 / 2 * ‖u‖ ^ 2) '' {u | inner ℝ d u = q})

theorem leastE_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : H} (hd : d ≠ 0) (q : ℝ) : leastE d q = 1 / (2 * ‖d‖ ^ 2) * q ^ 2 := (least_storage hd q).csInf_eq

/-- **The storage of the cell of the world `𝒲`**: at each of its eight sites the record is stored on a scalar port, with the least energy. -/
structure CellStorage (𝒲 : World) where
  H : Type
  [ng : NormedAddCommGroup H]
  [ip : InnerProductSpace ℝ H]
  d : (Fin 3 → Bool) → H
  ne : ∀ c, d c ≠ 0
  /-- no recorded datum distinguishes the sites by the energy that stores a unit datum -/
  sites : (factorWorld 𝒲.B fun c => leastE (d c) 1).Part 𝒲
  /-- the weight of the shear in the record -/
  shearW : ℝ
  /-- **The shear enters with the Riesz map of the comparison** (Paper III, Theorem «trace–shear source», proof of
  (i)): an equivariant map `𝟓 → 𝟓` is a multiple of the identity, the Riesz map of the frame-record comparison on `𝟓`
  is the identity, and a factor other than one would replace `I_𝟓` by another response operator. The alternative is
  excluded by the postulate (exclusion, not a derived reading). -/
  oneShear : (factorWorld 𝒲.B fun b : Bool => if b then shearW else 1).Part 𝒲

attribute [local instance] CellStorage.ng CellStorage.ip

/-- the stored energy of a homogeneous field with the retained trace `τ₀` and the fast components `μ Y_σ`; the characters are normalized, `w_σ(c)/√8` -/
noncomputable def CellStorage.energy {𝒲 : World} (S : CellStorage 𝒲) (τ₀ : ℝ) (Y : Fast → Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) : ℝ :=
  ∑ c, leastE (S.d c) (recordQ S.shearW ((1 / √8) • (τ₀ • traceB + μ • ∑ σ : Fast, walsh σ.1 c • Y σ)))

theorem walsh_parseval (f : Fast → ℝ) : ∑ c, (∑ σ : Fast, walsh σ.1 c * f σ) ^ 2 = 8 * ∑ σ, f σ ^ 2 := by
  have h1 : ∀ c, (∑ σ : Fast, walsh σ.1 c * f σ) ^ 2 = ∑ σ : Fast, ∑ τ : Fast, f σ * f τ * (walsh σ.1 c * walsh τ.1 c) := fun c => by
    rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, QEG.Gravity.Atlas.walsh_orthogonal]
  rw [Finset.sum_eq_single σ (fun τ _ h => by rw [ite_eq_right fun h' => h (Subtype.ext h'.symm), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  ring

/-- the orthonormal components of a symmetric field: the trace component (`none`) and the five shear components -/
noncomputable def comp : Option (Fin 5) → Matrix (Fin 3) (Fin 3) ℝ → ℝ
  | none, E => trace E / √3
  | some a, E => ![(E 0 0 - E 1 1) / √2, (E 0 0 + E 1 1 - 2 * E 2 2) / √6, √2 * E 0 1, √2 * E 0 2, √2 * E 1 2] a

theorem comp_shear {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : Eᵀ = E) : trace (traceFree E * (traceFree E)ᵀ) = ∑ a : Fin 5, comp (some a) E ^ 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h01 : E 1 0 = E 0 1 := by simpa using congrFun (congrFun hE 0) 1
  have h02 : E 2 0 = E 0 2 := by simpa using congrFun (congrFun hE 0) 2
  have h12 : E 2 1 = E 1 2 := by simpa using congrFun (congrFun hE 1) 2
  simp only [Fin.sum_univ_five, comp, trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, traceFree, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp [h01, h02, h12, div_pow, mul_pow]
  ring

theorem comp_sum (o : Option (Fin 5)) (f : Fast → ℝ) (Y : Fast → Matrix (Fin 3) (Fin 3) ℝ) : comp o (∑ σ, f σ • Y σ) = ∑ σ, f σ * comp o (Y σ) := by
  have e : ∀ i j, (∑ σ, f σ • Y σ) i j = ∑ σ, f σ * Y σ i j := fun i j => by simp [Matrix.sum_apply]
  rcases o with _ | a
  · simp only [comp, trace_sum, trace_smul, smul_eq_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  · fin_cases a <;> simp only [comp, e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div] <;>
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- the values of the vertices, found in `vertex_eq` -/
noncomputable def vertexVal (c₄ : ℝ) : Option (Fin 5) → ℝ
  | none => c₄ * (54 / 8)
  | some _ => c₄ * (6 / 8)

theorem CellStorage.coeff {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : CellStorage 𝒲) (c : Fin 3 → Bool) : 1 / (2 * ‖S.d c‖ ^ 2) = 1 / (2 * ‖S.d fun _ => false‖ ^ 2) := by
  have h : leastE (S.d c) 1 = leastE (S.d fun _ => false) 1 := one_factor (S.sites.single h𝒲) _ _
  rw [leastE_eq (S.ne _), leastE_eq (S.ne _)] at h
  simpa using h

/-- **The vertices of the stored quartic**: the part with two retained and two fast legs is `c₄ τ₀² Σ_σ (54 y_σ² + 6 |S_σ|²)/8`. The numbers `54 = 6·9` and `6` are those of the ray `(9, 6, 1)` of `(3τ² + |S|²)²`. -/
theorem stored_quartic {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : CellStorage 𝒲) (τ₀ : ℝ) (Y : Fast → Matrix (Fin 3) (Fin 3) ℝ) (hY : ∀ σ, (Y σ)ᵀ = Y σ) : ∃ a b d e : ℝ, ∀ μ : ℝ,
    S.energy τ₀ Y μ = a + b * μ + τ₀ ^ 2 * (∑ σ, ∑ o, vertexVal (1 / (2 * ‖S.d fun _ => false‖ ^ 2)) o * comp o (Y σ) ^ 2) * μ ^ 2 + d * μ ^ 3 + e * μ ^ 4 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := by positivity
  have h80 : √8 ≠ 0 := by positivity
  set c₄ := 1 / (2 * ‖S.d fun _ => false‖ ^ 2) with hc₄
  have hW : S.shearW = 1 := by
    have h := one_factor (S.oneShear.single h𝒲) true false
    simpa only [if_true, Bool.false_eq_true, if_false] using h
  let F : (Fin 3 → Bool) → Matrix (Fin 3) (Fin 3) ℝ := fun c => ∑ σ : Fast, walsh σ.1 c • Y σ
  have hF : ∀ c, (F c)ᵀ = F c := fun c => by simp only [F, transpose_sum, transpose_smul, hY]
  let T : (Fin 3 → Bool) → ℝ := fun c => comp none (F c)
  let A : (Fin 3 → Bool) → ℝ := fun c => ∑ a : Fin 5, comp (some a) (F c) ^ 2
  have hT : ∀ c, trace (F c) = √3 * T c := fun c => by simp only [T, comp]; field_simp
  -- the record of the field at a site
  have hrec : ∀ c μ, recordQ 1 ((1 / √8) • (τ₀ • traceB + μ • F c)) = ((√3 * τ₀ + μ * (√3 * T c)) ^ 2 + μ ^ 2 * A c) / 8 := fun c μ => by
    have e1 : trace ((1 / √8) • (τ₀ • traceB + μ • F c)) = 1 / √8 * (√3 * τ₀ + μ * (√3 * T c)) := by
      rw [trace_smul, trace_add, trace_smul, trace_smul, hT]
      simp only [traceB, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp; push_cast; linear_combination (-τ₀) * h3
    have e2 : traceFree ((1 / √8) • (τ₀ • traceB + μ • F c)) = (μ / √8) • traceFree (F c) := by
      unfold traceFree
      rw [e1, hT]
      ext i j
      simp only [traceB, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      field_simp
      linear_combination (-(τ₀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) * h3
    rw [recordQ_eq, e1, e2, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, comp_shear (hF c)]
    simp only [smul_eq_mul]
    show _ = ((√3 * τ₀ + μ * (√3 * T c)) ^ 2 + μ ^ 2 * A c) / 8
    rw [show ∑ a : Fin 5, comp (some a) (F c) ^ 2 = A c from rfl, mul_pow, div_pow, h8]
    have : μ / √8 * (μ / √8 * A c) = μ ^ 2 * A c / 8 := by
      rw [show μ / √8 * (μ / √8 * A c) = μ ^ 2 * A c / √8 ^ 2 by field_simp, h8]
    rw [this]; ring
  have hsum : ∀ o, ∑ c, comp o (F c) ^ 2 = 8 * ∑ σ, comp o (Y σ) ^ 2 := fun o => by
    rw [← walsh_parseval]; exact Finset.sum_congr rfl fun c _ => by rw [comp_sum]
  have hA : ∑ c, A c = 8 * ∑ σ, ∑ a : Fin 5, comp (some a) (Y σ) ^ 2 := by
    simp only [A]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Fast)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => hsum _
  have hTT : ∑ c, T c ^ 2 = 8 * ∑ σ, comp none (Y σ) ^ 2 := hsum none
  refine ⟨∑ _c : Fin 3 → Bool, c₄ / 64 * (9 * τ₀ ^ 4), ∑ c, c₄ / 64 * (36 * τ₀ ^ 3 * T c), ∑ c, c₄ / 64 * (12 * τ₀ * T c * (3 * T c ^ 2 + A c)), ∑ c, c₄ / 64 * (3 * T c ^ 2 + A c) ^ 2, fun μ => ?_⟩
  have hV : τ₀ ^ 2 * (∑ σ, ∑ o, vertexVal c₄ o * comp o (Y σ) ^ 2) = ∑ c, c₄ / 64 * (54 * τ₀ ^ 2 * T c ^ 2 + 6 * τ₀ ^ 2 * A c) := by
    have e1 : ∑ σ, ∑ o, vertexVal c₄ o * comp o (Y σ) ^ 2 = c₄ * (54 / 8) * ∑ σ, comp none (Y σ) ^ 2 + c₄ * (6 / 8) * ∑ σ, ∑ a : Fin 5, comp (some a) (Y σ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.sum_option, Finset.mul_sum]; rfl
    have e2 : ∑ c, c₄ / 64 * (54 * τ₀ ^ 2 * T c ^ 2 + 6 * τ₀ ^ 2 * A c) = c₄ / 64 * (54 * τ₀ ^ 2 * ∑ c, T c ^ 2 + 6 * τ₀ ^ 2 * ∑ c, A c) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [e1, e2, hTT, hA]; ring
  rw [hV]
  unfold CellStorage.energy
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [leastE_eq (S.ne c), S.coeff h𝒲 c, ← hc₄, hW, show recordQ _ _ = _ from hrec c μ]
  have h34 : √3 ^ 4 = 9 := by rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3]; norm_num
  have : ((√3 * τ₀ + μ * (√3 * T c)) ^ 2 + μ ^ 2 * A c) = 3 * (τ₀ + μ * T c) ^ 2 + μ ^ 2 * A c := by linear_combination ((τ₀ + μ * T c) ^ 2) * h3
  rw [this]; ring

/-- the unit fields of the trace and of the five shear components -/
noncomputable def unitField : Option (Fin 5) → Matrix (Fin 3) (Fin 3) ℝ
  | none => traceB
  | some a => ![(1 / √2) • !![1, 0, 0; 0, -1, 0; 0, 0, 0], (1 / √6) • !![1, 0, 0; 0, 1, 0; 0, 0, -2], (1 / √2) • !![0, 1, 0; 1, 0, 0; 0, 0, 0], (1 / √2) • !![0, 0, 1; 0, 0, 0; 1, 0, 0],
      (1 / √2) • !![0, 0, 0; 0, 0, 1; 0, 1, 0]] a

theorem unitField_symm (o : Option (Fin 5)) : (unitField o)ᵀ = unitField o := by
  rcases o with _ | a
  · simp [unitField, traceB]
  · fin_cases a <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [unitField])

theorem comp_unitField (o o' : Option (Fin 5)) : comp o (unitField o') = if o = o' then 1 else 0 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have n2 : √2 ≠ 0 := by positivity
  have n3 : √3 ≠ 0 := by positivity
  have n6 : √6 ≠ 0 := by positivity
  rcases o with _ | a <;> rcases o' with _ | b
  · simp only [comp, unitField, traceB, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, ite_true]; push_cast; field_simp; linarith
  · fin_cases b <;> simp [comp, unitField, trace, Fin.sum_univ_three] <;> ring
  · fin_cases a <;> simp [comp, unitField, traceB] <;> ring
  · fin_cases a <;> fin_cases b <;> simp [comp, unitField] <;> first | done | (field_simp; nlinarith)

/-- **The vertex** with two retained legs (at `τ₀ = 1`) and two fast legs of the component `o` of the character `σ`: the coefficient of the second order of the stored energy along the unit field. -/
noncomputable def CellStorage.vertex {𝒲 : World} (S : CellStorage 𝒲) (σ : Fast) (o : Option (Fin 5)) : ℝ := 1 / 2 * deriv (deriv (S.energy 1 (Pi.single σ (unitField o)))) 0

theorem vertex_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : CellStorage 𝒲) (σ : Fast) (o : Option (Fin 5)) : S.vertex σ o = vertexVal (1 / (2 * ‖S.d fun _ => false‖ ^ 2)) o := by
  obtain ⟨a, b, d, e, h⟩ := stored_quartic h𝒲 S 1 (Pi.single σ (unitField o)) fun τ => by
    by_cases hτ : τ = σ
    · subst hτ; rw [Pi.single_eq_same]; exact unitField_symm o
    · rw [Pi.single_eq_of_ne hτ, transpose_zero]
  have hV : ∑ τ, ∑ o', vertexVal (1 / (2 * ‖S.d fun _ => false‖ ^ 2)) o' * comp o' ((Pi.single σ (unitField o) : Fast → Matrix (Fin 3) (Fin 3) ℝ) τ) ^ 2 = vertexVal (1 / (2 * ‖S.d fun _ => false‖ ^ 2)) o := by
    have h0 : ∀ o', comp o' (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := fun o' => by rcases o' with _ | a <;> [simp [comp]; (fin_cases a <;> simp [comp])]
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by rw [Pi.single_eq_of_ne hτ]; simp [h0]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    simp [comp_unitField]
  rw [hV] at h
  set V := vertexVal (1 / (2 * ‖S.d fun _ => false‖ ^ 2)) o
  have e1 : S.energy 1 (Pi.single σ (unitField o)) = fun μ => a + b * μ + 1 ^ 2 * V * μ ^ 2 + d * μ ^ 3 + e * μ ^ 4 := funext h
  have d1 : ∀ μ : ℝ, HasDerivAt (fun μ : ℝ => a + b * μ + 1 ^ 2 * V * μ ^ 2 + d * μ ^ 3 + e * μ ^ 4) (b + 2 * V * μ + 3 * d * μ ^ 2 + 4 * e * μ ^ 3) μ := fun μ => by
    refine (((((hasDerivAt_id μ).const_mul b).const_add a).add ((hasDerivAt_pow 2 μ).const_mul (1 ^ 2 * V))).add ((hasDerivAt_pow 3 μ).const_mul d)).add ((hasDerivAt_pow 4 μ).const_mul e) |>.congr_deriv ?_
    simp; ring
  have d2 : HasDerivAt (fun μ : ℝ => b + 2 * V * μ + 3 * d * μ ^ 2 + 4 * e * μ ^ 3) (2 * V) 0 := by
    refine (((((hasDerivAt_id (0 : ℝ)).const_mul (2 * V)).const_add b).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * d))).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * e))).congr_deriv ?_
    simp
  unfold CellStorage.vertex
  rw [e1, show deriv (fun μ : ℝ => a + b * μ + 1 ^ 2 * V * μ ^ 2 + d * μ ^ 3 + e * μ ^ 4) = fun μ => b + 2 * V * μ + 3 * d * μ ^ 2 + 4 * e * μ ^ 3 from funext fun μ => (d1 μ).deriv, d2.deriv]
  ring

/-! ### the fast image and the return -/

/-- the squared weight that the normalization of the trace source removes: the pair states of one unit of the source `s₀ = tr E₀`, `s₀² = (tr b)² τ₀²`, at zero load -/
noncomputable def sourceNorm {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) : ℝ := ∑ σ : Fast, (S.vertex σ none / trace traceB ^ 2) ^ 2 * pairWeight (I.freq σ.1) 0

/-- **The normalized fast image** of the unit retained trace at the load `ε`: one component for each eliminated character and each trace or shear component (`none` is the retained line itself) -/
noncomputable def fastImage {𝒲 : World} (I : Incidence 𝒲) (S : CellStorage 𝒲) (ε : ℝ) : EuclideanSpace ℝ (Option (Fast × Option (Fin 5))) :=
  WithLp.toLp 2 fun o => o.elim 0 fun p => S.vertex p.1 p.2 * √(pairWeight (I.freq p.1.1) ε) / √(sourceNorm I S)

/-- the retained line -/
noncomputable def retained : EuclideanSpace ℝ (Option (Fast × Option (Fin 5))) := EuclideanSpace.single none 1

/-- the bubble ratio of the seven eliminated characters -/
noncomputable def bubbleR (ε : ℝ) : ℝ := (3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) / (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3))

theorem trace_traceB : trace traceB ^ 2 = 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [traceB, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_pow, div_pow, h3]; norm_num

theorem sum_fast (ε : ℝ) : ∑ σ : Fast, pairWeight (√(wt σ.1)) ε = 1 / 2 * ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0), 1 / ((wt σ : ℝ) * (2 * √(wt σ) - ε)) := by
  rw [Finset.mul_sum, ← Finset.sum_subtype_eq_sum_filter]
  refine Finset.sum_bij (fun σ _ => ⟨σ.1, σ.2⟩) ?_ ?_ ?_ ?_
  · intro σ _; simp
  · intro σ _ τ _ h; exact Subtype.ext (congrArg Subtype.val h)
  · intro σ _; exact ⟨⟨σ.1, σ.2⟩, Finset.mem_univ _, rfl⟩
  · intro σ _
    rw [pairWeight_eq (by have := freq_pos σ; linarith)]
    simp only [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **The square norm of the fast image** is `(86/9) R(ε)`, for every load below the pair threshold. -/
theorem fast_gram {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) (S : CellStorage 𝒲) {ε : ℝ} (hε : ε < 2) : inner ℝ (fastImage I S ε) (fastImage I S ε) = 86 / 9 * bubbleR ε := by
  set c₄ := 1 / (2 * ‖S.d fun _ => false‖ ^ 2) with hc₄
  have hc : 0 < c₄ := by have := norm_pos_iff.2 (S.ne fun _ => false); positivity
  have hv : ∀ σ o, S.vertex σ o = vertexVal c₄ o := fun σ o => vertex_eq h𝒲 S σ o
  have hfr : ∀ σ, I.freq σ = √(wt σ) := freq_eq h𝒲 I
  have hP : ∀ σ : Fast, ∀ e < 2, 0 < pairWeight (√(wt σ.1)) e := fun σ e he => by
    have h1 := freq_pos σ
    rw [pairWeight_eq (by linarith)]
    have : 0 < 2 * √(wt σ.1 : ℝ) - e := by linarith
    positivity
  have hne : (Finset.univ : Finset Fast).Nonempty := ⟨⟨fun _ => true, by decide⟩, Finset.mem_univ _⟩
  have hB0 : 0 < ∑ σ : Fast, pairWeight (√(wt σ.1)) 0 := Finset.sum_pos (fun σ _ => hP σ 0 (by norm_num)) hne
  have hN : sourceNorm I S = (c₄ * (18 / 8)) ^ 2 * ∑ σ : Fast, pairWeight (√(wt σ.1)) 0 := by
    unfold sourceNorm; rw [trace_traceB, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [hv, hfr]; simp only [vertexVal]; ring
  have hN0 : 0 < sourceNorm I S := by rw [hN]; positivity
  have h1 : inner ℝ (fastImage I S ε) (fastImage I S ε) = ∑ σ : Fast, ∑ o, vertexVal c₄ o ^ 2 * pairWeight (√(wt σ.1)) ε / sourceNorm I S := by
    rw [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_prod_type]
    simp only [fastImage, Option.elim_none, Option.elim_some, inner_zero_left, zero_add]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun o _ => ?_
    rw [hv, hfr, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt (hP σ ε hε).le, Real.sq_sqrt hN0.le]
  have h2 : ∑ σ : Fast, ∑ o, vertexVal c₄ o ^ 2 * pairWeight (√(wt σ.1)) ε / sourceNorm I S = c₄ ^ 2 * (54 ^ 2 + 5 * 6 ^ 2) / 64 / sourceNorm I S * ∑ σ : Fast, pairWeight (√(wt σ.1)) ε := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_option]; simp only [vertexVal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [h1, h2, hN]
  have h3 := bubble_ratio ε
  have h4 : (∑ σ : Fast, pairWeight (√(wt σ.1)) ε) / (∑ σ : Fast, pairWeight (√(wt σ.1)) 0) = bubbleR ε := by
    rw [sum_fast, sum_fast, mul_div_mul_left _ _ (by norm_num)]; exact h3
  rw [← h4]
  field_simp
  ring

/-- the space of the retained line and the fast components -/
abbrev RetSp := EuclideanSpace ℝ (Option (Fast × Option (Fin 5)))

/-- the enlarged rank-one generator `Σ = |v⟩⟨v|` -/
noncomputable def rankOne (v : RetSp) : Module.End ℝ RetSp := (LinearMap.toSpanSingleton ℝ RetSp v) ∘ₗ (innerₛₗ ℝ v)

/-- **The Cayley transform** `(1 − zΣ)(1 + zΣ)⁻¹` of the generator -/
noncomputable def cayley (z : ℝ) (v : RetSp) : Module.End ℝ RetSp := (1 - z • rankOne v) * Ring.inverse (1 + z • rankOne v)

theorem cayley_eq {z : ℝ} (hz : 0 ≤ z) (v x : RetSp) : cayley z v x = x - (2 * z / (1 + z * inner ℝ v v) * inner ℝ v x) • v := by
  have e : ∀ x, rankOne v x = (inner ℝ v x : ℝ) • v := fun x => rfl
  let K : Module.End ℝ RetSp := 1 - (2 * z / (1 + z * inner ℝ v v)) • rankOne v
  have h1 : K * (1 + z • rankOne v) = 1 - z • rankOne v := by
    refine LinearMap.ext fun x => ?_
    have h := (QEG.Gravity.Cayley.cayley_transfer v x z hz).1
    show (x + z • rankOne v x) - (2 * z / (1 + z * inner ℝ v v)) • rankOne v (x + z • rankOne v x) = x - z • rankOne v x
    simp only [e, smul_smul]
    exact h
  have hinj : Function.Injective (1 + z • rankOne v : Module.End ℝ RetSp) := (injective_iff_map_eq_zero _).2 fun x hx => by
    refine (QEG.Gravity.Cayley.cayley_transfer v x z hz).2 ?_
    have hx' : x + z • rankOne v x = 0 := hx
    rwa [e, smul_smul] at hx'
  have hu : IsUnit (1 + z • rankOne v : Module.End ℝ RetSp) := (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have h2 : cayley z v = K := by unfold cayley; rw [← h1, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  rw [h2]
  show x - (2 * z / (1 + z * inner ℝ v v)) • rankOne v x = _
  rw [e, smul_smul]

/-- **The leak of a history subcell** (Paper III, Supplementary Theorem «One-sided Schur tangent of the primitive
history channel», Equation (local Schur relation)): the one-pass map `L_z = z` pulled to the history interval is the
constant section `t ↦ z`; a subcell `[0, δ]` leaks of a retained amplitude `y` the determination of the section `z y`
on the subcell: the limit of the determinations `Pm` of the continuous profiles `z y · ramp δ n`, which decrease to
`z y` times the indicator of the subcell (`ramp`, `subcellDet`). The depth `δ` enters only through the subcell. -/
noncomputable def subcellLeak (Pm : C(unitInterval, ℝ) →L[ℝ] ℝ) (z δ y : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Pm ((z * y) • ramp δ n)

/-- the leak is `δ z y` for a determination that is the integral over the history interval -/
theorem subcellLeak_of_meanP {Pm : C(unitInterval, ℝ) →L[ℝ] ℝ} (hPm : ∀ f, Pm f = meanP f) (z : ℝ) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (y : ℝ) : subcellLeak Pm z δ y = δ * z * y := by
  unfold subcellLeak
  simp_rw [map_smul, hPm, smul_eq_mul]
  have := (tendsto_meanP_ramp h0 h1).const_mul (z * y)
  rw [this.limUnder_eq]; ring

/-- **The leak of a subcell of the world is `δ z y`**, derived from the determination of the world
(`history_unique`, through `subcellLeak_of_meanP`): the determination of the subcell is its depth (`subcellDet_eq`). -/
theorem subcellLeak_subcell {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (H : HistoryReading 𝒲) (z : ℝ) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (y : ℝ) : subcellLeak H.P z δ y = δ * z * y :=
  subcellLeak_of_meanP (history_unique h𝒲 H) z h0 h1 y

/-- **The transfer density** (Paper III, Supplementary Theorem «Generator transfer density induced by the Schur
tangent»): the weight transferred on a subcell `[0, δ]` per unit retained amplitude is `z δ = ∫₀^δ z dt`. -/
theorem transfer_density {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (H : HistoryReading 𝒲) (z : ℝ) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : subcellLeak H.P z δ 1 = ∫ _t in (0 : ℝ)..δ, z := by
  rw [subcellLeak_subcell h𝒲 H z h0 h1, intervalIntegral.integral_const]; simp

/-- **The balance at a history subcell**: a subcell of depth `δ` retains the fraction `ret δ` of the amplitude that
enters it, and what enters is what it retains together with its leak (`subcellLeak`). A presentation is an amount `x`
entering the subcell, read either as given or as the retained amplitude together with its leak; both are described by
the incoming amount, and nothing else is recorded of the subcell. -/
noncomputable def leakWorld (Bearer : Type) (z : ℝ) (ret : ℝ → ℝ) (Pm : C(unitInterval, ℝ) →L[ℝ] ℝ) : World where
  B := Bearer
  ι := {δ : ℝ // 0 ≤ δ ∧ δ ≤ 1 ∧ 1 + δ * z ≠ 0}
  X _ := ℝ × Bool
  D _ := ℝ
  desc _ p := p.1
  O δ p := if p.2 then p.1 else ret δ.1 * p.1 + subcellLeak Pm z δ.1 (ret δ.1 * p.1)

/-- **The retained fraction of a subcell is `(1 + δz)⁻¹`**, from the postulate on the balance `leakWorld` and the
leak of the subcell, for a determination that is the integral over the interval (in the carrier, `history_unique`). -/
theorem retain_eq {B : Type} {z : ℝ} {ret : ℝ → ℝ} {Pm : C(unitInterval, ℝ) →L[ℝ] ℝ} (hPm : ∀ f, Pm f = meanP f)
    (h : (leakWorld B z ret Pm).SingleSubstrate) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hz : 1 + δ * z ≠ 0) : ret δ = (1 + δ * z)⁻¹ := by
  have h1 := World.no_uncaused_difference h ⟨δ, hδ, hδ1, hz⟩ (x := ((1 : ℝ), true)) (y := ((1 : ℝ), false)) rfl
  simp only [leakWorld, if_true, Bool.false_eq_true, if_false, mul_one, subcellLeak_of_meanP hPm z hδ hδ1] at h1
  rw [eq_comm, inv_eq_iff_eq_inv, eq_comm]
  have hr : ret δ ≠ 0 := fun h0 => by rw [h0] at h1; norm_num at h1
  field_simp
  linear_combination h1

/-- **The rate is `z`** (Paper III, Supplementary Lemma «Reparametrization invariance and amplitude balance of the unit
history rate», (ii)): a survival `e^{−λzt}` agreeing with the survival of the composed subcells for all depths has
`λ = 1` when `z ≠ 0`. -/
theorem rate_unique {z lam : ℝ} (hz : z ≠ 0) (h : ∀ t : ℝ, exp (-(lam * z * t)) = survives z t) : lam = 1 := by
  have := h 1
  rw [survives_eq, Real.exp_eq_exp] at this
  have : (lam - 1) * z = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 hz

/-- the reading of the subcells is consistent: the fraction `(1 + δz)⁻¹` satisfies the postulate -/
theorem leak_single {B : Type} (hB : ∃ b : B, ∀ c, c = b) (z : ℝ) {Pm : C(unitInterval, ℝ) →L[ℝ] ℝ}
    (hPm : ∀ f, Pm f = meanP f) : (leakWorld B z (fun δ => (1 + δ * z)⁻¹) Pm).SingleSubstrate := by
  refine World.singleSubstrate_iff.2 ⟨hB, ?_⟩
  intro i p q hpq
  have hz : 1 + i.1 * z ≠ 0 := i.2.2.2
  have hxy : p.1 = q.1 := hpq
  have key : ∀ x : ℝ, (1 + i.1 * z)⁻¹ * x + subcellLeak Pm z i.1 ((1 + i.1 * z)⁻¹ * x) = x := fun x => by
    rw [subcellLeak_of_meanP hPm z i.2.1 i.2.2.1]; field_simp
  rcases p with ⟨x, b⟩
  rcases q with ⟨y, b'⟩
  change x = y at hxy
  subst hxy
  cases b <;> cases b' <;> simp [leakWorld, key]

/-- **The profile of the retained amplitude over the history interval**: at depth `t`, the limit of the amplitude
retained after `n` equal subcells, `retain (t/n) ^ n`, when these limits exist and form a continuous profile. -/
noncomputable def profile (retain : ℝ → ℝ) : C(unitInterval, ℝ) :=
  open Classical in if h : ∃ f : C(unitInterval, ℝ), ∀ t : unitInterval,
      Filter.Tendsto (fun n : ℕ => retain ((t : ℝ) / n) ^ n) Filter.atTop (nhds (f t)) then h.choose else 0

/-- **An endomorphism that commutes with every isometry of a finite-dimensional inner product space is a homothety**
(standard linear algebra: the reflection in the hyperplane orthogonal to `u` has `ℝ u` as its `−1` eigenspace, so the
endomorphism keeps every line, and an endomorphism that keeps every line is a multiple of the identity). -/
theorem commute_isometries_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (h : ∀ U : E ≃ₗᵢ[ℝ] E, ∀ x, A (U x) = U (A x)) : ∃ c : ℝ, A = c • 1 := by
  apply LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
  intro u hli
  set K := (ℝ ∙ u)ᗮ
  have hR : K.reflection (A u) = -(A u) := by
    rw [← h, Submodule.reflection_orthogonalComplement_singleton_eq_neg, map_neg]
  have hP : K.starProjection (A u) = 0 := by
    rw [Submodule.reflection_apply] at hR
    have h2 : (2:ℕ) • K.starProjection (A u) = 0 := by
      have := congrArg (· + A u) hR; simpa using this
    rw [two_nsmul] at h2
    have : (2:ℝ) • K.starProjection (A u) = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have hmem : A u ∈ Kᗮ := by rwa [Submodule.starProjection_apply_eq_zero_iff] at hP
  rw [Submodule.orthogonal_orthogonal] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have := LinearIndependent.pair_iff.1 hli c (-1)
  simp [hc] at this

/-- the rank-one generator applied to `x` is `⟨v, x⟩ v` -/
theorem rankOne_apply (v x : RetSp) : rankOne v x = inner ℝ v x • v := rfl

/-- **The eliminated contribution of the positive Schur relation** on the boundary trace `x`: `−½ ⟨x, z Σ x⟩`, the
value of the quadratic boundary functional at the stationary eliminated variable (Paper III, Proposition «Primitive
Cayley transfer», Equation (Schur boundary functional); the Schur complement, standard). -/
noncomputable def eliminated (z : ℝ) (v x : RetSp) : ℝ := -(1 / 2 * inner ℝ x (z • rankOne v x))

/-- **The returned-side effort** of the boundary trace `x`: `y = z Σ x`. -/
noncomputable def effort (z : ℝ) (v x : RetSp) : RetSp := z • rankOne v x

/-- **The effort is the conormal response of the eliminated contribution** with the returned-side orientation
(Paper III, proof of the Cayley transfer: «Its derivative in `x` is the conormal response `−Σ_P x`, which is `+Σ_P x`
with the returned-side orientation»): the gradient of `eliminated z v` at `x` is `−y`. -/
theorem effort_conormal (z : ℝ) (v x : RetSp) : HasGradientAt (eliminated z v) (-effort z v x) x := by
  have he : eliminated z v = fun x => -(z / 2) * inner ℝ v x ^ 2 := by
    funext x; simp only [eliminated, rankOne_apply, inner_smul_right, real_inner_comm x v]; ring
  rw [he, hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun x : RetSp => inner ℝ v x) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt
  have h2 := (h1.pow 2).const_mul (-(z / 2))
  convert h2 using 1
  ext w
  simp only [effort, rankOne_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  push_cast; ring

/-- **The reversal of the boundary orientation** on the pairs `(x, y)`, trace and Riesz image of the conormal
momentum (Paper III, Equation (boundary involution)): `ℐ(x, y) = (x, −y)`. -/
def reversal (p : RetSp × RetSp) : RetSp × RetSp := (p.1, -p.2)

/-- **A directed amplitude of the boundary pair**: a linear map of the pairs `(x, y)` to the retained space, built from
the boundary structure alone, the Gram metric of the trace and of the Riesz image of its momentum and the presymplectic
pairing; so it commutes with every isometry of the Gram metric acting on trace and momentum together, which keeps that
structure. The outgoing amplitude is the incoming one composed with the reversal (the two amplitudes are exchanged by
`ℐ`). -/
structure DirectedAmplitude where
  L : RetSp × RetSp →ₗ[ℝ] RetSp
  natural : ∀ U : RetSp ≃ₗᵢ[ℝ] RetSp, ∀ x y, L (U x, U y) = U (L (x, y))

namespace DirectedAmplitude

/-- **A directed amplitude is a combination `a x + b y`** with real coefficients (`commute_isometries_scalar` on its
two legs): the Riesz map has identified the momentum with the retained space, and the isometries leave no other
operator. -/
theorem scalar (u : DirectedAmplitude) : ∃ a b : ℝ, ∀ x y, u.L (x, y) = a • x + b • y := by
  obtain ⟨a, ha⟩ := commute_isometries_scalar (u.L ∘ₗ LinearMap.inl ℝ RetSp RetSp) fun U x => by
    simpa using u.natural U x 0
  obtain ⟨b, hb⟩ := commute_isometries_scalar (u.L ∘ₗ LinearMap.inr ℝ RetSp RetSp) fun U y => by
    simpa using u.natural U 0 y
  refine ⟨a, b, fun x y => ?_⟩
  have hx := LinearMap.congr_fun ha x
  have hy := LinearMap.congr_fun hb y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.smul_apply, Module.End.one_apply] at hx hy
  rw [← hx, ← hy, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

end DirectedAmplitude

/-- **The boundary pair of the retained channel** (Paper III, Proposition «Primitive Cayley transfer forced by the
carrier boundary pair»): the retained boundary trace `x` and its returned-side effort `y = z Σ x` (`effort`, the conormal
response of the eliminated block, `effort_conormal`), with `Σ = v v*` the generator of the channel and `z` its scalar
matrix element. The boundary metric on trace and momentum is `g ⊕ λ g⁻¹`, `λ` the weight of the dual line relative to the
Gram weight `1` of the line. The directed amplitudes are a pair exchanged by the reversal, orthonormal in the boundary
metric, the incoming one oriented along the returned-side effort; the transfer of the channel takes the incoming
amplitude to the outgoing one. The amplitudes themselves are derived (`incoming_eq`). -/
structure BoundaryTransfer (𝒲 : World) (z : ℝ) (v : RetSp) where
  dualWeight : ℝ
  /-- **The weight of the dual line is not recorded** (Paper III, proof of the Cayley transfer; Paper I, Corollary 3.5):
  a weight `λ ≠ 1` would be a relative scalar between the retained line and its dual that no carrier datum
  distinguishes. The alternative `λ ≠ 1` is excluded by the postulate (exclusion, not a derived reading). -/
  oneWeight : (factorWorld 𝒲.B fun b : Bool => if b then dualWeight else 1).Part 𝒲
  /-- the incoming directed amplitude; the outgoing one is `incoming ∘ ℐ` -/
  incoming : DirectedAmplitude
  /-- the incoming and outgoing amplitudes are an orthonormal pair for the boundary metric `g ⊕ λ g⁻¹` -/
  orthonormal : ∀ x y, ‖incoming.L (x, y)‖ ^ 2 + ‖incoming.L (reversal (x, y))‖ ^ 2 = ‖x‖ ^ 2 + dualWeight * ‖y‖ ^ 2
  /-- the incoming amplitude is oriented along the returned-side effort (Paper III: the conormal response `−Σ_P x` «is
  `+Σ_P x` with the returned-side orientation»): its trace and momentum parts have one sign -/
  oriented : ∀ x, 0 ≤ inner ℝ (incoming.L (x, 0)) (incoming.L (0, x))
  /-- the transfer of the channel, a linear map of the retained space -/
  transfer : RetSp →ₗ[ℝ] RetSp
  /-- it takes the incoming amplitude of the boundary pair `(x, z Σ x)` to the outgoing one -/
  carries : ∀ x, transfer (incoming.L (x, effort z v x)) = incoming.L (reversal (x, effort z v x))

namespace BoundaryTransfer

/-- **The directed amplitudes are `(x ± y)/√2`**, up to a common sign (Paper III, Equation (boundary waves)), from the
postulate: the dual weight is `1` (`oneWeight`), the amplitude is `a x + b y` (`DirectedAmplitude.scalar`), the
orthonormality at `y = 0` and at `x = 0` gives `2a² = 1` and `2b² = λ = 1`, and the orientation gives `ab > 0`, so
`b = a` with `a² = 1/2`. -/
theorem incoming_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {z : ℝ} {v : RetSp} (T : BoundaryTransfer 𝒲 z v) :
    T.dualWeight = 1 ∧ ∃ a : ℝ, a ^ 2 = 1 / 2 ∧ ∀ x y, T.incoming.L (x, y) = a • (x + y) := by
  have hlam : T.dualWeight = 1 := by
    have h := one_factor (T.oneWeight.single h𝒲) true false
    simpa only [if_true, Bool.false_eq_true, if_false] using h
  refine ⟨hlam, ?_⟩
  obtain ⟨a, b, hab⟩ := T.incoming.scalar
  obtain ⟨e, he⟩ : ∃ e : RetSp, ‖e‖ = 1 := ⟨EuclideanSpace.single none 1, by simp⟩
  have h1 := T.orthonormal e 0
  have h2 := T.orthonormal 0 e
  have h3 := T.oriented e
  simp only [reversal, neg_zero, hab, smul_zero, add_zero, zero_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he,
    smul_neg, norm_neg, norm_zero, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hlam] at h1 h2 h3
  have ha : a ^ 2 = 1 / 2 := by nlinarith
  have hb : b ^ 2 = 1 / 2 := by nlinarith
  have hpos : 0 ≤ a * b := by simpa [mul_comm] using h3
  have hba : b = a := by
    have h0 : (b - a) * (b + a) = 0 := by nlinarith
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · have : b = -a := by linarith
      subst this; nlinarith
  refine ⟨a, ha, fun x y => ?_⟩
  rw [hab, hba, smul_add]

/-- **The transfer of the boundary pair is the Cayley transform** `(I − zΣ)(I + zΣ)⁻¹`, from the postulate: the directed
amplitudes are `a(x ± zΣx)` with `a ≠ 0` (`incoming_eq`), so the transfer takes `x + zΣx` to `x − zΣx`; every incoming
amplitude comes from one trace (`I + zΣ` is onto for `z ≥ 0`), and eliminating the trace gives the Cayley transform. -/
theorem transfer_directed {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {z : ℝ} {v : RetSp} (T : BoundaryTransfer 𝒲 z v)
    (x : RetSp) : T.transfer (x + z • rankOne v x) = x - z • rankOne v x := by
  obtain ⟨-, a, ha, hL⟩ := T.incoming_eq h𝒲
  have h := T.carries x
  simp only [hL, reversal, effort, map_smul] at h
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  rw [← sub_eq_add_neg] at h
  exact smul_right_injective RetSp ha0 h

end BoundaryTransfer

/-- **The transfer of the boundary pair is the Cayley transform** `(I − zΣ)(I + zΣ)⁻¹` (Paper III, Equation (primitive
Cayley)), from the postulate: the transfer takes `x + zΣx` to `x − zΣx` (`transfer_directed`), `I + zΣ` is onto for
`z ≥ 0`, and eliminating the trace gives the Cayley transform. -/
theorem transfer_cayley {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {z : ℝ} (hz : 0 ≤ z) {v : RetSp}
    (T : BoundaryTransfer 𝒲 z v) (w : RetSp) : T.transfer w = cayley z v w := by
  have hq : 0 ≤ inner ℝ v v := real_inner_self_nonneg
  have hd : 0 < 1 + z * inner ℝ v v := by positivity
  set c := inner ℝ v w
  set x := w - (z / (1 + z * inner ℝ v v) * c) • v with hx
  have hvx : inner ℝ v x = c / (1 + z * inner ℝ v v) := by
    rw [hx, inner_sub_right, inner_smul_right]; field_simp; ring
  have hin : x + z • rankOne v x = w := by
    rw [rankOne_apply, hvx, smul_smul, hx, sub_add_eq_add_sub, sub_eq_iff_eq_add]
    congr 1; ring_nf
  have h := T.transfer_directed h𝒲 x
  rw [hin] at h
  rw [h, cayley_eq hz, rankOne_apply, hvx, smul_smul, hx, sub_sub, ← add_smul]
  congr 2; ring

/-- **The phase carrier of the world `𝒲`**: the data of the passes, of the loop and of the cell, with their readings (Paper III, Sections 6–8). -/
structure PhaseCarrier (𝒲 : World) where
  /-- the closed phase cell, a unit phase generator, and a normalized injection–determination pair -/
  cell : PhaseCell 𝒲
  ξ : PaperIII.Phase.W
  unitGen : star ξ ⬝ᵥ ξ = 1
  det : PaperIII.Phase.W →ₗ[ℝ] ℝ
  inj : PaperIII.Phase.W
  paired : det inj = 1
  /-- the static field of one unit of flux, as a function of the distance -/
  Φ : ℝ → ℝ
  Φ' : ℝ → ℝ
  field' : ∀ r, 0 < r → HasDerivAt Φ (Φ' r) r
  flux : ∀ r, 0 < r → -(4 * π * r ^ 2 * Φ' r) = 1
  decay : Filter.Tendsto Φ Filter.atTop (nhds 0)
  /-- the storage cell, of radius `R` and weight `κ`, and the amplitude of the field coordinate that stores one unit `κ/R` of work -/
  store : StorageCell 𝒲
  R : ℝ
  R_pos : 0 < R
  ball : store.D = Metric.ball 0 R
  κ : ℝ
  κ_pos : 0 < κ
  unitStore : store.work κ R = κ / R
  unitPos : 0 < store.enclosed R
  /-- the one-pass amplitude of the line, its response in one pass to its source of unit character -/
  pass : ℝ
  /-- **The pass is the composite of its three responses** (Paper III, Theorem «Complete primitive residue set» and
  its proof): the gluing of the cell, the unit-flux Green propagation and the positive determination of the storage
  act in series, and a further scalar multiplier would require another response operator, another source character
  or another determination map. The alternative is excluded by the postulate: a further multiplier would be a scalar
  that no recorded datum distinguishes (exclusion, not a derived reading). -/
  onePass : (factorWorld 𝒲.B fun b : Bool => if b then pass else
    det (cell.Γ (PaperIII.Phase.proj ξ) inj) * Φ 1 * (store.enclosed R / (4 * π * κ))).Part 𝒲
  /-- the retained fraction of a history subcell, as a function of its depth -/
  retain : ℝ → ℝ
  /-- the determination over one history interval -/
  history : HistoryReading 𝒲
  /-- the reading of the history subcells -/
  leak : (leakWorld 𝒲.B pass retain history.P).Part 𝒲
  /-- the kinetic coefficient of the loop of the line -/
  g : ℝ
  /-- **One scalar on the one line** (Paper III, Proposition «Phase-loop coefficient and Jacobi response»; Paper I,
  Corollary 3.5): the closed loop is the kinetic term of the same unit-winding line whose one pass is the pass above, and
  the line carries one scalar, its electric coefficient, the inverse of its stiffness before any return, which is the
  flux of the static field of one pass, `z Φ(r)/Φ(1)`, for the unit source. The reading of the two scalars of the line,
  the loop's and the electric one, with nothing recorded that distinguishes them. -/
  oneScalar : (factorWorld 𝒲.B fun b : Bool => if b then g else -(4 * π * 1 ^ 2 * (pass * (Φ' 1 / Φ 1)))).Part 𝒲
  /-- the loop of the line -/
  loop : PhaseLoop 𝒲 g
  /-- the relations of the cell and the storage of its sites -/
  incidence : Incidence 𝒲
  sites : CellStorage 𝒲
  /-- the boundary pair of the retained channel, whose generator is the retained line enlarged by the fast image at
  the load of the loop (`gen`) and whose scalar is the one-pass amplitude -/
  boundary : BoundaryTransfer 𝒲 pass (retained + fastImage incidence sites
    (history.P (trace (loop.K * (loop.quarter.response • (1 : Matrix (Fin 2) (Fin 2) ℝ))) • profile retain)))

namespace PhaseCarrier
variable {𝒲 : World} (P : PhaseCarrier 𝒲)

/-- the one-pass amplitude -/
noncomputable def z : ℝ := P.pass

/-- **The one-pass amplitude is the product of the three residues**, gluing, propagation and storage, from the
postulate on the reading `onePass`. -/
theorem z_product (h𝒲 : 𝒲.SingleSubstrate) :
    P.z = P.det (P.cell.Γ (PaperIII.Phase.proj P.ξ) P.inj) * P.Φ 1 * (P.store.enclosed P.R / (4 * π * P.κ)) := by
  have h := one_factor (P.onePass.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h
  exact h
/-- the load of the loop over the history interval -/
noncomputable def load : ℝ := P.history.P (trace (P.loop.K * (P.loop.quarter.response • (1 : Matrix (Fin 2) (Fin 2) ℝ))) • profile P.retain)
/-- the enlarged generator, `v = b + w` (Paper III, Supplementary Lemma «Explicit Gram normalization of the
energy-dependent scalar return», Equation (rank-one Gram generator): `v_ε := b ⊕ w_ε`, `Σ_ε := |v_ε⟩⟨v_ε|`, the rank-one
generator whose first moment on the retained line is `1` and whose second is `1 + ‖w_ε‖²`, `gen_moments`) -/
noncomputable def gen : EuclideanSpace ℝ (Option (Fast × Option (Fin 5))) := retained + fastImage P.incidence P.sites P.load
/-- the first return of the retained line: the transfer of its boundary pair read on the retained line -/
noncomputable def first : ℝ := inner ℝ retained (P.boundary.transfer retained)
/-- the amplitude of the phase line after all its passes -/
noncomputable def returned : ℝ := ∑' n : ℕ, P.z * (P.z * P.first) ^ n

/-- **The moments of the enlarged generator on the retained line**: `⟨b, Σ b⟩ = 1` and `⟨b, Σ² b⟩ = 1 + ‖w‖²`. -/
theorem gen_moments :
    inner ℝ retained (rankOne P.gen retained) = (1 : ℝ) ∧
      inner ℝ retained (rankOne P.gen (rankOne P.gen retained)) =
        1 + inner ℝ (fastImage P.incidence P.sites P.load) (fastImage P.incidence P.sites P.load) := by
  set w := fastImage P.incidence P.sites P.load with hw
  have hbb : inner ℝ retained retained = (1 : ℝ) := by simp [retained]
  have hbw : inner ℝ retained w = (0 : ℝ) := by simp [retained, hw, fastImage, EuclideanSpace.inner_single_left]
  have hwb : inner ℝ w retained = (0 : ℝ) := by rw [real_inner_comm]; exact hbw
  have hvb : inner ℝ P.gen retained = (1 : ℝ) := by
    simp only [gen, ← hw, inner_add_left, hbb, hwb, add_zero]
  have hbv : inner ℝ retained P.gen = (1 : ℝ) := by
    simp only [gen, ← hw, inner_add_right, hbb, hbw, add_zero]
  have hvv : inner ℝ P.gen P.gen = 1 + inner ℝ w w := by
    simp only [gen, ← hw, inner_add_left, inner_add_right, hbb, hbw, hwb]; ring
  simp only [rankOne_apply, inner_smul_right, inner_smul_left, hvb, hbv, hvv]
  constructor <;> simp

/-- **The first return is the Cayley readout** of the enlarged generator, from the postulate (`transfer_cayley`). -/
theorem first_cayley (h𝒲 : 𝒲.SingleSubstrate) (hz : 0 ≤ P.z) :
    P.first = inner ℝ retained (cayley P.z P.gen retained) := by
  unfold first; rw [transfer_cayley h𝒲 hz P.boundary]; rfl

/-- **The seed**, from the postulate. -/
theorem z_eq (h𝒲 : 𝒲.SingleSubstrate) : P.z = 1 / (16 * π) * √(5 / (12 * π)) := by
  have hπ := Real.pi_pos
  have h1 := P.κ_pos; have h2 := P.R_pos; have h3 := P.unitPos
  have hN := storage_number h𝒲 P.store h2 h1 P.ball
  rw [P.unitStore] at hN
  rw [P.z_product h𝒲, gluing_number h𝒲 P.cell P.unitGen P.det P.inj P.paired, green_number P.field' P.flux P.decay 1 one_pos, div_one]
  refine seed_value (by positivity) ?_
  have : P.κ / P.R * ((P.store.enclosed P.R / (4 * π * P.κ)) ^ 2 * (12 * π / 5)) = P.κ / P.R * 1 := by
    rw [mul_one]
    conv_rhs => rw [hN]
    ring
  exact mul_left_cancel₀ (by positivity) this

/-- the static field of one pass for the unit source, at the distance `r`: the pass is propagated by the field `Φ` of unit flux, normalized at the unit distance -/
noncomputable def passField (r : ℝ) : ℝ := P.z * (P.Φ r / P.Φ 1)

/-- **The stiffness of the line before any return**, in units of its source: the unit source over the flux of the static field of one pass. -/
noncomputable def Z₀ : ℝ := 1 / -(4 * π * 1 ^ 2 * (P.z * (P.Φ' 1 / P.Φ 1)))

/-- the flux of the field of one pass is `4πz` through every sphere -/
theorem pass_flux {r : ℝ} (hr : 0 < r) : -(4 * π * r ^ 2 * (P.z * (P.Φ' r / P.Φ 1))) = 4 * π * P.z := by
  have hπ := Real.pi_pos
  have h1 := green_number P.field' P.flux P.decay 1 one_pos
  have h2 := P.flux r hr
  rw [h1]
  field_simp at h2 ⊢
  linear_combination P.z * h2

/-- **The stiffness before any return** (Paper III, Theorem 6.20): `4πZ₀ = 1/z`. It is the flux of the field of the pass, by Gauss' law. -/
theorem bare_stiffness : 1 / P.Z₀ = 4 * π * P.z := by rw [Z₀, one_div_one_div, P.pass_flux one_pos]

/-- **The kinetic coefficient of the loop is `4πz`**, the inverse of the stiffness of the line before any return
(`bare_stiffness`), from the postulate on the reading `oneScalar`. -/
theorem g_eq (h𝒲 : 𝒲.SingleSubstrate) : P.g = 4 * π * P.z := by
  have h := one_factor (P.oneScalar.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h
  rw [h]
  exact P.pass_flux one_pos


/-- **The survival over the history is the limit of the retained fractions of its subcells**: `survival z` at `t` is
the limit of `retain (t/n) ^ n`, the amplitude retained after `n` equal subcells (Paper III, Supplementary Theorem
«Primitive history generator from the Schur tangent»; Chernoff, `survival_limit`). -/
theorem survival_retained (h𝒲 : 𝒲.SingleSubstrate) (hz : 0 ≤ P.z) (t : unitInterval) :
    Filter.Tendsto (fun n : ℕ => P.retain ((t : ℝ) / n) ^ n) Filter.atTop (nhds (survival P.z t)) := by
  have ht : (0 : ℝ) ≤ t := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have heq : ∀ n : ℕ, P.retain ((t : ℝ) / n) ^ n = ((1 + (t : ℝ) / n * P.z)⁻¹) ^ n := fun n => by
    have h0 : 0 ≤ (t : ℝ) / n := div_nonneg ht n.cast_nonneg
    have h1' : (t : ℝ) / n ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · exact (div_le_self ht (by exact_mod_cast hn)).trans ht1
    have h1 : 1 + (t : ℝ) / n * P.z ≠ 0 := by positivity
    rw [retain_eq (history_unique h𝒲 P.history) (P.leak.single h𝒲) h0 h1' h1]; rfl
  simp_rw [heq]
  change Filter.Tendsto _ _ (nhds (survives P.z t))
  rw [survives_eq]
  exact survival_limit P.z t

theorem z_nonneg (h𝒲 : 𝒲.SingleSubstrate) : 0 ≤ P.z := by rw [P.z_eq h𝒲]; positivity

/-- **The profile of the physical retained fractions is the survival** `e^{−zt}` -/
theorem profile_eq (h𝒲 : 𝒲.SingleSubstrate) : profile P.retain = survival P.z := by
  have ex : ∃ f : C(unitInterval, ℝ), ∀ t : unitInterval,
      Filter.Tendsto (fun n : ℕ => P.retain ((t : ℝ) / n) ^ n) Filter.atTop (nhds (f t)) :=
    ⟨survival P.z, P.survival_retained h𝒲 (P.z_nonneg h𝒲)⟩
  unfold profile
  rw [dif_pos ex]
  ext t
  exact tendsto_nhds_unique (ex.choose_spec t) (P.survival_retained h𝒲 (P.z_nonneg h𝒲) t)

/-- **The load of the loop**: the determination of the profile of the retained fractions of the history subcells
times the trace of the loop, `4π²(1 − e^{−z})`. -/
theorem load_eq (h𝒲 : 𝒲.SingleSubstrate) : P.load = 4 * π ^ 2 * (1 - exp (-P.z)) := by
  unfold load; rw [P.profile_eq h𝒲]; exact history_load h𝒲 P.history (P.g_eq h𝒲) P.loop

theorem z_bounds (h𝒲 : 𝒲.SingleSubstrate) : 0 < P.z ∧ P.z ≤ 0.0074 ∧ P.load < 1 := by
  have hz := P.z_eq h𝒲
  have hp1 : 3.14 < π := Real.pi_gt_d2
  have hp2 : π < 3.15 := Real.pi_lt_d2
  have hπ : 0 < π := Real.pi_pos
  have hs0 : 0 < √(5 / (12 * π)) := Real.sqrt_pos.2 (by positivity)
  have hs1 : √(5 / (12 * π)) ≤ 0.37 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hz0 : 0 < P.z := by rw [hz]; positivity
  have hz2 : P.z ≤ 0.0074 := by
    rw [hz]
    calc 1 / (16 * π) * √(5 / (12 * π)) ≤ 1 / (16 * π) * 0.37 := by gcongr
      _ = 0.37 / (16 * π) := by ring
      _ ≤ 0.0074 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨hz0, hz2, ?_⟩
  rw [P.load_eq h𝒲]
  have h1 := Real.add_one_le_exp (-P.z)
  have h2 : π ^ 2 < 3.15 ^ 2 := by nlinarith
  have h3 : 0 ≤ 1 - Real.exp (-P.z) := by linarith [Real.exp_le_one_iff.2 (by linarith : -P.z ≤ 0)]
  nlinarith

/-- the first return is in `[0, 1]`, so the passes add up: `α_ret = z/(1 − z u)`, with `u` the first return -/
theorem returned_sum (h𝒲 : 𝒲.SingleSubstrate) : 0 ≤ P.first ∧ |P.z * P.first| < 1 ∧ P.returned = P.z / (1 - P.z * P.first) := by
  obtain ⟨hz0, hz2, hl⟩ := P.z_bounds h𝒲
  set w := fastImage P.incidence P.sites P.load with hw
  have hbb : inner ℝ retained retained = (1 : ℝ) := by simp [retained]
  have hbw : inner ℝ retained w = (0 : ℝ) := by simp [retained, hw, fastImage, EuclideanSpace.inner_single_left]
  obtain ⟨h1, h2⟩ := QEG.Gravity.Cayley.cayley_readout retained w P.z hbb hbw
  have hf : P.first = 1 - 2 * P.z / (1 + (1 + inner ℝ w w) * P.z) := by rw [P.first_cayley h𝒲 hz0.le, cayley_eq hz0.le, ← h2]; exact h1
  have hw0 : 0 ≤ inner ℝ w w := real_inner_self_nonneg
  have hd : 0 < 1 + (1 + inner ℝ w w) * P.z := by positivity
  have h3 : 0 ≤ 2 * P.z / (1 + (1 + inner ℝ w w) * P.z) := by positivity
  have h4 : 2 * P.z / (1 + (1 + inner ℝ w w) * P.z) ≤ 2 := by rw [div_le_iff₀ hd]; nlinarith
  have h5 : 2 * P.z / (1 + (1 + inner ℝ w w) * P.z) ≤ 1 := by
    rw [div_le_iff₀ hd]; nlinarith [mul_nonneg hw0 hz0.le]
  have ha : |P.z * P.first| < 1 := by
    rw [abs_mul, abs_of_pos hz0]
    have : |P.first| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg P.first]
  exact ⟨by linarith, ha, (renewal_sum P.z P.first ha).tsum_eq⟩

/-- **The dressed stiffness** (Paper III, Theorem 7.22, with the renewal of Theorem 6.23): `1/α_ret = 4πZ₀ − u`, the stiffness before any return minus the first return. -/
theorem dressed_stiffness (h𝒲 : 𝒲.SingleSubstrate) : 1 / P.returned = 4 * π * P.Z₀ - P.first := by
  obtain ⟨-, ha, hr⟩ := P.returned_sum h𝒲
  have hz0 := (P.z_bounds h𝒲).1
  have hπ := Real.pi_pos
  have h1 : 4 * π * P.Z₀ = 1 / P.z := by
    have h2 := P.bare_stiffness
    have h3 : P.Z₀ = 1 / (4 * π * P.z) := by rw [← h2, one_div_one_div]
    rw [h3]; field_simp
  rw [hr, h1]
  field_simp

/-- **The return of the phase line** (Paper III, Theorem 7.20), from the postulate: `α_ret⁻¹ = z⁻¹ − 1 + 2z/(1 + z q(ε))` with `z = (1/16π)√(5/12π)`, `ε = 4π²(1 − e^{−z})` and `q(ε) = 1 + (86/9) R(ε)`. -/
theorem phase_return (h𝒲 : 𝒲.SingleSubstrate) :
    1 / P.returned = 1 / P.z - 1 + 2 * P.z / (1 + P.z * (1 + 86 / 9 * bubbleR (4 * π ^ 2 * (1 - exp (-P.z))))) := by
  obtain ⟨hz0, hz2, hl⟩ := P.z_bounds h𝒲
  have hg := fast_gram h𝒲 P.incidence P.sites (show P.load < 2 by linarith)
  rw [← P.load_eq h𝒲, ← hg]
  set w := fastImage P.incidence P.sites P.load with hw
  have hbb : inner ℝ retained retained = (1 : ℝ) := by simp [retained]
  have hbw : inner ℝ retained w = (0 : ℝ) := by simp [retained, hw, fastImage, EuclideanSpace.inner_single_left]
  obtain ⟨h1, h2⟩ := QEG.Gravity.Cayley.cayley_readout retained w P.z hbb hbw
  have hf : P.first = 1 - 2 * P.z / (1 + (1 + inner ℝ w w) * P.z) := by rw [P.first_cayley h𝒲 hz0.le, cayley_eq hz0.le, ← h2]; exact h1
  have hw0 : 0 ≤ inner ℝ w w := real_inner_self_nonneg
  have hd : 0 < 1 + (1 + inner ℝ w w) * P.z := by positivity
  have hf1 : P.first ≤ 1 := by
    rw [hf]
    have : 0 ≤ 2 * P.z / (1 + (1 + inner ℝ w w) * P.z) := by positivity
    linarith
  have hf0 : -1 ≤ P.first := by
    rw [hf]
    have : 2 * P.z / (1 + (1 + inner ℝ w w) * P.z) ≤ 2 := by rw [div_le_iff₀ hd]; nlinarith
    linarith
  have ha : |P.z * P.first| < 1 := by
    rw [abs_mul, abs_of_pos hz0]
    have : |P.first| ≤ 1 := abs_le.2 ⟨hf0, hf1⟩
    nlinarith [abs_nonneg P.first]
  have hs : P.returned = P.z / (1 - P.z * P.first) := (renewal_sum P.z P.first ha).tsum_eq
  rw [hs, hf]
  exact return_inverse P.z (1 + inner ℝ w w) hz0 (by positivity) (by rw [← hf]; nlinarith)

/-- **The window of the return**: `137.035998 ≤ α_ret⁻¹ ≤ 137.036`; in particular `α_ret > 0`. -/
theorem return_window (h𝒲 : 𝒲.SingleSubstrate) : 137.035998 ≤ 1 / P.returned ∧ 1 / P.returned ≤ 137.036 ∧ 0 < P.returned := by
  have h := alpha_window P.z _ _ _ (P.z_eq h𝒲) rfl rfl (P.phase_return h𝒲)
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 : 0 < 1 / P.returned := by linarith [h.1]
  exact one_div_pos.1 h1

/-- **The response of the phase line at the distance `r`**, all its passes included: every pass is propagated by the static field `Φ`, normalized at the unit distance -/
noncomputable def field (r : ℝ) : ℝ := P.returned * (P.Φ r / P.Φ 1)

theorem field_eq {r : ℝ} (hr : 0 < r) : P.field r = P.returned / r := by
  have hπ := Real.pi_pos
  unfold field
  rw [green_number P.field' P.flux P.decay r hr, green_number P.field' P.flux P.decay 1 one_pos]
  field_simp

theorem passField_eq {r : ℝ} (hr : 0 < r) : P.passField r = P.z / r := by
  have hπ := Real.pi_pos
  unfold passField
  rw [green_number P.field' P.flux P.decay r hr, green_number P.field' P.flux P.decay 1 one_pos]
  field_simp

end PhaseCarrier

end QEG.Unification.Chain
