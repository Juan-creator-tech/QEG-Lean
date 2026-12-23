module

public import QEG.Unification.Chain.Modulus
public import QEG.Unification.Chain.Constants
public import QEG.Unification.Chain.Radiative

/-!
# One modulus for the strain and the phase: the signs of the two constants

**Starting points**: the postulate `World.SingleSubstrate`; `modulus` (the symbol of the strain is `2π²√|G| c` times Fierz–Pauli); `Selected`; `HistoryRealization.lorentzian` of Paper I.

The text is Lemma «Single-carrier kinetic and source normalization» of Paper I (self-calibration of a retained block) applied to the two static blocks, as in Theorem 6.13 of Paper II. At a static
covector `k` (orthogonal to the history) the retained data are the transverse traceless strains and the transverse phases. Each block has its *stiffness*, minus the second variation of the response
(`strainStiff`, `phaseStiff`), and its *comparison*, computed with the positive metric of the space: `|k|²|H|²` and `|k ∧ a|²`.

A datum of a block is prepared by its bare source; the prepared state is in equilibrium with it (`equil`). Two readings enter (`StaticPorts`), with no recorded datum behind the difference that they would state:
* the datum read on the prepared state against the datum itself (clause (e), the static reflexive identity);
* the ratio of the bare source of a datum to its comparison, for the data of the two blocks (clause (f): a factor that depends on the block is a coupling).

From the postulate the prepared state is the datum (`state_eq`), the ratio is one number `κ` (`one_factor`), and the stiffness of either block is `κ` times its comparison: `calibration`.
Hence `z ≠ 0`, the two constants have one sign, and in the orientation of the action in which `κ > 0` both `G_N` and `α` are positive (`constants_positive`).

What this proves is that the two constants have the same sign: the common sign is the choice of the orientation. The unit `ell` of the phase is a real datum of `StaticPorts`; its value `ell² = 8ħG_N/(αc³)` is a conclusion, and
that the phase is measured in a real unit is what makes the sign of the phase block that of the strain block.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix Module QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperI.Block QEG.PaperII

/-! ### the readings -/

/-- **The datum read on its prepared state**: `true` is the reading after preparation, `false` the datum. No recorded datum distinguishes them (clause (e) of Paper I). -/
def preparedWorld (Bearer : Type) {V T : Type} (rd : T → V → ℝ) (state : V → V) : World where
  B := Bearer
  ι := T × V
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O i b := rd i.1 (if b then state i.2 else i.2)

/-- **The static reflexive identity**, from the postulate. -/
theorem state_eq {Bearer V T : Type} {rd : T → V → ℝ} {state : V → V} (h : (preparedWorld Bearer rd state).SingleSubstrate) (hrd : ∀ v w, (∀ t, rd t v = rd t w) → v = w) (v : V) :
    state v = v :=
  hrd _ _ fun t => World.no_uncaused_difference h (t, v) (x := true) (y := false) rfl

/-- **The factor of the bare source of a datum.** A factor that depended on the block, or on the datum, would be a coupling that no change has recorded (clause (f) of Paper I). -/
def factorWorld (Bearer : Type) {V : Type} (ratio : V → ℝ) : World where
  B := Bearer
  ι := Unit
  X _ := V
  D _ := Unit
  desc _ _ := ()
  O _ := ratio

/-- **One factor**, from the postulate. -/
theorem one_factor {Bearer V : Type} {ratio : V → ℝ} (h : (factorWorld Bearer ratio).SingleSubstrate) (v w : V) : ratio v = ratio w :=
  World.no_uncaused_difference h () (x := v) (y := w) rfl

/-! ### the two static blocks -/

section blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the transverse traceless strains at the static covector `k`, for the inverse metric `M` and the history covector `ds` -/
def StrainBlock (M : Matrix ι ι ℝ) (ds k : ι → ℝ) : Set (Matrix ι ι ℝ) :=
  {H | Hᵀ = H ∧ H *ᵥ (M *ᵥ k) = 0 ∧ H *ᵥ (M *ᵥ ds) = 0 ∧ trace (M * H) = 0}

/-- the transverse phases at the static covector `k` -/
def PhaseBlock (M : Matrix ι ι ℝ) (ds k : ι → ℝ) : Set (ι → ℝ) := {a | a ⬝ᵥ M *ᵥ k = 0 ∧ a ⬝ᵥ M *ᵥ ds = 0}

/-- **The inverse metric of the space**: the comparison with the sign of the history direction taken out, so that it is positive on the static covectors (`space_pos`). -/
noncomputable def spaceM (M : Matrix ι ι ℝ) (ds : ι → ℝ) : Matrix ι ι ℝ := -(k2 M ds / |k2 M ds|) • M

/-- the comparison of a static strain, `|k|²|H|²` in the metric `γ` of the space -/
def strainCmp (γ : Matrix ι ι ℝ) (k : ι → ℝ) (H : Matrix ι ι ℝ) : ℝ := k2 γ k * trace (γ * H * γ * H)
/-- the comparison of a static phase, `|k ∧ a|² = |k|²|a|²` for `a` transverse -/
def phaseCmp (γ : Matrix ι ι ℝ) (k a : ι → ℝ) : ℝ := k2 γ k * k2 γ a

omit [DecidableEq ι] in
theorem k2_smul_left (r : ℝ) (M : Matrix ι ι ℝ) (k : ι → ℝ) : k2 (r • M) k = r * k2 M k := by
  unfold k2; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

end blocks

variable {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- **The stiffness of the static strains**: minus the second variation of the response of the carrier at `k`. -/
noncomputable def strainStiff (R : PrimitiveRealization hODE M n) (k : Idx n → ℝ) (H H' : Matrix (Idx n) (Idx n) ℝ) : ℝ :=
  -(pair (vecH H) (R.K (WithLp.toLp 2 k) *ᵥ vecH H')).re

/-- the joint density of the wave `a_ν sin(k·x)` where its field strength is `k ∧ a` -/
noncomputable def waveDens {N : ℕ} (𝓛 : JPt N → ℝ) (g : M4) (k a : Fin 4 → ℝ) : ℝ :=
  𝓛 (jpt N (fun _ => g) (fun ν y => a ν * Real.sin (k ⬝ᵥ y)) 0) * Real.sqrt |g.det|

/-- **The stiffness of the static phases**: minus the second variation of the joint response along the connection, at the wave number `k` (the momentum of the Fourier variable is `2πk`). -/
noncomputable def phaseStiff {N : ℕ} (𝓛 : JPt N → ℝ) (g : M4) (k a a' : Fin 4 → ℝ) : ℝ := -(4 * Real.pi ^ 2) * polar (waveDens 𝓛 g k) a a'

/-- the data of the two static blocks whose comparison is not zero, those for which a ratio to the comparison exists -/
abbrev StaticData (M : Matrix (Idx n) (Idx n) ℝ) (ds k : Idx n → ℝ) : Type :=
  {H // H ∈ StrainBlock M ds k ∧ strainCmp (spaceM M ds) k H ≠ 0} ⊕ {a // a ∈ PhaseBlock M ds k ∧ phaseCmp (spaceM M ds) k a ≠ 0}

/-- **The two static blocks at a static covector `k`, retained in the world `W`**: every datum is prepared by its bare source and read. -/
structure StaticPorts (W : World) (R : PrimitiveRealization hODE M n) (e : Idx n ≃ Fin 4) {N : ℕ} (𝓛 : JPt N → ℝ) (ds : Idx n → ℝ) where
  /-- a static covector -/
  k : Idx n → ℝ
  k_static : R.Gb ds k = 0
  k_ne : k ≠ 0
  /-- the unit of the phase, an angle, in the unit of the comparison of the carrier -/
  ell : ℝ
  ell_ne : ell ≠ 0
  /-- the bare source of a datum, as a functional on its block -/
  srcT : Matrix (Idx n) (Idx n) ℝ → Matrix (Idx n) (Idx n) ℝ → ℝ
  srcA : (Idx n → ℝ) → (Idx n → ℝ) → ℝ
  /-- the prepared state of a datum -/
  stateT : StrainBlock R.G⁻¹ ds k → StrainBlock R.G⁻¹ ds k
  stateA : PhaseBlock R.G⁻¹ ds k → PhaseBlock R.G⁻¹ ds k
  /-- the prepared state is in equilibrium with the source: stiffness times state equals source -/
  equilT : ∀ v w : StrainBlock R.G⁻¹ ds k, strainStiff R k (stateT v).1 w.1 = srcT v.1 w.1
  equilA : ∀ v w : PhaseBlock R.G⁻¹ ds k, phaseStiff 𝓛 (flatG R.toFlatRealization e) (fun i => k (e.symm i)) (fun i => (stateA v).1 (e.symm i)) (fun i => w.1 (e.symm i)) = srcA v.1 w.1
  /-- the datum is read on its prepared state -/
  readT : (preparedWorld W.B (fun (p : Idx n × Idx n) (v : StrainBlock R.G⁻¹ ds k) => v.1 p.1 p.2) stateT).Part W
  readA : (preparedWorld W.B (fun (i : Idx n) (v : PhaseBlock R.G⁻¹ ds k) => v.1 i) stateA).Part W
  /-- the ratio of the bare source of a datum to its comparison -/
  factor : (factorWorld W.B fun v : StaticData R.G⁻¹ ds k => Sum.elim (fun H => srcT H.1 H.1 / strainCmp (spaceM R.G⁻¹ ds) k H.1)
    (fun a => srcA a.1 a.1 / phaseCmp (spaceM R.G⁻¹ ds) k (ell • a.1)) v).Part W

/-- a nonzero covector annihilated by fewer than four functionals -/
theorem exists_ann {m : ℕ} (hm : m < 4) (e : Idx n ≃ Fin 4) (f : Fin m → ((Idx n → ℝ) →ₗ[ℝ] ℝ)) : ∃ x : Idx n → ℝ, x ≠ 0 ∧ ∀ i, f i x = 0 := by
  have h : LinearMap.ker (LinearMap.pi f) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin]; exact hm)
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1 h
  exact ⟨x, h0, fun i => congrFun (LinearMap.mem_ker.1 hx) i⟩

/-- **The sign `s` is that of the history direction.** -/
theorem history_sign (R : HistoryRealization hODE M n) (hSF : PaperI.Cited.SchurFrobenius) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (e : Idx n ≃ Fin 4) {s : ℝ} (hs : s = 1 ∨ s = -1) (hflat : OnSheet s (flatG R.toFlatRealization e)) :
    0 < s * k2 R.G⁻¹ R.ds := by
  have hsig := (R.lorentzian hSF hFFT hU).1
  have ha0 : k2 R.G⁻¹ R.ds ≠ 0 := by have := R.ds_nc; rwa [PrimitiveRealization.Gb_apply] at this
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  by_contra hneg
  obtain ⟨B, hB, hBg⟩ := hflat
  let B' : Matrix (Idx n) (Idx n) ℝ := B.submatrix e e
  let ν : Idx n → ℝ := fun i => s * (![1, -1, -1, -1] : Fin 4 → ℝ) (e i)
  have hg : R.G = B'ᵀ * diagonal ν * B' := by
    have h1 : R.G = (flatG R.toFlatRealization e).submatrix e e := by ext i j; simp [flatG]
    have h2 : diagonal ν = (s • eta).submatrix e e := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [ν, eta]
      · simp [eta, hij]
    rw [h1, hBg, h2]
    simp only [B', transpose_submatrix, submatrix_mul_equiv]
  have hB' : B'.det ≠ 0 := by show (B.submatrix e e).det ≠ 0; rw [det_submatrix_equiv_self]; exact hB
  have hN : diagonal ν * diagonal ν = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    show s * _ * (s * _) = 1
    have : ∀ j : Fin 4, (![1, -1, -1, -1] : Fin 4 → ℝ) j * (![1, -1, -1, -1] : Fin 4 → ℝ) j = 1 := fun j => by fin_cases j <;> norm_num
    linear_combination s * s * this (e i) + hs2
  -- a covector orthogonal to the history whose first component in the frame is zero
  obtain ⟨x, hx, hx0⟩ := exists_ann (m := 2) (by norm_num) e ![LinearMap.proj (e.symm 0), (R.toPrimitiveRealization.Gb R.ds).comp (Matrix.mulVecLin B'ᵀ)]
  have h0 : x (e.symm 0) = 0 := hx0 0
  have h1 : R.toPrimitiveRealization.Gb R.ds (B'ᵀ *ᵥ x) = 0 := hx0 1
  have hne : B'ᵀ *ᵥ x ≠ 0 := fun h => hx (by
    have h2 : (B'ᵀ).det ≠ 0 := by rwa [det_transpose]
    have := congrArg (fun v => (B'ᵀ)⁻¹ *ᵥ v) h
    simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h2)] using this)
  have h3 := hsig _ h1 hne
  rw [PrimitiveRealization.Gb_apply, PrimitiveRealization.Gb_apply] at h3
  have h4 : (B'ᵀ *ᵥ x) ⬝ᵥ (R.G⁻¹ *ᵥ (B'ᵀ *ᵥ x)) = x ⬝ᵥ (diagonal ν *ᵥ x) := (frame_values (D := 0) hg hB' hN x).2.2.1
  have h5 : s * (x ⬝ᵥ (diagonal ν *ᵥ x)) ≤ 0 := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : i = e.symm 0
    · rw [hi, h0]; simp
    · have h6 : (![1, -1, -1, -1] : Fin 4 → ℝ) (e i) = -1 := by
        have : e i ≠ 0 := fun h => hi (by rw [← h, e.symm_apply_apply])
        generalize e i = j at this ⊢
        fin_cases j <;> simp_all
      show s * (x i * (s * _ * x i)) ≤ 0
      rw [h6]
      have : s * (x i * (s * -1 * x i)) = -(x i * x i) := by linear_combination (-(x i * x i)) * hs2
      rw [this]; linarith [mul_self_nonneg (x i)]
  rw [h4] at h3
  push Not at hneg
  have h7 : 0 ≤ (s * (x ⬝ᵥ (diagonal ν *ᵥ x))) * (s * k2 R.G⁻¹ R.ds) := mul_nonneg_of_nonpos_of_nonpos h5 hneg
  have h8 : (s * (x ⬝ᵥ (diagonal ν *ᵥ x))) * (s * k2 R.G⁻¹ R.ds) = (x ⬝ᵥ (diagonal ν *ᵥ x)) * k2 R.G⁻¹ R.ds := by linear_combination ((x ⬝ᵥ (diagonal ν *ᵥ x)) * k2 R.G⁻¹ R.ds) * hs2
  rw [h8] at h7
  have h9 : (x ⬝ᵥ (diagonal ν *ᵥ x)) * k2 R.G⁻¹ R.ds < 0 := by
    have h10 : (x ⬝ᵥ (diagonal ν *ᵥ x)) * k2 R.G⁻¹ R.ds = (x ⬝ᵥ (diagonal ν *ᵥ x)) / k2 R.G⁻¹ R.ds * (k2 R.G⁻¹ R.ds) ^ 2 := by field_simp
    rw [h10]; exact mul_neg_of_neg_of_pos h3 (by positivity)
  linarith

/-- the density of a wave on the flat comparison -/
theorem waveDens_eq {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ} (h : Selected 𝓛 s c z θ) {g : M4} (hg : OnSheet s g) (k a : Fin 4 → ℝ) :
    waveDens 𝓛 g k a = phSym z g⁻¹ k a * Real.sqrt |g.det| := by
  unfold waveDens
  rw [h (fun _ => g) _ ⟨fun _ _ => contDiff_const, fun _ => hg⟩ 0]
  have h1 : QEG.Connection.scalar (fun _ : Fin 4 → ℝ => g) 0 = 0 := by
    simp [QEG.Connection.scalar, QEG.Connection.ricci, QEG.Connection.riemann, QEG.Connection.christoffel, QEG.Connection.pd]
  have h2 := fSq_wave g k a z 0
  have h3 : fDual (fun ν y => a ν * Real.sin (k ⬝ᵥ y)) 0 = 0 := by
    have hd : ∀ (r : ℝ) (μ : Fin 4), fderiv ℝ (fun y : Fin 4 → ℝ => r * Real.sin (k ⬝ᵥ y)) 0 (Pi.single μ 1) = r * k μ := by
      intro r μ
      have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => k ⬝ᵥ y) (∑ i, k i • (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ)) 0 := by
        simp only [dotProduct]
        exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i 0).const_mul (k i)
      have h2 := (h1.sin.const_mul r).fderiv
      rw [h2]
      simp [Pi.single_apply]
    have hc : ∀ μ ν, curv (fun ν y => a ν * Real.sin (k ⬝ᵥ y)) μ ν 0 = k μ * a ν - k ν * a μ := by
      intro μ ν
      show fderiv ℝ (fun y => a ν * Real.sin (k ⬝ᵥ y)) 0 (Pi.single μ 1) - fderiv ℝ (fun y => a μ * Real.sin (k ⬝ᵥ y)) 0 (Pi.single ν 1) = _
      rw [hd, hd]; ring
    unfold fDual
    simp only [hc]
    simp only [eps_eq, TopE, Fin.sum_univ_four]
    ring
  rw [h1, h3, mul_zero, zero_add, mul_zero, add_zero, h2]
  simp

/-- **The metric of the space is positive on the static covectors.** -/
theorem space_pos (R : HistoryRealization hODE M n) (hSF : PaperI.Cited.SchurFrobenius) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {ξ : Idx n → ℝ} (h0 : R.toPrimitiveRealization.Gb R.ds ξ = 0) (hξ : ξ ≠ 0) :
    0 < k2 (spaceM R.G⁻¹ R.ds) ξ := by
  have h1 := (R.lorentzian hSF hFFT hU).1 ξ h0 hξ
  rw [PrimitiveRealization.Gb_apply, PrimitiveRealization.Gb_apply] at h1
  have ha0 : k2 R.G⁻¹ R.ds ≠ 0 := by have := R.ds_nc; rwa [PrimitiveRealization.Gb_apply] at this
  unfold spaceM
  rw [k2_smul_left]
  have h2 : k2 R.G⁻¹ ξ / k2 R.G⁻¹ R.ds < 0 := h1
  have h3 : -(k2 R.G⁻¹ R.ds / |k2 R.G⁻¹ R.ds|) * k2 R.G⁻¹ ξ = -(k2 R.G⁻¹ ξ / k2 R.G⁻¹ R.ds) * |k2 R.G⁻¹ R.ds| := by
    have h4 : |k2 R.G⁻¹ R.ds| ≠ 0 := abs_ne_zero.2 ha0
    field_simp
    rw [sq_abs]
  rw [h3]
  exact mul_pos (by linarith) (abs_pos.2 ha0)

/-- **The stiffnesses of the two static blocks** in the constants of the joint density, at any covector `k`. -/
theorem block_stiffness {W : World} (hW : W.SingleSubstrate) (R : HistoryRealization hODE M n) (e : Idx n ≃ Fin 4) (J : JointCarrier W R.toFlatRealization e) (hSF : PaperI.Cited.SchurFrobenius)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {s c z θ : ℝ} (hs : s = 1 ∨ s = -1)
    (hflat : OnSheet s (flatG R.toFlatRealization e)) (hsel : Selected J.𝓛 s c z θ) (k : Idx n → ℝ) :
    (∀ H ∈ StrainBlock R.G⁻¹ R.ds k, strainStiff R.toPrimitiveRealization k H H = 2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-s * c) * strainCmp (spaceM R.G⁻¹ R.ds) k H) ∧
      ∀ a ∈ PhaseBlock R.G⁻¹ R.ds k, phaseStiff J.𝓛 (flatG R.toFlatRealization e) (fun i => k (e.symm i)) (fun i => a (e.symm i)) (fun i => a (e.symm i)) =
        4 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-4 * z) * phaseCmp (spaceM R.G⁻¹ R.ds) k a := by
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs2
  have hsgn := history_sign R hSF hFFT hU e hs hflat
  have hγ : spaceM R.G⁻¹ R.ds = (-s) • R.G⁻¹ := by
    unfold spaceM
    congr 2
    rcases hs with rfl | rfl
    · rw [one_mul] at hsgn; rw [abs_of_pos hsgn, div_self hsgn.ne']
    · have : k2 R.G⁻¹ R.ds < 0 := by linarith
      rw [abs_of_neg this, div_neg, div_self this.ne]
  have hMs : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [transpose_nonsing_inv, R.G_symm]
  have hD : 0 < Real.sqrt |R.G.det| := Real.sqrt_pos.2 (abs_pos.2 R.G_unit.ne_zero)
  have hπ := Real.pi_ne_zero
  have hcomm : ∀ x y : Idx n → ℝ, x ⬝ᵥ R.G⁻¹ *ᵥ y = y ⬝ᵥ R.G⁻¹ *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
  have q1 : ∀ x, k2 R.G⁻¹ x = -s * k2 (spaceM R.G⁻¹ R.ds) x := fun x => by rw [hγ, k2_smul_left]; linear_combination (-(k2 R.G⁻¹ x)) * hs2
  -- the two stiffnesses
  obtain ⟨cd, hcd, hsym⟩ := modulus hW R.toPrimitiveRealization e J hs2 hflat hsel hFFT hU
  have hT : ∀ H ∈ StrainBlock R.G⁻¹ R.ds k, strainStiff R.toPrimitiveRealization k H H =
      2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-s * c) * strainCmp (spaceM R.G⁻¹ R.ds) k H := by
    rintro H ⟨h1, h2, h3, h4⟩
    unfold strainStiff
    rw [← hcd, pair_density, Complex.ofReal_re]
    have h5 := hsym k H h1
    rw [fp_on_TT _ _ _ h2 h4] at h5
    have h6 : strainCmp (spaceM R.G⁻¹ R.ds) k H = -s * (k2 R.G⁻¹ k * trace (R.G⁻¹ * H * R.G⁻¹ * H)) := by
      unfold strainCmp
      rw [hγ, k2_smul_left]
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
      linear_combination (-s * (k2 R.G⁻¹ k * trace (R.G⁻¹ * H * R.G⁻¹ * H))) * hs2
    show -(symbolQ (c6 cd) k H) = _
    rw [h5, h6]
    linear_combination (-(2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * c * (k2 R.G⁻¹ k * trace (R.G⁻¹ * H * R.G⁻¹ * H)))) * hs2
  have hre : ∀ x y : Idx n → ℝ, (fun i => x (e.symm i)) ⬝ᵥ (flatG R.toFlatRealization e)⁻¹ *ᵥ (fun i => y (e.symm i)) = x ⬝ᵥ R.G⁻¹ *ᵥ y := fun x y => by
    rw [flatG_inv]
    simp only [dotProduct, mulVec, submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp]
    simp only [e.symm_apply_apply]
  have hA : ∀ a ∈ PhaseBlock R.G⁻¹ R.ds k, phaseStiff J.𝓛 (flatG R.toFlatRealization e) (fun i => k (e.symm i)) (fun i => a (e.symm i)) (fun i => a (e.symm i)) =
      4 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-4 * z) * phaseCmp (spaceM R.G⁻¹ R.ds) k a := by
    intro a ha
    have hdet : (flatG R.toFlatRealization e).det = R.G.det := det_submatrix_equiv_self e.symm _
    have hgs : ((flatG R.toFlatRealization e)⁻¹)ᵀ = (flatG R.toFlatRealization e)⁻¹ := by rw [transpose_nonsing_inv, hflat.symm]
    have h2 : ((fun i => a (e.symm i)) + fun i => a (e.symm i) : Fin 4 → ℝ) = (2 : ℝ) • fun i => a (e.symm i) := (two_smul ℝ _).symm
    have h3 : (fun i => k (e.symm i)) ⬝ᵥ (flatG R.toFlatRealization e)⁻¹ *ᵥ (fun i => a (e.symm i)) = 0 := by rw [hre, hcomm]; exact ha.1
    have h4 : k2 (flatG R.toFlatRealization e)⁻¹ (fun i => k (e.symm i)) = k2 R.G⁻¹ k := hre _ _
    have h5 : k2 (flatG R.toFlatRealization e)⁻¹ (fun i => a (e.symm i)) = k2 R.G⁻¹ a := hre _ _
    have h6 : ∀ r : ℝ, k2 (flatG R.toFlatRealization e)⁻¹ (r • fun i => a (e.symm i)) = r ^ 2 * k2 R.G⁻¹ a := fun r => by
      rw [← h5]; unfold k2; rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    unfold phaseStiff polar
    rw [waveDens_eq hsel hflat, waveDens_eq hsel hflat, phSym_eq _ hgs, phSym_eq _ hgs, h2, mulVec_smul, dotProduct_smul, h3, h4, h5, h6, hdet]
    unfold phaseCmp
    rw [q1, q1 a]
    simp only [smul_zero]
    linear_combination (-(16 * Real.pi ^ 2 * Real.sqrt |R.G.det| * z * k2 (spaceM R.G⁻¹ R.ds) k * k2 (spaceM R.G⁻¹ R.ds) a)) * hs2
  exact ⟨hT, hA⟩

/-- **Self-calibration of the two static blocks**: the stiffness of each is `κ` times its comparison, with one number `κ ≠ 0`. In the constants of the joint density,
`2π²√|G| (−s c) = κ` and `4π²√|G| (−4z) = κ ℓ²`. -/
theorem calibration {W : World} (hW : W.SingleSubstrate) (R : HistoryRealization hODE M n) (e : Idx n ≃ Fin 4) (J : JointCarrier W R.toFlatRealization e) (hSF : PaperI.Cited.SchurFrobenius)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {s c z θ : ℝ} (hs : s = 1 ∨ s = -1)
    (hflat : OnSheet s (flatG R.toFlatRealization e)) (hsel : Selected J.𝓛 s c z θ) (hc : c ≠ 0) (P : StaticPorts W R.toPrimitiveRealization e J.𝓛 R.ds) :
    ∃ κ : ℝ, κ ≠ 0 ∧ 2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-s * c) = κ ∧ 4 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-4 * z) = κ * P.ell ^ 2 ∧
      (∀ H ∈ StrainBlock R.G⁻¹ R.ds P.k, strainStiff R.toPrimitiveRealization P.k H H = κ * strainCmp (spaceM R.G⁻¹ R.ds) P.k H) ∧
      ∀ a ∈ PhaseBlock R.G⁻¹ R.ds P.k, phaseStiff J.𝓛 (flatG R.toFlatRealization e) (fun i => P.k (e.symm i)) (fun i => a (e.symm i)) (fun i => a (e.symm i)) =
        κ * phaseCmp (spaceM R.G⁻¹ R.ds) P.k (P.ell • a) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs2
  have hsgn := history_sign R hSF hFFT hU e hs hflat
  have hγ : spaceM R.G⁻¹ R.ds = (-s) • R.G⁻¹ := by
    unfold spaceM
    congr 2
    rcases hs with rfl | rfl
    · rw [one_mul] at hsgn; rw [abs_of_pos hsgn, div_self hsgn.ne']
    · have : k2 R.G⁻¹ R.ds < 0 := by linarith
      rw [abs_of_neg this, div_neg, div_self this.ne]
  have hMs : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [transpose_nonsing_inv, R.G_symm]
  have hD : 0 < Real.sqrt |R.G.det| := Real.sqrt_pos.2 (abs_pos.2 R.G_unit.ne_zero)
  have hπ := Real.pi_ne_zero
  have hk := space_pos R hSF hFFT hU P.k_static P.k_ne
  have hcomm : ∀ x y : Idx n → ℝ, x ⬝ᵥ R.G⁻¹ *ᵥ y = y ⬝ᵥ R.G⁻¹ *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
  have st : ∀ {x : Idx n → ℝ}, x ∈ PhaseBlock R.G⁻¹ R.ds P.k → R.toPrimitiveRealization.Gb R.ds x = 0 := fun hx => by
    rw [PrimitiveRealization.Gb_apply, hcomm]; exact hx.2
  have q1 : ∀ x, k2 R.G⁻¹ x = -s * k2 (spaceM R.G⁻¹ R.ds) x := fun x => by rw [hγ, k2_smul_left]; linear_combination (-(k2 R.G⁻¹ x)) * hs2
  obtain ⟨hT, hA⟩ := block_stiffness hW R e J hSF hFFT hU hs hflat hsel P.k
  -- a phase and a strain of the blocks
  obtain ⟨a, ha0, haf⟩ := exists_ann (m := 2) (by norm_num) e ![(Matrix.toBilin' R.G⁻¹).flip P.k, (Matrix.toBilin' R.G⁻¹).flip R.ds]
  have ha : a ∈ PhaseBlock R.G⁻¹ R.ds P.k := ⟨by simpa [Matrix.toBilin'_apply'] using haf 0, by simpa [Matrix.toBilin'_apply'] using haf 1⟩
  obtain ⟨b, hb0, hbf⟩ := exists_ann (m := 3) (by norm_num) e ![(Matrix.toBilin' R.G⁻¹).flip P.k, (Matrix.toBilin' R.G⁻¹).flip R.ds, (Matrix.toBilin' R.G⁻¹).flip a]
  have hb : b ∈ PhaseBlock R.G⁻¹ R.ds P.k := ⟨by simpa [Matrix.toBilin'_apply'] using hbf 0, by simpa [Matrix.toBilin'_apply'] using hbf 1⟩
  have hab : b ⬝ᵥ R.G⁻¹ *ᵥ a = 0 := by simpa [Matrix.toBilin'_apply'] using hbf 2
  have hba : a ⬝ᵥ R.G⁻¹ *ᵥ b = 0 := by rw [hcomm]; exact hab
  have pa := space_pos R hSF hFFT hU (st ha) ha0
  have pb := space_pos R hSF hFFT hU (st hb) hb0
  let H : Matrix (Idx n) (Idx n) ℝ := k2 R.G⁻¹ b • vecMulVec a a - k2 R.G⁻¹ a • vecMulVec b b
  have hMH : R.G⁻¹ * H = k2 R.G⁻¹ b • vecMulVec (R.G⁻¹ *ᵥ a) a - k2 R.G⁻¹ a • vecMulVec (R.G⁻¹ *ᵥ b) b := by
    simp only [H, Matrix.mul_sub, Matrix.mul_smul, mul_vecMulVec]
  have hHv : ∀ w, a ⬝ᵥ w = 0 → b ⬝ᵥ w = 0 → H *ᵥ w = 0 := fun w h1 h2 => by
    simp only [H, sub_mulVec, smul_mulVec, vmv_mulVec, h1, h2, zero_smul, smul_zero, sub_zero]
  have hH : H ∈ StrainBlock R.G⁻¹ R.ds P.k := by
    refine ⟨by simp only [H, transpose_sub, transpose_smul, transpose_vecMulVec], hHv _ ha.1 hb.1, hHv _ ha.2 hb.2, ?_⟩
    rw [hMH, trace_sub, trace_smul, trace_smul, trace_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_comm (R.G⁻¹ *ᵥ b)]
    show k2 R.G⁻¹ b * k2 R.G⁻¹ a - k2 R.G⁻¹ a * k2 R.G⁻¹ b = 0
    ring
  have htr : trace (R.G⁻¹ * H * R.G⁻¹ * H) = 2 * (k2 R.G⁻¹ a * k2 R.G⁻¹ b) ^ 2 := by
    rw [Matrix.mul_assoc (R.G⁻¹ * H), hMH]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul, hab, hba, zero_smul, vecMulVec_zero, vecMulVec_smul]
    have e1 : a ⬝ᵥ R.G⁻¹ *ᵥ a = k2 R.G⁻¹ a := rfl
    have e2 : b ⬝ᵥ R.G⁻¹ *ᵥ b = k2 R.G⁻¹ b := rfl
    simp only [e1, e2, dotProduct_smul, smul_dotProduct, dotProduct_comm (R.G⁻¹ *ᵥ a), dotProduct_comm (R.G⁻¹ *ᵥ b), smul_eq_mul, trace_zero]
    ring
  have hcmpT : 0 < strainCmp (spaceM R.G⁻¹ R.ds) P.k H := by
    have : strainCmp (spaceM R.G⁻¹ R.ds) P.k H = k2 (spaceM R.G⁻¹ R.ds) P.k * (2 * (k2 (spaceM R.G⁻¹ R.ds) a * k2 (spaceM R.G⁻¹ R.ds) b) ^ 2) := by
      unfold strainCmp
      have e1 : trace (spaceM R.G⁻¹ R.ds * H * spaceM R.G⁻¹ R.ds * H) = trace (R.G⁻¹ * H * R.G⁻¹ * H) := by
        rw [hγ]; simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
        linear_combination (trace (R.G⁻¹ * H * R.G⁻¹ * H)) * hs2
      rw [e1, htr, q1 a, q1 b]
      linear_combination (k2 (spaceM R.G⁻¹ R.ds) P.k * 2 * (k2 (spaceM R.G⁻¹ R.ds) a * k2 (spaceM R.G⁻¹ R.ds) b) ^ 2) * (s ^ 2 + 1) * hs2
    rw [this]; positivity
  have hell : ∀ x, phaseCmp (spaceM R.G⁻¹ R.ds) P.k (P.ell • x) = P.ell ^ 2 * phaseCmp (spaceM R.G⁻¹ R.ds) P.k x := fun x => by
    unfold phaseCmp k2; rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hcmpA : 0 < phaseCmp (spaceM R.G⁻¹ R.ds) P.k a := mul_pos hk pa
  -- the readings
  have sT : ∀ v, P.stateT v = v := fun v => state_eq (P.readT.single hW) (fun v w h => Subtype.ext (by ext i j; exact h (i, j))) v
  have sA : ∀ v, P.stateA v = v := fun v => state_eq (P.readA.single hW) (fun v w h => Subtype.ext (funext h)) v
  have eT := P.equilT ⟨H, hH⟩ ⟨H, hH⟩
  have eA := P.equilA ⟨a, ha⟩ ⟨a, ha⟩
  rw [sT] at eT
  rw [sA] at eA
  have hrat : P.srcT H H / strainCmp (spaceM R.G⁻¹ R.ds) P.k H = P.srcA a a / phaseCmp (spaceM R.G⁻¹ R.ds) P.k (P.ell • a) :=
    one_factor (P.factor.single hW) (Sum.inl ⟨H, hH, hcmpT.ne'⟩) (Sum.inr ⟨a, ha, hcmpA.ne'⟩)
  have hl : P.ell ^ 2 ≠ 0 := pow_ne_zero 2 P.ell_ne
  rw [← eT, ← eA] at hrat
  simp only at hrat
  rw [hT H hH, hA a ha, hell, mul_div_assoc, div_self hcmpT.ne', mul_one, mul_div_mul_right _ _ hcmpA.ne', eq_div_iff hl] at hrat
  refine ⟨_, ?_, rfl, hrat.symm, fun H' h' => hT H' h', fun a' h' => ?_⟩
  · exact mul_ne_zero (by positivity) (mul_ne_zero (neg_ne_zero.2 hs0) hc)
  · rw [hA a' h', hell, ← hrat]; ring

/-- **The orientation of the action.** The action, its canonical momenta and `ħ` may be reversed together without changing any equation; in the orientation `u = ±1` in which `κ > 0`, the
Newton coefficient and `α` are positive for every `c_l > 0` and `ħ > 0`, and the square of the unit of the phase is `8 ħ G_N/(α c_l³)`. In particular `z ≠ 0`: the phase is read. -/
theorem constants_positive {W : World} (hW : W.SingleSubstrate) (R : HistoryRealization hODE M n) (e : Idx n ≃ Fin 4) (J : JointCarrier W R.toFlatRealization e) (hSF : PaperI.Cited.SchurFrobenius)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {s c z θ : ℝ} (hs : s = 1 ∨ s = -1)
    (hflat : OnSheet s (flatG R.toFlatRealization e)) (hsel : Selected J.𝓛 s c z θ) (hc : c ≠ 0) (P : StaticPorts W R.toPrimitiveRealization e J.𝓛 R.ds) :
    z ≠ 0 ∧ ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ ∀ cl ħ : ℝ, 0 < cl → 0 < ħ → 0 < newtonG s (u * c) cl ∧ 0 < alphaPh (u * z) ħ ∧
      P.ell ^ 2 = 8 * ħ * newtonG s (u * c) cl / (alphaPh (u * z) ħ * cl ^ 3) := by
  obtain ⟨κ, hκ, h1, h2, -⟩ := calibration hW R e J hSF hFFT hU hs hflat hsel hc P
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs2
  have hD : 0 < Real.sqrt |R.G.det| := Real.sqrt_pos.2 (abs_pos.2 R.G_unit.ne_zero)
  have hπ := Real.pi_pos
  have hl : 0 < P.ell ^ 2 := by have := P.ell_ne; positivity
  have hA : 0 < 2 * Real.pi ^ 2 * Real.sqrt |R.G.det| := by positivity
  have hz : z ≠ 0 := by
    rintro rfl
    have : κ * P.ell ^ 2 = 0 := by rw [← h2]; ring
    exact (mul_ne_zero hκ hl.ne') this
  -- the relation between the two constants
  have hrel : -s * c * P.ell ^ 2 = 2 * (-4 * z) := by
    have h3 : 2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * (-s * c * P.ell ^ 2 - 2 * (-4 * z)) = 0 := by linear_combination P.ell ^ 2 * h1 - h2
    linarith [(mul_eq_zero.1 h3).resolve_left hA.ne']
  obtain ⟨u, hu, hpos⟩ : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ 0 < u * (-s * c) := by
    have : -s * c ≠ 0 := mul_ne_zero (neg_ne_zero.2 hs0) hc
    rcases lt_or_gt_of_ne this with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hu2 : u * u = 1 := by rcases hu with h | h <;> rw [h] <;> norm_num
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu2
  have hz' : 0 < u * -z := by
    have h4 : u * (-s * c) * P.ell ^ 2 = 8 * (u * -z) := by linear_combination u * hrel
    have : 0 < u * (-s * c) * P.ell ^ 2 := mul_pos hpos hl
    linarith
  refine ⟨hz, u, hu, fun cl ħ hcl hħ => ?_⟩
  have e1 : newtonG s (u * c) cl = cl ^ 3 / (16 * Real.pi * (u * (-s * c))) := by
    unfold newtonG
    rw [div_eq_div_iff (mul_ne_zero (by positivity) (mul_ne_zero hu0 hc)) (by positivity)]
    linear_combination (cl ^ 3 * 16 * Real.pi * u * c) * hs2
  have e2 : alphaPh (u * z) ħ = ħ / (16 * Real.pi * (u * -z)) := by
    unfold alphaPh
    rw [div_eq_div_iff (mul_ne_zero (by positivity) (mul_ne_zero hu0 hz)) (by positivity)]
    ring
  refine ⟨by rw [e1]; positivity, by rw [e2]; positivity, ?_⟩
  rw [e1, e2]
  have h5 : u * (-s * c) ≠ 0 := hpos.ne'
  have h6 : u * -z ≠ 0 := hz'.ne'
  have h7 : P.ell ^ 2 = 8 * (u * -z) / (u * (-s * c)) := by rw [eq_div_iff h5]; linear_combination u * hrel
  rw [h7]
  field_simp

end QEG.Unification.Chain
