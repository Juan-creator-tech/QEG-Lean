module

public import QEG.Unification.Chain.StaticConstants
public import QEG.PaperIII.MetricContact
public import QEG.PaperIII.GravityExchange
public import QEG.Unification.Chain.ReturnCircle
public import QEG.PaperIII.ReturnClock
public import QEG.PaperII.PhaseStress

/-!
# The second metric contact `𝒟_G` (Paper III, Theorem 10.37 and 10.42)

**Starting points**: the return `α` of the phase line (`PhaseCarrier.returned`, `PhaseFast`), the homogeneous cell (`static_modulus`, `static_product`), the TT projector (`tt_projector`).

The returned datum has the amplitude `a = α`. In the direction `n` its energy on a strain `S` is `½ q² ω(S)/ω(0)`, derived from `E = Jω` at fixed adiabatic action and the Hilbert monopole of Paper II (`DatumEnergy.eq`, Lemma 10.36); to first order `½ q²(1 − ⟨n n, S⟩)`, and the comparison of the TT block is the Gram of the two records of the strain, its own
and that of the returned datum, `δ(P γ P)` for `γ = 1 + 2S` (Lemma 10.34).

* `mixed_leg`: the mixed derivative of the datum energy at the returned datum is `−a ⟨n n, S⟩`.
* `handoff_exchange`: eliminating the phase data of all the directions subtracts `a² C(S)`, `C` the comparison of the homogeneous cell; the directions have one weight from the postulate.
* `record_return`: `δ(P γ P) = P S + S P`, which is `2 S` on the TT block.
* `metric_contact`: the least value of the form of the handoff is `1 + (58/15) α²` on the TT block and `1 − α²/3` on the scalar source line. The quotient of these two quadratic forms differs from `1 − (21/5) α²` by at most `17 α⁴`;
  Paper III states `𝒟_G = 1 − (21/5) α² + O(α³)`, where the remainder also contains the orders of the handoff beyond the quadratic one, which are not in these forms. With the TT form in the stiffness and the scalar form in the
  source, which is the place that Theorem 10.42 gives them, the static laws hold exactly with `𝒢 = 𝒟_G · 9/κ`, and `𝒢 K_e = (3/5) 𝒟_G`.
* `reference_length`: in the units of the joint action the static product is the statement that the unit of length `L` is `L² = (5/24) α² ℓ²/𝒟_G`, `ℓ` the unit of the phase; it is no relation between `G_N` and `α` alone.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperI QEG.PaperII

local notation "S2'" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- the null record of a strain in the direction `n` -/
noncomputable def nullRec (S : Matrix (Fin 3) (Fin 3) ℝ) (n : S2') : ℝ := ∑ i, ∑ j, S i j * co i n * co j n

theorem nullRec_cont (S : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (nullRec S) := by
  have := continuous_co 0; have := continuous_co 1; have := continuous_co 2
  unfold nullRec; simp only [Fin.sum_univ_three]; fun_prop

/-- the coordinates of a unit direction -/
noncomputable def nvec (n : S2') : Fin 3 → ℝ := fun i => co i n

theorem nvec_unit (n : S2') : nvec n ⬝ᵥ nvec n = 1 := by
  have h : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simpa using n.2
  have h2 : ‖(n : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ∑ i, ‖(n : EuclideanSpace ℝ (Fin 3)) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [h, one_pow] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  simpa [nvec, co, dotProduct, sq] using h2.symm

theorem nullRec_eq (S : Matrix (Fin 3) (Fin 3) ℝ) (n : S2') : nullRec S n = nvec n ⬝ᵥ (S *ᵥ nvec n) := by
  simp only [nullRec, nvec, dotProduct, mulVec, Fin.sum_univ_three]; ring

/-- **The rate of the return clock of a null datum** along `n` on the strain `S`, relative to the unstrained rate:
`ω(S)/ω(0) = √(nᵀ(I + 2S)⁻¹n)`. A null datum with covector `k n` in the static chart `G₀₀ = 1`, `γ = I + 2S` has
`ω² = c² k_i γ^{ij} k_j` (the null condition; Paper III, Lemma 10.19), and `nᵀn = 1`. -/
noncomputable def clockRate (S : Matrix (Fin 3) (Fin 3) ℝ) (n : S2') : ℝ :=
  Real.sqrt (nvec n ⬝ᵥ ((1 + (2 : ℝ) • S)⁻¹ *ᵥ nvec n))

theorem clockRate_zero (n : S2') : clockRate 0 n = 1 := by
  simp [clockRate, nvec_unit]

/-- a function `t ↦ t g(t)` with `g` continuous at `0` has derivative `g 0` at `0` -/
theorem hasDerivAt_mul_self_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun t => t * g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
  field_simp [show t ≠ 0 from ht]

/-- **The first variation of the clock rate** along a symmetric strain is `−⟨n, S n⟩` (Paper III, Lemma 10.19: the rate
is `1 − σ + O(S²)`; `QEG.PaperIII.clock_expansion`). -/
theorem clockRate_hasDerivAt (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) (n : S2') :
    HasDerivAt (fun ε : ℝ => clockRate (ε • S) n) (-nullRec S n) 0 := by
  obtain ⟨ρ, hρ, hev⟩ := QEG.PaperIII.clock_expansion (nvec n) (nvec_unit n) S hS
  set σ := nvec n ⬝ᵥ (S *ᵥ nvec n)
  set c := (1 / 2) * (4 * ((S *ᵥ nvec n - σ • nvec n) ⬝ᵥ (S *ᵥ nvec n - σ • nvec n)) + 3 * σ ^ 2)
  have hpath : ∀ ε : ℝ, clockRate (ε • S) n = Real.sqrt (nvec n ⬝ᵥ ((QEG.PaperIII.metricPath S ε)⁻¹ *ᵥ nvec n)) :=
    fun ε => by simp only [clockRate, QEG.PaperIII.metricPath, smul_smul, mul_comm (2 : ℝ) ε]
  have hg : ContinuousAt (fun t : ℝ => c * t + t ^ 2 * ρ t) 0 :=
    (by fun_prop : ContinuousAt (fun t : ℝ => c * t) 0).add ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2) 0).mul hρ)
  have h1 := hasDerivAt_mul_self_of_continuousAt hg
  have h2 : HasDerivAt (fun t : ℝ => 1 - σ * t + t * (c * t + t ^ 2 * ρ t)) (-σ + (c * 0 + 0 ^ 2 * ρ 0)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_sub 1).add h1
    convert this using 1
    · funext t; simp
    · simp
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at h2
  rw [nullRec_eq]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  rw [hpath, ht]; ring

/-- **A returned null phase datum along `n`** (Paper III, Lemmas 10.19 and 10.36): its energy `E(S, q)` on the static
strain `S` at whitened amplitude `q`. -/
structure DatumEnergy (n : S2') where
  E : Matrix (Fin 3) (Fin 3) ℝ → ℝ → ℝ
  /-- the adiabatic action of the mode, fixed by its amplitude, and its unstrained clock rate -/
  J : ℝ → ℝ
  ω₀ : ℝ
  /-- **the stationary energy at fixed adiabatic action is `J ω`** (the Hamiltonian of a mode in action–angle variables;
  a static strain changes the mode adiabatically, so `J` is conserved; standard, `CITED.md`), with `ω` the rate of the
  return clock of the null datum -/
  adiabatic : ∀ S q, E S q = J q * (ω₀ * clockRate S n)
  /-- the phase field of the datum at unit amplitude, and the coefficient of the phase action -/
  cZ : ℝ
  Ef : Fin 3 → ℝ
  Bf : Fin 3 → ℝ
  /-- on the unstrained chart the energy of the datum is the Hilbert monopole of its phase field, which scales with the
  amplitude (Paper II, Theorem 8.13, `QEG.PaperII.phase_energy`); it is written with the energy density `T₀₀` of the
  field at unit profile, and any other positive normalization of the profile (its integral over the support) is
  removed by `whitened` -/
  monopole : ∀ q, E 0 q = QEG.PaperII.phaseStress cZ QEG.PaperII.etaM QEG.PaperII.etaM (q • QEG.PaperII.fEB Ef Bf) 0 0
  /-- `q` is the whitened amplitude: the second derivative of the energy in it is one -/
  whitened : deriv (fun t => deriv (fun q => E 0 q) t) 0 = 1

/-- **The energy of the returned datum is `½ q² ω(S)/ω(0)`** (Paper III, Lemma 10.36), from Lemma 10.19 and Paper II:
the Hilbert monopole is quadratic in the amplitude (`phase_stress_quadratic`), so `E(0, q) = K q²`; the whitening gives
`2K = 1`; and at fixed adiabatic action `E(S, q) = E(0, q) ω(S)/ω(0)`. To first order in `S` it is
`½ q²(1 − ⟨n, S n⟩)`. -/
theorem DatumEnergy.eq {n : S2'} (D : DatumEnergy n) (S : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ) :
    D.E S q = 1 / 2 * q ^ 2 * clockRate S n := by
  set K := QEG.PaperII.phaseStress D.cZ QEG.PaperII.etaM QEG.PaperII.etaM (QEG.PaperII.fEB D.Ef D.Bf) 0 0
  have h0 : ∀ q, D.E 0 q = K * q ^ 2 := fun q => by
    rw [D.monopole, QEG.PaperII.phase_stress_quadratic]; ring
  have hd : ∀ t, deriv (fun q => D.E 0 q) t = 2 * K * t := fun t => by
    have : (fun q => D.E 0 q) = fun q => K * q ^ 2 := funext h0
    rw [this, ((hasDerivAt_pow 2 t).const_mul K).deriv]; ring
  have hK : K = 1 / 2 := by
    have h := D.whitened
    have : (fun t => deriv (fun q => D.E 0 q) t) = fun t => 2 * K * t := funext hd
    rw [this, deriv_const_mul_field', deriv_id''] at h
    linarith
  have hJ : D.J q * D.ω₀ = 1 / 2 * q ^ 2 := by
    have := D.adiabatic 0 q
    rw [clockRate_zero, h0, hK] at this; linarith
  rw [D.adiabatic, ← mul_assoc, hJ]

/-- **The hypotheses of `DatumEnergy` are met**: the mode of unit electric field along one axis, `J = ½ q²`, `ω₀ = 1`,
`cZ = 1`; its unstrained energy is `½ q²` and its second derivative is one. -/
noncomputable def datumEnergyWitness (n : S2') : DatumEnergy n where
  E S q := 1 / 2 * q ^ 2 * clockRate S n
  J q := 1 / 2 * q ^ 2
  ω₀ := 1
  adiabatic S q := by ring
  cZ := 1
  Ef := ![1, 0, 0]
  Bf := 0
  monopole q := by
    rw [QEG.PaperII.phase_stress_quadratic, QEG.PaperII.phase_energy, clockRate_zero]; simp; ring
  whitened := by
    have h : (fun t => deriv (fun q => 1 / 2 * q ^ 2 * clockRate 0 n) t) = fun t => t := by
      funext t; rw [clockRate_zero]
      have := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (1 : ℝ)
      rw [this.deriv]; ring
    simp only [h, deriv_id'']

/-- **The mixed leg** at the returned datum `a`, along the datum `q` and the symmetric strain `S`: `−a q ⟨n, S n⟩`; the
second derivative along the datum is one (`DatumEnergy.eq`, `clockRate_hasDerivAt`). -/
theorem mixed_leg {n : S2'} (D : DatumEnergy n) (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) (a q : ℝ) :
    deriv (fun ε : ℝ => deriv (fun η : ℝ => D.E (ε • S) (a + η * q)) 0) 0 = -(a * q * nullRec S n) ∧
      deriv (fun η : ℝ => deriv (fun t : ℝ => D.E 0 t) η) 0 = 1 := by
  have h2 : ∀ (S' : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ), HasDerivAt (fun t : ℝ => D.E S' t) (t * clockRate S' n) t :=
    fun S' t => by
      have := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (clockRate S' n)
      simp only [D.eq]
      refine this.congr_deriv ?_; ring
  refine ⟨?_, D.whitened⟩
  have h3 : (fun ε : ℝ => deriv (fun η : ℝ => D.E (ε • S) (a + η * q)) 0) = fun ε => a * q * clockRate (ε • S) n := by
    funext ε
    have k1 : HasDerivAt (fun η : ℝ => a + η * q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add a
    have k2 := h2 (ε • S) (a + 0 * q)
    have := (k2.comp (0 : ℝ) k1).deriv
    simp only [Function.comp_def, zero_mul, add_zero] at this
    rw [this]; ring
  rw [h3, ((clockRate_hasDerivAt S hS n).const_mul (a * q)).deriv]; ring

/-- **The null record is the Hilbert pairing of the dyad** (Paper III, Lemma 10.19, `QEG.PaperIII.record_source_splitting`):
`⟨n̂, S n̂⟩ = tr(n̂n̂ᵀ S)`; with it the mixed leg of the datum energy at the unit datum is the mixed vertex `−tr(n̂n̂ᵀ S)` of
Lemma 10.36 (`QEG.PaperIII.mixed_vertex`). -/
theorem nullRec_pairing {n : S2'} (D : DatumEnergy n) (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) :
    nullRec S n = (vecMulVec (fun i => co i n) (fun i => co i n) * S).trace ∧
      deriv (fun ε : ℝ => deriv (fun η : ℝ => D.E (ε • S) (1 + η * 1)) 0) 0 =
        -(vecMulVec (fun i => co i n) (fun i => co i n) * S).trace ∧
      HasDerivAt (fun q : ℝ => -(1 / 2) * q ^ 2 * (vecMulVec (fun i => co i n) (fun i => co i n) * S).trace)
        (-(vecMulVec (fun i => co i n) (fun i => co i n) * S).trace) 1 := by
  have h1 : nullRec S n = (vecMulVec (fun i => co i n) (fun i => co i n) * S).trace := by
    simp only [nullRec, trace, diag, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_three]; ring
  refine ⟨h1, ?_, QEG.PaperIII.mixed_vertex _ S⟩
  rw [(mixed_leg D S hS 1 1).1, h1]; ring

/-- the mean over the directions, with the weights of the cell -/
noncomputable def StaticCell.mean {𝒲 : World} (S : StaticCell 𝒲) (f : S2' → ℝ) : ℝ := (∫ n, S.weight n * f n ∂σ) / ∫ n, S.weight n ∂σ

/-- **The quadratic form of the handoff** (Lemma 10.32): half the direct form `D` on the strain `E`, the mixed derivative of the energy of the data at the returned datum `a`, and half their second derivative along the data `q`, in
the mean over the directions -/
noncomputable def handoffE {𝒲 : World} (S : StaticCell 𝒲) (Dt : ∀ n : S2', DatumEnergy n) (a D : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (q : S2' → ℝ) : ℝ :=
  D / 2 + S.mean (fun n => deriv (fun ε : ℝ => deriv (fun η : ℝ => (Dt n).E (ε • E) (a + η * q n)) 0) 0) + S.mean (fun n => deriv (fun η : ℝ => deriv (fun t : ℝ => (Dt n).E 0 t) η) 0 * q n ^ 2) / 2

theorem handoffE_eq {𝒲 : World} (S : StaticCell 𝒲) (Dt : ∀ n : S2', DatumEnergy n) (a D : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : Eᵀ = E) (q : S2' → ℝ) :
    handoffE S Dt a D E q = D / 2 - S.mean (fun n => a * q n * nullRec E n) + S.mean (fun n => q n ^ 2) / 2 := by
  have h1 : (fun n => deriv (fun ε : ℝ => deriv (fun η : ℝ => (Dt n).E (ε • E) (a + η * q n)) 0) 0) = fun n => -(a * q n * nullRec E n) := funext fun n => (mixed_leg (Dt n) E hE a (q n)).1
  have h2 : (fun n : S2' => deriv (fun η : ℝ => deriv (fun t : ℝ => (Dt n).E 0 t) η) 0 * q n ^ 2) = fun n => q n ^ 2 := funext fun n => by rw [(mixed_leg (Dt n) E hE a (q n)).2, one_mul]
  have h3 : S.mean (fun n => -(a * q n * nullRec E n)) = -S.mean (fun n => a * q n * nullRec E n) := by
    unfold StaticCell.mean; simp only [mul_neg, integral_neg, neg_div]
  unfold handoffE; rw [h1, h2, h3]; ring

/-- **The exchange through the phase data of all the directions** (Lemma 10.32): the least value of the form of the handoff over the data subtracts `a² C(E)` from the direct form `D`. -/
theorem handoff_exchange {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StaticCell 𝒲) (Dt : ∀ n : S2', DatumEnergy n) (a D : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : Eᵀ = E) :
    IsLeast (Set.range fun q : C(S2', ℝ) => handoffE S Dt a D E q) ((D - a ^ 2 * comparison E) / 2) := by
  simp only [handoffE_eq S Dt a D E hE]
  let n₀ : S2' := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hw : ∀ n, S.weight n = S.weight n₀ := fun n => one_factor (S.directions.single h𝒲) n n₀
  have hw0 := S.positive n₀
  have hσ : 0 < σu := by
    have h := comparison_sphere SE
    rw [comparison_SE] at h
    have h0 : 0 ≤ σu := measureReal_nonneg
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, div_zero] at h; norm_num at h
  have hm : ∀ f : S2' → ℝ, S.mean f = (∫ n, f n ∂σ) / σu := fun f => by
    unfold StaticCell.mean
    simp_rw [hw]
    rw [integral_const_mul, integral_const, smul_eq_mul]
    field_simp
  have hR : S.mean (fun n => nullRec E n ^ 2) = comparison E := by rw [hm, comparison_sphere]; rfl
  have hc := nullRec_cont E
  have key : ∀ q : C(S2', ℝ), D / 2 - S.mean (fun n => a * q n * nullRec E n) + S.mean (fun n => q n ^ 2) / 2 = (D - a ^ 2 * comparison E) / 2 + S.mean (fun n => (q n - a * nullRec E n) ^ 2) / 2 := fun q => by
    have hq := q.continuous
    have e : S.mean (fun n => (q n - a * nullRec E n) ^ 2) = S.mean (fun n => q n ^ 2) - 2 * S.mean (fun n => a * q n * nullRec E n) + a ^ 2 * S.mean (fun n => nullRec E n ^ 2) := by
      simp only [hm]
      have e1 : (fun n => (q n - a * nullRec E n) ^ 2) = fun n => q n ^ 2 - 2 * (a * q n * nullRec E n) + a ^ 2 * nullRec E n ^ 2 := funext fun n => by ring
      have i1 : Integrable (fun n => q n ^ 2) σ := integrable_cont (by fun_prop)
      have i2 : Integrable (fun n => 2 * (a * q n * nullRec E n)) σ := integrable_cont (by fun_prop)
      have i3 : Integrable (fun n => a ^ 2 * nullRec E n ^ 2) σ := integrable_cont (by fun_prop)
      have i4 : Integrable (fun n => q n ^ 2 - 2 * (a * q n * nullRec E n)) σ := i1.sub i2
      rw [e1, integral_add i4 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [e, hR]; ring
  refine ⟨⟨⟨fun n => a * nullRec E n, by fun_prop⟩, ?_⟩, ?_⟩
  · refine (key _).trans ?_
    have : S.mean (fun n => (a * nullRec E n - a * nullRec E n) ^ 2) = 0 := by rw [hm]; simp
    show _ + S.mean (fun n => (a * nullRec E n - a * nullRec E n) ^ 2) / 2 = _
    rw [this]; ring
  · rintro _ ⟨q, rfl⟩
    show _ ≤ D / 2 - S.mean (fun n => a * q n * nullRec E n) + S.mean (fun n => q n ^ 2) / 2
    rw [key]
    have : 0 ≤ S.mean (fun n => (q n - a * nullRec E n) ^ 2) := by rw [hm]; exact div_nonneg (integral_nonneg fun n => sq_nonneg _) hσ.le
    linarith

/-- the transverse projector -/
def trP (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec n n

/-- **The record of the returned datum** (Lemma 10.34): the first change of its transverse comparison `P γ P`, `γ = 1 + 2εS`, is `P S + S P` when `S` is transverse, and this is `2 S`. -/
theorem record_return {n : Fin 3 → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : Sᵀ = S) (h : S *ᵥ n = 0) (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ => (trP n * (1 + (2 * ε) • S) * trP n) i j) ((trP n * S + S * trP n) i j) 0 ∧ trP n * S + S * trP n = (2 : ℝ) • S := by
  have h1 : S * vecMulVec n n = 0 := by rw [mul_vecMulVec, h]; ext a b; simp [vecMulVec_apply]
  have h2 : vecMulVec n n * S = 0 := by rw [vecMulVec_mul, ← mulVec_transpose, hS, h]; ext a b; simp [vecMulVec_apply]
  have h3 : S * trP n = S := by unfold trP; rw [mul_sub, h1, mul_one, sub_zero]
  have h4 : trP n * S = S := by unfold trP; rw [sub_mul, h2, one_mul, sub_zero]
  have h5 : trP n * S + S * trP n = (2 : ℝ) • S := by rw [h3, h4, two_smul]
  refine ⟨?_, h5⟩
  have h6 : (fun ε : ℝ => (trP n * (1 + (2 * ε) • S) * trP n) i j) = fun ε => (trP n * trP n) i j + ε * (2 * S i j) := by
    funext ε
    rw [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, h4, h3]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h6, h5]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * S i j)).const_add ((trP n * trP n) i j)

/-- **The record of the returned datum is the first variation of its quarter turn** (Paper III, Lemma 10.34, Record;
`QEG.PaperIII.quarter_turn_variation`, `QEG.PaperIII.record_gram`): on the transverse plane, for the TT strain
`S = [[a, b], [b, −a]]`, `δI_γ = (tr S)ε − 2Sε` has the Hilbert–Schmidt Gram `4‖S‖²`, the Gram of `L_P S = 2S`
(`record_return`), and it vanishes on the transverse trace. -/
theorem record_quarter_turn (a b : ℝ) :
    (0 : ℝ) • !![(0 : ℝ), 1; -1, 0] - 2 • (!![a, b; b, -a] * !![(0 : ℝ), 1; -1, 0]) =
        !![2 * b, -a - a; -a - a, -(2 * b)] ∧
      (2 * b) ^ 2 + (-a - a) ^ 2 + (-a - a) ^ 2 + (-(2 * b)) ^ 2 = 4 * (a ^ 2 + b ^ 2 + b ^ 2 + (-a) ^ 2) ∧
      (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * b) ^ 2 + (2 * -a) ^ 2 = 4 * (a ^ 2 + b ^ 2 + b ^ 2 + (-a) ^ 2) := by
  have h := (QEG.PaperIII.quarter_turn_variation a b (-a)).2.2.2
  rw [show a + -a = 0 by ring] at h
  obtain ⟨g1, g2, -⟩ := QEG.PaperIII.record_gram a b 0 0 0
  exact ⟨h, g1, g2⟩

/-- the quarter turn about `n`: with it the phase group rotates the returned datum -/
def crossM (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, -n 2, n 1; n 2, 0, -n 0; -n 1, n 0, 0]

theorem quarter_norm {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {T : Matrix (Fin 3) (Fin 3) ℝ} (hT : Tᵀ = T) (h : T *ᵥ n = 0) : trace ((crossM n * T)ᵀ * (crossM n * T)) = trace (T * T) := by
  have h1 : (crossM n)ᵀ * crossM n = trP n := by
    have h2 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three, sq] using hn
    ext i j; fin_cases i <;> fin_cases j <;> simp [crossM, trP, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply] <;> linarith
  have h3 : trP n * T = T := by
    unfold trP; rw [sub_mul, one_mul, vecMulVec_mul, ← mulVec_transpose, hT, h]; ext a b; simp [vecMulVec_apply]
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ T, h1, h3, hT]

/-- the Gram of the record of the strain `S` and of the record `T` of the returned datum `a`, at the origin `ψ` of its phase -/
noncomputable def gramAt (a : ℝ) (n : Fin 3 → ℝ) (S T : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℝ) : ℝ :=
  let R := S + a • (Real.cos ψ • T + Real.sin ψ • (crossM n * T))
  trace (Rᵀ * R)

/-- **No cross term**: in the mean over the origins of the phase of the datum, none of which is recorded, the Gram of the two records is the sum of their Grams. -/
theorem gram_mean (a : ℝ) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (S : Matrix (Fin 3) (Fin 3) ℝ) {T : Matrix (Fin 3) (Fin 3) ℝ} (hT : Tᵀ = T) (h : T *ᵥ n = 0) :
    (∫ ψ in (0 : ℝ)..2 * Real.pi, gramAt a n S T ψ) / (2 * Real.pi) = trace (Sᵀ * S) + a ^ 2 * trace (T * T) := by
  have hq := quarter_norm hn hT h
  set K := crossM n * T
  have hc : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ, trace (Yᵀ * X) = trace (Xᵀ * Y) := fun X Y => by rw [← trace_transpose, transpose_mul, transpose_transpose]
  have e : gramAt a n S T = fun ψ => (trace (Sᵀ * S) + a ^ 2 * trace (T * T)) + (2 * a * trace (Sᵀ * T) * Real.cos ψ + 2 * a * trace (Sᵀ * K) * Real.sin ψ + 2 * a ^ 2 * trace (Tᵀ * K) * (Real.sin ψ * Real.cos ψ)) := by
    funext ψ
    unfold gramAt
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, smul_add]
    rw [hc S T, hc S K, hc T K, hq, hT]
    linear_combination (a ^ 2 * trace (T * T)) * Real.sin_sq_add_cos_sq ψ
  have hπ := Real.pi_pos
  rw [e, intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_cos, integral_sin, integral_sin_mul_cos₁, intervalIntegral.integral_const, smul_eq_mul]
  simp
  field_simp

/-- **The comparison of the TT block with the returned datum `a`**: the Gram of the records of the strain, its own and that of the datum (`record_return`), in the mean over the origins of the phase of the datum -/
noncomputable def directTT (a : ℝ) (n : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (∫ ψ in (0 : ℝ)..2 * Real.pi, gramAt a n S (trP n * S + S * trP n) ψ) / (2 * Real.pi)

/-- on the TT block it is `1 + 4a²` -/
theorem directTT_eq (a : ℝ) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : Sᵀ = S) (h : S *ᵥ n = 0) : directTT a n S = (1 + 4 * a ^ 2) * trace (S * S) := by
  unfold directTT
  rw [(record_return hS h 0 0).2, gram_mean a hn S (by rw [transpose_smul, hS]) (by rw [smul_mulVec, h, smul_zero]), hS, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]; ring

/-- the TT block of the characteristic `e₃` as strains of space -/
def ttEmbed (s : QEG.Unification.sym0) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(s : Fin 2 → Fin 2 → ℝ) 0 0, (s : Fin 2 → Fin 2 → ℝ) 0 1, 0;
    (s : Fin 2 → Fin 2 → ℝ) 1 0, (s : Fin 2 → Fin 2 → ℝ) 1 1, 0; 0, 0, 0]

/-- **The phase of the returned datum turns its record by the return circle** (Paper II, Proposition 6.4; `circ2`,
`return_circle`): on the TT block of the characteristic `e₃`, the quarter turn `e₃ ×` is the quarter turn of the
return, and `cos ψ T + sin ψ (e₃ × T)` is the return `circ2 ψ` of the record `T`. -/
theorem phase_return_circle (s : QEG.Unification.sym0) (ψ : ℝ) :
    crossM (Pi.single 2 1) * ttEmbed s = ttEmbed (quarter s) ∧
      Real.cos ψ • ttEmbed s + Real.sin ψ • (crossM (Pi.single 2 1) * ttEmbed s) = ttEmbed (circ2 ψ s) := by
  obtain ⟨s, h1, h2⟩ := s
  have hq : crossM (Pi.single 2 1) * ttEmbed ⟨s, h1, h2⟩ = ttEmbed (quarter ⟨s, h1, h2⟩) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ttEmbed, crossM, quarter, Matrix.mul_apply, Fin.sum_univ_three, QEG.Unification.sym0Equiv,
        Pi.single_apply] <;> linarith
  refine ⟨hq, ?_⟩
  rw [hq, circ2_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ttEmbed]

/-- **The record family of a TT strain with the returned datum** (Paper III, Lemma 10.34, Record embedding (a)–(e)):
the configuration record `R₀`, read at the amplitude `b` of the returned datum, and the record `R_ret` of the returned
datum of amplitude `b` at the origin `ψ` of its phase. -/
structure ReturnRecord (𝒲 : World) (n : Fin 3 → ℝ) where
  R0 : ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- (a) **no term on the old record**: the configuration record is the record of the strain coordinate of the
  carrier, which contains no returned datum; its entries at two amplitudes are not distinguished by any record -/
  noOld : ∀ S i j, (factorWorld 𝒲.B fun b : ℝ => R0 b S i j).Part 𝒲
  /-- the configuration record in the canonical chart, before any return, is the strain itself (self-calibration,
  Corollary «canonical tensor chart») -/
  chart : ∀ S, R0 0 S = S
  Rret : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- the record of the returned datum is linear in it and vanishes with it -/
  linear : ∀ b ψ S, Rret b ψ S = b • Rret 1 ψ S
  /-- the weight of the record of the returned datum relative to the first change of its comparison -/
  t : ℝ
  /-- (b) the return group acts on the returned datum by its unit-frame rotation (Paper II, Proposition 6.4): at the
  origin `ψ` of its phase the record is the first change `t L_P S` of its comparison (the first variation of its
  quarter turn, `record_quarter_turn`) turned by `ψ` about `n`, which is the return `circ2 ψ` on the TT block
  (`phase_return_circle`) -/
  phase : ∀ ψ S, Rret 1 ψ S = Real.cos ψ • (t • (trP n * S + S * trP n)) +
    Real.sin ψ • (crossM n * (t • (trP n * S + S * trP n)))
  /-- (c) **no rescaled record**: a weight `t ≠ 1` would be the first change of `PγP` in a fibre metric `t²` times the
  restriction, which is not the fibre metric of the return bundle. The alternative is excluded by the postulate
  (exclusion). -/
  oneT : (factorWorld 𝒲.B fun b : Bool => if b then t else 1).Part 𝒲

/-- **The comparison of the TT block with the returned datum** (Lemma 10.34): the mean, over the unrecorded origins `ψ`
of the phase, of the Gram of the record `R₀ + R_ret` of the strain `S` at the amplitude `a` -/
noncomputable def ReturnRecord.gram {𝒲 : World} {n : Fin 3 → ℝ} (F : ReturnRecord 𝒲 n) (a : ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (∫ ψ in (0 : ℝ)..2 * Real.pi, trace ((F.R0 a S + F.Rret a ψ S)ᵀ * (F.R0 a S + F.Rret a ψ S))) / (2 * Real.pi)

/-- **The comparison of the TT block with the returned datum is the mean Gram of the record family** (Lemma 10.34),
from the postulate: (a) the configuration record does not depend on the amplitude, so the records add and no record
is rotated (e); (c) the weight is one; (b) in the mean over the unrecorded origins of the phase the cross term
vanishes (`gram_mean`); hence the Gram is `directTT`, which is `(1 + 4a²)‖S‖²` on the TT block. -/
theorem returnRecord_gram {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {n : Fin 3 → ℝ} (F : ReturnRecord 𝒲 n) (a : ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    (∫ ψ in (0 : ℝ)..2 * Real.pi, trace ((F.R0 a S + F.Rret a ψ S)ᵀ * (F.R0 a S + F.Rret a ψ S))) / (2 * Real.pi) =
      directTT a n S := by
  have h0 : F.R0 a S = S := by
    ext i j
    have h : F.R0 a S i j = F.R0 0 S i j := one_factor ((F.noOld S i j).single h𝒲) a 0
    rw [h, F.chart]
  have ht : F.t = 1 := by
    have h := one_factor ((F.oneT).single h𝒲) true false
    simpa only [if_true, Bool.false_eq_true, if_false] using h
  have hR : ∀ ψ, F.R0 a S + F.Rret a ψ S = S + a • (Real.cos ψ • (trP n * S + S * trP n) +
      Real.sin ψ • (crossM n * (trP n * S + S * trP n))) := fun ψ => by
    rw [h0, F.linear, F.phase, ht, one_smul]
  unfold directTT gramAt
  simp only [hR]

/-- the record family of the witness: constant configuration record, unit weight -/
noncomputable def recordWitness {𝒲 : World} {n : Fin 3 → ℝ}
    (hc : ∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3), (factorWorld 𝒲.B fun _ : ℝ => S i j).Part 𝒲)
    (h1 : (factorWorld 𝒲.B fun b : Bool => if b then (1 : ℝ) else 1).Part 𝒲) : ReturnRecord 𝒲 n where
  R0 _ S := S
  noOld := hc
  chart _ := rfl
  Rret b ψ S := b • (Real.cos ψ • ((1 : ℝ) • (trP n * S + S * trP n)) +
    Real.sin ψ • (crossM n * ((1 : ℝ) • (trP n * S + S * trP n))))
  linear b ψ S := by simp only [one_smul]
  t := 1
  phase _ _ := one_smul _ _
  oneT := h1

/-- the hypotheses of `ReturnRecord` are met: the constant configuration record, the record of the returned datum with
unit weight, and the readings of constant quantities; on a nonzero TT strain its Gram is `(1 + 4a²)‖S‖² ≠ 0` -/
theorem returnRecord_witness {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hc : ∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3), (factorWorld 𝒲.B fun _ : ℝ => S i j).Part 𝒲)
    (h1 : (factorWorld 𝒲.B fun b : Bool => if b then (1 : ℝ) else 1).Part 𝒲) :
    ∃ F : ReturnRecord 𝒲 n, ∀ (a : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ), Sᵀ = S → S *ᵥ n = 0 →
      (∫ ψ in (0 : ℝ)..2 * Real.pi, trace ((F.R0 a S + F.Rret a ψ S)ᵀ * (F.R0 a S + F.Rret a ψ S))) /
        (2 * Real.pi) = (1 + 4 * a ^ 2) * trace (S * S) := by
  refine ⟨recordWitness hc h1, ?_⟩
  intro a S hS hSn
  rw [returnRecord_gram h𝒲, directTT_eq a hn hS hSn]

/-- **The TT form after the handoff**, relative to the form before it: the coefficient of the least value of `handoffE` on the TT block (`metric_contact`) -/
noncomputable def rhoTT (a : ℝ) : ℝ := 1 + (4 - 2 / 15) * a ^ 2
/-- **The scalar source form after the handoff**, relative to the form before it -/
noncomputable def rhoSc (a : ℝ) : ℝ := 1 - 1 / 3 * a ^ 2
/-- **The second metric contact** (Theorem 10.37): the quotient of the scalar source form and the TT form -/
noncomputable def contactG (a : ℝ) : ℝ := rhoSc a / rhoTT a

/-- **The static laws at the primitive moduli**: with the volume stiffness `K_E` and the shear stiffness `κ/15`, Newton's law holds exactly with `𝒢 = 1/K_E` and Coulomb's with `K_c = κ/15`. -/
theorem static_laws {κ KE : ℝ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (B : Matrix m n ℝ) (hB : (Bᵀ * B).PosDef) (𝒢 Kc : ℝ) :
    StaticLaws B KE (κ / 15) 𝒢 Kc ↔ 𝒢 = 1 / KE ∧ Kc = κ / 15 := by
  have hs : (Bᵀ * B)ᵀ = Bᵀ * B := PaperIII.posDef_symm hB
  have hf : ∀ J₁ J₂ : n → ℝ, forceMin (Bᵀ * B) KE (J₁ + J₂) - forceMin (Bᵀ * B) KE J₁ - forceMin (Bᵀ * B) KE J₂ = -(1 / KE) * (J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂) := fun J₁ J₂ => by
    obtain ⟨-, h, -⟩ := PaperIII.interaction_energies (Bᵀ * B) hs J₁ J₂ KE
    unfold forceMin
    have e : -(1 / KE) * (J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂) = -(J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂) / KE := by ring
    rw [e, ← h]; ring
  have hx : ∀ J₁ J₂ : n → ℝ, fluxMin (Bᵀ * B) (κ / 15) (J₁ + J₂) - fluxMin (Bᵀ * B) (κ / 15) J₁ - fluxMin (Bᵀ * B) (κ / 15) J₂ = κ / 15 * (J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂) := fun J₁ J₂ => by
    obtain ⟨-, -, h⟩ := PaperIII.interaction_energies (Bᵀ * B) hs J₁ J₂ (κ / 15)
    unfold fluxMin
    rw [← h]; ring
  let J : n → ℝ := fun _ => 1
  have hJ : J ≠ 0 := fun h => by obtain ⟨i⟩ := ‹Nonempty n›; exact one_ne_zero (congrFun h i)
  have hp : J ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J ≠ 0 := by
    have h := hB.inv.dotProduct_mulVec_pos hJ
    simpa using h.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have k1 := h1 J J
    have k2 := h2 J J
    rw [hf] at k1; rw [hx] at k2
    exact ⟨(neg_injective (mul_right_cancel₀ hp k1)).symm, (mul_right_cancel₀ hp k2).symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨hf, hx⟩

/-- **The placement of the two contacts in Newton's coefficient** (Paper III, Theorem «absolute gravity closure»,
placement of `𝒟_G`): the Newton coefficient is the inverse-Hessian Gram of the rest source; the handoff multiplies the
stiffness of the propagating block by `ρ_TT`, which enters the inverse Hessian as `ρ_TT⁻¹`, and the source form on the
scalar line by `ρ_sc`, the Gram of the source read with amplitude `√ρ_sc`; the least force energy is multiplied by
`ρ_sc/ρ_TT`. -/
theorem handoff_placement {n : Type} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) {KE ρT ρS : ℝ} (hS : 0 ≤ ρS)
    (J : n → ℝ) : forceMin L (ρT * KE) (√ρS • J) = ρS / ρT * forceMin L KE J := by
  unfold forceMin
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hs : √ρS * √ρS = ρS := Real.mul_self_sqrt hS
  by_cases hT : ρT = 0
  · simp [hT]
  by_cases hK : KE = 0
  · simp [hK]
  field_simp
  have hs2 : √ρS ^ 2 = ρS := Real.sq_sqrt hS
  rw [hs2]; ring

/-- **Newton's law after the handoff, for the placement of Theorem «absolute gravity closure»**: if the TT contact sits
in the stiffness and the scalar contact on the source (the placement itself is not derived here), the interaction of
two rest sources has the coefficient `(ρ_sc/ρ_TT)/K_E`; at `K_E = κ/9` it is `𝒟_G · 9/κ`. -/
theorem newton_handoff {n : Type} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) (hL : Lᵀ = L) (κ a : ℝ)
    (ha : 0 ≤ rhoSc a) (J₁ J₂ : n → ℝ) :
    forceMin L (rhoTT a * (κ / 9)) (√(rhoSc a) • (J₁ + J₂)) - forceMin L (rhoTT a * (κ / 9)) (√(rhoSc a) • J₁) -
      forceMin L (rhoTT a * (κ / 9)) (√(rhoSc a) • J₂) = -(contactG a * (9 / κ)) * (J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) := by
  rw [handoff_placement L ha, handoff_placement L ha, handoff_placement L ha]
  obtain ⟨-, h, -⟩ := PaperIII.interaction_energies L hL J₁ J₂ (κ / 9)
  have e : forceMin L (κ / 9) (J₁ + J₂) - forceMin L (κ / 9) J₁ - forceMin L (κ / 9) J₂ =
      -(J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) / (κ / 9) := by unfold forceMin; rw [← h]; ring
  have e2 : rhoSc a / rhoTT a * forceMin L (κ / 9) (J₁ + J₂) - rhoSc a / rhoTT a * forceMin L (κ / 9) J₁ -
      rhoSc a / rhoTT a * forceMin L (κ / 9) J₂ =
      rhoSc a / rhoTT a * (forceMin L (κ / 9) (J₁ + J₂) - forceMin L (κ / 9) J₁ - forceMin L (κ / 9) J₂) := by ring
  rw [e2, e, contactG]
  by_cases hκ : κ = 0
  · simp [hκ]
  field_simp

/-- **The metric contact of the carrier** (Theorems 10.37 and 10.42), from the postulate. -/
theorem metric_contact {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲) (Dt : ∀ n : S2', DatumEnergy n) :
    -- the TT form in the direction `n`: the direct term, minus the exchange
    -- (the direct term is the comparison of the record family of the returned datum, `ReturnRecord.gram`)
    (∀ (n : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), n ⬝ᵥ n = 1 → Eᵀ = E → E *ᵥ n = 0 → trace E = 0 → ∀ F : ReturnRecord 𝒲 n,
      IsLeast (Set.range fun q : C(S2', ℝ) => handoffE S Dt A.returned (F.gram A.returned E) E q) (rhoTT A.returned * trace (E * E) / 2)) ∧
    -- the scalar source form: the direct contact has no scalar element, and the exchange is the only term
    (∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 → PaperIII.ttProj n 1 = 0) ∧
    (∀ E : Matrix (Fin 3) (Fin 3) ℝ, Eᵀ = E → traceFree E = 0 →
      IsLeast (Set.range fun q : C(S2', ℝ) => handoffE S Dt A.returned (trace (E * E)) E q) (rhoSc A.returned * trace (E * E) / 2)) ∧
    -- the quotient of the two forms
    |contactG A.returned - (1 - 21 / 5 * A.returned ^ 2)| ≤ 17 * A.returned ^ 4 ∧ 0.999776 ≤ contactG A.returned ∧ contactG A.returned ≤ 0.999777 ∧
    -- the static laws with the TT form in the stiffness of Newton's law and the scalar form in its source
    ∃ κ : ℝ, 0 < κ ∧ (∀ E, S.energy E = κ * comparison E) ∧ contactG A.returned * (9 / κ) * (κ / 15) = 3 / 5 * contactG A.returned ∧
      ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (B : Matrix m n ℝ), (Bᵀ * B).PosDef → ∀ 𝒢 Kc : ℝ,
        StaticLaws B (rhoTT A.returned * (κ / 9) / rhoSc A.returned) (κ / 15) 𝒢 Kc ↔ 𝒢 = contactG A.returned * (9 / κ) ∧ Kc = κ / 15 := by
  obtain ⟨κ, hκ, hE⟩ := static_modulus h𝒲 S
  set a := A.returned with ha
  have hw := A.return_window h𝒲
  have ha0 : 0 < a := hw.2.2
  have a1 : 1 / 137.036 ≤ a := by rw [div_le_iff₀ (by norm_num)]; have := hw.2.1; rw [div_le_iff₀ ha0] at this; linarith
  have a2 : a ≤ 1 / 137.035998 := by rw [le_div_iff₀ (by norm_num)]; have := hw.1; rw [le_div_iff₀ ha0] at this; linarith
  have b1 : (1 / 137.036) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) a1 2
  have b2 : a ^ 2 ≤ (1 / 137.035998) ^ 2 := pow_le_pow_left₀ ha0.le a2 2
  have hD : 0 < rhoTT a := by unfold rhoTT; nlinarith [sq_nonneg a]
  have hN : 0 < rhoSc a := by unfold rhoSc; norm_num at b2 ⊢; linarith
  refine ⟨fun n E hn h1 h2 h3 F => ?_, fun n hn => (PaperIII.tt_projector n hn 1).1, fun E h1 h2 => ?_, ?_, ?_, ?_, κ, hκ, hE, by field_simp; ring, fun m n _ _ _ _ B hB 𝒢 Kc => ?_⟩
  · have hF : F.gram a E = directTT a n E := returnRecord_gram h𝒲 F a E
    rw [hF]
    have h := handoff_exchange h𝒲 S Dt a (directTT a n E) E h1
    have e : directTT a n E - a ^ 2 * comparison E = rhoTT a * trace (E * E) := by
      rw [directTT_eq a hn h1 h2, comparison_eq E h1, h3]; unfold rhoTT; ring
    rwa [e] at h
  · have h := handoff_exchange h𝒲 S Dt a (trace (E * E)) E h1
    have e : trace (E * E) - a ^ 2 * comparison E = rhoSc a * trace (E * E) := by
      have h4 : E = (trace E / 3) • 1 := by
        have : E - (trace E / 3) • 1 = 0 := h2
        exact sub_eq_zero.1 this
      have h5 : trace (E * E) = trace E ^ 2 / 3 := by
        conv_lhs => rw [h4]
        simp [trace_smul]; ring
      rw [comparison_eq E h1, h5]; unfold rhoSc; ring
    rwa [e] at h
  · have e : contactG a - (1 - 21 / 5 * a ^ 2) = 406 / 25 * a ^ 4 / rhoTT a := by
      unfold contactG; rw [eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']; unfold rhoTT rhoSc; ring
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ hD]
    unfold rhoTT
    nlinarith [pow_pos ha0 4, pow_pos ha0 6]
  · unfold contactG; rw [le_div_iff₀ hD]; unfold rhoTT rhoSc; norm_num at b1 b2 ⊢; linarith
  · unfold contactG; rw [div_le_iff₀ hD]; unfold rhoTT rhoSc; norm_num at b1 b2 ⊢; linarith
  · rw [static_laws B hB]
    have e : 1 / (rhoTT a * (κ / 9) / rhoSc a) = contactG a * (9 / κ) := by unfold contactG; field_simp
    rw [e]

/-- **The placement of `𝒟_G` by composition** (Paper III, Theorem «absolute gravity closure»: the Newton coefficient is
the inverse-Hessian Gram of the rest source; Lemma «metric contact domain separation»): the handoff multiplies the form
of a TT strain by the ratio `ρ_T` of the least value of its handoff form to its value before, which is the stiffness of
the propagating block and enters the inverse Hessian; and the form of the scalar source line by the ratio `ρ_S` of the
least value of its handoff form, which enters the source. Both ratios are read from `metric_contact`, and the Newton
interaction of two rest sources has the coefficient `(ρ_S/ρ_T)/K_E = 𝒟_G/K_E`. -/
theorem newton_by_composition {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲) (Dt : ∀ n : S2', DatumEnergy n)
    {nv : Fin 3 → ℝ} {E Es : Matrix (Fin 3) (Fin 3) ℝ} (hn : nv ⬝ᵥ nv = 1) (hE : Eᵀ = E) (hEn : E *ᵥ nv = 0)
    (hEt : trace E = 0) (hE0 : trace (E * E) ≠ 0) (hEs : Esᵀ = Es) (hEsf : traceFree Es = 0)
    (hEs0 : trace (Es * Es) ≠ 0) {mT mS : ℝ}
    (F : ReturnRecord 𝒲 nv) (hT : IsLeast (Set.range fun q : C(S2', ℝ) => handoffE S Dt A.returned (F.gram A.returned E) E q) mT)
    (hS : IsLeast (Set.range fun q : C(S2', ℝ) => handoffE S Dt A.returned (trace (Es * Es)) Es q) mS)
    {m : Type} [Fintype m] [DecidableEq m] (L : Matrix m m ℝ) (hL : Lᵀ = L) (KE : ℝ) (J₁ J₂ : m → ℝ) :
    let ρT := mT / (trace (E * E) / 2)
    let ρS := mS / (trace (Es * Es) / 2)
    ρS / ρT = contactG A.returned ∧
      forceMin L (ρT * KE) (√ρS • (J₁ + J₂)) - forceMin L (ρT * KE) (√ρS • J₁) - forceMin L (ρT * KE) (√ρS • J₂) =
        -(ρS / ρT / KE) * (J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) := by
  intro ρT ρS
  obtain ⟨h1, -, h3, -, -, -, -⟩ := metric_contact h𝒲 A S Dt
  have eT : mT = rhoTT A.returned * trace (E * E) / 2 := hT.unique (h1 nv E hn hE hEn hEt F)
  have eS : mS = rhoSc A.returned * trace (Es * Es) / 2 := hS.unique (h3 Es hEs hEsf)
  have hρT : ρT = rhoTT A.returned := by simp only [ρT, eT]; field_simp
  have hρS : ρS = rhoSc A.returned := by simp only [ρS, eS]; field_simp
  have hw := A.return_window h𝒲
  have ha0 : 0 < A.returned := hw.2.2
  have a2 : A.returned ≤ 1 / 137.035998 := by
    rw [le_div_iff₀ (by norm_num)]; have := hw.1; rw [le_div_iff₀ ha0] at this; linarith
  have hSnn : 0 ≤ ρS := by
    rw [hρS]; unfold rhoSc
    have : A.returned ^ 2 ≤ (1 / 137.035998) ^ 2 := pow_le_pow_left₀ ha0.le a2 2
    norm_num at this ⊢; linarith
  refine ⟨by rw [hρT, hρS]; rfl, ?_⟩
  rw [handoff_placement L hSnn, handoff_placement L hSnn, handoff_placement L hSnn]
  obtain ⟨-, h, -⟩ := PaperIII.interaction_energies L hL J₁ J₂ KE
  have e : forceMin L KE (J₁ + J₂) - forceMin L KE J₁ - forceMin L KE J₂ = -(J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) / KE := by
    unfold forceMin; rw [← h]; ring
  have e2 : ρS / ρT * forceMin L KE (J₁ + J₂) - ρS / ρT * forceMin L KE J₁ - ρS / ρT * forceMin L KE J₂ =
      ρS / ρT * (forceMin L KE (J₁ + J₂) - forceMin L KE J₁ - forceMin L KE J₂) := by ring
  rw [e2, e]; ring

/-- **Typed separation of the direct metric contact and the exchange** (Paper III, Lemma «Typed separation of the
direct metric contact and the exchange calibration»): the range of the TT projector is the TT block — its outputs are
TT (`tt_projector`) and a transverse, traceless, symmetric strain is fixed by it — which is the propagating block of
the strain (the tensor pole of Paper I, `tensor_pole_master`), so the direct contact acts on the propagating block; every operator
compressed by it has no scalar matrix element (`no_scalar_contact`); and the rest source, read on the unit energy field
`I/3` (`unit_energy_volume`), is killed by it, so its only dressing is the exchange. -/
theorem contact_typing {nv : Fin 3 → ℝ} (hn : nv ⬝ᵥ nv = 1) :
    (∀ E : Matrix (Fin 3) (Fin 3) ℝ, Eᵀ = E → E *ᵥ nv = 0 → trace E = 0 → PaperIII.ttProj nv E = E) ∧
      (∀ C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ,
        PaperIII.ttProj nv (C (PaperIII.ttProj nv 1)) = 0) ∧
      PaperIII.ttProj nv ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  refine ⟨fun E hE hEn hEt => ?_, PaperIII.no_scalar_contact nv hn, ?_⟩
  · have h1 : E * vecMulVec nv nv = 0 := by rw [mul_vecMulVec, hEn]; ext a b; simp [vecMulVec_apply]
    have h2 : vecMulVec nv nv * E = 0 := by
      rw [vecMulVec_mul, ← mulVec_transpose, hE, hEn]; ext a b; simp [vecMulVec_apply]
    have hPE : (1 - vecMulVec nv nv) * E = E := by rw [sub_mul, h2, one_mul, sub_zero]
    have hEP : E * (1 - vecMulVec nv nv) = E := by rw [mul_sub, h1, mul_one, sub_zero]
    simp only [PaperIII.ttProj]
    rw [hPE, hEP, hEt]; simp
  · have h := (PaperIII.tt_projector nv hn 1).1
    have e : PaperIII.ttProj nv ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        (1 / 3 : ℝ) • PaperIII.ttProj nv 1 := by
      simp only [PaperIII.ttProj, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, smul_sub, smul_smul]
      ring_nf
    rw [e, h, smul_zero]

/-- **Newton's coefficient after the handoff, typed** (Paper III, Theorem «absolute gravity closure»): the TT strain
is in the range of the direct contact and the rest source `I/3` is killed by it (`contact_typing`), so the TT ratio
multiplies the stiffness and the scalar ratio the source (`newton_by_composition`), and the coefficient is
`𝒟_G/K_E`. -/
theorem newton_typed {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲) (Dt : ∀ n : S2', DatumEnergy n)
    {nv : Fin 3 → ℝ} {E : Matrix (Fin 3) (Fin 3) ℝ} (hn : nv ⬝ᵥ nv = 1) (hE : Eᵀ = E) (hEn : E *ᵥ nv = 0)
    (hEt : trace E = 0) (hE0 : trace (E * E) ≠ 0) {mT mS : ℝ}
    (F : ReturnRecord 𝒲 nv) (hT : IsLeast (Set.range fun q : C(S2', ℝ) => handoffE S Dt A.returned (F.gram A.returned E) E q) mT)
    (hS : IsLeast (Set.range fun q : C(S2', ℝ) => handoffE S Dt A.returned
      (trace (((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * ((1 / 3 : ℝ) • 1))) ((1 / 3 : ℝ) • 1) q) mS)
    {m : Type} [Fintype m] [DecidableEq m] (L : Matrix m m ℝ) (hL : Lᵀ = L) (KE : ℝ) (J₁ J₂ : m → ℝ) :
    PaperIII.ttProj nv E = E ∧ PaperIII.ttProj nv ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ∧
      let ρT := mT / (trace (E * E) / 2)
      let ρS := mS / (trace (((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * ((1 / 3 : ℝ) • 1)) / 2)
      ρS / ρT = contactG A.returned ∧
        forceMin L (ρT * KE) (√ρS • (J₁ + J₂)) - forceMin L (ρT * KE) (√ρS • J₁) -
          forceMin L (ρT * KE) (√ρS • J₂) = -(ρS / ρT / KE) * (J₁ ⬝ᵥ L⁻¹ *ᵥ J₂) := by
  obtain ⟨t1, -, t3⟩ := contact_typing hn
  have hEs0 : trace (((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * ((1 / 3 : ℝ) • 1)) ≠ 0 := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hf : traceFree ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    simp only [traceFree, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; norm_num
  exact ⟨t1 E hE hEn hEt, t3, newton_by_composition h𝒲 A S Dt hn hE hEn hEt hE0 (by rw [transpose_smul, transpose_one])
    hf hEs0 F hT hS L hL KE J₁ J₂⟩

/-! ### The static constants in the units of the joint action -/

/-- **The Coulomb coefficient of the joint action**: the charge `m ħ` times the static field of the charge `n ħ` (`static_response`) is `n m αħ/r`. -/
theorem coulomb_energy (z ħ n m r : ℝ) : m * ħ * (n * ħ / (4 * Real.pi * (-4 * z)) / r) = n * m * (alphaPh z ħ * ħ) / r := by
  rw [← static_alpha]; ring

/-- **The static product in the units of the joint action** (not in the text, which states that a reference length is needed; this is that length). The product `𝒢 K_e` is read here as that of `G_N/c⁴` and `αħc`: `G_N/c⁴` and `αħc` are the coefficients of Newton's law for energies and of Coulomb's law for characters; their product is a length squared. It has the value
`(3/5) D` in the unit `L` exactly when `L² = (5/24) α² ℓ²/D`, where `ℓ` is the unit of the phase of the two static blocks, `ℓ² = 8ħG_N/(αc³)` (`constants_positive`). -/
theorem reference_length {G α ħ cl ell L D : ℝ} (hG : 0 < G) (hα : 0 < α) (hħ : 0 < ħ) (hcl : 0 < cl) (hL : 0 < L) (hD : 0 < D) (h : ell ^ 2 = 8 * ħ * G / (α * cl ^ 3)) :
    G / cl ^ 4 * (α * ħ * cl) / L ^ 2 = 3 / 5 * D ↔ L ^ 2 = 5 / 24 * α ^ 2 * ell ^ 2 / D := by
  rw [h, div_eq_iff (by positivity), eq_div_iff hD.ne']
  have e1 : G / cl ^ 4 * (α * ħ * cl) = G * α * ħ / cl ^ 3 := by field_simp
  have e2 : 5 / 24 * α ^ 2 * (8 * ħ * G / (α * cl ^ 3)) = 5 / 3 * (G * α * ħ / cl ^ 3) := by field_simp; ring
  rw [e1, e2]
  constructor <;> intro h <;> linarith

end QEG.Unification.Chain
