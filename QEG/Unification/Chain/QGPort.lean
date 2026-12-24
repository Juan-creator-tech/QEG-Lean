module

public import QEG.Unification.Chain.QGCell
public import QEG.Unification.Chain.QGInputs
public import QEG.PaperV.Metrology
public import QEG.Principle.BridgeChains
public import QEG.PaperIV.ReturnedDepth

/-!
# The scalar port of the saturating channel (Paper V, Supplement Prop. «Scalar port of the saturating channel»;
Prop. «Vacuum action-cell syzygies»: `λ_QEG = λ_vac/S_ret²`, `γ₄ = νλ_QEG = 1/(8π²c¹¹S_ret²)`)

**Starting points**: the vacuum action cell (`QGCell`: `λ_vac = 1/(4πc⁵)`, `ν = 1/(2πc⁶)`); the endpoint inequality
`PaperIII.segment_stiffness` (Cauchy–Schwarz on an interval); the decagonal caliper and the scale-Haar depth of the
transverse shell (`PaperV.caliper_ratio`, `PaperV.packing_depth`); the returned fine-structure invariant
(`QGInputs.alphaQEG_eq_returned`); the postulate (`one_factor`).

* `port_cs`: `(∫₀^S u)² ≤ S ∫₀^S u²` for continuous `u`.
* `port_storage`: on a port with readout `c₁ ∫ u` and storage `½ c₂ ∫ u²` over a depth interval of Haar length `S`,
  the least storage of the datum `a` is `a²/(2DD*)`, `DD* = c₁²S/c₂`, attained by the homogeneous vector.
* `ScalarPort`: the localized port of the transverse shell, with the storage read as the invariant mean (`c₂S = 1`) and
  the readout with the returned character (`c₁ = 1 − 7α`, `α` the returned invariant).
* `port_DDstar`: `DD* = S_ret²`, `S_ret = log(1+√5)(1 − 7α)·…`; `port_coupling`: `λ_loc = λ_vac/S_ret²`;
  `gamma_carrier`: in the SI chart `νλ_loc = gammaQEG`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Real QEG.PaperI MeasureTheory

/-- **Cauchy–Schwarz on the depth interval**: `(∫₀^S u)² ≤ S ∫₀^S u²`, from the endpoint inequality of a segment
applied to the primitive of `u`. -/
theorem port_cs {S : ℝ} (hS : 0 < S) (u : ℝ → ℝ) (hu : Continuous u) :
    (∫ x in (0 : ℝ)..S, u x) ^ 2 ≤ S * ∫ x in (0 : ℝ)..S, u x ^ 2 := by
  have hprim : ∀ s, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, u x) (u s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 s) hu.aestronglyMeasurable.stronglyMeasurableAtFilter
      hu.continuousAt
  have h := (PaperIII.segment_stiffness 1 S (∫ x in (0 : ℝ)..S, u x) hS (fun t => ∫ x in (0 : ℝ)..t, u x) u hprim hu
    (by simp) rfl).1
  simp only [one_pow, one_mul] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hS] at h
  linarith

/-- **The least storage on the port** (Paper V, Supplement Prop. «Scalar port», with Paper II Thm. 13.3): a datum `a`
read by `u ↦ c₁ ∫₀^S u` is stored at least with `½ c₂ ∫₀^S u² ≥ a²/(2DD*)`, `DD* = c₁²S/c₂`, and the homogeneous
vector `u = a/(c₁S)` attains it. -/
theorem port_storage {c₁ c₂ S a : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hS : 0 < S) :
    (∀ u : ℝ → ℝ, Continuous u → c₁ * ∫ x in (0 : ℝ)..S, u x = a →
      a ^ 2 / (2 * (c₁ ^ 2 * S / c₂)) ≤ 1 / 2 * (c₂ * ∫ x in (0 : ℝ)..S, u x ^ 2)) ∧
    c₁ * (∫ _x in (0 : ℝ)..S, a / (c₁ * S)) = a ∧
      1 / 2 * (c₂ * ∫ _x in (0 : ℝ)..S, (a / (c₁ * S)) ^ 2) = a ^ 2 / (2 * (c₁ ^ 2 * S / c₂)) := by
  refine ⟨fun u hu hread => ?_, ?_, ?_⟩
  · have hcs := port_cs hS u hu
    have hint : ∫ x in (0 : ℝ)..S, u x = a / c₁ := by field_simp; linarith
    rw [hint] at hcs
    rw [div_le_iff₀ (by positivity)]
    have : a ^ 2 ≤ c₁ ^ 2 * (S * ∫ x in (0 : ℝ)..S, u x ^ 2) := by
      have := mul_le_mul_of_nonneg_left hcs (sq_nonneg c₁)
      rwa [div_pow, mul_div_cancel₀ _ (by positivity : c₁ ^ 2 ≠ 0)] at this
    have e : 1 / 2 * (c₂ * ∫ x in (0 : ℝ)..S, u x ^ 2) * (2 * (c₁ ^ 2 * S / c₂)) =
        c₁ ^ 2 * (S * ∫ x in (0 : ℝ)..S, u x ^ 2) := by field_simp
    linarith
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp

/-- **The quartic coupling of a chart** (Paper IV, Supplement Prop. «A convex trace–shear family» (ii)): the family
`ρ_vac[a/2 x² + b/2 ‖S‖² + λ/4 (x² + κ_V‖S‖²)²]` has the generated source quartic `c₄ Q_src²` as its quartic part exactly
when `ρ_vac λ = 4c₄`: matching the coefficient of `Q_src²`. -/
theorem coupling_of_storage {ρ lam c₄ : ℝ} (hρ : ρ ≠ 0) (h : ∀ Q : ℝ, ρ * (lam / 4 * Q ^ 2) = c₄ * Q ^ 2) :
    lam = 4 * c₄ / ρ := by
  have := h 1; field_simp; linarith

/-- **The localized scalar port of the transverse shell** (Paper V, Supplement Prop. «Scalar port of the saturating
channel», proof). The port lies on the depth interval `[r₀, r_c]` of the primitive transverse shell, with the decagonal
caliper `r_c = 2 r₀/(2 sin(π/10))` (`PaperV.decagon_circumradius`); its depths are unresolved and scale-congruent
subintervals are equivalent, so readout and storage are multiples `c₁`, `c₂` of the scale-Haar measure (unique up to a
factor, `PaperV.scale_haar_unique`), of total length `S = ∫_{r₀}^{r_c} dr/r`. Two readings fix the factors:
* `storeMean`: the storage is the energy of the prepared vector, stationary and composed along no orbit, so its norm
  is the invariant mean and gives the homogeneous vector the cell storage: `c₂ S = 1`;
* `readRet`: the readout accumulates the returned depth, the bulk record of a localized datum being its integral with
  the full returned measure, whose character is constant on the interval: `c₁ = 1 − 7α²`, with `α` the returned
  invariant of the carrier. The candidate readings are `(1 − 7α²)^k` (Paper IV, Supp. Prop. «returned depth»); this
  field is a declared exclusion with the text's argument: `k = 0` contradicts the exchange (`readRet_not_unweighted`,
  from `ReturnedDepth.unweighted_contradiction` and `PhaseCarrier.return_window`), and `k ≥ 2` inserts the returned
  character more often than the single exchanged mode of coefficient `−7` requires (minimality). -/
structure ScalarPort (𝒲 : World) (A : PhaseCarrier 𝒲) where
  r₀ : ℝ
  hr₀ : 0 < r₀
  c₁ : ℝ
  c₂ : ℝ
  h₁ : 0 < c₁
  h₂ : 0 < c₂
  storeMean : (factorWorld 𝒲.B fun b : Bool =>
    if b then c₂ * ∫ r in r₀..2 * (r₀ / (2 * Real.sin (π / 10))), r⁻¹ else 1).Part 𝒲
  readRet : (factorWorld 𝒲.B fun b : Bool =>
    if b then c₁ else QEG.PaperIV.ReturnedDepth.depthReading A.returned 1 1).Part 𝒲

/-- **The unweighted reading is refuted**: for every phase carrier of the world the returned invariant is nonzero
(`return_window`), so the reading `k = 0` differs from the returned one (`unweighted_contradiction`). -/
theorem readRet_not_unweighted {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) :
    QEG.PaperIV.ReturnedDepth.depthReading A.returned 1 1 ≠
      QEG.PaperIV.ReturnedDepth.depthReading A.returned 1 0 :=
  QEG.PaperIV.ReturnedDepth.unweighted_contradiction _ _ (A.return_window h𝒲).2.2.ne' one_ne_zero

namespace ScalarPort

variable {𝒲 : World} {A : PhaseCarrier 𝒲} (P : ScalarPort 𝒲 A)

/-- the scale-Haar length of the depth interval -/
noncomputable def S : ℝ := ∫ r in P.r₀..2 * (P.r₀ / (2 * Real.sin (π / 10))), r⁻¹

/-- **The packing depth** `S_pack = log(1+√5)` (Paper V, Prop. «depth interval», `caliper_ratio`, `packing_depth`). -/
theorem S_eq : P.S = Real.log (1 + √5) := by
  have hc : 2 * (P.r₀ / (2 * Real.sin (π / 10))) = (1 + √5) * P.r₀ := by
    rw [show 2 * (P.r₀ / (2 * Real.sin (π / 10))) = (2 * (P.r₀ / (2 * Real.sin (π / 10))) / P.r₀) * P.r₀ by
      field_simp, PaperV.caliper_ratio P.hr₀.ne']
  unfold S; rw [hc]; exact PaperV.packing_depth P.hr₀

/-- the returned depth `S_ret = S_pack (1 − 7α²)` -/
noncomputable def Sret (_P : ScalarPort 𝒲 A) : ℝ := Real.log (1 + √5) * (1 - 7 * A.returned ^ 2)

/-- **The port constant** (Paper V, Supplement Prop. «Scalar port»), from the postulate: `c₂ S_pack = 1`,
`c₁ = 1 − 7α²`, so `DD* = c₁²S/c₂ = S_ret²`. -/
theorem port_DDstar (h𝒲 : 𝒲.SingleSubstrate) : P.c₁ ^ 2 * P.S / P.c₂ = P.Sret ^ 2 := by
  have hm := one_factor (P.storeMean.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at hm
  have hr := one_factor (P.readRet.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at hr
  rw [QEG.PaperIV.ReturnedDepth.returned_depth_value, mul_one] at hr
  have hS : P.c₂ * P.S = 1 := hm
  have hlog : 0 < Real.log (1 + √5) := Real.log_pos (by have h5 : (0:ℝ) < √5 := (by positivity); linarith)
  rw [P.S_eq] at hS ⊢
  have hc2 : P.c₂ = 1 / Real.log (1 + √5) := by field_simp; linarith
  rw [hc2, hr, Sret]; field_simp

/-- **The quartic coupling of the localized sector** (Paper V, Supplement Prop. «Scalar port»), from the postulate.
The least storage of a datum `a` on a port is `a²/(2DD*)` (`port_storage`), so the storage coefficient is
`c₄ = 1/(2DD*)`; the chart coupling is `λ = 4c₄/ρ_vac` (`coupling_of_storage`, Paper IV Prop. S5.6(ii)). The bulk
cell port has unit readout and unit storage of the homogeneous vector, `DD* = 1`, and its coupling is the cell
coordinate `λ_vac`, which normalizes the port (Paper III, Def. S3.1(iv)). The ratio of the two couplings at the same
`ρ_vac` is `1/DD*`, so `λ_loc = λ_vac/DD* = λ_vac/S_ret² = 1/(4πc⁵S_ret²)`. -/
theorem port_coupling (h𝒲 : 𝒲.SingleSubstrate) (C : ActionCell 𝒲) (e : ℝ → ℝ) (hp : Function.Periodic e (2 * π))
    (hE : ∫ x in (0 : ℝ)..2 * π, e x = C.Estar) (ρ : ℝ)
    (hρ : ρ * C.Lcell ^ 3 = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, e (0 - θ)) :
    (4 * (1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂))) / ρ) / (4 * (1 / (2 * 1)) / ρ) * (1 / 2 * C.hbar * ρ) =
      1 / (4 * π * C.c ^ 5 * P.Sret ^ 2) := by
  have hsyz := C.cell_syzygies h𝒲 e hp hE ρ hρ
  have hρ0 : ρ ≠ 0 := by
    rw [hsyz.2.2.1]; have := C.hc; have : 0 < C.Lcell := by unfold ActionCell.Lcell; have := C.hκ; positivity
    positivity
  have hS : P.Sret ≠ 0 := by
    unfold Sret
    have h1 : 0 < Real.log (1 + √5) := Real.log_pos (by have h5 : (0:ℝ) < √5 := (by positivity); linarith)
    have h3 : 1 - 7 * A.returned ^ 2 ≠ 0 := by
      rw [← alphaQEG_eq_returned h𝒲 A]; exact Principle.alphaQEG_seven
    exact mul_ne_zero h1.ne' h3
  have hl := hsyz.2.2.2.2
  rw [P.port_DDstar h𝒲]
  have e1 : 4 * (1 / (2 * P.Sret ^ 2)) / ρ / (4 * (1 / (2 * 1)) / ρ) * (1 / 2 * C.hbar * ρ) =
      (1 / 2 * C.hbar * ρ) / P.Sret ^ 2 := by field_simp
  rw [e1, hl]; field_simp

/-- **The carrier quartic scale** (CJP row 495; Paper V, Prop. «Vacuum action-cell syzygies»): in the SI chart
`c = 299792458` (the chart convention of the speed), `ν λ_loc = 1/(8π²c¹¹S_ret²)` is `gammaQEG = ν λ_QEG` with
`λ_QEG = 1/(4πc⁵ log²(1+√5)(1 − 7α²)²)` at the returned invariant `α = alphaQEG`. -/
theorem gamma_carrier (h𝒲 : 𝒲.SingleSubstrate) (C : ActionCell 𝒲) (hc : C.c = 299792458) (e : ℝ → ℝ)
    (hp : Function.Periodic e (2 * π)) (hE : ∫ x in (0 : ℝ)..2 * π, e x = C.Estar) (ρ : ℝ)
    (hρ : ρ * C.Lcell ^ 3 = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, e (0 - θ)) :
    (ρ * C.ell ^ 3 / C.Estar) * ((4 * (1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂))) / ρ) / (4 * (1 / (2 * 1)) / ρ) *
        (1 / 2 * C.hbar * ρ)) = Principle.gammaQEG ∧
      ρ * C.ell ^ 3 / C.Estar = QEG.Gravity.CarrierInputs.nu 299792458 ∧
      (4 * (1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂))) / ρ) / (4 * (1 / (2 * 1)) / ρ) * (1 / 2 * C.hbar * ρ) =
        Principle.lambdaQEG := by
  have hν : ρ * C.ell ^ 3 / C.Estar = QEG.Gravity.CarrierInputs.nu 299792458 := by
    rw [(C.cell_syzygies h𝒲 e hp hE ρ hρ).2.2.2.1, hc, QEG.Gravity.CarrierInputs.nu]; push_cast; ring
  have hlam : (4 * (1 / (2 * (P.c₁ ^ 2 * P.S / P.c₂))) / ρ) / (4 * (1 / (2 * 1)) / ρ) * (1 / 2 * C.hbar * ρ) =
      Principle.lambdaQEG := by
    rw [P.port_coupling h𝒲 C e hp hE ρ hρ, hc, Principle.lambdaQEG, Sret, ← alphaQEG_eq_returned h𝒲 A]
    ring
  refine ⟨?_, hν, hlam⟩
  rw [hν, hlam, Principle.gammaQEG]

end ScalarPort

end QEG.Unification.Chain
