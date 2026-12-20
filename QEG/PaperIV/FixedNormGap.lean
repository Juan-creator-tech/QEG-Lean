module

public import Mathlib
public import QEG.PaperIV.Recovery

/-!
# Paper IV: the fixed-norm gap, chained

eq. `eq:qegIVv44infimumGap`: `fixedNormAdm`, `ballEnergy`, `normInf` (the fixed-norm infimum on
`B_{3L}` over continuous configurations with the vortex traces outside `B_{2L}`), and
`fixed_norm_gap`: with the cited Bogomolny lower bound, the compensated competitor (admissible for
large `L`) and `recovery_cost`, `0 ≤ E_L^norm - E_L^BPS` and `L²(E_L^norm - E_L^BPS) ≤ c M² Ψ₂/Ψ₁² + δ`
eventually; the hypotheses `hlow`, `hup`, `hlim` of `infimum_gap` are discharged.
-/

@[expose] public section

open Filter Topology MeasureTheory Metric

namespace QEG.PaperIV.Recovery

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Admissible configurations of the fixed-norm problem on `B_{3L}`: continuous fields `(B', a', Y')`
with the norm constraint `∫_{B_{3L}} |Y'|² = v² |B_{3L}|` and the traces of the vortex `(B, a, Y)`
outside `B_{2L}`. -/
def fixedNormAdm (v : ℝ) (B : E2 → ℝ) (a : E2 → Fin 2 → ℝ) (Y : E2 → ℂ) (L : ℝ) :
    Set ((E2 → ℝ) × (E2 → Fin 2 → ℝ) × (E2 → ℂ)) :=
  {F | Continuous F.2.2 ∧ (∀ x, 2 * L < ‖x‖ → F.1 x = B x ∧ F.2.1 x = a x ∧ F.2.2 x = Y x) ∧
    (∫ x in ball (0 : E2) (3 * L), ‖F.2.2 x‖ ^ 2) = v ^ 2 * volume.real (ball (0 : E2) (3 * L))}

/-- The energy of a configuration on `B_{3L}`. -/
noncomputable def ballEnergy (K κ c v L : ℝ) (F : (E2 → ℝ) × (E2 → Fin 2 → ℝ) × (E2 → ℂ)) : ℝ :=
  ∫ x in ball (0 : E2) (3 * L), ahDensity K κ c v F.1 F.2.1 F.2.2 x

/-- The fixed-norm infimum on `B_{3L}`. -/
noncomputable def normInf (K κ c v : ℝ) (B : E2 → ℝ) (a : E2 → Fin 2 → ℝ) (Y : E2 → ℂ) (L : ℝ) :
    ℝ :=
  sInf (ballEnergy K κ c v L '' fixedNormAdm v B a Y L)

set_option maxHeartbeats 1000000 in
/-- **The fixed-norm gap, chained** (eq. `eq:qegIVv44infimumGap`): with `E_L^norm` the infimum of
the energy on `B_{3L}` over the admissible configurations and `E_L^BPS` the energy of the vortex,
the Bogomolny lower bound (cited: no admissible configuration with the vortex traces lies below
the vortex) and the compensated competitor (admissible for large `L`, by `norm_condition` and
`compensator_root`) give `0 ≤ E_L^norm - E_L^BPS ≤ 𝒯[Y_L] - E_L^BPS`; with `recovery_cost`,
`L² (E_L^norm - E_L^BPS)` is eventually below `c M² Ψ₂/Ψ₁² + δ` for every `δ > 0`. The bounds
`hlow`, `hup` and `hlim` of `infimum_gap` are no longer hypotheses. -/
theorem fixed_norm_gap (K κ c v : ℝ) (B : E2 → ℝ) (a : E2 → Fin 2 → ℝ) (Y : E2 → ℂ)
    (ψ : E2 → ℝ) (Mψ Cψ W : ℝ) (ε η : ℝ → ℝ) (hv : 0 < v) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (hY : Differentiable ℝ Y)
    (hψd : Differentiable ℝ ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψM : ∀ z, ψ z ≤ Mψ)
    (hCψ : ∀ z, ‖fderiv ℝ ψ z‖ ≤ Cψ) (hψne : ∃ z, ψ z ≠ 0) (hW : ∀ x, ‖Y x‖ ^ 2 ≤ W)
    (hε0 : ∀ L, 0 ≤ ε L) (hη0 : ∀ L, 0 ≤ η L)
    (hdec : ∀ L, 0 < L → ∀ x, L ≤ ‖x‖ → |‖Y x‖ ^ 2 - v ^ 2| ≤ ε L ∧ ∀ i, ‖covD Y a i x‖ ≤ η L)
    (hεL : Tendsto (fun L => L ^ 2 * ε L) atTop (𝓝 0))
    (hηL : Tendsto (fun L => L * η L) atTop (𝓝 0))
    (hdef : Integrable (fun x => v ^ 2 - ‖Y x‖ ^ 2)) (hM : 0 < ∫ x, (v ^ 2 - ‖Y x‖ ^ 2))
    (hI : ∀ L, 0 < L → ∀ s, IntegrableOn (ahDensity K κ c v B a Y) (ball 0 (3 * L)) ∧
      IntegrableOn (ahDensity K κ c v B a (compField ψ L s Y)) (ball 0 (3 * L)))
    (hBog : ∀ L, 0 < L → ∀ F ∈ fixedNormAdm v B a Y L,
      ballEnergy K κ c v L (B, a, Y) ≤ ballEnergy K κ c v L F) :
    let EBPS := fun L : ℝ => ∫ x in ball (0 : E2) (3 * L), ahDensity K κ c v B a Y x
    let ℓ := c * (∫ x, (v ^ 2 - ‖Y x‖ ^ 2)) ^ 2 * (∫ z, ψ z ^ 2) / (∫ z, ψ z ^ 1) ^ 2
    (∀ᶠ L in atTop, 0 ≤ normInf K κ c v B a Y L - EBPS L) ∧
      ∀ δ > 0, ∀ᶠ L in atTop, L ^ 2 * (normInf K κ c v B a Y L - EBPS L) ≤ ℓ + δ := by
  intro EBPS ℓ
  have hrc := recovery_cost K κ c v B a Y ψ Mψ Cψ W ε η hv hc hκ hsupp hY hψd hψ0 hψM hCψ hψne
    hW hε0 hη0 hdec hεL hηL hdef hM hI
  set d := fun L : ℝ => ∫ x in ball (0 : E2) (3 * L), (v ^ 2 - ‖Y x‖ ^ 2) with hd_def
  set m₁ := fun L : ℝ => ∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ 1 * ‖Y x‖ ^ 2
  set m₂ := fun L : ℝ => ∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ 2 * ‖Y x‖ ^ 2
  set sL := fun L : ℝ => compensator (d L) (m₁ L) (m₂ L) with hsL_def
  have hψc : Continuous ψ := hψd.continuous
  have hYc : Continuous Y := hY.continuous
  -- positivity of the profile moments
  have hcs : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall (0 : E2) 2)
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (by simpa using (hsupp h).2)))
  obtain ⟨z0, hz0⟩ := hψne
  have hΨ1p : 0 < ∫ z, ψ z ^ 1 := by
    simp only [pow_one]
    exact hψc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs (fun z => hψ0 z) hz0
  have hcs2 : HasCompactSupport (fun z => ψ z ^ 2) := HasCompactSupport.intro
    (isCompact_closedBall (0 : E2) 2) (fun x hx => by
      have : ψ x = 0 := image_eq_zero_of_notMem_tsupport (f := ψ)
        (fun h => hx (by simpa using (hsupp h).2))
      simp [this])
  have hΨ2p : 0 < ∫ z, ψ z ^ 2 :=
    (hψc.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs2
      (fun z => sq_nonneg _) (pow_ne_zero 2 hz0)
  have hinv2 : Tendsto (fun L : ℝ => (L ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := hεL.mul hinv2
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    field_simp
  have hmom : ∀ k : ℕ, 1 ≤ k → Tendsto (fun L => (∫ x in ball (0 : E2) (3 * L),
      profileL ψ L x ^ k * ‖Y x‖ ^ 2) / L ^ 2) atTop (𝓝 (v ^ 2 * ∫ z, ψ z ^ k)) := by
    intro k hk
    rw [← tendsto_sub_nhds_zero_iff]
    have hb : Tendsto (fun L => Mψ ^ k * ε L * (Real.pi * 9)) atTop (𝓝 0) := by
      simpa using (hε.const_mul (Mψ ^ k)).mul_const (Real.pi * 9)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have h := moment_bound Y ψ L Mψ (ε L) v k hL hsupp hYc hψc hψ0 hψM hk (hε0 L)
      (fun x hx => (hdec L hL x hx).1)
    rw [Real.norm_eq_abs]
    have e : (∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ k * ‖Y x‖ ^ 2) / L ^ 2 -
        v ^ 2 * ∫ z, ψ z ^ k = ((∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ k * ‖Y x‖ ^ 2) -
        v ^ 2 * (L ^ 2 * ∫ z, ψ z ^ k)) / L ^ 2 := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < L ^ 2), div_le_iff₀ (by positivity)]
    calc _ ≤ Mψ ^ k * ε L * (Real.pi * (3 * L) ^ 2) := h
      _ = _ := by ring
  have hm1 := hmom 1 le_rfl
  have hm2 := hmom 2 (by norm_num)
  have hd : Tendsto d atTop (𝓝 _) := deficit_tendsto _ hdef
  have hdpos : ∀ᶠ L in atTop, 0 < d L := hd.eventually (lt_mem_nhds hM)
  have hm1pos : ∀ᶠ L in atTop, 0 < m₁ L := by
    filter_upwards [hm1.eventually (lt_mem_nhds (by positivity : (0:ℝ) < v ^ 2 * ∫ z, ψ z ^ 1)),
      eventually_gt_atTop (0:ℝ)] with L h hL
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  have hm2pos : ∀ᶠ L in atTop, 0 < m₂ L := by
    filter_upwards [hm2.eventually (lt_mem_nhds (by positivity : (0:ℝ) < v ^ 2 * ∫ z, ψ z ^ 2)),
      eventually_gt_atTop (0:ℝ)] with L h hL
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  -- the competitor is admissible
  have hadm : ∀ᶠ L in atTop, (B, a, compField ψ L (sL L) Y) ∈ fixedNormAdm v B a Y L ∧ 0 < L := by
    filter_upwards [hdpos, hm1pos, hm2pos, eventually_gt_atTop (0:ℝ)] with L h1 h2 h3 hL
    refine ⟨⟨?_, fun x hx => ⟨rfl, rfl, compField_trace ψ L _ Y hL hsupp x hx⟩, ?_⟩, hL⟩
    · have hψLc : Continuous (profileL ψ L) := hψc.comp (continuous_const_smul L⁻¹)
      unfold compField
      exact (Complex.continuous_ofReal.comp (continuous_const.add
        (continuous_const.mul hψLc))).mul hYc
    · have hroot := (compensator_root (d L) (m₁ L) (m₂ L) h1 h2 h3).2.1
      refine (norm_condition Y ψ L (sL L) v hYc hψc).mpr ?_
      simpa [m₁, m₂, d, sL, pow_one] using hroot
  -- sandwich
  have hsand : ∀ᶠ L in atTop, EBPS L ≤ normInf K κ c v B a Y L ∧
      normInf K κ c v B a Y L ≤ ballEnergy K κ c v L (B, a, compField ψ L (sL L) Y) := by
    filter_upwards [hadm] with L hL
    obtain ⟨hA, hL0⟩ := hL
    have hne : (ballEnergy K κ c v L '' fixedNormAdm v B a Y L).Nonempty :=
      ⟨_, Set.mem_image_of_mem _ hA⟩
    have hlb : ∀ y ∈ ballEnergy K κ c v L '' fixedNormAdm v B a Y L,
        ballEnergy K κ c v L (B, a, Y) ≤ y := by
      rintro _ ⟨F, hF, rfl⟩
      exact hBog L hL0 F hF
    have hbdd : BddBelow (ballEnergy K κ c v L '' fixedNormAdm v B a Y L) :=
      ⟨_, fun y hy => hlb y hy⟩
    exact ⟨le_csInf hne hlb, csInf_le hbdd (Set.mem_image_of_mem _ hA)⟩
  refine ⟨hsand.mono fun L h => sub_nonneg.mpr h.1, fun δ hδ => ?_⟩
  filter_upwards [hsand, hrc.eventually (gt_mem_nhds (lt_add_of_pos_right ℓ hδ))] with L h hL
  have hE : ballEnergy K κ c v L (B, a, compField ψ L (sL L) Y) =
      ∫ x in ball (0 : E2) (3 * L), ahDensity K κ c v B a (compField ψ L (sL L) Y) x := rfl
  have : L ^ 2 * (normInf K κ c v B a Y L - EBPS L) ≤
      L ^ 2 * ((∫ x in ball (0 : E2) (3 * L), ahDensity K κ c v B a (compField ψ L (sL L) Y) x) -
        EBPS L) := mul_le_mul_of_nonneg_left (by rw [← hE]; linarith [h.2]) (sq_nonneg L)
  exact this.trans hL.le

end QEG.PaperIV.Recovery
