module

public import QEG.Unification.Chain.EinsteinMaxwell
public import QEG.Unification.TopologicalTerm
public import QEG.Unification.FieldEquations
public import QEG.PaperI.EHDensity

/-!
# The field equations of the selected action (Theorems 5.1 and 6.1 (ii), (iii))

**Starting point**: the conclusion of `einstein_maxwell`, stated here as `Selected 𝓛 s c z θ`: on the metrics of the carrier's signature
`𝓛 √|G| = (c R + z f_{μν}f^{μν}) √|G| + θ ε f f`. The phase stiffness is `Z = −4z`.

* `maxwell_iff`: the connection `a` is stationary for the joint action coupled to a current `J` exactly when `∂_μ(Z √|G| f^{μν}) = J^ν`; the
  term in `θ` does not contribute.
* `current_conserved`: then `∂_ν J^ν = 0`.
* `phase_source`: the first variation of the phase part of the joint action with respect to the metric is the phase stress.
* `lorentz_force`: on Maxwell's equations its covariant divergence is the Lorentz force density.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperII QEG.PaperI.EH Filter Topology

local notation "X" => (Fin 4 → ℝ)

/-- **The selected joint density**: the conclusion of `einstein_maxwell`. -/
def Selected {N : ℕ} (𝓛 : JPt N → ℝ) (s c z θ : ℝ) : Prop :=
  ∀ G a, SheetField s G → ∀ x, 𝓛 (jpt N G a x) * Real.sqrt |(G x).det| =
    (c * QEG.Connection.scalar G x + z * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x

variable {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ}

/-- the volume factor and the inverse metric are as regular as the metric -/
theorem cd_vol {k : WithTop ℕ∞} {G : X → M4} (hG : ∀ i j, ContDiff ℝ k fun x => G x i j) (hd : ∀ x, (G x).det ≠ 0) :
    ContDiff ℝ k fun x => Real.sqrt |(G x).det| :=
  contDiff_iff_contDiffAt.2 fun x => cd_sqrt (fun i j => (hG i j).contDiffAt) (hd x)

theorem cd_invE {k : WithTop ℕ∞} {G : X → M4} (hG : ∀ i j, ContDiff ℝ k fun x => G x i j) (hd : ∀ x, (G x).det ≠ 0) (i j : Fin 4) :
    ContDiff ℝ k fun x => (G x)⁻¹ i j :=
  contDiff_iff_contDiffAt.2 fun x => cd_inv (fun i j => (hG i j).contDiffAt) (hd x) i j

/-- The change of the joint action, coupled to a current `J`, along a variation of the connection. -/
noncomputable def phaseVar (𝓛 : JPt N → ℝ) (G : X → M4) (J a φ : Fin 4 → X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, ((𝓛 (jpt N G (qvary a φ t) x) - 𝓛 (jpt N G a x)) * Real.sqrt |(G x).det| - ∑ ν, J ν x * (qvary a φ t ν x - a ν x))

/-- the inverse metric field -/
noncomputable def invF (G : X → M4) : Fin 4 → Fin 4 → X → ℝ := fun μ ν x => (G x)⁻¹ μ ν

/-- the selected density in the coefficients of the general quadratic action -/
theorem selected_dens (G : X → M4) (a : Fin 4 → X → ℝ) (hs : ∀ x, (G x)ᵀ = G x) (z θ : ℝ) (x : X) :
    z * fSq G a x * Real.sqrt |(G x).det| + θ * fDual a x =
      vDens (addC (curvedC (fun y => -4 * z * Real.sqrt |(G y).det|) (invF G)) (topC fun ν μ β α => 8 * θ * Grading.eps μ ν α β)) (fun _ _ => 0) a x := by
  have hW : ∀ μ ν y, invF G μ ν y = invF G ν μ y := fun μ ν y => by
    have h : ((G y)⁻¹)ᵀ = (G y)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
    exact congrFun (congrFun h ν) μ
  have h1 := curved_density_eq (fun y => -4 * z * Real.sqrt |(G y).det|) (invF G) hW (fun _ _ => 0) a x
  have h2 : vDens (addC (curvedC (fun y => -4 * z * Real.sqrt |(G y).det|) (invF G)) (topC fun ν μ β α => 8 * θ * Grading.eps μ ν α β)) (fun _ _ => 0) a x =
      vDens (curvedC (fun y => -4 * z * Real.sqrt |(G y).det|) (invF G)) (fun _ _ => 0) a x +
        1 / 2 * ∑ ν, ∑ μ, ∑ β, ∑ α, 8 * θ * Grading.eps μ ν α β * dd (a ν) μ x * dd (a β) α x := by
    unfold vDens addC topC
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  rw [h2, ← h1]
  have h3 : fDual a x = 4 * ∑ ν, ∑ μ, ∑ β, ∑ α, Grading.eps μ ν α β * dd (a ν) μ x * dd (a β) α x := by
    unfold fDual curv
    simp only [eps_eq, TopE, Fin.sum_univ_four]
    norm_num
    ring
  have h4 : fSq G a x = ∑ μ, ∑ ν, ∑ α, ∑ β, invF G μ α x * invF G ν β x * curv a μ ν x * curv a α β x := by
    unfold fSq invF
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h3]
  unfold curvedDens
  rw [← h4]
  simp only [Finset.mul_sum, zero_mul, Finset.sum_const_zero, sub_zero]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem phaseVar_eq (h : Selected 𝓛 s c z θ) {G : X → M4} (hG : SheetField s G) (J a φ : Fin 4 → X → ℝ) :
    phaseVar 𝓛 G J a φ =
      vDeltaS (addC (curvedC (fun y => -4 * z * Real.sqrt |(G y).det|) (invF G)) (topC fun ν μ β α => 8 * θ * Grading.eps μ ν α β)) J a φ := by
  funext t
  unfold phaseVar vDeltaS
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hsy : ∀ y, (G y)ᵀ = G y := fun y => (hG.sheet y).symm
  have e : ∀ (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ) (u : Fin 4 → X → ℝ), vDens C J u x = vDens C (fun _ _ => 0) u x - ∑ ν, J ν x * u ν x := by
    intro C u; unfold vDens; simp
  show (_ - _) * _ - _ = _ - _
  rw [sub_mul, h G _ hG x, h G a hG x, e _ (qvary a φ t), e _ a, ← selected_dens G _ hsy, ← selected_dens G _ hsy]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Maxwell's equations from the joint action of the carrier**, on every metric of its signature, with a current. -/
theorem maxwell_iff (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {G : X → M4} (hG : SheetField s G) {J a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hJ : ∀ ν, Continuous (J ν)) :
    (∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 G J a φ) 0 = 0) ↔
      ∀ ν x, ∑ μ, dd (fdens (fun y => -4 * z * Real.sqrt |(G y).det|) (invF G) a μ ν) μ x = J ν x := by
  have hd : ∀ x, (G x).det ≠ 0 := fun x => (hG.sheet x).det_ne hs
  have hG1 : ∀ i j, ContDiff ℝ 1 fun x => G x i j := fun i j => (hG.smooth i j).of_le (by norm_num)
  have hW : ∀ μ ν y, invF G μ ν y = invF G ν μ y := fun μ ν y => by
    have h : ((G y)⁻¹)ᵀ = (G y)⁻¹ := by rw [Matrix.transpose_nonsing_inv, (hG.sheet y).symm]
    exact congrFun (congrFun h ν) μ
  simp only [phaseVar_eq h hG]
  refine curved_selected_iff (contDiff_const.mul (cd_vol hG1 hd)) (cd_invE hG1 hd) hW _ (fun ν μ β α => ?_) ha hJ
  simp only [eps_eq, TopE]; ring

theorem fdens_const (k : ℝ) (S : X → ℝ) (W : Fin 4 → Fin 4 → X → ℝ) (a : Fin 4 → X → ℝ) (μ ν : Fin 4) (x : X) :
    dd (fdens (fun y => k * S y) W a μ ν) μ x = k * dd (fdens S W a μ ν) μ x := by
  have : fdens (fun y => k * S y) W a μ ν = fun y => k * fdens S W a μ ν y := by funext y; unfold fdens; ring
  rw [this]; exact QEG.Connection.pd_smul k (fdens S W a μ ν) μ x

/-- **The source-free equations**: `∂_μ(√|G| f^{μν}) = 0`. -/
theorem maxwell_free (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) {G : X → M4} (hG : SheetField s G) {a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) :
    (∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 G (fun _ _ => 0) a φ) 0 = 0) ↔
      ∀ ν x, ∑ μ, dd (fdens (fun y => Real.sqrt |(G y).det|) (invF G) a μ ν) μ x = 0 := by
  rw [maxwell_iff h hs hG ha fun _ => continuous_const]
  refine forall_congr' fun ν => forall_congr' fun x => ?_
  simp only [fdens_const, ← Finset.mul_sum]
  exact mul_eq_zero.trans (or_iff_right (mul_ne_zero (by norm_num) hz))

/-- **The current is conserved** (Theorem 6.1 (iii)). -/
theorem current_conserved (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {G : X → M4} (hG : SheetField s G) {J a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 3 (a ν)) (hJ : ∀ ν, Continuous (J ν))
    (hst : ∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 G J a φ) 0 = 0) (x : X) :
    ∑ ν, dd (J ν) ν x = 0 := by
  have hd : ∀ x, (G x).det ≠ 0 := fun x => (hG.sheet x).det_ne hs
  exact curved_maxwell_current (contDiff_const.mul (cd_vol hG.smooth hd)) (cd_invE hG.smooth hd) ha
    ((maxwell_iff h hs hG (fun ν => (ha ν).of_le (by norm_num)) hJ).1 hst) x

/-! ### the phase stress -/

/-- the field strength as a matrix field -/
noncomputable def fMat (a : Fin 4 → X → ℝ) (x : X) : M4 := Matrix.of fun μ ν => curv a μ ν x

theorem fMat_antisymm (a : Fin 4 → X → ℝ) (x : X) : (fMat a x)ᵀ = -fMat a x := by
  ext i j; show curv a j i x = -curv a i j x; unfold curv; ring

/-- **The phase part of the joint action along a variation of the metric**: the response minus its value at the phase vacuum. -/
noncomputable def metricVar (𝓛 : JPt N → ℝ) (G δ : X → M4) (a : Fin 4 → X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, ((𝓛 (jpt N (fun y => G y + t • δ y) a x) - 𝓛 (jpt N (fun y => G y + t • δ y) 0 x)) * Real.sqrt |(G x + t • δ x).det| -
    (𝓛 (jpt N G a x) - 𝓛 (jpt N G 0 x)) * Real.sqrt |(G x).det|)

theorem phase_part (h : Selected 𝓛 s c z θ) {G : X → M4} (hG : SheetField s G) (a : Fin 4 → X → ℝ) (x : X) :
    (𝓛 (jpt N G a x) - 𝓛 (jpt N G 0 x)) * Real.sqrt |(G x).det| = Lph (-4 * z) (G x) (fMat a x) + θ * fDual a x := by
  rw [sub_mul, h G a hG x, h G 0 hG x, fSq_zero, fDual_zero]
  have : fSq G a x = ffG (G x)⁻¹ (fMat a x) := by
    unfold fSq ffG fMat
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [Matrix.of_apply]; ring
  rw [this]; unfold Lph Lph'; ring

/-- a compactly supported variation keeps the signature for small parameters -/
theorem sheet_vary (hs : s ^ 2 = 1) {G δ : X → M4} (hG : SheetField s G) (hδ : ∀ i j, ContDiff ℝ 2 fun x => δ x i j)
    (hδs : ∀ x, (δ x)ᵀ = δ x) (hδc : HasCompactSupport δ) : ∀ᶠ t in 𝓝 (0 : ℝ), SheetField s fun x => G x + t • δ x := by
  have cG : Continuous G := continuous_pi fun i => continuous_pi fun j => (hG.smooth i j).continuous
  have cδ : Continuous δ := continuous_pi fun i => continuous_pi fun j => (hδ i j).continuous
  have hc : Continuous fun p : ℝ × X => G p.2 + p.1 • δ p.2 := (cG.comp continuous_snd).add (continuous_fst.smul (cδ.comp continuous_snd))
  have h5 : ∀ x ∈ tsupport δ, ∀ᶠ p : ℝ × X in 𝓝 (0, x), OnSheet s (G p.2 + p.1 • δ p.2) := by
    intro x _
    have h6 : Tendsto (fun p : ℝ × X => G p.2 + p.1 • δ p.2) (𝓝 (0, x)) (𝓝 (G x)) := by simpa using hc.tendsto ((0 : ℝ), x)
    filter_upwards [h6.eventually (sheet_open hs (hG.sheet x))] with p hp
    exact hp (by rw [transpose_add, transpose_smul, hδs, (hG.sheet _).symm])
  filter_upwards [hδc.isCompact.eventually_forall_of_forall_eventually (P := fun t x => OnSheet s (G x + t • δ x)) h5] with t ht
  refine ⟨fun i j => (hG.smooth i j).add (contDiff_const.mul (hδ i j)), fun x => ?_⟩
  by_cases hx : x ∈ tsupport δ
  · exact ht x hx
  · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero]; exact hG.sheet x

/-- **The phase stress is the source of the metric** (Theorem 6.1 (ii)): the first variation of the phase part of the joint action of the carrier
along a metric variation `δ` is `∫ ∑ δ_{ρσ} T^{ρσ}`, with `T` the phase stress density of stiffness `Z = −4z`. -/
theorem phase_source (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {G δ : X → M4} (hG : SheetField s G) {a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hδ : ∀ i j, ContDiff ℝ 2 fun x => δ x i j) (hδs : ∀ x, (δ x)ᵀ = δ x) (hδc : HasCompactSupport δ) :
    HasDerivAt (metricVar 𝓛 G δ a) (∫ x, ∑ b : Fin 4 × Fin 4, δ x b.1 b.2 * phaseSource (-4 * z) (G x) (fMat a x) b) 0 := by
  have cG : Continuous G := continuous_pi fun i => continuous_pi fun j => (hG.smooth i j).continuous
  have cδ : Continuous δ := continuous_pi fun i => continuous_pi fun j => (hδ i j).continuous
  have cf : Continuous (fMat a) := continuous_pi fun i => continuous_pi fun j => (diff_curv ha i j).continuous
  have h1 := phase_field_variation (-4 * z) cG (fun x => ((hG.sheet x).det_ne hs).isUnit) (fun x => (hG.sheet x).symm) cδ hδs hδc cf (fMat_antisymm a)
  simp only [Dph_eq_source] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [sheet_vary hs hG hδ hδs hδc] with t ht
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 := phase_part h ht a x
  have h3 := phase_part h hG a x
  show _ - _ = _ - _
  rw [h2, h3]; ring

/-- the determinant is negative on the sheet -/
theorem OnSheet.det_neg {g : M4} (hs : s ^ 2 = 1) (h : OnSheet s g) : g.det < 0 := by
  obtain ⟨B, hB, rfl⟩ := h
  rw [det_mul, det_mul, det_transpose, det_smul, eta_det, Fintype.card_fin]
  have h4 : s ^ 4 = 1 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hs]; norm_num
  rw [h4]
  have : 0 < B.det * B.det := mul_self_pos.2 hB
  linarith

theorem SheetField.lorentz (hs : s ^ 2 = 1) {G : X → M4} (hG : SheetField s G) : LorentzField G where
  diff α β := (hG.smooth α β).differentiable (by norm_num)
  symm x α β := congrFun (congrFun (hG.sheet x).symm β) α
  neg x := (hG.sheet x).det_neg hs

theorem sqrtDet_eq (hs : s ^ 2 = 1) {G : X → M4} (hG : SheetField s G) : sqrtDet G = fun y => Real.sqrt |(G y).det| := by
  funext y
  show Real.sqrt (-(G y).det) = _
  rw [abs_of_neg ((hG.sheet y).det_neg hs)]

/-- **The Lorentz force density** (Theorem 6.1 (ii)): when the connection is stationary for the joint action with current `J`, the covariant divergence
of the phase stress `Z 𝔗` is `J^ρ f_{νρ}`. -/
theorem lorentz_force (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) {G : X → M4} (hG : SheetField s G) {J a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hJ : ∀ ν, Continuous (J ν))
    (hst : ∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 G J a φ) 0 = 0)
    (x : X) (ν : Fin 4) :
    -4 * z * (∑ μ, dd (Td G a μ ν) μ x - ∑ μ, ∑ l, chris (invMet G x) (dgAt G x) l μ ν * Td G a μ l x) = ∑ ρ, J ρ x * curv a ν ρ x := by
  rw [stress_covariant_divergence (hG.lorentz hs) ha x ν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← (maxwell_iff h hs hG ha hJ).1 hst ρ x, ← mul_assoc]
  congr 1
  simp only [fdens_const, ← Finset.mul_sum]
  unfold fd
  rw [sqrtDet_eq hs hG]; rfl

end QEG.Unification.Chain
