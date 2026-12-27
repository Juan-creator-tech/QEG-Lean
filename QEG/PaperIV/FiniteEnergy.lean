module

public import QEG.PaperIV.LiteralVacuum
public import QEG.PaperIV.ShearProvenance

/-!
# Paper IV, Cor. `cor:finiteenergy`: asymptotic values and contractibility (v86)

* `energy_infinite`: a density tending to `L > 0` at infinity has infinite integral over `ℝ³`;
* `asymptotic_volume`: finite scalar-port energy forces `I₁(E_∞) = 0`, i.e. `det G_∞ = det Ḡ`;
* `Qsrc_pos`, `asymptotic_vacuum`: finite primitive energy forces `E_∞ = 0`;
* `uvac_contract`, `density_contracts_vac`: along `E ↦ tE`, `0 ≤ t ≤ 1`, the primitive density
  `U_vac(I₁) + c₄Q_src²` does not increase (star-shaped class).
-/

@[expose] public section

namespace QEG.PaperIV.FiniteEnergy

open MeasureTheory Filter Topology Matrix QEG.PaperIV.LiteralVacuum

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A density tending to `L > 0` at infinity has infinite integral. -/
theorem energy_infinite (u : E3 → ℝ) (L : ℝ) (hu : Tendsto u (cocompact E3) (𝓝 L)) (hL : 0 < L) :
    ∫⁻ x, ENNReal.ofReal (u x) = ⊤ := by
  have hev : ∀ᶠ x in cocompact E3, L / 2 < u x := hu.eventually (lt_mem_nhds (by linarith))
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.1 hev
  have hKc : volume Kᶜ = ⊤ := by
    by_contra h
    have h1 : volume (Set.univ : Set E3) ≤ volume K + volume Kᶜ := by
      rw [← Set.union_compl_self K]; exact measure_union_le _ _
    rw [measure_univ_of_isAddLeftInvariant volume] at h1
    exact absurd (lt_of_le_of_lt h1
      (ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, lt_top_iff_ne_top.2 h⟩)) (lt_irrefl _)
  have hle : ∫⁻ x in Kᶜ, ENNReal.ofReal (L / 2) ≤ ∫⁻ x, ENNReal.ofReal (u x) := by
    calc ∫⁻ x in Kᶜ, ENNReal.ofReal (L / 2) ≤ ∫⁻ x in Kᶜ, ENNReal.ofReal (u x) := by
          apply setLIntegral_mono' hK.isClosed.isOpen_compl.measurableSet
          intro x hx; exact ENNReal.ofReal_le_ofReal (hsub hx).le
      _ ≤ ∫⁻ x, ENNReal.ofReal (u x) := setLIntegral_le_lintegral _ _
  rw [setLIntegral_const, hKc, ENNReal.mul_top (by simp; linarith)] at hle
  exact top_le_iff.1 hle

/-- **Asymptotic volume** (part (i), scalar port): if the strain tends to `E_∞` at infinity and the
energy `∫(e_grad + f(I₁) − f(0))` with `e_grad ≥ 0` is finite, then `I₁(E_∞) = 0`. -/
theorem asymptotic_volume (V₀ ρ c₄ : ℝ) (hρ : 0 < ρ) (hc : 0 ≤ c₄)
    (E : E3 → Matrix (Fin 3) (Fin 3) ℝ) (Einf : Matrix (Fin 3) (Fin 3) ℝ)
    (hE : Tendsto E (cocompact E3) (𝓝 Einf)) (eg : E3 → ℝ) (heg : ∀ x, 0 ≤ eg x)
    (hfin : ∫⁻ x, ENNReal.ofReal (eg x + ((V₀ + Uvac ρ (inv1 (E x)) + c₄ * inv1 (E x) ^ 4) -
      (V₀ + Uvac ρ 0 + c₄ * 0 ^ 4))) ≠ ⊤) : inv1 Einf = 0 := by
  by_contra hne
  set f : ℝ → ℝ := fun z => (V₀ + Uvac ρ z + c₄ * z ^ 4) - (V₀ + Uvac ρ 0 + c₄ * 0 ^ 4)
  have hcont : Continuous f := by unfold f Uvac; fun_prop
  have htr : Continuous (inv1 : Matrix (Fin 3) (Fin 3) ℝ → ℝ) := by
    unfold inv1; exact continuous_id.matrix_trace
  have hL : 0 < f (inv1 Einf) := by
    have := (scalar_port_properties V₀ ρ c₄ hρ hc).2.1 _ hne; simp only [f]; linarith
  have hu : Tendsto (fun x => f (inv1 (E x))) (cocompact E3) (𝓝 (f (inv1 Einf))) :=
    ((hcont.comp htr).tendsto _).comp hE
  have hinf := energy_infinite _ _ hu hL
  apply hfin
  refine top_le_iff.1 (hinf ▸ lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
  have := heg x; simp only [f] at *; linarith

/-- `Q_src(E) > 0` for a nonzero symmetric strain. -/
theorem Qsrc_pos (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : Eᵀ = E) (h0 : E ≠ 0) :
    0 < LogStrain.Qsrc E := by
  rw [LiteralPotential.Qsrc_eq_inv]
  by_cases htf : tracefree E = 0
  · have hI : inv1 E ≠ 0 := by
      intro hI; apply h0
      have : E = (E.trace / 3) • 1 := by
        have := htf; unfold tracefree at this; exact sub_eq_zero.1 this
      rw [this]; simp only [inv1] at hI; simp [hI]
    have : 0 ≤ inv2 E := by simp [inv2, htf]
    positivity
  · have hs : (tracefree E)ᵀ = tracefree E := by
      simp [tracefree, transpose_sub, transpose_smul, transpose_one, hE]
    have := trace_sq_pos (tracefree E) hs htf
    have : 0 ≤ inv1 E ^ 2 := sq_nonneg _
    unfold inv2; linarith

/-- **Asymptotic vacuum** (part (i), primitive density): finite `∫(e_grad + V_lit − V₀)` forces
`E_∞ = 0`, since `V_lit − V₀ ≥ c₄Q_src² > 0` off `E = 0`. -/
theorem asymptotic_vacuum (V₀ ρ c₄ : ℝ) (hρ : 0 ≤ ρ) (hc : 0 < c₄)
    (E : E3 → Matrix (Fin 3) (Fin 3) ℝ) (Einf : Matrix (Fin 3) (Fin 3) ℝ) (hsym : Einfᵀ = Einf)
    (hE : Tendsto E (cocompact E3) (𝓝 Einf)) (eg : E3 → ℝ) (heg : ∀ x, 0 ≤ eg x)
    (hfin : ∫⁻ x, ENNReal.ofReal (eg x + (VlitVac V₀ ρ c₄ (E x) - V₀)) ≠ ⊤) : Einf = 0 := by
  by_contra hne
  have hU0 : ∀ z, 0 ≤ Uvac ρ z := fun z => by
    have : z / 2 + 1 ≤ Real.exp (z / 2) := Real.add_one_le_exp _
    unfold Uvac; nlinarith
  have hcont : Continuous fun F : Matrix (Fin 3) (Fin 3) ℝ => VlitVac V₀ ρ c₄ F - V₀ := by
    unfold VlitVac Uvac LogStrain.Qsrc inv1; fun_prop
  have hL : 0 < VlitVac V₀ ρ c₄ Einf - V₀ := by
    have hq := Qsrc_pos Einf hsym hne
    have h0 := hU0 (inv1 Einf)
    have := mul_pos hc (pow_pos hq 2)
    simp only [VlitVac]; linarith
  have hu := (hcont.tendsto _).comp hE
  have hinf := energy_infinite _ _ hu hL
  apply hfin
  refine top_le_iff.1 (hinf ▸ lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
  have := heg x; simp only [Function.comp_apply]; linarith

/-- `U_vac(tx) ≤ U_vac(x)` for `0 ≤ t ≤ 1`: `U_vac` is convex, nonnegative and zero at `0`. -/
theorem uvac_contract (ρ x t : ℝ) (hρ : 0 ≤ ρ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Uvac ρ (t * x) ≤ Uvac ρ x := by
  have hconv : ConvexOn ℝ Set.univ (fun y : ℝ => Real.exp (y / 2) - 1 - y / 2) := by
    have h1 : ConvexOn ℝ Set.univ (fun y : ℝ => Real.exp (y / 2)) := by
      have := convexOn_exp.comp_linearMap ((1 / 2 : ℝ) • LinearMap.id)
      convert this using 1
      · simp
      · funext y; simp [div_eq_mul_inv, mul_comm]
    have hA : ConvexOn ℝ Set.univ (fun y : ℝ => -1 - y / 2) :=
      ⟨convex_univ, fun x _ y _ a b _ _ hab => by
        simp only [smul_eq_mul]; have : b = 1 - a := by linarith
        subst this; nlinarith⟩
    have := h1.add hA
    refine this.congr ?_
    intro y _; simp only [Pi.add_apply]; ring
  have hg0 : ∀ y, 0 ≤ Real.exp (y / 2) - 1 - y / 2 := fun y => by
    have := Real.add_one_le_exp (y / 2); linarith
  have key := hconv.2 (Set.mem_univ x) (Set.mem_univ 0) ht0 (by linarith : 0 ≤ 1 - t)
    (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, zero_div, Real.exp_zero, sub_self] at key
  have : Real.exp (t * x / 2) - 1 - t * x / 2 ≤ Real.exp (x / 2) - 1 - x / 2 := by
    have h := hg0 x; nlinarith
  unfold Uvac; exact mul_le_mul_of_nonneg_left this hρ

/-- **Star-shaped finite-energy class** (part (iii), v86): along `E ↦ tE` the primitive density
`U_vac(I₁) + c₄Q_src²` does not increase. -/
theorem density_contracts_vac (V₀ ρ c₄ t : ℝ) (hρ : 0 ≤ ρ) (hc : 0 ≤ c₄) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    VlitVac V₀ ρ c₄ (t • E) - V₀ ≤ VlitVac V₀ ρ c₄ E - V₀ := by
  rw [ray_vac]
  have h1 := uvac_contract ρ (inv1 E) t hρ ht0 ht1
  have h4 : t ^ 4 ≤ 1 := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have : c₄ * LogStrain.Qsrc E ^ 2 * t ^ 4 ≤ c₄ * LogStrain.Qsrc E ^ 2 :=
    mul_le_of_le_one_right (by positivity) h4
  simp only [VlitVac]; linarith

/-- **Star-shaped class for the scalar-port density** (part (iii)): along `E ↦ tE`,
`U_vac(tI₁) + c₄(tI₁)⁴ ≤ U_vac(I₁) + c₄I₁⁴`. -/
theorem port_density_contracts (ρ c₄ t I : ℝ) (hρ : 0 ≤ ρ) (hc : 0 ≤ c₄) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : Uvac ρ (t * I) + c₄ * (t * I) ^ 4 ≤ Uvac ρ I + c₄ * I ^ 4 := by
  have h1 := uvac_contract ρ I t hρ ht0 ht1
  have h4 : t ^ 4 ≤ 1 := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have : c₄ * (t * I) ^ 4 ≤ c₄ * I ^ 4 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h4) hc
  linarith

/-- The pointwise bound integrates: if the density does not increase pointwise, neither does the
energy `∫⁻`. -/
theorem energy_contracts (u v : E3 → ℝ) (h : ∀ x, u x ≤ v x) :
    ∫⁻ x, ENNReal.ofReal (u x) ≤ ∫⁻ x, ENNReal.ofReal (v x) :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h x)

end QEG.PaperIV.FiniteEnergy
