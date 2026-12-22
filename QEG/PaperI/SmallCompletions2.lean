module

public import QEG.PaperI.Locality
public import QEG.PaperI.Matching
public import QEG.PaperI.DressedSymbol
public import QEG.PaperI.ReducedOnRealization

/-!
# Paper I: sentences completed (2)

* `representative_unique`: Proposition «Finite-jet action representative» (l. 2031), uniqueness: two densities with the same Euler operator have regional
  actions that differ by a quantity that no variation inside the region changes;
* `cover_descends_iff`, `universal_cover_free`, `half_integral`: Remark «Marked covers and the character lattice» (l. 4330);
* `dressed_grade_complex`: Proposition «The two canonical gradings» (ii) (l. 906), for zeros anywhere in the complex plane;
* `positive_residue`: Theorem «Physical quotient of the homogeneous carrier» (l. 3193), the residue of the TT pole.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix

/-! ### uniqueness of the finite-jet representative -/
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] (μ : Measure E)

/-- **Uniqueness of the representative.** If two densities represent the same Euler operator on `Ω`, then the difference of their regional actions has zero first
variation and does not change under any variation with compact support in `Ω`. That a density with this property is locally a horizontal divergence plus a
variationally constant piece is not stated here. -/
theorem representative_unique (r r' : ℕ) (Ω : Set E) (𝓔 : (E → F) → (E → F) → ℝ)
    (L : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ)
    (L' : E → ((i : Fin (r' + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ)
    (hL : ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h → tsupport h ⊆ Ω →
      HasDerivAt (fun t : ℝ => ∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0)
    (hL' : ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h → tsupport h ⊆ Ω →
      HasDerivAt (fun t : ℝ => ∫ y in Ω, L' y (jet r' (G + t • h) y) ∂μ) (𝓔 G h) 0)
    (G h : E → F) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hc : HasCompactSupport h) (hs : tsupport h ⊆ Ω) :
    (∫ y in Ω, L y (jet r (G + h) y) ∂μ) - ∫ y in Ω, L' y (jet r' (G + h) y) ∂μ =
      (∫ y in Ω, L y (jet r G y) ∂μ) - ∫ y in Ω, L' y (jet r' G y) ∂μ := by
  let f : ℝ → ℝ := fun t => (∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) - ∫ y in Ω, L' y (jet r' (G + t • h) y) ∂μ
  have hf : ∀ t, HasDerivAt f 0 t := fun t => by
    have hGt : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G + t • h) := hG.add (hh.const_smul t)
    have h1 := (hL _ h hGt hh hc hs).sub (hL' _ h hGt hh hc hs)
    rw [sub_self] at h1
    have h2 : HasDerivAt (fun u => (∫ y in Ω, L y (jet r (G + t • h + u • h) y) ∂μ) - ∫ y in Ω, L' y (jet r' (G + t • h + u • h) y) ∂μ) 0 (t - t) := by
      rw [sub_self]; exact h1
    refine (h2.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    have : G + t • h + (u - t) • h = G + u • h := by rw [add_assoc, ← add_smul, add_sub_cancel]
    show f u = _
    simp only [f]
    rw [this]
  have h3 := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  simpa [f] using h3
end

/-! ### marked covers -/

/-- **On a `q`-fold cover** the phase `e^{iA/ħ}` is single valued under `q` turns, `A ↦ A + q·2πJ`, exactly when `J/ħ ∈ (1/q)ℤ`. -/
theorem cover_descends_iff (ħ J : ℝ) (hħ : ħ ≠ 0) (q : ℕ) (hq : q ≠ 0) :
    (∀ A : ℝ, Complex.exp (Complex.I * ((A + q * (2 * Real.pi * J)) / ħ : ℝ)) = Complex.exp (Complex.I * (A / ħ : ℝ))) ↔ ∃ n : ℤ, J / ħ = n / q := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have h := QEG.PaperI.Matching.descends_iff ħ (q * J) hħ
  have e : ∀ A : ℝ, A + 2 * Real.pi * (q * J) = A + q * (2 * Real.pi * J) := fun A => by ring
  simp only [e] at h
  rw [h]
  refine exists_congr fun n => ?_
  rw [eq_div_iff hq', mul_div_assoc, mul_comm]

/-- the double cover admits the half-integral values -/
theorem half_integral (ħ J : ℝ) (hħ : ħ ≠ 0) :
    (∀ A : ℝ, Complex.exp (Complex.I * ((A + 2 * (2 * Real.pi * J)) / ħ : ℝ)) = Complex.exp (Complex.I * (A / ħ : ℝ))) ↔ ∃ n : ℤ, J / ħ = n / 2 := by
  have := cover_descends_iff ħ J hħ 2 two_ne_zero
  simpa using this

/-- **The universal cover imposes no lattice**: on the line `A ∈ ℝ` the phase is a character for every `ħ`, with no identification to satisfy. -/
theorem universal_cover_free (ħ : ℝ) (A B : ℝ) :
    Complex.exp (Complex.I * ((A + B) / ħ : ℝ)) = Complex.exp (Complex.I * (A / ħ : ℝ)) * Complex.exp (Complex.I * (B / ħ : ℝ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-! ### the grade of a product of factors and a unit, in the complex plane -/

/-- **The symbol `∏ (z − z_j)·U(z)` has at every point of the complex plane the multiplicity of the product**, and the multiplicities add up to the number of
factors. -/
theorem dressed_grade_complex (zs : Multiset ℂ) (U : ℂ → ℂ) (hUa : ∀ z, AnalyticAt ℂ U z) (hU : ∀ z, U z ≠ 0) :
    (∀ z, analyticOrderAt (fun x => (zs.map fun a => x - a).prod * U x) z = (zs.count z : ℕ∞)) ∧
      ∑ z ∈ zs.toFinset, zs.count z = Multiset.card zs := by
  refine ⟨fun z => ?_, Multiset.toFinset_sum_count_eq zs⟩
  have hP : ∀ (s : Multiset ℂ) z, AnalyticAt ℂ (fun x => (s.map fun a => x - a).prod) z ∧
      analyticOrderAt (fun x => (s.map fun a => x - a).prod) z = (s.count z : ℕ∞) := fun s z => by
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨by simpa using analyticAt_const, ?_⟩
      have : (fun x : ℂ => ((0 : Multiset ℂ).map fun a => x - a).prod) = fun _ => 1 := by funext x; simp
      rw [this]
      simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := z)).analyticOrderAt_eq_zero.2 one_ne_zero
    | cons a s ih =>
      have e : (fun x : ℂ => ((a ::ₘ s).map fun a => x - a).prod) = (fun x => x - a) * fun x => (s.map fun a => x - a).prod := by funext x; simp
      have h1 : AnalyticAt ℂ (fun x : ℂ => x - a) z := analyticAt_id.sub analyticAt_const
      refine ⟨by rw [e]; exact h1.mul ih.1, ?_⟩
      rw [e, analyticOrderAt_mul h1 ih.1, ih.2, Multiset.count_cons]
      by_cases hz : z = a
      · subst hz
        have : analyticOrderAt (fun x : ℂ => x - z) z = (1 : ℕ) := by
          rw [h1.analyticOrderAt_eq_natCast]
          exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun x => by simp⟩
        rw [this]; simp [add_comm]
      · have : analyticOrderAt (fun x : ℂ => x - a) z = 0 := h1.analyticOrderAt_eq_zero.2 (sub_ne_zero.2 hz)
        rw [this]; simp [hz]
  have e : (fun x => (zs.map fun a => x - a).prod * U x) = (fun x => (zs.map fun a => x - a).prod) * U := rfl
  rw [e, analyticOrderAt_mul (hP zs z).1 (hUa z), (hP zs z).2, (hUa z).analyticOrderAt_eq_zero.2 (hU z), add_zero]

/-! ### the residue of the TT pole -/
open QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Density

/-- **The TT pole has positive residue.** In one orientation `ε` of the action, on the values of the TT sector (`h_{zμ} = 0`, `tr h = 0`) that are transverse to
the covector `k`, in a frame of signs `(σ_z, s, …, s)`, the symbol is `ρ⁻¹ (σ_z q_G(k)) Σ h²` with `ρ > 0`, where `σ_z q_G(k) = ω² − …` has positive coefficient on
the history direction: one simple pole at the cone, of positive residue `ρ`. -/
theorem positive_residue {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel} (R : PrimitiveRealization hODE M n)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {σ : Idx n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hG : R.G = diagonal σ) (z : Idx n) {s : ℝ} (hs : ∀ i, i ≠ z → σ i = s) (hs2 : s ^ 2 = 1) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K ∧
      ∃ ε ρ : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ρ ∧ ∀ (k : Idx n → ℝ) (x : Fin (Fintype.card (Idx n × Idx n)) → ℝ), IsTTval σ z x →
        tens x *ᵥ (diagonal σ *ᵥ k) = 0 → ε * symbolQ (c6 cd) k (tens x) = ρ⁻¹ * (σ z * k2 (diagonal σ) k) * ∑ p, x p ^ 2 := by
  obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
  have hGi : R.G⁻¹ = diagonal σ := by
    rw [hG]
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rcases hσ i with h | h <;> rw [h] <;> norm_num
  have key : ∀ (k : Idx n → ℝ) (x : Fin (Fintype.card (Idx n × Idx n)) → ℝ), IsTTval σ z x → tens x *ᵥ (diagonal σ *ᵥ k) = 0 →
      symbolQ (c6 cd) k (tens x) = -u * k2 (diagonal σ) k * ∑ p, x p ^ 2 := fun k x hx hk => by
    have htr : trace (diagonal σ * tens x) = 0 := by rw [← hx.trace]; simp [Matrix.trace, tens, Matrix.diagonal_mul]
    rw [hu k _ (by ext i j; exact hx.symm j i), hGi]
    simp only [Lgen, I1, I2, I3, I4, hk, htr, trace_TT hx hs hs2]
    simp
    ring
  have hz2 : σ z * σ z = 1 := by rcases hσ z with h | h <;> rw [h] <;> norm_num
  have hzu : σ z * u ≠ 0 := mul_ne_zero (fun h => by rw [h] at hz2; norm_num at hz2) hu0
  rcases lt_or_gt_of_ne hzu with h | h
  · exact ⟨cd, hcd, 1, (-(σ z * u))⁻¹, Or.inl rfl, inv_pos.2 (by linarith), fun k x hx hk => by
      rw [key k x hx hk, inv_inv]; linear_combination (u * k2 (diagonal σ) k * ∑ p, x p ^ 2) * hz2⟩
  · exact ⟨cd, hcd, -1, (σ z * u)⁻¹, Or.inr rfl, inv_pos.2 h, fun k x hx hk => by
      rw [key k x hx hk, inv_inv]; linear_combination (-(u * k2 (diagonal σ) k * ∑ p, x p ^ 2)) * hz2⟩

end QEG.PaperI
