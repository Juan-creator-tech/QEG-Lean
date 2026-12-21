import QEG.PaperI.DensitySymbol
open scoped FourierTransform RealInnerProductSpace ComplexConjugate ContDiff
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.PaperI.Density
namespace QEG.PaperI.Jet
variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- Iterated coordinate derivatives along a list of directions. -/
noncomputable def dl {m : ℕ} (h : (W n) → Fin m → ℂ) : List (Idx n) → (W n) → Fin m → ℂ
  | [] => h
  | μ :: L => dfield (dl h L) μ

/-- The Fourier multiplier of `dl · L`: `∏_{μ ∈ L} 2πi k_μ`. -/
noncomputable def mult (L : List (Idx n)) (k : W n) : ℂ :=
  (L.map fun μ => 2 * Real.pi * Complex.I * (k μ : ℂ)).prod

theorem dl_test {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) :
    ∀ L, dl h L ∈ Test (W n) m
  | [] => hh
  | μ :: L => dfield_test (dl_test hh L) μ

theorem fourier_dl {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) :
    ∀ L k, 𝓕 (dl h L) k = mult L k • 𝓕 h k
  | [], k => by simp [dl, mult]
  | μ :: L, k => by
    simp only [dl, mult, List.map_cons, List.prod_cons]
    rw [fourier_dfield (dl_test hh L) μ k, fourier_dl hh L k, smul_smul]
    rfl

/-- A constant-coefficient bilinear jet density of finite order. -/
noncomputable def jetForm {m : ℕ} {ι : Type*} [Fintype ι] (L : ι → List (Idx n))
    (a : ι → ι → Fin m → Fin m → ℝ) (h g : (W n) → Fin m → ℂ) : ℂ :=
  ∫ x, ∑ i, ∑ j, ∑ p, ∑ q, (a i j p q : ℂ) * (star (dl h (L i) x p) * dl g (L j) x q)

/-- Its symbol: `𝕂(k)_{pq} = Σ a_{ijpq} conj(m_i(k)) m_j(k)`. -/
noncomputable def jetSym {m : ℕ} {ι : Type*} [Fintype ι] (L : ι → List (Idx n))
    (a : ι → ι → Fin m → Fin m → ℝ) (k : W n) : Matrix (Fin m) (Fin m) ℂ :=
  fun p q => ∑ i, ∑ j, (a i j p q : ℂ) * (star (mult (L i) k) * mult (L j) k)

/-- **The symbol of a constant-coefficient jet density.** -/
theorem jet_hasSymbol {m : ℕ} {ι : Type*} [Fintype ι] (L : ι → List (Idx n))
    (a : ι → ι → Fin m → Fin m → ℝ) : HasSymbol (jetForm L a) (jetSym L a) := by
  intro h hh g hg
  have fc : ∀ {f : (W n) → Fin m → ℂ}, f ∈ Test (W n) m → ∀ i p ξ,
      𝓕 (fun x => dl f (L i) x p) ξ = mult (L i) ξ * 𝓕 f ξ p := by
    intro f hf i p ξ
    rw [Hann.fourier_component _ (test_integrable (dl_test hf (L i))), fourier_dl hf (L i) ξ]
    rfl
  have hct := fun {f : (W n) → Fin m → ℂ} (hf : f ∈ Test (W n) m) i p => comp_test (dl_test hf (L i)) p
  have hx : jetForm L a h g = ∑ i, ∑ j, ∑ p, ∑ q, (a i j p q : ℂ) *
      ∫ x, star (dl h (L i) x p) * dl g (L j) x q := by
    unfold jetForm
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => ?_]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun p _ => ?_]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [integral_finsetSum _ fun q _ => ?_]
          · exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _
          · exact (integrable_prod (hct hh i p).1 (hct hh i p).2 (hct hg j q).1).const_mul _
        · exact integrable_finsetSum _ fun q _ =>
            (integrable_prod (hct hh i p).1 (hct hh i p).2 (hct hg j q).1).const_mul _
      · exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
            (integrable_prod (hct hh i p).1 (hct hh i p).2 (hct hg j q).1).const_mul _
    · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun p _ =>
        integrable_finsetSum _ fun q _ =>
          (integrable_prod (hct hh i p).1 (hct hh i p).2 (hct hg j q).1).const_mul _
  have hint : ∀ i j p q, Integrable (fun ξ => (a i j p q : ℂ) *
      (star (𝓕 (fun x => dl h (L i) x p) ξ) * 𝓕 (fun x => dl g (L j) x q) ξ)) := fun i j p q =>
    (integrable_fourier_prod (hct hh i p).1 (hct hh i p).2 (hct hg j q).1 (hct hg j q).2).const_mul _
  have key : ∀ ξ, pair (𝓕 h ξ) (jetSym L a ξ *ᵥ 𝓕 g ξ) = ∑ i, ∑ j, ∑ p, ∑ q, (a i j p q : ℂ) *
      (star (𝓕 (fun x => dl h (L i) x p) ξ) * 𝓕 (fun x => dl g (L j) x q) ξ) := by
    intro ξ
    simp_rw [fc hh, fc hg]
    rw [sum4_reorder]
    unfold pair jetSym
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul']
    ring
  unfold formOf
  simp_rw [key]
  rw [hx]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _
    fun p _ => integrable_finsetSum _ fun q _ => hint i j p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _
    fun p _ => integrable_finsetSum _ fun q _ => hint i j p q]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint i j p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hint i j p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, plancherel_scalar (hct hh i p).1 (hct hh i p).2 (hct hg j q).1 (hct hg j q).2]

end QEG.PaperI.Jet
