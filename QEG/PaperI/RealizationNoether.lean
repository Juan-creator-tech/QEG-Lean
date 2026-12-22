module

public import QEG.PaperI.GaugeNoether
public import QEG.PaperI.PrimitiveBlock
public import QEG.PaperI.SymbolHermitian

/-!
# Paper I: the Noether identity of the realization in position space

The Hessian symbol of the realization is the density symbol `K(k) = 4π² Σ c^{μν} k_μ k_ν`
(`degree_two`); it is Hermitian (reciprocity, `symbol_hermitian`) and annihilates the relabelling
symbol (`K_relab`). Hence the symmetrized position-space coefficients
`C^{μν}_{pq} = ½(c^{μν}_{pq} + c^{νμ}_{qp})` satisfy `C^{μν}_{pq} = C^{νμ}_{qp}` and the cubic Noether
identity `Σ_q C^{μν}_{pq} G^ρ_{qa} k_μk_νk_ρ = 0`, with `G` the coefficients of the linearized
relabelling `h_{ij} = ∂_iξ_j + ∂_jξ_i` (`noether_cubic`): the inputs of `gauge_degenerate`.
-/

@[expose] public section

open Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Density

namespace QEG.PaperI

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- The symmetrized position-space coefficients. -/
noncomputable def symCoeff {m : ℕ} (cd : Idx n → Idx n → Fin m → Fin m → ℝ) :
    Idx n → Idx n → Fin m → Fin m → ℝ :=
  fun μ ν p q => (cd μ ν p q + cd ν μ q p) / 2

theorem symCoeff_symm {m : ℕ} (cd : Idx n → Idx n → Fin m → Fin m → ℝ) (μ ν p q) :
    symCoeff cd μ ν p q = symCoeff cd ν μ q p := by
  simp only [symCoeff]; ring

/-- The coefficients of the linearized relabelling `h_{(ij)} = ∂_iξ_j + ∂_jξ_i`. -/
noncomputable def relabCoeff (ρ : Idx n) (q : Fin (Fintype.card (Idx n × Idx n)))
    (a : Fin (Fintype.card (Idx n))) : ℝ :=
  (if eι.symm a = (eP.symm q).2 ∧ ρ = (eP.symm q).1 then 1 else 0) +
    (if eι.symm a = (eP.symm q).1 ∧ ρ = (eP.symm q).2 then 1 else 0)

theorem gaugeSym_coeff (k : Idx n → ℝ) (q : Fin (Fintype.card (Idx n × Idx n)))
    (a : Fin (Fintype.card (Idx n))) :
    gaugeSym k (eP.symm q) (eι.symm a) = ∑ ρ, k ρ * relabCoeff ρ q a := by
  simp only [gaugeSym, relabCoeff, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  congr 1
  · by_cases h : eι.symm a = (eP.symm q).2
    · simp [h]
    · simp [h]
  · by_cases h : eι.symm a = (eP.symm q).1
    · simp [h]
    · simp [h]

namespace AnalyticRealization

variable {M : CarrierModel} (R : AnalyticRealization M n)

/-- **The Noether identity of the realization in position space.** -/
theorem noether_cubic (hU : Cited.SymbolUnique (W n))
    (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ)
    (hcd : densitySym cd = R.K) (p : Fin (Fintype.card (Idx n × Idx n)))
    (a : Fin (Fintype.card (Idx n))) (k : Idx n → ℝ) :
    Symplectic.tri (fun μ ν ρ => ∑ q, symCoeff cd μ ν p q * relabCoeff ρ q a) k k k = 0 := by
  set y : W n := WithLp.toLp 2 k
  have hyk : (fun i => y i) = k := rfl
  -- the scalar symbol `s(p, q) = Σ c^{μν}_{pq} k_μ k_ν`
  set s : Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ :=
    fun p q => ∑ μ, ∑ ν, cd μ ν p q * k μ * k ν
  have hK : ∀ p q, R.K y p q = ((4 * Real.pi ^ 2 * s p q : ℝ) : ℂ) := by
    intro p q; rw [← hcd]; rfl
  -- symmetry from reciprocity
  have hherm := symbol_hermitian hU R.D R.toFlatRealization.D_symm R.K R.K_symbol R.K_cont
    R.K_bound y
  have hsym : ∀ p q, s p q = s q p := by
    intro p q
    have := congrFun (congrFun hherm q) p
    rw [Matrix.conjTranspose_apply, hK, hK, Complex.star_def, Complex.conj_ofReal] at this
    have h4 : (4 * Real.pi ^ 2) ≠ 0 := by positivity
    exact (mul_left_cancel₀ h4 (by exact_mod_cast this))
  -- the annihilation of the relabelling symbol
  have hann := congrFun (congrFun (R.K_relab hU y) p) a
  simp only [Matrix.mul_apply, Matrix.zero_apply, hK, relabSym, hyk] at hann
  have hreal : ∑ q, s p q * gaugeSym k (eP.symm q) (eι.symm a) = 0 := by
    have h : ((4 * Real.pi ^ 2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I *
        ((∑ q, s p q * gaugeSym k (eP.symm q) (eι.symm a) : ℝ) : ℂ) = 0 := by
      rw [← hann]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hne : ((4 * Real.pi ^ 2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast (by positivity : (4 * Real.pi ^ 2 * (2 * Real.pi)) ≠ 0)
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hne
  -- the symmetrized coefficients give the same scalar symbol
  have hss : ∀ q, ∑ μ, ∑ ν, symCoeff cd μ ν p q * k μ * k ν = s p q := by
    intro q
    have hsw : ∑ μ, ∑ ν, cd ν μ q p * k μ * k ν = s q p := by
      simp only [s]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by ring
    have : ∑ μ, ∑ ν, symCoeff cd μ ν p q * k μ * k ν =
        (s p q + ∑ μ, ∑ ν, cd ν μ q p * k μ * k ν) / 2 := by
      simp only [symCoeff, s, add_div, add_mul, Finset.sum_add_distrib, Finset.sum_div]
      congr 1 <;> refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [this, hsw, ← hsym p q]; ring
  -- assemble the cubic form
  rw [← hreal]
  simp only [Symplectic.tri, gaugeSym_coeff, ← hss, Finset.sum_mul, Finset.mul_sum]
  symm
  set f : Fin (Fintype.card (Idx n × Idx n)) → Idx n → Idx n → Idx n → ℝ :=
    fun q ρ μ ν => symCoeff cd μ ν p q * k μ * k ν * (k ρ * relabCoeff ρ q a)
  calc ∑ q, ∑ ρ, ∑ μ, ∑ ν, f q ρ μ ν
      = ∑ q, ∑ μ, ∑ ρ, ∑ ν, f q ρ μ ν := Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ q, ∑ μ, ∑ ν, ∑ ρ, f q ρ μ ν :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ μ, ∑ q, ∑ ν, ∑ ρ, f q ρ μ ν := Finset.sum_comm
    _ = ∑ μ, ∑ ν, ∑ q, ∑ ρ, f q ρ μ ν := Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ μ, ∑ ν, ∑ ρ, ∑ q, f q ρ μ ν :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun q _ => by simp only [f]; ring

/-- **The linearized relabellings are degeneracy directions of the symplectic form of the
realization** (Proposition «Covariant symplectic structure»), on the four-dimensional chart: with the
position-space coefficients of the realization's density (`degree_two`), `Ω(h, h_ξ) = 0` on every
slice for every spatially compact solution `h` and every compactly supported relabelling `ξ`. -/
theorem realization_gauge_degenerate (R : AnalyticRealization M 2) (hU : Cited.SymbolUnique (W 2))
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (hcd : densitySym cd = R.K) (e : Idx 2 ≃ Fin 4)
    {h : Symplectic.ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ} (hh : ContDiff ℝ 2 h)
    (hs : ∀ p a, Symplectic.euler (fun μ ν => symCoeff cd (e.symm μ) (e.symm ν))
      (fun μ ν => Symplectic.d2 h μ ν p) a = 0)
    (K : ℝ → Set (EuclideanSpace ℝ (Fin 3))) (hK : ∀ τ, IsCompact (K τ)) (hKh : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h (t, x) = 0)
    {ξ : Symplectic.ST → Fin (Fintype.card (Idx 2)) → ℝ}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (T : ℝ)
    (hξK : ∀ τ t x, |t| ≤ τ → x ∉ K τ → ∀ᶠ q in nhds ((t, x) : Symplectic.ST), ξ q = 0)
    (hξT : ∀ t x, T ≤ t → ∀ᶠ q in nhds ((t, x) : Symplectic.ST), ξ q = 0) :
    ∀ t, ∫ x, Symplectic.curr (fun μ ν => symCoeff cd (e.symm μ) (e.symm ν)) h
      (Symplectic.gaugeF (fun ρ => relabCoeff (e.symm ρ)) ξ) 0 (t, x) = 0 := by
  refine Symplectic.gauge_degenerate _ (fun μ ν a b => symCoeff_symm cd _ _ a b) _ ?_ hh hs K hK
    hKh hξ T hξK hξT
  intro a c k
  have := R.noether_cubic hU cd hcd a c (fun i => k (e i))
  simp only [Symplectic.tri] at this ⊢
  rw [← this]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp

/-- The cubic condition of the realization on the four-dimensional chart. -/
theorem realization_cubic (R : AnalyticRealization M 2) (hU : Cited.SymbolUnique (W 2))
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (hcd : densitySym cd = R.K) (e : Idx 2 ≃ Fin 4) :
    ∀ a c, ∀ k : Fin 4 → ℝ, Symplectic.tri (fun μ ν ρ => ∑ b,
      (fun μ ν => symCoeff cd (e.symm μ) (e.symm ν)) μ ν a b *
        (fun ρ => relabCoeff (e.symm ρ)) ρ b c) k k k = 0 := by
  intro a c k
  have := R.noether_cubic hU cd hcd a c (fun i => k (e i))
  simp only [Symplectic.tri] at this ⊢
  rw [← this]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp

/-- **The source of the realization's sourced law is conserved** (proof of Corollary «Inertia and
free fall» and of Proposition «Universal infrared static Green tail»: relabelling invariance of the
carrier action makes the source divergence-free). For any smooth field `h` on the four-dimensional
chart, the source `J := 𝕂h` of the realization's Euler operator satisfies
`Σ_ρ Σ_q 𝒟^ρ_{q c} ∂_ρ J_q = 0`, i.e. `∂_μ J^{μν} = 0` (with `𝒟` the linearized relabelling
`(𝒟ξ)_{μν} = ∂_μξ_ν + ∂_νξ_μ`). -/
theorem realization_source_conserved (R : AnalyticRealization M 2) (hU : Cited.SymbolUnique (W 2))
    (cd : Idx 2 → Idx 2 → Fin (Fintype.card (Idx 2 × Idx 2)) → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ)
    (hcd : densitySym cd = R.K) (e : Idx 2 ≃ Fin 4)
    {h : Symplectic.ST → Fin (Fintype.card (Idx 2 × Idx 2)) → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (p : Symplectic.ST) (c : Fin (Fintype.card (Idx 2))) :
    ∑ ρ, ∑ q, relabCoeff (e.symm ρ) q c *
      fderiv ℝ (fun x => Symplectic.euler (fun μ ν => symCoeff cd (e.symm μ) (e.symm ν))
        (fun μ ν => Symplectic.d2 h μ ν x) q) p (Symplectic.dirv ρ) = 0 :=
  Symplectic.source_div_free _ (fun μ ν a b => symCoeff_symm cd _ _ a b) _
    (realization_cubic R hU cd hcd e) hh p c

end AnalyticRealization

end QEG.PaperI
