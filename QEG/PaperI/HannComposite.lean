module

public import QEG.PaperI.TensorPoleChain
public import QEG.PaperI.FourierDeriv

/-!
# Paper I, Theorem «Carrier-determined primitive tensor pole»: the gauge identity from the
annihilation of relabellings by the Hessian

The infinitesimal relabelling of the flat carrier, `ζ ↦ ∂_aζ_b + ∂_bζ_a` (`relabOp`), maps test
fields to test fields and has the Fourier multiplier `2πi (k ⊙ ·)` (`relabOp_fourier`). If the
Hessian form annihilates the relabellings (`hessian_annihilates_relabellings`, read on test fields),
`symbol_annihilation` gives `𝕂(k)(k ⊙ ·) = 0` (`symbol_kills_gauge`), which is the input `hann` of
`gauge_of_symbol`; `gauge_from_hessian` composes the two.
-/

@[expose] public section

namespace QEG.PaperI.Hann

open scoped FourierTransform RealInnerProductSpace
open MeasureTheory Matrix QEG.FPGeneral QEG.TT QEG.PaperI.Symbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier transform commutes with taking a component. -/
theorem fourier_component {ι : Type*} [Fintype ι] (F : V → ι → ℂ) (hF : Integrable F) (j : ι)
    (k : V) : 𝓕 (fun x => F x j) k = 𝓕 F k j := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hint : Integrable (fun v => (Real.fourierChar (-⟪v, k⟫)) • F v) :=
    (Real.fourierIntegral_convergent_iff (μ := volume) k).2 hF
  rw [← ContinuousLinearMap.proj_apply (R := ℂ) j (∫ v, _),
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  simp

/-- The Fourier transform is additive on integrable functions. -/
theorem fourier_add' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f g : V → E) (hf : Integrable f) (hg : Integrable g) (k : V) :
    𝓕 (fun x => f x + g x) k = 𝓕 f k + 𝓕 g k := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  simp_rw [smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff (μ := volume) k).2 hf)
    ((Real.fourierIntegral_convergent_iff (μ := volume) k).2 hg)

variable {n : ℕ}

/-- Index equivalences with `Fin`. -/
noncomputable abbrev eι : Idx n ≃ Fin (Fintype.card (Idx n)) := Fintype.equivFin _
noncomputable abbrev eP : Idx n × Idx n ≃ Fin (Fintype.card (Idx n × Idx n)) := Fintype.equivFin _

local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- The infinitesimal relabelling of the flat carrier on test fields:
`(ℒζ)_{ab} = ∂_aζ_b + ∂_bζ_a`. -/
noncomputable def relabOp (ζ : (W n) → Fin (Fintype.card (Idx n)) → ℂ) :
    (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ :=
  fun x p => fderiv ℝ ζ x (EuclideanSpace.single (eP.symm p).1 1) (eι (eP.symm p).2) +
    fderiv ℝ ζ x (EuclideanSpace.single (eP.symm p).2 1) (eι (eP.symm p).1)

/-- The multiplier of the relabelling: `2πi (k ⊙ ·)`, reindexed. -/
noncomputable def relabSym (k : W n) :
    Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n))) ℂ :=
  fun p a => (2 * Real.pi * Complex.I) * ((gaugeSym (fun i => k i) (eP.symm p) (eι.symm a) : ℝ) : ℂ)

theorem relabOp_test (ζ : (W n) → Fin (Fintype.card (Idx n)) → ℂ)
    (hζ : ζ ∈ Test (W n) (Fintype.card (Idx n))) :
    relabOp ζ ∈ Test (W n) (Fintype.card (Idx n × Idx n)) := by
  obtain ⟨hs, hc⟩ := hζ
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ ζ) :=
    hs.fderiv_right (by exact_mod_cast le_top)
  have hdir : ∀ e : W n, ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => fderiv ℝ ζ x e j) :=
    fun e j => contDiff_pi.1 (hd.clm_apply contDiff_const) j
  refine ⟨contDiff_pi.2 fun p => (hdir _ _).add (hdir _ _), ?_⟩
  refine HasCompactSupport.mono (hc.fderiv (𝕜 := ℝ)) fun x hx => ?_
  intro h0
  apply hx
  funext p
  simp [relabOp, h0]

/-- **The Fourier multiplier of the relabelling.** -/
theorem relabOp_fourier (ζ : (W n) → Fin (Fintype.card (Idx n)) → ℂ)
    (hζ : ζ ∈ Test (W n) (Fintype.card (Idx n))) (k : W n) :
    𝓕 (relabOp ζ) k = relabSym k *ᵥ 𝓕 ζ k := by
  obtain ⟨hs, hc⟩ := hζ
  have hs1 : ContDiff ℝ 1 ζ := hs.of_le (by exact_mod_cast le_top)
  have hcont : Continuous (fderiv ℝ ζ) := hs1.continuous_fderiv one_ne_zero
  have hGint : ∀ e : W n, Integrable (fun x => fderiv ℝ ζ x e) := fun e =>
    (hcont.clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp [h0]))
  have hLint : Integrable (relabOp ζ) := by
    have := (relabOp_test ζ ⟨hs, hc⟩)
    exact this.1.continuous.integrable_of_hasCompactSupport this.2
  funext p
  rw [← fourier_component _ hLint]
  have hcomp : ∀ (e : W n) (j : Fin (Fintype.card (Idx n))),
      Integrable (fun x => fderiv ℝ ζ x e j) := fun e j => by
    have := (hGint e)
    exact (ContinuousLinearMap.proj (R := ℂ) j).integrable_comp this
  rw [show (fun x => relabOp ζ x p) = fun x =>
      fderiv ℝ ζ x (EuclideanSpace.single (eP.symm p).1 1) (eι (eP.symm p).2) +
        fderiv ℝ ζ x (EuclideanSpace.single (eP.symm p).2 1) (eι (eP.symm p).1) from rfl,
    fourier_add' _ _ (hcomp _ _) (hcomp _ _), fourier_component _ (hGint _),
    fourier_component _ (hGint _), fourier_dir_deriv ζ hs1 hc, fourier_dir_deriv ζ hs1 hc]
  simp only [Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left, map_one, one_mul,
    relabSym, mulVec, dotProduct, gaugeSym]
  rw [← Equiv.sum_comp eι]
  simp only [Equiv.symm_apply_apply, Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]
  simp only [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero, mul_ite, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem relabSym_continuous : Continuous (relabSym (n := n)) := by
  refine continuous_pi fun p => continuous_pi fun a => ?_
  simp only [relabSym, gaugeSym]
  refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  refine Continuous.add ?_ ?_
  · split_ifs
    · exact (PiLp.continuous_apply 2 _ _)
    · exact continuous_const
  · split_ifs
    · exact (PiLp.continuous_apply 2 _ _)
    · exact continuous_const

theorem relabSym_bound (k : W n) (q a) : ‖relabSym k q a‖ ≤ 4 * Real.pi * (1 + ‖k‖) := by
  simp only [relabSym, gaugeSym, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    abs_of_pos Real.pi_pos, mul_one]
  rw [show ‖(2 : ℂ)‖ = 2 by simp]
  have hb : ∀ i, |k i| ≤ ‖k‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
  have : |(if eι.symm a = (eP.symm q).2 then k (eP.symm q).1 else 0) +
      (if eι.symm a = (eP.symm q).1 then k (eP.symm q).2 else 0)| ≤ 2 * (1 + ‖k‖) := by
    refine (abs_add_le _ _).trans ?_
    have h0 : 0 ≤ ‖k‖ := norm_nonneg _
    split_ifs <;> simp <;> linarith [hb (eP.symm q).1, hb (eP.symm q).2]
  nlinarith [Real.pi_pos]

/-- The reindexed complex symbol of a real symbol on symmetric-tensor components. -/
noncomputable def Kc (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ) (k : W n) :
    Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ :=
  fun p q => ((K (fun i => k i) (eP.symm p) (eP.symm q) : ℝ) : ℂ)

theorem polyBounded_mul (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hKb : PolyBounded (Kc K)) : PolyBounded (fun k => Kc K k * relabSym k) := by
  obtain ⟨C, N, hC⟩ := hKb
  refine ⟨Fintype.card (Idx n × Idx n) * (max C 0) * (4 * Real.pi), N + 1, fun k p a => ?_⟩
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ q, ‖Kc K k p q * relabSym k q a‖ ≤
      max C 0 * (4 * Real.pi) * (1 + ‖k‖) ^ (N + 1) := by
    intro q
    rw [norm_mul, pow_succ]
    have h1 := hC k p q
    have h2 := relabSym_bound k q a
    have hp : 0 ≤ (1 + ‖k‖) ^ N := by positivity
    calc ‖Kc K k p q‖ * ‖relabSym k q a‖ ≤ (max C 0 * (1 + ‖k‖) ^ N) * (4 * Real.pi * (1 + ‖k‖)) := by
          apply mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)) h2
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf; exact le_refl _

/-- **The Hessian symbol annihilates the relabelling symbol**: `𝕂(k)(k ⊙ ·) = 0`. -/
theorem symbol_kills_gauge (hU : Cited.SymbolUnique (W n))
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (D2 : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℂ)
    (hK : HasSymbol D2 (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K))
    (hann : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ ζ ∈ Test (W n) (Fintype.card (Idx n)), D2 h (relabOp ζ) = 0) (k : Idx n → ℝ) :
    K k * gaugeSym k = 0 := by
  have h := symbol_annihilation hU D2 (Kc K) hK hKc hKb relabOp relabSym
    (fun ζ hζ => relabOp_test ζ hζ) (fun ζ hζ k => relabOp_fourier ζ hζ k) relabSym_continuous
    (polyBounded_mul K hKb) hann (WithLp.toLp 2 k)
  ext i a
  have e := congrFun (congrFun h (eP i)) (eι a)
  simp only [Matrix.mul_apply, Kc, relabSym, Equiv.symm_apply_apply, Matrix.zero_apply] at e
  rw [← Equiv.sum_comp eP] at e
  simp only [Equiv.symm_apply_apply] at e
  have hk : (fun i => (WithLp.toLp 2 k : W n) i) = k := rfl
  rw [hk] at e
  have e' : (2 * Real.pi * Complex.I) * ((∑ j, K k i j * gaugeSym k j a : ℝ) : ℂ) = 0 := by
    rw [← e]; push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have := (mul_eq_zero.mp e').resolve_left hne
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact_mod_cast this

/-- **The gauge identity of the tensor pole, from the annihilation of relabellings by the
Hessian.** -/
theorem gauge_from_hessian (hU : Cited.SymbolUnique (W n))
    (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (hKs : ∀ k, (K k)ᵀ = K k)
    (D2 : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℂ)
    (hK : HasSymbol D2 (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K))
    (hann : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ ζ ∈ Test (W n) (Fintype.card (Idx n)), D2 h (relabOp ζ) = 0) :
    ∀ (k ξ : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k (H + gaugeM k ξ) - symbolQ c k H - symbolQ c k (gaugeM k ξ) = 0 := by
  refine gauge_of_symbol c K hQ hKs fun k => ?_
  have h0 := symbol_kills_gauge hU K D2 hK hKc hKb hann k
  rw [Matrix.mul_smul]
  have : ((K k).map fun x : ℝ => (x : ℂ)) * (gaugeSym k).map (fun x : ℝ => (x : ℂ)) = 0 := by
    have hm := (Matrix.map_mul (L := K k) (M := gaugeSym k) (f := Complex.ofRealHom)).symm
    simp only [h0, Matrix.map_zero _ (map_zero _)] at hm; exact hm
  rw [this, smul_zero]

/-- **Theorem «Carrier-determined primitive tensor pole», from the annihilation of relabellings
by the Hessian**: the gauge identity is no longer an input; it follows from
`D²S(h, ℒζ) = 0` on test fields through the symbol. -/
theorem tensor_pole_from_relabelling (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n))
    (hdet : (Gm n).det ≠ 0) (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (hO : ∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * Gm n * B = Gm n → ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      Hᵀ = H → symbolQ c (B *ᵥ k) (B * H * Bᵀ) = symbolQ c k H)
    (K : (Idx n → ℝ) → Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ)
    (hQ : ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      symbolQ c k H = ∑ i, ∑ j, H i.1 i.2 * K k i j * H j.1 j.2)
    (hKs : ∀ k, (K k)ᵀ = K k)
    (D2 : ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) → ℂ)
    (hK : HasSymbol D2 (Kc K)) (hKc : Continuous (Kc K)) (hKb : PolyBounded (Kc K))
    (hann : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ ζ ∈ Test (W n) (Fintype.card (Idx n)), D2 h (relabOp ζ) = 0) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k H = u * Lgen (M := Gm n) ![-1, 2, -2, 1] k H :=
  tensor_pole hFFT hdet c hO (gauge_from_hessian hU c K hQ hKs D2 hK hKc hKb hann)

end QEG.PaperI.Hann
