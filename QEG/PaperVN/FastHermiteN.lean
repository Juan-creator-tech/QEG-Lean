module

public import QEG.PaperVN.FastCellN
public import QEG.PaperVN.FastFockN

/-!
# The Fock space of the fast block as `L²` of the free vacuum (Paper V, Supplement, Lemma S1.44)

The occupation-number basis of the fast oscillators is the product Hermite basis of `L²` of the free vacuum: the
products `Π_j h_{k_j}(z_j/σ_j)` of the normalized Hermite polynomials, with `σ_j² = 1/(2ω_j)`, form a Hilbert basis
of `L²(vac)` (completeness of the Hermite polynomials for the Gaussian weight, product over the modes: Szegő,
*Orthogonal Polynomials*, §5.5 and Thm. 5.7.1; cited, `HermiteONB`), the vacuum `e_0` is the constant function `1`,
and multiplication by a mode coordinate acts by the three-term recurrence
`z_j e_k = σ_j(√k_j e_{k−1_j} + √(k_j+1) e_{k+1_j})` (the ladder operators of
`QEG.PaperI.OscillatorSpectrum`, mode by mode). The recurrence and `e_0 = 1` determine the basis vector by vector.

With the basis, `b.repr : L²(vac) ≃ Fock` carries the vacuum vectors of the step into the Fock space of `FastFockN`:

* `vecV`, `vecV_norm`: the vertex `V(s)` as an element of `L²(vac)`, with `‖V(s)|0⟩‖ ≤ 36γ √(64 M)`;
* `v0`, `v0_norm`: the vacuum expectation `⟨0|V(s)|0⟩ = ⟨e_0, V(s)⟩`, bounded by the same constant;
* `phiV`, `phiV_norm`, `phiV_vac`: the vector `Q V(s)|0⟩ = V(s)|0⟩ − ⟨0|V(s)|0⟩|0⟩`, orthogonal to the vacuum and of
  norm at most `‖V(s)|0⟩‖`;
* `psiV`, `psiV_norm`: the vector `V(s)†|0⟩`, the complex conjugate function, of the same norm;
* `fock_vectors`: their images in the Fock space, with the norms of `StepRealization`.
-/

@[expose] public section

namespace QEG.PaperVN.FastHermite

open MeasureTheory ProbabilityTheory Complex QEG.UnifN QEG.Unification.Chain QEG.PaperVN.FastCell
  QEG.PaperVN.FastVertex QEG.PaperVN.FastFock
open scoped NNReal ComplexConjugate

/-- `L²` of the free vacuum of the step -/
noncomputable abbrev L2vac (μτ μS : ℝ) := Lp ℂ 2 (vac μτ μS)

/-- the vacuum vector: the constant function `1` -/
noncomputable def vacOne (μτ μS : ℝ) : L2vac μτ μS := (memLp_const (1 : ℂ)).toLp _

/-- **The product Hermite basis** (cited): a Hilbert basis of `L²(vac)` indexed by the occupation numbers, whose
vacuum vector is `1` and on which every mode coordinate acts by the three-term recurrence. -/
def HermiteONB (μτ μS : ℝ) : Prop :=
  ∃ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS ∧
    ∀ (j : Fin 42) (k : Fin 42 → ℕ), ∀ᵐ z ∂vac μτ μS,
      (z j : ℂ) * (b k : (Fin 42 → ℝ) → ℂ) z =
        (Real.sqrt (modeVar μτ μS j) : ℂ) *
          ((Real.sqrt (k j) : ℂ) * (b (k - Pi.single j 1) : (Fin 42 → ℝ) → ℂ) z +
            (Real.sqrt (k j + 1) : ℂ) * (b (k + Pi.single j 1) : (Fin 42 → ℝ) → ℂ) z)


/-! ## `L²` generalities -/

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the squared `L²` norm is the integral of the squared modulus -/
theorem norm_sq_toLp {f : Ω → ℂ} (hf : MemLp f 2 P) : ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂P := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
  rw [L2.inner_def] at h
  have hc : ∫ a, (inner ℂ ((hf.toLp f) a) ((hf.toLp f) a)) ∂P = ∫ a, ((‖f a‖ ^ 2 : ℝ) : ℂ) ∂P := by
    refine integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun a ha => ?_)
    simp only [ha, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hc, integral_complex_ofReal] at h
  have h' : ((∫ a, ‖f a‖ ^ 2 ∂P : ℝ) : ℂ) = ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) := by rw [h]; push_cast; rfl
  exact (Complex.ofReal_injective h').symm

/-- the pairing with the constant `1` is the integral -/
theorem inner_one_toLp [IsFiniteMeasure P] {f : Ω → ℂ} (hf : MemLp f 2 P) :
    inner ℂ ((memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ)) : Lp ℂ 2 P) (hf.toLp f) = ∫ z, f z ∂P := by
  rw [L2.inner_def]
  have h1 := (memLp_const (1 : ℂ) (p := 2) (μ := P)).coeFn_toLp
  have h2 := MemLp.coeFn_toLp hf
  refine integral_congr_ae (h1.mp (h2.mono fun a ha hb => ?_))
  simp only [ha, hb]; simp

/-- the conjugate of a square-integrable function is square integrable -/
theorem memLp_conj {f : Ω → ℂ} (hf : MemLp f 2 P) : MemLp (fun z => conj (f z)) 2 P :=
  hf.of_le_mul (c := 1) (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => by simp)

/-- **Projection off a unit vector**: `‖x − ⟨e, x⟩e‖ ≤ ‖x‖` and `⟨e, x − ⟨e, x⟩e⟩ = 0`. -/
theorem proj_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : E} (he : ‖e‖ = 1) (x : E) :
    ‖x - inner ℂ e x • e‖ ≤ ‖x‖ ∧ inner ℂ e (x - inner ℂ e x • e) = 0 := by
  have hee : inner ℂ e e = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  refine ⟨?_, by rw [inner_sub_right, inner_smul_right, hee, mul_one, sub_self]⟩
  set c := inner ℂ e x
  have key : ‖x - c • e‖ ^ 2 = ‖x‖ ^ 2 - ‖c‖ ^ 2 := by
    have h1 := @norm_sub_sq ℂ E _ _ _ x (c • e)
    rw [h1, norm_smul, he, mul_one, inner_smul_right, ← inner_conj_symm x e]
    have : RCLike.re (c * (starRingEnd ℂ) (inner ℂ e x)) = ‖c‖ ^ 2 := by
      show (c * (starRingEnd ℂ) c).re = ‖c‖ ^ 2
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    rw [this]; ring
  have : ‖x - c • e‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [key]; nlinarith [norm_nonneg c]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp this

end General

/-! ## The vacuum vectors in `L²(vac)` -/

section Vectors

variable {μτ μS : ℝ} (hμ : -(1 / 4) ≤ min μτ μS) (hχ : ChiSq6) {utt uts uss g : ℝ} (hg : 0 ≤ g)
  (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g) {v : Fin 6 → ℝ}
  (hv : nrm v ≤ 1 / Real.sqrt 8) {s : ℂ} (hs : ‖s‖ ≤ 1)

/-- the vertex as a function of the mode amplitudes -/
noncomputable def vfun (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ) (z : Fin 42 → ℝ) : ℂ :=
  vert (QEG.N.Gravity.QuarticBeta.Lam utt uts uss) v (fastEmb z) s

theorem vfun_meas (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ) : Measurable (vfun utt uts uss v s) := by
  unfold vfun vert QEG.PaperVN.FastSector.T4 fastEmb; fun_prop

include hμ hχ hg h0 h1 h2 hv hs in
theorem vfun_memLp : MemLp (vfun utt uts uss v s) 2 (vac μτ μS) :=
  (memLp_two_iff_integrable_sq_norm (vfun_meas utt uts uss v s).aestronglyMeasurable).mpr
    (vac_vector_step hμ hχ hg h0 h1 h2 hv hs).1

include hμ hχ hg h0 h1 h2 hv hs in
/-- **The vacuum vectors of the step in the Fock space.** With the product Hermite basis `b` (cited), the vectors
`ψ = b(V(s)†|0⟩)`, `φ = b(Q V(s)|0⟩)` and the number `v₀ = ⟨0|V(s)|0⟩ = E V(s)` obey
`‖ψ‖, ‖φ‖, |v₀| ≤ A`, `A = √((18g)² · 64 · M)`, `M = 5760𝔳⁴ + 24𝔳² + 1/16`, and `φ` has no vacuum component. With
`g = 2γ`, `A = 36γ√(64 M)` (`vac_const_eq`), the constant `a` of `StepRealization`. -/
theorem fock_vectors (hH : HermiteONB μτ μS) :
    ∃ b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS), b 0 = vacOne μτ μS ∧
      let V : L2vac μτ μS := (vfun_memLp hμ hχ hg h0 h1 h2 hv hs).toLp _
      let v0 : ℂ := inner ℂ (vacOne μτ μS) V
      let A : ℝ := Real.sqrt ((18 * g) ^ 2 * 64 *
        (5760 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 4 +
          24 * QEG.N.Gravity.CanonicalStep.fastVar (min μτ μS) ^ 2 + 1 / 16))
      v0 = ∫ z, vfun utt uts uss v s z ∂vac μτ μS ∧
      ‖b.repr ((memLp_conj (vfun_memLp hμ hχ hg h0 h1 h2 hv hs)).toLp _)‖ ≤ A ∧
      ‖b.repr (V - v0 • vacOne μτ μS)‖ ≤ A ∧ ‖v0‖ ≤ A ∧ b.repr (V - v0 • vacOne μτ μS) 0 = 0 := by
  obtain ⟨b, hb0, -⟩ := hH
  refine ⟨b, hb0, ?_⟩
  intro V v0 A
  have hm := vfun_memLp hμ hχ hg h0 h1 h2 hv hs
  have hI := (vac_vector_step hμ hχ hg h0 h1 h2 hv hs).2
  have hVA : ‖V‖ ≤ A := by
    have := norm_sq_toLp hm
    refine Real.le_sqrt_of_sq_le ?_
    rw [this]; exact hI
  have hone : ‖vacOne μτ μS‖ = 1 := by rw [← hb0]; exact b.orthonormal.1 0
  obtain ⟨hp, hpo⟩ := proj_unit hone V
  refine ⟨inner_one_toLp hm, ?_, ?_, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    have := norm_sq_toLp (memLp_conj hm)
    refine Real.le_sqrt_of_sq_le ?_
    rw [this]; simpa [vfun] using hI
  · rw [LinearIsometryEquiv.norm_map]; exact hp.trans hVA
  · calc ‖v0‖ ≤ ‖vacOne μτ μS‖ * ‖V‖ := norm_inner_le_norm _ _
      _ ≤ A := by rw [hone, one_mul]; exact hVA
  · rw [b.repr_apply_apply, hb0]; exact hpo

end Vectors

end QEG.PaperVN.FastHermite
