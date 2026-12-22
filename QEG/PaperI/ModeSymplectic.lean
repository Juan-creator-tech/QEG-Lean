module

public import QEG.PaperI.ReducedOnRealization
public import QEG.PaperI.PlaneWitness

/-!
# Paper I, Proposition «Covariant symplectic structure of the carrier action» (l. 3796): the reduced form on modes

`Ω_red = ∫_Σ δπ^{ij} ∧ δh^TT_{ij} d³x = ∫ d³k Σ_r δp_r(k) ∧ δq_r(k)`, «where `(q_r, p_r)` are real mode coordinates in an
orthonormal basis of the TT plane `W(k)`».

* `real mode`: for a real field `f` the real amplitude is `md f k = Re f̂(k) + Im f̂(k)`; the amplitudes at `k` and `−k` together are the
  real and imaginary parts of `f̂(k)`, since `f̂(−k)` is its conjugate;
* `plancherel_real`: `∫ f g = ∫ md f · md g`;
* `TTp k`, `exists_basis`: the TT plane `W(k)` has an orthonormal basis of two elements for `k ≠ 0`;
* `md_mem`: the amplitudes of a transverse traceless field lie in `W(k)`;
* `reduced_modes`: the equality of the two expressions of `Ω_red`;
* `realization_modes`: for the density of the realization, with `π = κ ∂_t h^TT`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped FourierTransform RealInnerProductSpace ContDiff

namespace QEG.PaperI.Modes

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev P3 := Fin 3 × Fin 3
/-- spatial tensors -/
abbrev T3 := EuclideanSpace ℝ P3

/-! ### the real amplitude and Plancherel -/
section scalar
variable {f g : E3 → ℝ}

/-- the Fourier transform of a real function -/
noncomputable def ft (f : E3 → ℝ) (k : E3) : ℂ := 𝓕 (fun x => (f x : ℂ)) k

/-- **The real mode amplitude.** -/
noncomputable def md (f : E3 → ℝ) (k : E3) : ℝ := (ft f k).re + (ft f k).im

theorem ft_neg (f : E3 → ℝ) (k : E3) : ft f (-k) = star (ft f k) := by
  simp only [ft, Real.fourier_eq, Complex.star_def]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, inner_neg_right, neg_neg]
  congr 1
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

theorem cx (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp hf
theorem cxs (hf : HasCompactSupport f) : HasCompactSupport fun x => (f x : ℂ) := hf.comp_left Complex.ofReal_zero

theorem ft_int (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    Integrable fun k => star (ft f k) * ft g k := by
  have e : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (cu : HasCompactSupport u), ⇑(𝓕 ((cxs cu).toSchwartzMap (cx hu)) : SchwartzMap E3 ℂ) = ft u := fun hu cu => by
    rw [SchwartzMap.fourier_coe]; rfl
  have h2 := (𝓕 ((cxs cf).toSchwartzMap (cx hf)) : SchwartzMap E3 ℂ).memLp 2 (by norm_num) volume
  have h3 := (𝓕 ((cxs cg).toSchwartzMap (cx hg)) : SchwartzMap E3 ℂ).memLp 2 (by norm_num) volume
  rw [e hf cf] at h2; rw [e hg cg] at h3
  exact h2.star.integrable_mul h3

theorem ft_planch (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    ∫ k, star (ft f k) * ft g k = ((∫ x, f x * g x : ℝ) : ℂ) := by
  have := SchwartzMap.integral_inner_fourier_fourier ((cxs cf).toSchwartzMap (cx hf)) ((cxs cg).toSchwartzMap (cx hg))
  have eu : ⇑((cxs cf).toSchwartzMap (cx hf)) = fun x => (f x : ℂ) := rfl
  have ev : ⇑((cxs cg).toSchwartzMap (cx hg)) = fun x => (g x : ℂ) := rfl
  simp only [SchwartzMap.fourier_coe, eu, ev, inner, RCLike.inner_apply] at this
  rw [← integral_complex_ofReal]
  refine Eq.trans ?_ (this.trans ?_)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun k => mul_comm _ _)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_comm]

theorem md_mul (k : E3) : md f k * md g k = (star (ft f k) * ft g k).re + ((ft f k).re * (ft g k).im + (ft f k).im * (ft g k).re) := by
  simp [md]; ring

theorem cross_int (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    Integrable fun k => (ft f k).re * (ft g k).im + (ft f k).im * (ft g k).re := by
  have h := ((ft_int hf cf hg cg).norm)
  have hc : ∀ {u : E3 → ℝ} (_ : ContDiff ℝ ∞ u) (_ : HasCompactSupport u), Continuous (ft u) := fun {u} hu cu => by
    have : ⇑(𝓕 ((cxs cu).toSchwartzMap (cx hu)) : SchwartzMap E3 ℂ) = ft u := by rw [SchwartzMap.fourier_coe]; rfl
    rw [← this]; exact (𝓕 ((cxs cu).toSchwartzMap (cx hu)) : SchwartzMap E3 ℂ).continuous
  have c1 := hc hf cf
  have c2 := hc hg cg
  refine h.mono' (by
    exact (((Complex.continuous_re.comp c1).mul (Complex.continuous_im.comp c2)).add
      ((Complex.continuous_im.comp c1).mul (Complex.continuous_re.comp c2))).aestronglyMeasurable) (Filter.Eventually.of_forall fun k => ?_)
  have e : (ft f k).re * (ft g k).im + (ft f k).im * (ft g k).re = (ft f k * ft g k).im := by simp [Complex.mul_im]
  rw [e, norm_mul, norm_star, ← norm_mul]; exact Complex.abs_im_le_norm _

/-- the cross term is odd -/
theorem cross_zero : ∫ k, ((ft f k).re * (ft g k).im + (ft f k).im * (ft g k).re) = 0 := by
  have h := integral_neg_eq_self (fun k => (ft f k).re * (ft g k).im + (ft f k).im * (ft g k).re) (volume : Measure E3)
  have e : (fun k => (ft f (-k)).re * (ft g (-k)).im + (ft f (-k)).im * (ft g (-k)).re) =
      fun k => -((ft f k).re * (ft g k).im + (ft f k).im * (ft g k).re) := funext fun k => by
    rw [ft_neg, ft_neg]; simp; ring
  rw [e, integral_neg] at h
  linarith

theorem md_int (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    Integrable fun k => md f k * md g k := by
  simp only [md_mul]; exact (ft_int hf cf hg cg).re.add (cross_int hf cf hg cg)

/-- **Plancherel for the real amplitudes.** -/
theorem plancherel_real (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    ∫ k, md f k * md g k = ∫ x, f x * g x := by
  simp only [md_mul]
  have hre : Integrable fun k => (star (ft f k) * ft g k).re := (ft_int hf cf hg cg).re
  rw [integral_add hre (cross_int hf cf hg cg), cross_zero, add_zero]
  have := congrArg Complex.re (ft_planch hf cf hg cg)
  rw [Complex.ofReal_re] at this
  rw [← this]; exact integral_re (ft_int hf cf hg cg)

/-- the amplitude of a combination with constant coefficients -/
theorem ft_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {u : ι → E3 → ℝ} (hu : ∀ i, Continuous (u i)) (cu : ∀ i, HasCompactSupport (u i)) (k : E3) :
    ft (fun x => ∑ i ∈ s, c i * u i x) k = ∑ i ∈ s, (c i : ℂ) * ft (u i) k := by
  have hi : ∀ i, Integrable fun x => (u i x : ℂ) := fun i => (Complex.continuous_ofReal.comp (hu i)).integrable_of_hasCompactSupport (cxs (cu i))
  simp only [ft, Real.fourier_eq]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [Circle.smul_def, smul_eq_mul]; ring)
  · exact (Real.fourierIntegral_convergent_iff k).2 ((hi i).const_mul _)

/-- the transform of a derivative -/
theorem ft_deriv (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (i : Fin 3) (k : E3) :
    ft (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) k = (2 * Real.pi * Complex.I * (k i : ℂ)) * ft f k := by
  have hd : ∀ x, HasFDerivAt (fun x => (f x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f x)) x := fun x =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  have h1 : (fun x => ((fderiv ℝ f x (EuclideanSpace.single i 1) : ℝ) : ℂ)) = fun x => fderiv ℝ (fun x => (f x : ℂ)) x (EuclideanSpace.single i 1) :=
    funext fun x => by rw [(hd x).fderiv]; rfl
  unfold ft
  rw [h1, Symbol.fourier_dir_deriv _ ((cx hf).of_le (by exact_mod_cast le_top)) (cxs cf)]
  simp [EuclideanSpace.inner_single_left]
end scalar

/-! ### the TT plane -/

/-- the matrix of a spatial tensor -/
def m3 (w : T3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => w (i, j)

/-- **The TT plane `W(k)`**: symmetric, traceless, annihilated by `k`. -/
def TTp (k : E3) : Submodule ℝ T3 where
  carrier := {w | (m3 w)ᵀ = m3 w ∧ trace (m3 w) = 0 ∧ m3 w *ᵥ (k : Fin 3 → ℝ) = 0}
  add_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    have e : m3 (a + b) = m3 a + m3 b := rfl
    exact ⟨by rw [e, transpose_add, a1, b1], by rw [e, trace_add, a2, b2, add_zero], by rw [e, add_mulVec, a3, b3, add_zero]⟩
  zero_mem' := by
    have e : m3 (0 : T3) = 0 := rfl
    exact ⟨by rw [e, transpose_zero], by rw [e, trace_zero], by rw [e, zero_mulVec]⟩
  smul_mem' := by
    rintro c a ⟨a1, a2, a3⟩
    have e : m3 (c • a) = c • m3 a := rfl
    exact ⟨by rw [e, transpose_smul, a1], by rw [e, trace_smul, a2, smul_zero], by rw [e, smul_mulVec, a3, smul_zero]⟩

/-- a tensor from a matrix -/
noncomputable def t3 (M : Matrix (Fin 3) (Fin 3) ℝ) : T3 := WithLp.toLp 2 fun p => M p.1 p.2

theorem inner_t3 (M N : Matrix (Fin 3) (Fin 3) ℝ) : ⟪t3 M, t3 N⟫ = ∑ i, ∑ j, M i j * N i j := by
  simp only [t3, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- a rotation whose first column is the direction of `k` -/
theorem exists_frame (k : E3) (hk : k ≠ 0) : ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (K : ℝ), K ≠ 0 ∧ Rᵀ * R = 1 ∧ (k : Fin 3 → ℝ) = fun i => K * R i 0 := by
  set K := ‖k‖
  have hK : K ≠ 0 := norm_ne_zero_iff.2 hk
  have hK2 : K ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  obtain ⟨a, ha⟩ : ∃ a, a = k 0 / K := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = k 1 / K := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = k 2 / K := ⟨_, rfl⟩
  have h1 : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    rw [ha, hb, hc]; field_simp; rw [hK2]
  obtain ⟨p, q, r, h2, h3⟩ := FieldBlock.RetWitness.exists_perp a b c h1
  have hcr : (b * r - c * q) ^ 2 + (c * p - a * r) ^ 2 + (a * q - b * p) ^ 2 = 1 := by
    linear_combination (p ^ 2 + q ^ 2 + r ^ 2) * h1 + h2 - (a * p + b * q + c * r) * h3
  refine ⟨!![a, p, b * r - c * q; b, q, c * p - a * r; c, r, a * q - b * p], K, hK, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      (first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h3
        | linear_combination hcr
        | ring)
  · funext i; fin_cases i <;> simp [ha, hb, hc] <;> field_simp

/-- **The TT plane has dimension two**: an orthonormal basis of two elements, for `k ≠ 0`. -/
theorem exists_basis (k : E3) (hk : k ≠ 0) : Nonempty (OrthonormalBasis (Fin 2) ℝ (TTp k)) := by
  obtain ⟨R, K, hK, hR, hkR⟩ := exists_frame k hk
  have hR' : R * Rᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hR
  let s : ℝ := (√2)⁻¹
  have hs : s * s = 1 / 2 := by simp only [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  let N : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![!![0, 0, 0; 0, s, 0; 0, 0, -s], !![0, 0, 0; 0, 0, s; 0, s, 0]]
  have hin : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, ⟪t3 (R * A * Rᵀ), t3 (R * B * Rᵀ)⟫ = ∑ i, ∑ j, A i j * B i j := fun A B => by
    have tr : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ, ∑ i, ∑ j, X i j * Y i j = trace (X * Yᵀ) := fun X Y => by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [inner_t3, tr, tr]
    calc trace (R * A * Rᵀ * (R * B * Rᵀ)ᵀ) = trace (R * (A * (Rᵀ * R) * Bᵀ * Rᵀ)) := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = trace (A * Bᵀ * (Rᵀ * R)) := by
          rw [trace_mul_comm, hR, Matrix.mul_one, Matrix.mul_assoc, hR]
      _ = _ := by rw [hR, Matrix.mul_one]
  have hRk : Rᵀ *ᵥ (k : Fin 3 → ℝ) = fun i => if i = 0 then K else 0 := by
    funext i
    have := congrFun (congrFun hR i) 0
    rw [hkR]
    simp only [mulVec, dotProduct, transpose_apply]
    rw [Matrix.mul_apply] at this
    simp only [transpose_apply] at this
    calc ∑ j, R j i * (K * R j 0) = K * ∑ j, R j i * R j 0 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [this, Matrix.one_apply]; split_ifs <;> simp
  have hmem : ∀ r, t3 (R * N r * Rᵀ) ∈ TTp k := fun r => by
    have e : m3 (t3 (R * N r * Rᵀ)) = R * N r * Rᵀ := rfl
    refine ⟨?_, ?_, ?_⟩ <;> rw [e]
    · rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      congr 2; ext i j; fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [N]
    · rw [trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul]
      fin_cases r <;> simp [N, Matrix.trace, Fin.sum_univ_three]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, hRk]
      have : N r *ᵥ (fun i => if i = 0 then K else 0) = 0 := by
        funext i; fin_cases r <;> fin_cases i <;> simp [N, mulVec, dotProduct, Fin.sum_univ_three]
      rw [this, mulVec_zero]
  let v : Fin 2 → TTp k := fun r => ⟨t3 (R * N r * Rᵀ), hmem r⟩
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    show ⟪t3 (R * N i * Rᵀ), t3 (R * N j * Rᵀ)⟫ = _
    rw [hin]
    fin_cases i <;> fin_cases j <;> simp [N, Fin.sum_univ_three, hs]; all_goals norm_num
  refine ⟨OrthonormalBasis.mk hv ?_⟩
  rintro ⟨w, h1, h2, h3⟩ -
  -- the matrix of `w` in the frame
  set A := Rᵀ * m3 w * R with hA
  have hw : m3 w = R * A * Rᵀ := by
    calc m3 w = (R * Rᵀ) * m3 w * (R * Rᵀ) := by rw [hR']; simp
      _ = _ := by rw [hA]; simp only [Matrix.mul_assoc]
  have hAs : ∀ i j, A j i = A i j := fun i j => by
    have : Aᵀ = A := by rw [hA, transpose_mul, transpose_mul, h1, transpose_transpose, Matrix.mul_assoc]
    exact congrFun (congrFun this i) j
  have hA0 : ∀ i, A i 0 = 0 := fun i => by
    have : A *ᵥ (Rᵀ *ᵥ (k : Fin 3 → ℝ)) = 0 := by
      rw [mulVec_mulVec, hA]
      have : Rᵀ * m3 w * R * Rᵀ = Rᵀ * m3 w := by rw [Matrix.mul_assoc, hR', Matrix.mul_one]
      rw [this, ← mulVec_mulVec, h3, mulVec_zero]
    rw [hRk] at this
    have := congrFun this i
    simp [mulVec, dotProduct] at this
    exact this.resolve_right hK
  have hAt : A 1 1 + A 2 2 = 0 := by
    have : trace A = 0 := by rw [hA, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hR', Matrix.mul_one, h2]
    simp [Matrix.trace, Fin.sum_univ_three, hA0] at this; exact this
  have hAN : A = (2 * s * A 1 1) • N 0 + (2 * s * A 1 2) • N 1 := by
    have e : 2 * s * s = 1 := by rw [mul_assoc, hs]; norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, hA0, hAs 0 1, hAs 0 2, hAs 1 0, hAs 2 0]
    · linear_combination (-A 1 1) * e
    · linear_combination (-A 1 2) * e
    · rw [hAs 1 2]; linear_combination (-A 1 2) * e
    · linear_combination hAt + (A 1 1) * e
  have hfin : (⟨w, h1, h2, h3⟩ : TTp k) = (2 * s * A 1 1) • v 0 + (2 * s * A 1 2) • v 1 := by
    refine Subtype.ext ?_
    have : m3 w = R * ((2 * s * A 1 1) • N 0 + (2 * s * A 1 2) • N 1) * Rᵀ := by rw [← hAN]; exact hw
    ext p
    have := congrFun (congrFun this p.1) p.2
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at this
    exact this
  rw [hfin]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-! ### the reduced form -/

/-- **TT Cauchy data**: a smooth spatially compact field of symmetric traceless tensors with zero divergence. -/
structure IsTT (h : E3 → P3 → ℝ) : Prop where
  smooth : ∀ a, ContDiff ℝ ∞ fun x => h x a
  supp : ∀ a, HasCompactSupport fun x => h x a
  symm : ∀ x i j, h x (i, j) = h x (j, i)
  trace : ∀ x, ∑ i, h x (i, i) = 0
  div : ∀ x j, ∑ i, fderiv ℝ (fun x => h x (j, i)) x (EuclideanSpace.single i 1) = 0

/-- the vector of the real amplitudes at `k` -/
noncomputable def mdv (h : E3 → P3 → ℝ) (k : E3) : T3 := WithLp.toLp 2 fun a => md (fun x => h x a) k

/-- **The amplitudes of a TT field lie in `W(k)`.** -/
theorem md_mem {h : E3 → P3 → ℝ} (hh : IsTT h) (k : E3) : mdv h k ∈ TTp k := by
  have z : ft (fun _ => 0) k = 0 := by simp [ft, Real.fourier_eq]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    show md (fun x => h x (j, i)) k = md (fun x => h x (i, j)) k
    congr 1; funext x; exact hh.symm x j i
  · have h1 := ft_sum Finset.univ (fun _ : Fin 3 => (1 : ℝ)) (u := fun i x => h x (i, i)) (fun i => (hh.smooth _).continuous) (fun i => hh.supp _) k
    simp only [one_mul, hh.trace, z, Complex.ofReal_one] at h1
    show ∑ i, ((ft (fun x => h x (i, i)) k).re + (ft (fun x => h x (i, i)) k).im) = 0
    rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.im_sum, ← h1]; simp
  · funext j
    have hd : ∀ i, ContDiff ℝ ∞ fun x => fderiv ℝ (fun x => h x (j, i)) x (EuclideanSpace.single i 1) := fun i =>
      ((hh.smooth (j, i)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hc : ∀ i, HasCompactSupport fun x => fderiv ℝ (fun x => h x (j, i)) x (EuclideanSpace.single i 1) := fun i =>
      ((hh.supp (j, i)).fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
    have h1 := ft_sum Finset.univ (fun _ : Fin 3 => (1 : ℝ)) (u := fun i x => fderiv ℝ (fun x => h x (j, i)) x (EuclideanSpace.single i 1))
      (fun i => (hd i).continuous) hc k
    simp only [one_mul, hh.div, z, Complex.ofReal_one] at h1
    simp only [ft_deriv (hh.smooth _) (hh.supp _)] at h1
    have h2 : (2 * Real.pi * Complex.I) * ∑ i, (k i : ℂ) * ft (fun x => h x (j, i)) k = 0 := by
      rw [Finset.mul_sum, h1]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 := (mul_eq_zero.1 h2).resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    have hr := congrArg Complex.re h3
    have hi := congrArg Complex.im h3
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im] at hr hi
    show ∑ i, ((ft (fun x => h x (j, i)) k).re + (ft (fun x => h x (j, i)) k).im) * k i = 0
    rw [← add_zero (0 : ℝ)]
    nth_rewrite 1 [← hr]; rw [← hi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- an orthonormal basis of the TT plane at every covector; at `k = 0`, which has measure zero, no condition -/
abbrev Bases := ∀ k : {k : E3 // k ≠ 0}, OrthonormalBasis (Fin 2) ℝ (TTp k.1)

open Classical in
/-- **The real mode coordinates** of a field in the basis of `W(k)`. -/
noncomputable def coord (e : Bases) (h : E3 → P3 → ℝ) (r : Fin 2) (k : E3) : ℝ :=
  if hk : k ≠ 0 then ⟪((e ⟨k, hk⟩ r : TTp k) : T3), mdv h k⟫ else 0

theorem coord_sum (e : Bases) {f g : E3 → P3 → ℝ} (hf : IsTT f) (hg : IsTT g) {k : E3} (hk : k ≠ 0) :
    ∑ r, coord e f r k * coord e g r k = ∑ a, md (fun x => f x a) k * md (fun x => g x a) k := by
  have h1 := (e ⟨k, hk⟩).sum_inner_mul_inner ⟨mdv f k, md_mem hf k⟩ ⟨mdv g k, md_mem hg k⟩
  have h2 : ⟪(⟨mdv f k, md_mem hf k⟩ : TTp k), ⟨mdv g k, md_mem hg k⟩⟫ = ∑ a, md (fun x => f x a) k * md (fun x => g x a) k := by
    show ⟪mdv f k, mdv g k⟫ = _
    simp only [mdv, PiLp.inner_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  rw [← h2, ← h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [coord, dif_pos hk]
  congr 1
  exact real_inner_comm _ _

theorem coord_int (e : Bases) {f g : E3 → P3 → ℝ} (hf : IsTT f) (hg : IsTT g) :
    Integrable (fun k => ∑ r, coord e f r k * coord e g r k) ∧
      ∫ k, ∑ r, coord e f r k * coord e g r k = ∫ x, ∑ a, f x a * g x a := by
  have hae : (fun k => ∑ r, coord e f r k * coord e g r k) =ᵐ[volume] fun k => ∑ a, md (fun x => f x a) k * md (fun x => g x a) k := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E3))] with k hk
    exact coord_sum e hf hg hk
  have hi : ∀ a, Integrable fun k => md (fun x => f x a) k * md (fun x => g x a) k := fun a => md_int (hf.smooth a) (hf.supp a) (hg.smooth a) (hg.supp a)
  refine ⟨(integrable_finsetSum _ fun a _ => hi a).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ fun a _ => hi a, integral_finsetSum _ fun a _ => ?_]
  · exact Finset.sum_congr rfl fun a _ => plancherel_real (hf.smooth a) (hf.supp a) (hg.smooth a) (hg.supp a)
  · exact ((hf.smooth a).continuous.mul (hg.smooth a).continuous).integrable_of_hasCompactSupport (hf.supp a).mul_right

/-- **The two expressions of `Ω_red`** (l. 3820-3824):
`∫_Σ (π₁ · h₂ − π₂ · h₁) d³x = ∫ d³k Σ_r (p₁ q₂ − p₂ q₁)`. -/
theorem reduced_modes (e : Bases) {h₁ h₂ π₁ π₂ : E3 → P3 → ℝ} (H₁ : IsTT h₁) (H₂ : IsTT h₂) (P₁ : IsTT π₁) (P₂ : IsTT π₂) :
    ∫ x, ∑ a, (π₁ x a * h₂ x a - π₂ x a * h₁ x a) =
      ∫ k, ∑ r, (coord e π₁ r k * coord e h₂ r k - coord e π₂ r k * coord e h₁ r k) := by
  have i : ∀ {f g : E3 → P3 → ℝ}, IsTT f → IsTT g → Integrable fun x => ∑ a, f x a * g x a := fun hf hg =>
    integrable_finsetSum _ fun a _ => ((hf.smooth a).continuous.mul (hg.smooth a).continuous).integrable_of_hasCompactSupport (hf.supp a).mul_right
  simp only [Finset.sum_sub_distrib]
  rw [integral_sub (i P₁ H₂) (i P₂ H₁), integral_sub (coord_int e P₁ H₂).1 (coord_int e P₂ H₁).1, (coord_int e P₁ H₂).2, (coord_int e P₂ H₁).2]

/-! ### the realization -/
section realization
open QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Density Symplectic
local notation "N2" => Fintype.card (Idx 2 × Idx 2)

/-- the component of a spatial pair -/
noncomputable def cp (e : Idx 2 ≃ Fin 4) (a : P3) : Fin N2 := eP (e.symm a.1.succ, e.symm a.2.succ)

/-- **A TT field on the chart**: smooth, spatially compact on every bounded time interval, with `h_{0μ} = 0`, `tr h = 0` and `∂^i h_{ij} = 0`. -/
structure IsTTfield (σ : Idx 2 → ℝ) (e : Idx 2 ≃ Fin 4) (h : ST → Fin N2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  supp : ∀ τ : ℝ, ∃ K : Set E3, IsCompact K ∧ ∀ t x, |t| ≤ τ → x ∉ K → h (t, x) = 0
  val : ∀ p, IsTTval σ (e.symm 0) (h p)
  div : ∀ p j, ∑ i : Fin 3, d1 h i.succ p (cp e (j, i)) = 0

/-- the configuration on the slice `t` -/
noncomputable def slice (e : Idx 2 ≃ Fin 4) (h : ST → Fin N2 → ℝ) (t : ℝ) : E3 → P3 → ℝ := fun x a => h (t, x) (cp e a)

/-- the momentum `π = κ ∂_t h` on the slice `t` -/
noncomputable def mom (e : Idx 2 ≃ Fin 4) (κ : ℝ) (h : ST → Fin N2 → ℝ) (t : ℝ) : E3 → P3 → ℝ :=
  fun x a => κ * d1 h 0 (t, x) (cp e a)

variable {σ : Idx 2 → ℝ} {e : Idx 2 ≃ Fin 4} {h : ST → Fin N2 → ℝ}

theorem d1_comp (hh : ContDiff ℝ ∞ h) (ν : Fin 4) (p : ST) (a : Fin N2) : d1 h ν p a = fderiv ℝ (fun q => h q a) p (dirv ν) := by
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N2 => ℝ) a).hasFDerivAt.comp p (hh.differentiable (by simp) p).hasFDerivAt).fderiv
  exact (congrArg (fun L => L (dirv ν)) this).symm

theorem d1_smooth (hh : ContDiff ℝ ∞ h) (ν : Fin 4) : ContDiff ℝ ∞ (d1 h ν) :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem space_deriv {g : ST → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) (x : E3) (i : Fin 3) :
    fderiv ℝ (fun x => g (t, x)) x (EuclideanSpace.single i 1) = fderiv ℝ g (t, x) (dirv i.succ) := by
  have := ((hg.differentiable (by simp) (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) this

theorem spatial_sum {x y : Fin N2 → ℝ} (hy : IsTTval σ (e.symm 0) y) : ∑ a, x a * y a = ∑ a : P3, x (cp e a) * y (cp e a) := by
  have h0 : ∀ j, y (eP (e.symm 0, j)) = 0 := fun j => by rw [hy.symm, hy.zero]
  rw [← Equiv.sum_comp eP, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero (fun j _ => by rw [h0, mul_zero]), zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ, hy.zero, mul_zero, zero_add]
  rfl

theorem trace_space {s : ℝ} (hs : ∀ i, i ≠ e.symm 0 → σ i = s) (hs2 : s ^ 2 = 1) {x : Fin N2 → ℝ} (hx : IsTTval σ (e.symm 0) x) :
    ∑ i : Fin 3, x (cp e (i, i)) = 0 := by
  have h1 := hx.trace
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ, hx.zero, mul_zero, zero_add] at h1
  have h2 : ∑ i : Fin 3, σ (e.symm i.succ) * x (eP (e.symm i.succ, e.symm i.succ)) = s * ∑ i : Fin 3, x (cp e (i, i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hs _ fun h' => Fin.succ_ne_zero i (e.symm.injective h')]; rfl
  rw [h2] at h1
  exact (mul_eq_zero.1 h1).resolve_left (fun h' => by rw [h'] at hs2; norm_num at hs2)

/-- the values of `∂_t h` are again of the TT sector -/
theorem dt_val (H : IsTTfield σ e h) (p : ST) : IsTTval σ (e.symm 0) (d1 h 0 p) := by
  have hd := fun a => d1_comp H.smooth 0 p a
  have ca : ∀ a, DifferentiableAt ℝ (fun q => h q a) p := fun a => (contDiff_pi.1 H.smooth a).differentiable (by simp) p
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · rw [hd, hd]; congr 2; funext q; exact (H.val q).symm i j
  · rw [hd]; have : (fun q => h q (eP (i, e.symm 0))) = fun _ => 0 := funext fun q => (H.val q).zero i
    rw [this]; simp
  · have h1 : (fun q => ∑ i, σ i * h q (eP (i, i))) = fun _ => 0 := funext fun q => (H.val q).trace
    have h2 : HasFDerivAt (fun q => ∑ i, σ i * h q (eP (i, i))) (∑ i, σ i • fderiv ℝ (fun q => h q (eP (i, i))) p) p :=
      HasFDerivAt.fun_sum fun i _ => (ca _).hasFDerivAt.const_mul _
    have h3 := h2.fderiv
    rw [h1, fderiv_const_apply] at h3
    have h4 := congrArg (fun L : ST →L[ℝ] ℝ => L (dirv 0)) h3
    simp only [_root_.sum_apply, ContinuousLinearMap.smul_apply, _root_.zero_apply, smul_eq_mul] at h4
    rw [h4]; exact Finset.sum_congr rfl fun i _ => by rw [hd]

theorem slice_smooth {g : ST → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) : ContDiff ℝ ∞ fun x : E3 => g (t, x) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

/-- the configuration on a slice is TT Cauchy data -/
theorem slice_TT {s : ℝ} (hs : ∀ i, i ≠ e.symm 0 → σ i = s) (hs2 : s ^ 2 = 1) (H : IsTTfield σ e h) (t : ℝ) : IsTT (slice e h t) := by
  obtain ⟨K, hK, hz⟩ := H.supp |t|
  have hc := fun a => contDiff_pi.1 H.smooth a
  refine ⟨fun a => slice_smooth (hc _) t, fun a => HasCompactSupport.intro hK fun x hx => ?_, fun x i j => (H.val _).symm _ _,
    fun x => trace_space hs hs2 (H.val _), fun x j => ?_⟩
  · simp [slice, hz t x le_rfl hx]
  · rw [← H.div (t, x) j]
    exact Finset.sum_congr rfl fun i _ => by rw [d1_comp H.smooth]; exact space_deriv (hc _) t x i

/-- the momentum on a slice is TT Cauchy data -/
theorem mom_TT {s : ℝ} (hs : ∀ i, i ≠ e.symm 0 → σ i = s) (hs2 : s ^ 2 = 1) (H : IsTTfield σ e h) (κ t : ℝ) : IsTT (mom e κ h t) := by
  obtain ⟨K, hK, hz⟩ := H.supp (|t| + 1)
  have hc := fun a => contDiff_pi.1 (d1_smooth H.smooth 0) a
  refine ⟨fun a => contDiff_const.mul (slice_smooth (hc _) t), fun a => HasCompactSupport.intro hK fun x hx => ?_,
    fun x i j => by simp only [mom, cp]; rw [(dt_val H _).symm], fun x => ?_, fun x j => ?_⟩
  · have h1 : (fun τ : ℝ => h (τ, x) (cp e a)) =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds t one_pos] with τ hτ
      have h0 := abs_sub_abs_le_abs_sub τ t
      rw [Metric.mem_ball, Real.dist_eq] at hτ
      rw [hz τ x (by linarith) hx]; rfl
    have h2 := (((contDiff_pi.1 H.smooth (cp e a)).differentiable (by simp) (t, x)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).fderiv
    have h3 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h2
    have h4 : fderiv ℝ ((fun q => h q (cp e a)) ∘ fun τ : ℝ => (τ, x)) t = 0 := by
      have h1' : ((fun q => h q (cp e a)) ∘ fun τ : ℝ => (τ, x)) =ᶠ[nhds t] fun _ => 0 := h1
      rw [h1'.fderiv_eq]; simp
    rw [h4] at h3
    show κ * d1 h 0 (t, x) (cp e a) = 0
    rw [d1_comp H.smooth]
    rw [show fderiv ℝ (fun q => h q (cp e a)) (t, x) (dirv 0) = 0 from h3.symm, mul_zero]
  · simp only [mom]; rw [← Finset.mul_sum, trace_space hs hs2 (dt_val H _), mul_zero]
  · -- `∂_i ∂_t h = ∂_t ∂_i h`
    have h1 : ∀ i : Fin 3, fderiv ℝ (fun x => mom e κ h t x (j, i)) x (EuclideanSpace.single i 1) =
        κ * fderiv ℝ (fun q => d1 h i.succ q (cp e (j, i))) (t, x) (dirv 0) := fun i => by
      have hg := contDiff_pi.1 H.smooth (cp e (j, i))
      have e1 : fderiv ℝ (fun x => mom e κ h t x (j, i)) x (EuclideanSpace.single i 1) =
          κ * fderiv ℝ (fun x => d1 h 0 (t, x) (cp e (j, i))) x (EuclideanSpace.single i 1) := by
        show fderiv ℝ (fun x => κ * d1 h 0 (t, x) (cp e (j, i))) x _ = _
        rw [fderiv_const_mul ((slice_smooth (hc _) t).differentiable (by simp) x)]; rfl
      rw [e1, space_deriv (hc _) t x i]
      congr 1
      have f1 : ∀ ν, (fun q => d1 h ν q (cp e (j, i))) = fun q => fderiv ℝ (fun q => h q (cp e (j, i))) q (dirv ν) :=
        fun ν => funext fun q => d1_comp H.smooth ν q _
      rw [f1, f1]
      have hd : DifferentiableAt ℝ (fderiv ℝ fun q => h q (cp e (j, i))) (t, x) :=
        (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
      have f2 : ∀ ν μ, fderiv ℝ (fun q => fderiv ℝ (fun q => h q (cp e (j, i))) q (dirv ν)) (t, x) (dirv μ) =
          fderiv ℝ (fderiv ℝ fun q => h q (cp e (j, i))) (t, x) (dirv μ) (dirv ν) := fun ν μ => by
        rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
      rw [f2, f2]
      exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
    simp only [h1]
    rw [← Finset.mul_sum]
    have h2 : HasFDerivAt (fun q => ∑ i : Fin 3, d1 h i.succ q (cp e (j, i)))
        (∑ i : Fin 3, fderiv ℝ (fun q => d1 h i.succ q (cp e (j, i))) (t, x)) (t, x) :=
      HasFDerivAt.fun_sum fun i _ => ((contDiff_pi.1 (d1_smooth H.smooth i.succ) _).differentiable (by simp) _).hasFDerivAt
    have h3 := h2.fderiv
    rw [show (fun q => ∑ i : Fin 3, d1 h i.succ q (cp e (j, i))) = fun _ => 0 from funext fun q => H.div q j, fderiv_const_apply] at h3
    have h4 := congrArg (fun L : ST →L[ℝ] ℝ => L (dirv 0)) h3
    simp only [_root_.sum_apply, _root_.zero_apply] at h4
    rw [← h4, mul_zero]

/-- **`Ω_red` of the realization on modes** (Proposition l. 3796, both expressions): for transverse traceless fields the symplectic form
of the realization on every slice is `∫ d³k Σ_r (p_r[h₁] q_r[h₂] − p_r[h₂] q_r[h₁])`, with `q_r` the real mode coordinates of `h^TT` in an
orthonormal basis of `W(k)` and `p_r` those of `π = κ ∂_t h^TT`. The chart is adapted to the history direction, as in
`reduced_symplectic`. -/
theorem realization_modes {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel} (R : PrimitiveRealization hODE M 2)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) {σ : Idx 2 → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hG : R.G = diagonal σ) (e : Idx 2 ≃ Fin 4) {s : ℝ} (hs : ∀ i, i ≠ e.symm 0 → σ i = s)
    (hs2 : s ^ 2 = 1) (b : Bases) :
    ∃ C : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ, Density.densitySym C = R.K ∧ ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ h₁ h₂ : ST → Fin N2 → ℝ, IsTTfield σ e h₁ → IsTTfield σ e h₂ → ∀ t,
        ∫ x, curr (fun μ ν => C (e.symm μ) (e.symm ν)) h₁ h₂ 0 (t, x) =
          ∫ k, ∑ r, (coord b (mom e κ h₁ t) r k * coord b (slice e h₂ t) r k -
            coord b (mom e κ h₂ t) r k * coord b (slice e h₁ t) r k) := by
  obtain ⟨C, hC, -, κ, hκ, hcur⟩ := R.reduced_symplectic hFFT hU hσ hG e hs hs2
  refine ⟨C, hC, κ, hκ, fun h₁ h₂ H₁ H₂ t => ?_⟩
  rw [← reduced_modes b (slice_TT hs hs2 H₁ t) (slice_TT hs hs2 H₂ t) (mom_TT hs hs2 H₁ κ t) (mom_TT hs hs2 H₂ κ t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [hcur h₁ h₂ (H₁.smooth.differentiable (by simp)) (H₂.smooth.differentiable (by simp)) H₁.val H₂.val, Finset.sum_sub_distrib,
    spatial_sum (H₂.val _), spatial_sum (H₁.val _), Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum]
  simp only [mom, slice, mul_assoc]

end realization

end QEG.PaperI.Modes
