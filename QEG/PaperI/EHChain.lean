module

public import QEG.PaperI.EHPole
public import QEG.PaperI.ChainWitness

/-!
# Paper I: the complete chain can be fulfilled

`chain_nonempty`: with the cited theorems, there is a carrier and a complete `ChainData` on it: the response is the first
variation of the Einstein–Hilbert action at first order in derivatives, the section is `diag(1, −1, −1, −1)`, its Hessian has the
symbol `densitySym`, whose transverse traceless block is a nonzero multiple of `a² − b²`, and the return is that of
`PlaneWitness`. The conditions of `paperI_chain` are therefore jointly satisfiable, with a nonzero response.
-/

@[expose] public section

namespace QEG.PaperI.EH

open Matrix QEG.TT QEG.PaperI.Symbol Hann QEG.FPGeneral Witness Density Set FieldBlock.RetWitness Block MeasureTheory QEG.Connection

local notation "W" n => EuclideanSpace ℝ (Idx n)

variable {n : ℕ}

/-- the reading of first derivatives in the chart `x ↦ Bx + d` -/
noncomputable def tau (B : Matrix (Idx n) (Idx n) ℝ) (p : Idx n → Comp n) : Idx n → Comp n :=
  fun μ => ptL (Pt B) (∑ ν, B ν μ • p ν)

theorem tau_add (B : Matrix (Idx n) (Idx n) ℝ) (p q : Idx n → Comp n) : tau B (p + q) = tau B p + tau B q := by
  funext μ; simp only [tau, Pi.add_apply, smul_add, Finset.sum_add_distrib, map_add]
theorem tau_smul (B : Matrix (Idx n) (Idx n) ℝ) (c : ℝ) (p : Idx n → Comp n) : tau B (c • p) = c • tau B p := by
  funext μ; simp only [tau, Pi.smul_apply, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem dfield_affine (B Bi : Matrix (Idx n) (Idx n) ℝ) (d : W n) (hB : Bi * B = 1) {h : Fld n} (hh : Differentiable ℝ h) (x : W n) :
    (fun μ => dfield (pullT (fun x : W n => lin B x + d) h) μ x) = tau B fun μ => dfield h μ (lin B x + d) := by
  funext μ
  have hJ : ∀ y : W n, jacW (fun x : W n => lin B x + d) y = B := fun y => by rw [jacW_add_const, jacW_lin]
  rw [dfield_pull (isDiffeo_affine B Bi hB d).1 hh, hJ]
  have : (fun x => ptL (Pt (jacW (fun x : W n => lin B x + d) x))) = fun _ : W n => ptL (Pt B) := funext fun y => by rw [hJ]
  rw [this]; simp [tau]

/-- the change of variables of an affine chart -/
theorem integral_affine (B Bi : Matrix (Idx n) (Idx n) ℝ) (d : W n) (hB : Bi * B = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ f : (W n) → ℝ, ∫ x, f (lin B x + d) = κ * ∫ x, f x := by
  obtain ⟨h1, h2, h3, h4⟩ := isDiffeo_affine B Bi hB d
  let L : (W n) →L[ℝ] (W n) := (lin B).toContinuousLinearMap
  have hL : ∀ x, HasFDerivAt (fun x : W n => lin B x + d) L x := fun x => L.hasFDerivAt.add_const d
  have hdet : L.det ≠ 0 := by
    have e : (lin Bi) ∘ₗ (lin B) = LinearMap.id := LinearMap.ext fun x => by
      show lin Bi (lin B x) = x; rw [lin_comp, hB, lin_one]
    have := congrArg LinearMap.det e
    rw [LinearMap.det_comp, LinearMap.det_id] at this
    exact fun h0 => one_ne_zero (this.symm.trans (by
      have : LinearMap.det (lin B) = 0 := h0
      rw [this, mul_zero]))
  refine ⟨|L.det|⁻¹, inv_pos.2 (abs_pos.2 hdet), fun f => ?_⟩
  have himg : (fun x : W n => lin B x + d) '' univ = univ := by rw [image_univ]; exact range_eq_univ.2 fun y => ⟨_, h3 y⟩
  have := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (W n)) MeasurableSet.univ
    (fun x _ => (hL x).hasFDerivWithinAt) (fun a _ b _ hab => (h4 a).symm.trans ((congrArg (fun y => lin Bi (y - d)) hab).trans (h4 b))) f
  rw [himg, Measure.restrict_univ] at this
  rw [this]
  simp only [smul_eq_mul]
  rw [integral_const_mul, inv_mul_cancel_left₀ (abs_ne_zero.2 hdet)]

/-- the unit derivative `∂_μ h_i = 1` -/
noncomputable def E1 (μ : Idx n) (i : Fin (Fintype.card (Idx n × Idx n))) : Idx n → Comp n := Pi.single μ (Pi.single i 1)

theorem expand {p : Idx n → Comp n} (hp : ∀ μ i, (p μ i).im = 0) : p = ∑ μ, ∑ i, (p μ i).re • E1 μ i := by
  funext ν j
  simp only [Finset.sum_apply, Pi.smul_apply, E1]
  rw [Finset.sum_eq_single ν, Finset.sum_eq_single j]
  · refine Complex.ext ?_ ?_ <;> simp [hp]
  · intro i _ hi; simp [Pi.single_apply, Ne.symm hi]
  · simp
  · intro μ _ hμ; simp [Pi.single_apply, Ne.symm hμ]
  · simp

theorem sum4_real {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : ∀ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ b, F a b c d := fun a => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- the coefficients of the Hessian density -/
noncomputable def cdE (κ : ℝ) (v : Comp n) (B : Matrix (Idx n) (Idx n) ℝ) (μ ν : Idx n) (i j : Fin (Fintype.card (Idx n × Idx n))) : ℝ :=
  κ * bet v (tau B (E1 μ i)) (tau B (E1 ν j))

theorem bet_sum (v : Comp n) (B : Matrix (Idx n) (Idx n) ℝ) {p q : Idx n → Comp n} (hp : ∀ μ i, (p μ i).im = 0) (hq : ∀ μ i, (q μ i).im = 0) :
    bet v (tau B p) (tau B q) = ∑ μ, ∑ ν, ∑ i, ∑ j, bet v (tau B (E1 μ i)) (tau B (E1 ν j)) * ((p μ i).re * (q ν j).re) := by
  let T : (Idx n → Comp n) →ₗ[ℝ] Jet n :=
    { toFun := fun p => (0, tau B p)
      map_add' := fun a b => by rw [tau_add]; ext <;> simp
      map_smul' := fun c a => by rw [tau_smul]; ext <;> simp }
  let H := fderiv ℝ (fderiv ℝ (Fj (n := n))) ((v, 0) : Jet n)
  show H (T p) (T q) = ∑ μ, ∑ ν, ∑ i, ∑ j, H (T (E1 μ i)) (T (E1 ν j)) * _
  conv_lhs => rw [expand hp, expand hq]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [sum4_real]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural) (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow)

/-- the flat realization of the example -/
noncomputable abbrev Fl := (flatS hCN).toUnmarked.toFlatRealization hI hCN hGF hCF

/-- **The Hessian in the flat chart is a density.** -/
theorem exists_density : ∃ (B Bi : Matrix (Idx 2) (Idx 2) ℝ) (κ : ℝ), Bi * B = 1 ∧ 0 < κ ∧ (Fl hI hCN hGF hCF).G = Biᵀ * G₁ * Bi ∧
    ∀ h ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2)), ∀ g ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2)),
      (∀ x i, (h x i).im = 0) → (∀ x i, (g x i).im = 0) →
      (Fl hI hCN hGF hCF).D h g = realDens (cdE κ (vecF (fun _ : W 2 => G₁) 0) B) h g := by
  let C : GlobalFlatChart (fun _ : W 2 => G₁) := (flatS hCN).toUnmarked.globalFlatChart hI hCN hGF
  obtain ⟨A, Ai, c, hA, hψ, hφ⟩ := chart_affine G₁_symm G₁_det C
  have hA' : A * Ai = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hA
  have hφ' : C.φ = fun x => lin Ai x + -lin Ai c := by rw [hφ]; funext x; rw [map_sub, sub_eq_add_neg]
  obtain ⟨κ, hκ, hint⟩ := integral_affine Ai A (-lin Ai c) hA'
  refine ⟨Ai, A, κ, hA', hκ, ?_, fun h hh g hg hr hs => ?_⟩
  · show C.G₀ = _
    have h1 := C.flat
    rw [pullT_vecF, constField_eq_vecF] at h1
    have h2 := congrFun (vecF_inj h1) 0
    rw [← h2, hψ, jacW_add_const, jacW_lin]
  · have m : ∀ {k : Fld 2}, k ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2)) → pullT C.φ k ∈ ChartField 2 := fun hk =>
      test_mem (test_pullT C.diffeo hk)
    have dk : ∀ {k : Fld 2}, k ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2)) → Differentiable ℝ k := fun hk => hk.1.differentiable (by simp)
    show fderiv ℝ (fderiv ℝ (act (n := 2))) cG (embC 2 (pullT C.φ h)) (embC 2 (pullT C.φ g)) = _
    rw [embC_mem (m hh), embC_mem (m hg), act_hess cG_reg (vecF (fun _ : W 2 => G₁) 0) rfl]
    simp only [Cf.fld_mk]
    have e : ∀ x, bet (vecF (fun _ : W 2 => G₁) 0) (fun μ => dfield (pullT C.φ h) μ x) (fun μ => dfield (pullT C.φ g) μ x) =
        (fun y => bet (vecF (fun _ : W 2 => G₁) 0) (tau Ai fun μ => dfield h μ y) (tau Ai fun μ => dfield g μ y)) (lin Ai x + -lin Ai c) := fun x => by
      rw [hφ', dfield_affine Ai A _ hA' (dk hh), dfield_affine Ai A _ hA' (dk hg)]
    simp only [e]
    refine (hint fun y => bet (vecF (fun _ : W 2 => G₁) 0) (tau Ai fun μ => dfield h μ y) (tau Ai fun μ => dfield g μ y)).trans ?_
    rw [realDens, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have im : ∀ {k : Fld 2} (_ : k ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2))), (∀ x i, (k x i).im = 0) → ∀ μ i, (dfield k μ x i).im = 0 :=
      fun {k} hk hr μ i => by
        have h1 : HasFDerivAt (fun y => (k y i).im) (Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp (fderiv ℝ k x))) x :=
          Complex.imCLM.hasFDerivAt.comp x ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).hasFDerivAt.comp x (dk hk x).hasFDerivAt)
        have h2 := h1.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hr y i))
        exact congrArg (fun L : (W 2) →L[ℝ] ℝ => L (EuclideanSpace.single μ 1)) h2
    show κ * bet _ (tau Ai fun μ => dfield h μ x) (tau Ai fun μ => dfield g μ x) = _
    rw [bet_sum _ _ (im hh hr) (im hg hs)]
    simp only [dens, Complex.re_sum, Finset.mul_sum, cdE]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, im hh hr, im hg hs]
    ring

/-- a density form has its symbol, with the regularity asked of it -/
noncomputable def analyticOf {M : CarrierModel} (R : FlatRealization M n) (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ)
    (hdens : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)), ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      (∀ x i, (h x i).im = 0) → (∀ x i, (g x i).im = 0) → R.D h g = realDens cd h g) : AnalyticData R where
  K := densitySym cd
  K_symbol_of_trans := fun _ => by
    have rr : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ, ∀ x i, (Rf f x i).im = 0 := fun f x i => by simp [Rf]
    have ri : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ, ∀ x i, (If f x i).im = 0 := fun f x i => by simp [If]
    refine ⟨fun h hh g hg => ?_, densitySym_tame cd⟩
    have e : cplx R.D h g = cplx (realDens cd) h g := by
      unfold cplx
      rw [hdens _ (Rf_test hh) _ (Rf_test hg) (rr h) (rr g), hdens _ (If_test hh) _ (If_test hg) (ri h) (ri g),
        hdens _ (Rf_test hh) _ (If_test hg) (rr h) (ri g), hdens _ (If_test hh) _ (Rf_test hg) (ri h) (rr g)]
    rw [e, cplx_realDens cd hh hg]
    exact density_hasSymbol cd h hh g hg
  K_cont := densitySym_continuous cd
  K_order := fun p q => by
    refine order_determined_of_poly 2 (fun t ht k => ?_) ?_
    · change ((4 * Real.pi ^ 2 * ∑ μ, ∑ ν, cd μ ν p q * (t • k) μ * (t • k) ν : ℝ) : ℂ) =
        t ^ ((2 : ℕ) : ℝ) • ((4 * Real.pi ^ 2 * ∑ μ, ∑ ν, cd μ ν p q * k μ * k ν : ℝ) : ℂ)
      rw [Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      simp only [PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat, Real.rpow_two, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    · have h1 : ∀ μ : Idx n, ContDiff ℝ 2 (fun k : W n => k μ) := fun μ =>
        (EuclideanSpace.proj μ : (W n) →L[ℝ] ℝ).contDiff
      refine (Complex.ofRealCLM.contDiff.comp (f := fun k : W n => 4 * Real.pi ^ 2 * ∑ μ, ∑ ν, cd μ ν p q * k μ * k ν) ?_).contDiffAt
      refine contDiff_const.mul (ContDiff.sum fun μ _ => ContDiff.sum fun ν _ => ?_)
      exact (contDiff_const.mul (h1 μ)).mul (h1 ν)

/-- the quadratic symbol of the Hessian density -/
theorem symbolQ_cdE (κ : ℝ) {v : Comp n} (hv : ((v, 0) : Jet n) ∈ Uj n) (B : Matrix (Idx n) (Idx n) ℝ) (k : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ)
    (hH : Hᵀ = H) : symbolQ (c6 (cdE κ v B)) k H =
      8 * Real.pi ^ 2 * κ * Ld (mat v) fun μ => (Bᵀ *ᵥ k) μ • (Bᵀ * H * B) := by
  let p : Idx n → Comp n := fun μ => k μ • vecF (fun _ : W n => H) 0
  have hp : ∀ μ i, (p μ i).im = 0 := fun μ i => by simp [p, vecF]
  have h1 := bet_sum v B hp hp
  rw [bet_diag hv] at h1
  have h2 : Fj ((v, tau B p) : Jet n) = Ld (mat v) fun μ => (Bᵀ *ᵥ k) μ • (Bᵀ * H * B) := by
    simp only [Fj]
    congr 1; funext μ
    have e1 : ∑ ν, B ν μ • p ν = (Bᵀ *ᵥ k) μ • vecF (fun _ : W n => H) 0 := by
      simp only [p, smul_smul, ← Finset.sum_smul]; rfl
    show mat (ptL (Pt B) (∑ ν, B ν μ • p ν)) = _
    rw [e1, map_smul, mat_smul]
    congr 1
    show mat (Pt B *ᵥ _) = _
    rw [mat_pull, mat_vecF (fun _ => H) 0 hH]
  rw [← h2, show 8 * Real.pi ^ 2 * κ * Fj ((v, tau B p) : Jet n) = 4 * Real.pi ^ 2 * κ * (2 * Fj (v, tau B p)) by ring, h1, symbolQ_c6]
  simp only [Kd, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_real]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Fintype.sum_equiv eP _ _ fun i =>
    Fintype.sum_equiv eP _ _ fun j => ?_
  simp [p, vecF, cdE]; ring

/-- **The block symbol of the example**: a nonzero multiple of `a² − b²`. -/
theorem block_value (κ : ℝ) (B Bi : Matrix (Idx 2) (Idx 2) ℝ) (hB : Bi * B = 1) (a b : ℝ) :
    blockSym (frameK Bi (densitySym (cdE κ (vecF (fun _ : W 2 => G₁) 0) B))) 0 1 a b =
      ((-(4 * Real.pi ^ 2 * κ) * (sg 1 (.inl 0) * a ^ 2 + sg 1 (.inl 1) * b ^ 2) : ℝ) : ℂ) := by
  have hBB : B * Bi = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hB
  have hE : epᵀ = ep := by ext i j; rw [Matrix.transpose_apply, ep_apply, ep_apply]; by_cases h : i = j <;> simp [h, Ne.symm, eq_comm]
  have hHs : (Biᵀ * ep * Bi)ᵀ = Biᵀ * ep * Bi := by rw [transpose_mul, transpose_mul, hE, transpose_transpose, Matrix.mul_assoc]
  have hv : Pt Bi *ᵥ epsv 0 1 = fun p => (((Biᵀ * ep * Bi) (eP.symm p).1 (eP.symm p).2 : ℝ) : ℂ) := Hann.Pt_vec Bi (epsM 0 1)
  have hU : ((vecF (fun _ : W 2 => G₁) 0, 0) : Jet 2) ∈ Uj 2 := by
    show (mat _).det ≠ 0; rw [mat_vecF (fun _ => G₁) 0 G₁_symm]; exact G₁_det
  unfold blockSym frameK
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← pair_mulVec, hv, ← Kc_Kd, PrimitiveRealization.pair_vec, ← symbolQ_c6, symbolQ_cdE κ hU B _ _ hHs,
    mat_vecF (fun _ => G₁) 0 G₁_symm]
  have e1 : Bᵀ * (Biᵀ * ep * Bi) * B = ep := by
    calc _ = (Bi * B)ᵀ * ep * (Bi * B) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = ep := by rw [hB]; simp
  have e2 : (Bᵀ *ᵥ fun i => (lin Biᵀ (ky a b : EuclideanSpace ℝ (Idx 2))) i) = kv a b := by
    rw [show (fun i => (lin Biᵀ (ky a b : EuclideanSpace ℝ (Idx 2))) i) = Biᵀ *ᵥ kv a b from lin_toLp Biᵀ (kv a b), mulVec_mulVec,
      ← transpose_mul, hB, transpose_one, one_mulVec]
  rw [e1, e2, Ld_ep]
  congr 1; simp [sg]; ring

/-- The chain of the example, on the section `flatS`. -/
theorem chain_exists (hODE : Cited.ConstantCoefficientDimension) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) :
    ∃ C : ChainData hODE hI hCN hGF hCF (carrier hCN), C.S = flatS hCN := by
  obtain ⟨B, Bi, κ, hB, hκ, hG, hD⟩ := exists_density hI hCN hGF hCF
  have hBB : B * Bi = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hB
  let an : AnalyticData (Fl hI hCN hGF hCF) := analyticOf _ (cdE κ (vecF (fun _ : W 2 => G₁) 0) B) hD
  have hfr : Bᵀ * (Fl hI hCN hGF hCF).G * B = diagonal (sg 1) := by
    rw [hG]
    calc _ = (Bi * B)ᵀ * G₁ * (Bi * B) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB]; simp [G₁]
  have hsg : ∀ μ, sg 1 μ = 1 ∨ sg 1 μ = -1 := fun μ => by simp only [sg]; split_ifs <;> simp
  have hc : -(4 * Real.pi ^ 2 * κ) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hval := block_value κ B Bi hB
  let pole : PoleData hODE an :=
    { F := B
      Finv := Bi
      F_inv := hB
      σ := sg 1
      σ_sign := hsg
      frame := hfr
      A := 0
      B := 1
      hAB := by decide
      σ_AB := rfl
      block_ne := ⟨1, 0, by
        refine (hval 1 0).trans_ne ?_
        rw [Complex.ofReal_ne_zero]
        simpa [sg] using hκ.ne'⟩
      block_count := fun Φ hΦ => by
        refine (linear_primitive hODE (-(4 * Real.pi ^ 2 * κ)) hc Φ (Polynomial.funext fun z => ?_)).2.2.le
        have h1 := (hΦ ((z + 1) / 2) ((z - 1) / 2)).symm.trans (hval _ _)
        have h2 : sg 1 (.inl 0) * ((z + 1) / 2) ^ 2 + sg 1 (.inl 1) * ((z - 1) / 2) ^ 2 = z := by simp [sg]; ring
        rw [h2] at h1
        rw [Complex.ofReal_injective h1]; simp }
  have : Unique (carrier hCN).Bearer := inferInstanceAs (Unique Unit)
  obtain ⟨C, hC, -⟩ := chain_of_pole hFFT hU (flatS hCN)
    (fun _ => ⟨(WithLp.linearEquiv 2 ℝ (Idx 2 → ℝ)).symm, fun _ => rfl⟩) an pole B Bi hB 1 (Or.inl rfl) hfr
  exact ⟨C, hC⟩

/-- **The complete chain of Paper I can be fulfilled, with a nonzero response** (with the cited theorems). -/
theorem chain_nonempty (hODE : Cited.ConstantCoefficientDimension) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) :
    Nonempty (ChainData hODE hI hCN hGF hCF (carrier hCN)) :=
  let ⟨C, _⟩ := chain_exists hI hCN hGF hCF hODE hFFT hU
  ⟨C⟩

end QEG.PaperI.EH
