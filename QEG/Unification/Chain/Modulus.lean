module

public import QEG.Unification.Chain.SymbolLine
public import QEG.Unification.Chain.FieldEquations

/-!
# The coefficient of the curvature and the modulus of the response of the carrier

**Starting points**: `Selected` (the conclusion of `einstein_maxwell`), the field `metric` of `JointCarrier`, and `tensor_pole_master` of Paper I: the symbol of the response of
the carrier is `u` times the Fierz–Pauli form, `u ≠ 0`.

* `Ld_tt`: on a transverse traceless polarization the density of `√|G| R` is `−¼ √|G| q_G(k) tr(G⁻¹HG⁻¹H)`;
* `modulus`: `u = 2π² √|G| c`: the coefficient of the curvature in the joint density and the modulus of Paper I are one number up to a positive factor.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.PaperI.Block QEG.PaperI.Density QEG.PaperI.EH QEG.PaperI.Witness QEG.PaperII Filter Topology

section tt
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The density on a transverse traceless polarization.** -/
theorem Ld_tt {g : Matrix ι ι ℝ} (hg : gᵀ = g) (k : ι → ℝ) {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (hT : H *ᵥ (g⁻¹ *ᵥ k) = 0) (htr : trace (g⁻¹ * H) = 0) :
    Ld g (fun μ => k μ • H) = -(1 / 4) * Real.sqrt |g.det| * (k2 g⁻¹ k * trace (g⁻¹ * H * g⁻¹ * H)) := by
  obtain ⟨M, hM⟩ : ∃ M, M = g⁻¹ := ⟨_, rfl⟩
  have hMs : Mᵀ = M := by rw [hM, transpose_nonsing_inv, hg]
  rw [← hM] at hT htr ⊢
  let A := M * H
  let v := M *ᵥ k
  let q := k2 M k
  let t := trace (M * H * M * H)
  let S := Real.sqrt |g.det|
  have hq : k ⬝ᵥ v = q := rfl
  have hkA : k ᵥ* A = 0 := by
    show k ᵥ* (M * H) = 0
    rw [← vecMul_vecMul, show k ᵥ* M = M *ᵥ k by rw [← mulVec_transpose, hMs], ← mulVec_transpose, hH]; exact hT
  have hAv : A *ᵥ v = 0 := by show (M * H) *ᵥ v = 0; rw [← mulVec_mulVec, hT, mulVec_zero]
  have hHM : ∀ a b, (H * A) a b = ∑ c, H a c * A c b := fun a b => Matrix.mul_apply
  -- the connection of the polarization, as matrices
  let Γ : ι → Matrix ι ι ℝ := fun ν => (1 / 2 : ℝ) • (k ν • A + vecMulVec (fun ρ => A ρ ν) k - vecMulVec v (H ν))
  have hΓ : ∀ ρ μ ν, Ga g (fun μ => k μ • H) ρ μ ν = Γ μ ρ ν := fun ρ μ ν => by
    have e : ∀ a, ∑ σ, M ρ σ * H σ a = A ρ a := fun a => (Matrix.mul_apply).symm
    have e3 : ∑ σ, M ρ σ * k σ = v ρ := rfl
    have hs : ∀ σ, M ρ σ * ((k μ • H) σ ν + (k ν • H) σ μ - (k σ • H) μ ν) = k μ * (M ρ σ * H σ ν) + k ν * (M ρ σ * H σ μ) - (M ρ σ * k σ) * H μ ν := fun σ => by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    unfold Ga
    rw [← hM]
    simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e, e3]
    simp only [Γ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
    ring
  have hΓs : ∀ ρ μ ν, Γ μ ρ ν = Γ ν ρ μ := fun ρ μ ν => by
    have h1 : H μ ν = H ν μ := congrFun (congrFun hH ν) μ
    simp only [Γ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul, h1]; ring
  have hΓt : ∀ ν, ∑ ρ, Γ ν ρ ρ = 0 := fun ν => by
    show trace (Γ ν) = 0
    simp only [Γ, trace_smul, trace_sub, trace_add, trace_vecMulVec]
    have h1 : (fun ρ => A ρ ν) ⬝ᵥ k = 0 := by rw [dotProduct_comm]; exact congrFun hkA ν
    have h2 : v ⬝ᵥ H ν = 0 := by rw [dotProduct_comm]; exact congrFun hT ν
    rw [show trace A = 0 from htr, h1, h2]; simp
  have hd : ∀ ρ σ ν, dWd g (k ρ • H) σ ν = -(k ρ * S * (M * H * M) σ ν) := fun ρ σ ν => by
    rw [dWd_smul]; unfold dWd
    rw [← hM, htr]; simp only [S]; ring
  have hW : ∀ σ ν, Wd g σ ν = S * M σ ν := fun σ ν => by unfold Wd; rw [← hM]
  have hprod : ∀ ν σ, trace (Γ ν * Γ σ) = 1 / 4 * (k ν * k σ * t - 2 * q * (H * A) ν σ) := fun ν σ => by
    have a1 : trace (A * A) = t := by show trace (M * H * (M * H)) = trace (M * H * M * H); simp only [Matrix.mul_assoc]
    have a2 : ∀ ν, A *ᵥ (fun ρ => A ρ ν) = fun ρ => (A * A) ρ ν := fun ν => rfl
    have a3 : ∀ ν, k ⬝ᵥ (fun ρ => A ρ ν) = 0 := fun ν => congrFun hkA ν
    have a4 : ∀ ν, H ν ⬝ᵥ v = 0 := fun ν => congrFun hT ν
    have a5 : ∀ ν, k ⬝ᵥ (A *ᵥ fun ρ => A ρ ν) = 0 := fun ν => by rw [dotProduct_mulVec, hkA, zero_dotProduct]
    have a6 : ∀ a b, H a ⬝ᵥ (fun ρ => A ρ b) = (H * A) a b := fun a b => rfl
    have a7 : (H * A) σ ν = (H * A) ν σ := by
      have : (H * A)ᵀ = H * A := by
        show (H * (M * H))ᵀ = H * (M * H)
        rw [transpose_mul, transpose_mul, hMs, hH, Matrix.mul_assoc]
      exact congrFun (congrFun this ν) σ
    simp only [Γ, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, trace_smul, trace_add, trace_sub, smul_eq_mul]
    have c : ∀ (B : Matrix ι ι ℝ) (x y : ι → ℝ), trace (vecMulVec x y * B) = y ⬝ᵥ (B *ᵥ x) := fun B x y => by
      rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    have c' : ∀ (B : Matrix ι ι ℝ) (x y : ι → ℝ), trace (B * vecMulVec x y) = y ⬝ᵥ (B *ᵥ x) := fun B x y => by
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    have m : ∀ x y z : ι → ℝ, vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := fun x y z => vmv_mulVec x y z
    simp only [c, c', m, dotProduct_smul, a1, a3, a4, a5, a6, a7, hAv, dotProduct_zero, hq, smul_eq_mul]
    ring
  -- the three terms of the density
  have hsum : Ld g (fun μ => k μ • H) = ∑ σ, ∑ ν, (S * M σ ν * (-trace (Γ ν * Γ σ)) + S * (M * H * M) σ ν * ∑ ρ, k ρ * Γ ν ρ σ) := by
    unfold Ld
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [hΓ, hd, hW, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ ρ, S * M σ ν * (∑ l, Γ ρ ρ l * Γ ν l σ - ∑ l, Γ ν ρ l * Γ ρ l σ) = S * M σ ν * (-trace (Γ ν * Γ σ)) := by
      have e1 : ∑ ρ, ∑ l, Γ ρ ρ l * Γ ν l σ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [← Finset.sum_mul, Finset.sum_congr rfl fun ρ _ => hΓs ρ ρ l, hΓt, zero_mul]
      have e2 : ∑ ρ, ∑ l, Γ ν ρ l * Γ ρ l σ = trace (Γ ν * Γ σ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun l _ => by rw [hΓs l ρ σ]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, e1, e2, zero_sub]
    have h3 : ∑ ρ, -(k ν * S * (M * H * M) σ ν) * Γ ρ ρ σ = 0 := by
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun ρ _ => hΓs ρ ρ σ, hΓt, mul_zero]
    rw [h1, h3, add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hkΓ : ∀ ν σ, ∑ ρ, k ρ * Γ ν ρ σ = -(1 / 2) * q * H ν σ := fun ν σ => by
    have e1 : ∑ ρ, k ρ * A ρ σ = 0 := congrFun hkA σ
    have e2 : ∑ ρ, k ρ * A ρ ν = 0 := congrFun hkA ν
    have e3 : ∑ ρ, k ρ * v ρ = q := rfl
    have hs : ∀ ρ, k ρ * Γ ν ρ σ = 1 / 2 * k ν * (k ρ * A ρ σ) + 1 / 2 * k σ * (k ρ * A ρ ν) - 1 / 2 * H ν σ * (k ρ * v ρ) := fun ρ => by
      simp only [Γ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]; ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, e3]; ring
  have s1 : ∑ σ, ∑ ν, M σ ν * (k ν * k σ) = q := by
    show _ = k ⬝ᵥ (M *ᵥ k)
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s2 : ∑ σ, ∑ ν, M σ ν * (H * A) ν σ = t := by
    have : trace (M * (H * A)) = t := by show trace (M * (H * (M * H))) = trace (M * H * M * H); simp only [Matrix.mul_assoc]
    rw [← this]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := M)]
  have s3 : ∑ σ, ∑ ν, (M * H * M) σ ν * H ν σ = t := by
    show _ = trace (M * H * M * H)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := M * H * M)]
  rw [hsum]
  have hall : ∀ σ ν, S * M σ ν * (-trace (Γ ν * Γ σ)) + S * (M * H * M) σ ν * ∑ ρ, k ρ * Γ ν ρ σ =
      -(1 / 4) * S * t * (M σ ν * (k ν * k σ)) + 1 / 2 * S * q * (M σ ν * (H * A) ν σ) - 1 / 2 * S * q * ((M * H * M) σ ν * H ν σ) := fun σ ν => by
    rw [hprod, hkΓ]; ring
  simp only [hall, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, s3]
  show _ = -(1 / 4) * S * (q * t)
  ring

end tt

section frame
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- contractions in a frame of the comparison -/
theorem frame_values {g B N D : Matrix ι ι ℝ} (hg : g = Bᵀ * N * B) (hB : B.det ≠ 0) (hN : N * N = 1) (x : ι → ℝ) :
    (Bᵀ * D * B) *ᵥ (g⁻¹ *ᵥ (Bᵀ *ᵥ x)) = Bᵀ *ᵥ (D *ᵥ (N *ᵥ x)) ∧ trace (g⁻¹ * (Bᵀ * D * B)) = trace (N * D) ∧ k2 g⁻¹ (Bᵀ *ᵥ x) = x ⬝ᵥ (N *ᵥ x) ∧
      trace (g⁻¹ * (Bᵀ * D * B) * g⁻¹ * (Bᵀ * D * B)) = trace (N * D * N * D) := by
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have h1 : B * B⁻¹ = 1 := mul_nonsing_inv _ hBu
  have h2 : (B⁻¹)ᵀ * Bᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have h3 : B⁻¹ * B = 1 := nonsing_inv_mul _ hBu
  have hi : g⁻¹ = B⁻¹ * N * (B⁻¹)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [hg]
    calc B⁻¹ * N * (B⁻¹)ᵀ * (Bᵀ * N * B) = B⁻¹ * N * ((B⁻¹)ᵀ * Bᵀ) * N * B := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (N * N) * B := by rw [h2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = 1 := by rw [hN, Matrix.mul_one, h3]
  have e1 : g⁻¹ *ᵥ (Bᵀ *ᵥ x) = B⁻¹ *ᵥ (N *ᵥ x) := by
    rw [hi, mulVec_mulVec, mulVec_mulVec]
    congr 1
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have e2 : g⁻¹ * (Bᵀ * D * B) = B⁻¹ * (N * D) * B := by
    rw [hi]
    calc B⁻¹ * N * (B⁻¹)ᵀ * (Bᵀ * D * B) = B⁻¹ * N * ((B⁻¹)ᵀ * Bᵀ) * D * B := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have tr : ∀ Y : Matrix ι ι ℝ, trace (B⁻¹ * Y * B) = trace Y := fun Y => by rw [trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨?_, by rw [e2, tr], ?_, ?_⟩
  · rw [e1, mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one, ← mulVec_mulVec]
  · show (Bᵀ *ᵥ x) ⬝ᵥ (g⁻¹ *ᵥ (Bᵀ *ᵥ x)) = _
    rw [e1, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, h1, one_mulVec]
  · rw [Matrix.mul_assoc (g⁻¹ * (Bᵀ * D * B)), e2]
    rw [show B⁻¹ * (N * D) * B * (B⁻¹ * (N * D) * B) = B⁻¹ * (N * D * (B * B⁻¹) * (N * D)) * B by simp only [Matrix.mul_assoc], h1, tr]
    simp only [Matrix.mul_one, Matrix.mul_assoc]

end frame

variable {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "X" => (Fin 4 → ℝ)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- **The metric sector of the joint action is `c` times the scalar action**: on the fields `φ H`, the response of the carrier is `c` times the second variation of `∫√|G| R`. -/
theorem response_scalar {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (R : PrimitiveRealization hODE M n) (e : Idx n ≃ Fin 4) (J : JointCarrier 𝒲 R.toFlatRealization e) {s c z θ : ℝ}
    (hs : s ^ 2 = 1) (hflat : OnSheet s (flatG R.toFlatRealization e)) (h : Selected J.𝓛 s c z θ) {H : Matrix (Idx n) (Idx n) ℝ} (hH : Hᵀ = H) {φ : (W n) → ℝ}
    (h1 : ContDiff ℝ ∞' φ) (h2 : HasCompactSupport φ) :
    R.D (vecF fun x => φ x • H) (vecF fun x => φ x • H) = ehForm c (Cf.mk (constField R.G) (constField_mem _)) (vecF fun x => φ x • H) (vecF fun x => φ x • H) := by
  let v : Cf n := Cf.mk (constField R.G) (constField_mem _)
  have hvc : ∀ x, cmp v x = R.G := fun x => mat_vecF (fun _ : W n => R.G) x R.G_symm
  have hv : v ∈ RegS n := fun x => by rw [hvc]; exact R.G_unit.ne_zero
  let ch := chart e
  have hch : ∀ y : W n, ch (fun i => y (e.symm i)) = y := chart_eq e
  let H' : X → M4 := fun x => φ (ch x) • H.submatrix e.symm e.symm
  have k1 : ∀ i j, ContDiff ℝ ∞' fun x => H' x i j := fun i j => (h1.comp ch.contDiff).mul contDiff_const
  have k2 : HasCompactSupport H' := (h2.comp_homeomorph ch.toHomeomorph).smul_right
  have k3 : ∀ x, (H' x)ᵀ = H' x := fun x => by
    show (_ • _)ᵀ = _
    rw [transpose_smul, transpose_submatrix, hH]
  have hF : chF e H' = vecF fun x => φ x • H := by
    funext y i
    simp only [chF, vecF, H', hch]
    simp
  have hT : (vecF fun x => φ x • H) ∈ Test (W n) (Fintype.card (Idx n × Idx n)) := by
    refine ⟨contDiff_pi.2 fun i => Complex.ofRealCLM.contDiff.comp (h1.mul contDiff_const), ?_⟩
    exact h2.comp_left (g := fun r : ℝ => fun i : Fin (Fintype.card (Idx n × Idx n)) => (((r • H) (eP.symm i).1 (eP.symm i).2 : ℝ) : ℂ)) (by funext i; simp)
  have hm := J.metric H' k1 k2 k3
  rw [hF, J.one_functional h𝒲] at hm
  rw [← hm]
  have hmt : ∀ t : ℝ, constField R.G + t • (vecF fun x => φ x • H) ∈ ChartField n := fun t => add_mem (constField_mem _) (Submodule.smul_mem _ _ (test_mem hT))
  let k : ℝ → Cf n := fun t => Cf.mk _ (hmt t)
  let G' : ℝ → X → M4 := fun t x => flatG R.toFlatRealization e + t • H' x
  have hk : ∀ t x, cmp (k t) x = R.G + t • (φ x • H) := fun t x => by
    have e1 : (constField R.G + t • (vecF fun x => φ x • H) : Fld n) = vecF fun x => R.G + t • (φ x • H) := by
      funext x i; simp [constField, vecF]
    show mat ((constField R.G + t • (vecF fun x => φ x • H) : Fld n) x) = _
    rw [e1]
    exact mat_vecF (fun x : W n => R.G + t • (φ x • H)) x (by rw [transpose_add, transpose_smul, transpose_smul, hH, R.G_symm])
  have hGk : ∀ t, toPi (cmp (k t)) = reG e (G' t) := fun t => by
    funext y
    show cmp (k t) ((eW n).symm y) = _
    rw [hk]
    ext i j
    show R.G i j + t * (φ ((eW n).symm y) * H i j) = R.G (e.symm (e i)) (e.symm (e j)) + t * (φ (ch fun i => y (e.symm i)) * H (e.symm (e i)) (e.symm (e j)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    have : ch (fun i => y (e.symm i)) = (eW n).symm y := hch ((eW n).symm y)
    rw [this]
  have hsh : ∀ᶠ t in 𝓝 (0 : ℝ), SheetField s (G' t) :=
    sheet_vary hs (G := fun _ => flatG R.toFlatRealization e) (δ := H') ⟨fun _ _ => contDiff_const, fun _ => hflat⟩ (fun i j => contDiff_infty.1 (k1 i j) 2) k3 k2
  have key : (fun t : ℝ => jointAction J.𝓛 (fun x => flatG R.toFlatRealization e + t • H' x) 0) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => c * act (v + t • embC n (vecF fun x => φ x • H)) := by
    filter_upwards [hsh] with t ht
    have hr : k t ∈ RegS n := fun x => by
      have h4 : cmp (k t) x = reG e (G' t) (eW n x) := by rw [← hGk]; show _ = cmp (k t) ((eW n).symm (eW n x)); rw [ContinuousLinearEquiv.symm_apply_apply]
      rw [h4]
      show ((G' t _).submatrix e e).det ≠ 0
      rw [det_submatrix_equiv_self]; exact (ht.sheet _).det_ne hs
    have h5 : v + t • embC n (vecF fun x => φ x • H) = k t := Cf.ext (by rw [embC_mem (test_mem hT)]; rfl)
    rw [h5, act_scalar hr, hGk]
    simp only [ehD_re]
    rw [integral_re e fun x => Real.sqrt |(G' t x).det| * QEG.Connection.scalar (G' t) x, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show J.𝓛 (jpt J.N (G' t) 0 x) * Real.sqrt |(G' t x).det| = _
    rw [h (G' t) 0 ht x, fSq_zero, fDual_zero]; ring
  have hfin : secVar (fun t : ℝ => c * act (v + t • embC n (vecF fun x => φ x • H))) = c * secVar fun t : ℝ => act (v + t • embC n (vecF fun x => φ x • H)) := by
    unfold secVar
    rw [show deriv (fun t : ℝ => c * act (v + t • embC n (vecF fun x => φ x • H))) = fun t => c * deriv (fun t : ℝ => act (v + t • embC n (vecF fun x => φ x • H))) t from
      funext fun t => deriv_const_mul_field _, deriv_const_mul_field]
  unfold secVar
  rw [key.deriv.deriv_eq]
  exact hfin.trans (by rw [secVar_line reg_open (act_contDiffOn 2) hv]; rfl)

/-- **The coefficient of the curvature is the modulus of the response of the carrier**, up to the positive factor `2π²√|G|`. -/
theorem modulus {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (R : PrimitiveRealization hODE M n) (e : Idx n ≃ Fin 4) (J : JointCarrier 𝒲 R.toFlatRealization e) {s c z θ : ℝ}
    (hs : s ^ 2 = 1) (hflat : OnSheet s (flatG R.toFlatRealization e)) (h : Selected J.𝓛 s c z θ) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (W n)) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K ∧
      ∀ (k : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
        symbolQ (c6 cd) k H = 2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * c * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H := by
  obtain ⟨cd, hcd, u, hu, hsym, -⟩ := R.tensor_pole_master hFFT hU
  refine ⟨cd, hcd, ?_⟩
  suffices hval : u = 2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * c by
    intro k H hH; rw [hsym k H hH, hval]
  let v : Cf n := Cf.mk (constField R.G) (constField_mem _)
  let u₀ : Comp n := constField R.G 0
  have hvu : v.fld = fun _ => u₀ := rfl
  have hmu : mat u₀ = R.G := mat_vecF (fun _ : W n => R.G) 0 R.G_symm
  have hv : v ∈ RegS n := fun x => by rw [show cmp v x = R.G from mat_vecF (fun _ : W n => R.G) x R.G_symm]; exact R.G_unit.ne_zero
  have hU0 : ((u₀, 0) : Jet n) ∈ Uj n := by show (mat u₀).det ≠ 0; rw [hmu]; exact R.G_unit.ne_zero
  -- the two symbols agree on every symmetric tensor
  have hag : ∀ (k : W n) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H → symbolQ (c6 cd) (fun i => k i) H = symbolQ (c6 (cdE c u₀ 1)) (fun i => k i) H := by
    intro k H hH
    have := symbol_on_line hU H (D₁ := R.D) (D₂ := ehForm c v) (D_add_left R.toFlatRealization) (D_add_right R.toFlatRealization) R.toFlatRealization.D_symm
      (fun _ _ _ _ _ _ _ _ _ => ehForm_add c v _ _ _) (fun _ _ => ehForm_symm c hv _ _) R.toAnalyticRealization.K_symbol (act_symbol c hv u₀ hvu) R.K_cont (densitySym_continuous _)
      R.toAnalyticRealization.K_tame (densitySym_tame _) (fun φ h1 h2 => response_scalar h𝒲 R e J hs hflat h hH h1 h2) k
    rw [show R.toAnalyticRealization.K = densitySym cd from hcd.symm, pair_density, pair_density] at this
    exact_mod_cast this
  -- a transverse traceless polarization
  obtain ⟨B, hB, hBg⟩ := hflat
  let B' : Matrix (Idx n) (Idx n) ℝ := B.submatrix e e
  let ν : Idx n → ℝ := fun i => s * (![1, -1, -1, -1] : Fin 4 → ℝ) (e i)
  let δ : Idx n → ℝ := fun i => (![0, 0, 1, -1] : Fin 4 → ℝ) (e i)
  have hg : R.G = B'ᵀ * diagonal ν * B' := by
    have h1 : R.G = (flatG R.toFlatRealization e).submatrix e e := by ext i j; simp [flatG]
    have h2 : diagonal ν = (s • eta).submatrix e e := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [ν, eta]
      · simp [eta, hij]
    rw [h1, hBg, h2]
    simp only [B', transpose_submatrix, submatrix_mul_equiv]
  have hB' : B'.det ≠ 0 := by show (B.submatrix e e).det ≠ 0; rw [det_submatrix_equiv_self]; exact hB
  have hN : diagonal ν * diagonal ν = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    show s * _ * (s * _) = 1
    have : ∀ j : Fin 4, (![1, -1, -1, -1] : Fin 4 → ℝ) j * (![1, -1, -1, -1] : Fin 4 → ℝ) j = 1 := fun j => by fin_cases j <;> norm_num
    linear_combination s ^ 2 * this (e i) + hs
  let x : Idx n → ℝ := Pi.single (e.symm 1) 1
  let H := B'ᵀ * diagonal δ * B'
  have hH : Hᵀ = H := by show (B'ᵀ * diagonal δ * B')ᵀ = _; rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc]
  obtain ⟨f1, f2, f3, f4⟩ := frame_values (D := diagonal δ) hg hB' hN x
  have g1 : H *ᵥ (R.G⁻¹ *ᵥ (B'ᵀ *ᵥ x)) = 0 := by
    rw [f1, show diagonal δ *ᵥ (diagonal ν *ᵥ x) = 0 from ?_, mulVec_zero]
    funext i
    rw [mulVec_diagonal, mulVec_diagonal]
    by_cases hi : i = e.symm 1
    · subst hi; simp [δ]
    · simp [x, Pi.single_apply, hi]
  have re : ∀ f : Fin 4 → ℝ, ∑ i, f (e i) = ∑ j, f j := fun f => e.sum_comp f
  have g2 : trace (R.G⁻¹ * H) = 0 := by
    rw [f2, diagonal_mul_diagonal, trace_diagonal]
    refine (re fun j => s * (![1, -1, -1, -1] : Fin 4 → ℝ) j * (![0, 0, 1, -1] : Fin 4 → ℝ) j).trans ?_
    simp [Fin.sum_univ_four]
  have g3 : FPGeneral.k2 R.G⁻¹ (B'ᵀ *ᵥ x) = -s := by
    rw [f3]
    show ∑ i, x i * (diagonal ν *ᵥ x) i = _
    simp only [mulVec_diagonal, x, Pi.single_apply]
    simp [ν]
  have g4 : trace (R.G⁻¹ * H * R.G⁻¹ * H) = 2 := by
    rw [f4, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal]
    refine (re fun j => s * (![1, -1, -1, -1] : Fin 4 → ℝ) j * (![0, 0, 1, -1] : Fin 4 → ℝ) j * (s * (![1, -1, -1, -1] : Fin 4 → ℝ) j) * (![0, 0, 1, -1] : Fin 4 → ℝ) j).trans ?_
    simp [Fin.sum_univ_four]
    linear_combination 2 * hs
  have e1 := hag (WithLp.toLp 2 (B'ᵀ *ᵥ x)) H hH
  have e2 := symbolQ_cdE c hU0 1 (B'ᵀ *ᵥ x) H hH
  simp only [transpose_one, one_mulVec, Matrix.one_mul, Matrix.mul_one, hmu] at e2
  have e3 : symbolQ (c6 cd) (B'ᵀ *ᵥ x) H = symbolQ (c6 (cdE c u₀ 1)) (B'ᵀ *ᵥ x) H := e1
  rw [hsym _ _ hH, fp_on_TT _ _ _ g1 g2, e2, Ld_tt R.G_symm _ hH g1 g2, g3, g4] at e3
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have : s * (u - 2 * Real.pi ^ 2 * Real.sqrt |R.G.det| * c) = 0 := by linear_combination (1 / 2) * e3
  linarith [(mul_eq_zero.1 this).resolve_left hs0]

end QEG.Unification.Chain
