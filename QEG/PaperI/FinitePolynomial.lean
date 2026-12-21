module

public import Mathlib

/-!
# Paper I, Lemma «Finite comparison data are polynomial» (lem:qegglfinitepolynomial)

A continuous comparison `F : ℝⁿ → ℝ` (`n ≥ 2`) whose chart changes span a finite-dimensional space
`W_F` is a polynomial; if it is moreover homogeneous of a positive degree `m`, then `m` is an
integer and `F` is a homogeneous polynomial of degree `m`.

Proof as in the paper: chart-change representation on `W_F`, made continuous by unisolvent
evaluation points; transvection one-parameter groups `exp(tA)` (cited); nilpotence of `A` from the
dilation conjugacy `d u(t) d⁻¹ = u(2t)` (characteristic polynomial); polynomiality on every affine
line not through the origin; tensor Lagrange interpolation on a box (cited); extension along lines.
-/

open Polynomial Matrix

@[expose] public section

namespace QEG.PaperI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem charpoly_smul_eval' (M : Matrix ι ι ℝ) (c x : ℝ) (hc : c ≠ 0) :
    (c • M).charpoly.eval x = c ^ Fintype.card ι * M.charpoly.eval (x / c) := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, ← Matrix.det_smul]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs <;> field_simp <;> ring

theorem charpoly_smul' (M : Matrix ι ι ℝ) (c : ℝ) (hc : c ≠ 0) :
    (c • M).charpoly = C (c ^ Fintype.card ι) * M.charpoly.comp (C c⁻¹ * X) := by
  apply Polynomial.funext; intro x
  rw [charpoly_smul_eval' M c x hc]; simp [div_eq_inv_mul]

/-- **Nilpotence from a scaling conjugacy.** -/
theorem pow_card_eq_zero_of_similar_two (M : Matrix ι ι ℝ)
    (h : ((2 : ℝ) • M).charpoly = M.charpoly) : M ^ Fintype.card ι = 0 := by
  have hX : M.charpoly = X ^ Fintype.card ι := by
    have h2 := h
    rw [charpoly_smul' M 2 two_ne_zero] at h2
    ext k
    have hk := congrArg (fun p => p.coeff k) h2
    simp only [coeff_C_mul, comp_C_mul_X_coeff] at hk
    rw [coeff_X_pow]
    by_cases hkN : k = Fintype.card ι
    · subst hkN; rw [if_pos rfl]
      have := (Matrix.charpoly_monic M).coeff_natDegree
      rwa [Matrix.charpoly_natDegree_eq_dim] at this
    · rw [if_neg hkN]
      by_cases hlt : k < Fintype.card ι
      · have hne : (2 : ℝ) ^ Fintype.card ι * (2⁻¹) ^ k ≠ 1 := by
          rw [inv_pow, ← div_eq_mul_inv, ne_eq, div_eq_one_iff_eq (by positivity)]
          exact (ne_of_gt (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hlt))
        have : (2 ^ Fintype.card ι * (2⁻¹) ^ k - 1) * M.charpoly.coeff k = 0 := by
          linear_combination hk
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
      · apply coeff_eq_zero_of_natDegree_lt
        rw [Matrix.charpoly_natDegree_eq_dim]; omega
  have := Matrix.aeval_self_charpoly M
  rwa [hX, map_pow, aeval_X] at this

/-- The exponential of a nilpotent matrix is the finite sum of its series. -/
theorem exp_smul_nilpotent (A : Matrix ι ι ℝ) (hA : A ^ Fintype.card ι = 0) (t : ℝ) :
    NormedSpace.exp (t • A) =
      ∑ k ∈ Finset.range (Fintype.card ι), (t ^ k / k.factorial) • A ^ k := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  show ∑' n : ℕ, _ = _
  rw [tsum_eq_sum (s := Finset.range (Fintype.card ι))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.smul_pow, smul_smul, div_eq_inv_mul]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [_root_.smul_pow, pow_eq_zero_of_le hk hA, smul_zero, smul_zero]

/-- A matrix whose exponential curve is conjugate to the curve at doubled speed is similar to its
own double. -/
theorem conj_eq_two_of_exp (A D : Matrix ι ι ℝ) (hD : IsUnit D)
    (h : ∀ t : ℝ, D⁻¹ * NormedSpace.exp (t • A) * D = NormedSpace.exp ((2 * t) • A)) :
    D⁻¹ * A * D = (2 : ℝ) • A := by
  letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (D⁻¹ * A * D)))
      (NormedSpace.exp ((0 : ℝ) • (D⁻¹ * A * D)) * (D⁻¹ * A * D)) 0 :=
    hasDerivAt_exp_smul_const _ _
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • ((2 : ℝ) • A)))
      (NormedSpace.exp ((0 : ℝ) • ((2 : ℝ) • A)) * ((2 : ℝ) • A)) 0 :=
    hasDerivAt_exp_smul_const _ _
  have heq : (fun t : ℝ => NormedSpace.exp (t • (D⁻¹ * A * D))) =
      fun t : ℝ => NormedSpace.exp (t • ((2 : ℝ) • A)) := by
    funext t
    have : t • (D⁻¹ * A * D) = D⁻¹ * (t • A) * D := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [this, Matrix.exp_conj' D _ hD, h t, smul_smul, mul_comm]
  rw [heq] at h1
  have := h1.unique h2
  simpa using this

end QEG.PaperI


namespace QEG.PaperI.FinPoly

variable {n : ℕ}

local notation "V" n => (Fin n → ℝ)

/-- The span of all chart changes of a comparison function. -/
def WF (F : (V n) → ℝ) : Submodule ℝ ((V n) → ℝ) :=
  Submodule.span ℝ (Set.range fun g : (V n) ≃ₗ[ℝ] (V n) => F ∘ g)

theorem comp_mem {F f : (V n) → ℝ} (hf : f ∈ WF F) (g : (V n) ≃ₗ[ℝ] (V n)) : f ∘ g ∈ WF F := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g', rfl⟩ := hx
    exact Submodule.subset_span ⟨g.trans g', rfl⟩
  | zero => exact (show (0 : (V n) → ℝ) ∘ g = 0 from rfl) ▸ (WF F).zero_mem
  | add x y _ _ hx hy => exact (show (x + y) ∘ g = x ∘ g + y ∘ g from rfl) ▸ (WF F).add_mem hx hy
  | smul c x _ hx => exact (show (c • x) ∘ g = c • (x ∘ g) from rfl) ▸ (WF F).smul_mem c hx

theorem continuous_of_mem {F f : (V n) → ℝ} (hF : Continuous F) (hf : f ∈ WF F) :
    Continuous f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact hF.comp (LinearMap.continuous_of_finiteDimensional g.toLinearMap)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.const_smul c

/-- Precomposition by a chart change, as an endomorphism of `W_F`. -/
def R (F : (V n) → ℝ) (g : (V n) ≃ₗ[ℝ] (V n)) : WF F →ₗ[ℝ] WF F where
  toFun f := ⟨f.1 ∘ g, comp_mem f.2 g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem R_apply (F : (V n) → ℝ) (g : (V n) ≃ₗ[ℝ] (V n)) (f : WF F) (v : V n) :
    (R F g f).1 v = f.1 (g v) := rfl

theorem R_comp (F : (V n) → ℝ) (g h : (V n) ≃ₗ[ℝ] (V n)) :
    (R F g).comp (R F h) = R F (g.trans h) := by
  ext f v; rfl

/-- Evaluation at a point, as a functional on `W_F`. -/
def ev (F : (V n) → ℝ) (p : V n) : Module.Dual ℝ (WF F) where
  toFun f := f.1 p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem span_ev (F : (V n) → ℝ) [FiniteDimensional ℝ (WF F)] :
    Submodule.span ℝ (Set.range (ev F)) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro z hz
  have : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
  obtain ⟨p, hp⟩ := Function.ne_iff.mp this
  exact ⟨ev F p, ⟨p, rfl⟩, hp⟩

/-- **Unisolvent points.** There are `dim W_F` points at which evaluation is an isomorphism
`W_F ≅ ℝ^N`. -/
theorem exists_unisolvent (F : (V n) → ℝ) [FiniteDimensional ℝ (WF F)] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → V n),
      Function.Bijective (fun f : WF F => fun j => f.1 (p j)) ∧
      Fintype.card ι = Module.finrank ℝ (WF F) := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range (ev F))
  rw [span_ev] at hspan
  have hfin : b.Finite := hli.setFinite
  letI : Fintype b := hfin.fintype
  let B : Module.Basis b ℝ (Module.Dual ℝ (WF F)) := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  have hp : ∀ j : b, ∃ p, ev F p = j.1 := fun j => hbs j.2
  choose p hp using hp
  have hcard : Fintype.card b = Module.finrank ℝ (WF F) := by
    rw [← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq]
  refine ⟨b, inferInstance, p, ?_, hcard⟩
  let E : WF F →ₗ[ℝ] (b → ℝ) :=
    { toFun := fun f j => f.1 (p j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hall : ∀ φ : Module.Dual ℝ (WF F), φ f = 0 := by
      intro φ
      have hφ : φ ∈ Submodule.span ℝ (Set.range ((↑) : b → Module.Dual ℝ (WF F))) := by
        rw [Subtype.range_coe, hspan]; trivial
      induction hφ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [← hp j]; exact congrFun hf j
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    exact (Module.forall_dual_apply_eq_zero_iff ℝ f).mp hall
  have hsurj : Function.Surjective E := by
    have := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := E) (by rw [Module.finrank_fintype_fun_eq_card, hcard])
    exact this.mp hinj
  exact ⟨hinj, hsurj⟩

/-! ### Transvections, dilations, and the matrix of the representation -/

/-- The transvection `v ↦ v + t ℓ(v) a` (with `ℓ(a) = 0`). -/
def transv (a : V n) (ℓ : Module.Dual ℝ (V n)) (hℓ : ℓ a = 0) (t : ℝ) : (V n) ≃ₗ[ℝ] (V n) :=
  LinearEquiv.ofLinear (LinearMap.id + t • ℓ.smulRight a) (LinearMap.id + (-t) • ℓ.smulRight a)
    (by ext v i; simp [hℓ]; try ring) (by ext v i; simp [hℓ]; try ring)

@[simp] theorem transv_apply (a : V n) (ℓ : Module.Dual ℝ (V n)) (hℓ : ℓ a = 0) (t : ℝ) (v : V n) :
    transv a ℓ hℓ t v = v + (t * ℓ v) • a := by
  simp [transv, mul_smul]

theorem transv_trans (a : V n) (ℓ : Module.Dual ℝ (V n)) (hℓ : ℓ a = 0) (s t : ℝ) :
    (transv a ℓ hℓ s).trans (transv a ℓ hℓ t) = transv a ℓ hℓ (s + t) := by
  ext v i; simp [hℓ]; ring

theorem transv_zero (a : V n) (ℓ : Module.Dual ℝ (V n)) (hℓ : ℓ a = 0) :
    transv a ℓ hℓ 0 = LinearEquiv.refl ℝ (V n) := by
  ext v i; simp

/-- The dilation acting as `2` on `a` and as the identity on `ker ℓ'` (with `ℓ'(a) = 1`). -/
noncomputable def dil (a : V n) (ℓ' : Module.Dual ℝ (V n)) (h1 : ℓ' a = 1) : (V n) ≃ₗ[ℝ] (V n) :=
  LinearEquiv.ofLinear (LinearMap.id + ℓ'.smulRight a) (LinearMap.id + (-(1/2 : ℝ)) • ℓ'.smulRight a)
    (by ext v i; simp [h1]; try ring) (by ext v i; simp [h1]; try ring)

theorem dil_conj (a : V n) (ℓ ℓ' : Module.Dual ℝ (V n)) (hℓ : ℓ a = 0) (h1 : ℓ' a = 1) (t : ℝ) :
    ((dil a ℓ' h1).symm.trans (transv a ℓ hℓ t)).trans (dil a ℓ' h1) = transv a ℓ hℓ (2 * t) := by
  ext v i
  simp [dil, transv, hℓ, h1]
  ring

/-- **The one-parameter group theorem** (cited): a continuous homomorphism from `(ℝ, +)` to the
invertible real `N × N` matrices is `t ↦ exp(tA)` for a unique generator `A`. -/
def Cited.OneParameterGroup : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : ℝ → Matrix ι ι ℝ), Continuous U → U 0 = 1 →
    (∀ s t, U (s + t) = U s * U t) → ∃ A : Matrix ι ι ℝ, ∀ t, U t = NormedSpace.exp (t • A)

theorem self_mem (F : (V n) → ℝ) : F ∈ WF F :=
  Submodule.subset_span ⟨LinearEquiv.refl ℝ _, rfl⟩

/-- **Polynomiality along transvection orbits.** For every `v`, `t ↦ F(v + t ℓ(v) a)` is a
polynomial of degree `< dim W_F`. -/
theorem transv_poly (hOP : Cited.OneParameterGroup) {F : (V n) → ℝ} (hF : Continuous F)
    [FiniteDimensional ℝ (WF F)] (a : V n) (ℓ ℓ' : Module.Dual ℝ (V n)) (hℓ : ℓ a = 0)
    (h1 : ℓ' a = 1) (v : V n) :
    ∃ q ∈ degreeLT ℝ (Module.finrank ℝ (WF F)), ∀ t, F (transv a ℓ hℓ t v) = q.eval t := by
  classical
  obtain ⟨ι, _, p, hbij, hcard⟩ := exists_unisolvent F
  let E0 : WF F →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun f j => f.1 (p j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let E : WF F ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective E0 hbij
  let mat : (WF F →ₗ[ℝ] WF F) → Matrix ι ι ℝ := fun T =>
    LinearMap.toMatrix' (E.toLinearMap ∘ₗ T ∘ₗ E.symm.toLinearMap)
  have mat_comp : ∀ S T, mat (S.comp T) = mat S * mat T := by
    intro S T
    simp only [mat, ← LinearMap.toMatrix'_comp]
    congr 1; ext x; simp
  have mat_id : mat LinearMap.id = 1 := by
    simp only [mat]; rw [← LinearMap.toMatrix'_id]; congr 1; ext x; simp
  have R_refl : R F (LinearEquiv.refl ℝ _) = LinearMap.id := by ext f w; rfl
  let U : ℝ → Matrix ι ι ℝ := fun t => mat (R F (transv a ℓ hℓ t))
  have hU0 : U 0 = 1 := by simp only [U, transv_zero, R_refl, mat_id]
  have hUadd : ∀ s t, U (s + t) = U s * U t := by
    intro s t; simp only [U, ← mat_comp, R_comp, transv_trans]
  have hUentry : ∀ t j k, U t j k = (E.symm (Pi.single k 1)).1 (transv a ℓ hℓ t (p j)) := by
    intro t j k
    simp only [U, mat, LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rfl
  have hUcont : Continuous U := by
    refine continuous_pi fun j => continuous_pi fun k => ?_
    simp only [hUentry]
    refine (continuous_of_mem hF (E.symm (Pi.single k 1)).2).comp ?_
    simp only [transv_apply]
    fun_prop
  obtain ⟨A, hA⟩ := hOP ι U hUcont hU0 hUadd
  -- the dilation conjugacy
  let D := mat (R F (dil a ℓ' h1))
  let D' := mat (R F (dil a ℓ' h1).symm)
  have hD'D : D' * D = 1 := by
    simp only [D, D', ← mat_comp, R_comp, LinearEquiv.symm_trans_self, R_refl, mat_id]
  have hDinv : D⁻¹ = D' := Matrix.inv_eq_left_inv hD'D
  have hDunit : IsUnit D :=
    (Matrix.isUnit_iff_isUnit_det D).mpr (Matrix.isUnit_det_of_left_inverse hD'D)
  have hconj : ∀ t, D⁻¹ * U t * D = U (2 * t) := by
    intro t
    rw [hDinv]
    simp only [D, D', U, ← mat_comp, R_comp, dil_conj]
  have hA2 : D⁻¹ * A * D = (2 : ℝ) • A :=
    conj_eq_two_of_exp A D hDunit (fun t => by rw [← hA, ← hA, hconj])
  have hchar : ((2 : ℝ) • A).charpoly = A.charpoly := by
    rw [← hA2]
    have := Matrix.charpoly_units_conj' hDunit.unit A
    simpa [Matrix.coe_units_inv] using this
  have hnil := pow_card_eq_zero_of_similar_two A hchar
  -- the polynomial
  let c := E ⟨F, self_mem F⟩
  let lam : (ι → ℝ) →ₗ[ℝ] ℝ := ev F v ∘ₗ E.symm.toLinearMap
  have hval : ∀ t, F (transv a ℓ hℓ t v) = lam (U t *ᵥ c) := by
    intro t
    have : U t *ᵥ c = E (R F (transv a ℓ hℓ t) ⟨F, self_mem F⟩) := by
      simp only [U, mat, c, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    rw [this]; simp [lam, ev]
  let N := Fintype.card ι
  refine ⟨∑ k ∈ Finset.range N, C (lam ((A ^ k) *ᵥ c) / k.factorial) * X ^ k, ?_, ?_⟩
  · rw [← hcard]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [mem_degreeLT]
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.mp hk
  · intro t
    rw [hval, hA, exp_smul_nilpotent A hnil, Matrix.sum_mulVec, map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, map_smul, smul_eq_mul]
    simp only [eval_mul, eval_C, eval_X_pow]
    ring

/-- **Polynomiality on every affine line not through the origin.** -/
theorem line_poly (hOP : Cited.OneParameterGroup) {F : (V n) → ℝ} (hF : Continuous F)
    [FiniteDimensional ℝ (WF F)] (p a : V n) (ha : a ≠ 0) (hp : p ∉ Submodule.span ℝ {a}) :
    ∃ q ∈ degreeLT ℝ (Module.finrank ℝ (WF F)), ∀ s, F (p + s • a) = q.eval s := by
  obtain ⟨f, hfp, hfa⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  have hfa' : f a = 0 := by
    have : f a ∈ (Submodule.span ℝ {a}).map f := ⟨a, Submodule.mem_span_singleton_self a, rfl⟩
    rw [hfa] at this; exact this
  have hna : a ∉ (⊥ : Submodule ℝ (V n)) := by simpa using ha
  obtain ⟨g, hga, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hna inferInstance
  let ℓ : Module.Dual ℝ (V n) := (f p)⁻¹ • f
  let ℓ' : Module.Dual ℝ (V n) := (g a)⁻¹ • g
  have hℓ : ℓ a = 0 := by simp [ℓ, hfa']
  have h1 : ℓ' a = 1 := by simp [ℓ', hga]
  have hℓp : ℓ p = 1 := by simp [ℓ, hfp]
  obtain ⟨q, hq, hqe⟩ := transv_poly hOP hF a ℓ ℓ' hℓ h1 p
  exact ⟨q, hq, fun s => by rw [← hqe s, transv_apply, hℓp, mul_one]⟩

/-! ### From lines to a global polynomial -/

/-- The open box `(1,2)ⁿ`. -/
def box (n : ℕ) : Set (V n) := {p | ∀ i, p i ∈ Set.Ioo (1 : ℝ) 2}

theorem box_open (n : ℕ) : IsOpen (box n) := by
  have : box n = ⋂ i, (fun p : V n => p i) ⁻¹' Set.Ioo 1 2 := by ext; simp [box]
  rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

/-- **Tensor-product Lagrange interpolation** (cited): a function on the box which on every
coordinate line is a polynomial of degree `< N` agrees on the box with a polynomial. -/
def Cited.TensorLagrange : Prop :=
  ∀ (n N : ℕ) (f : (V n) → ℝ),
    (∀ p ∈ box n, ∀ i, ∃ q ∈ degreeLT ℝ N, ∀ s, f (p + s • Pi.single i 1) = q.eval s) →
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ p ∈ box n, f p = MvPolynomial.eval p P

/-- A polynomial restricted to an affine line is a polynomial in the parameter. -/
theorem mvpoly_line (P : MvPolynomial (Fin n) ℝ) (p w : V n) :
    ∃ r : ℝ[X], ∀ s, MvPolynomial.eval (p + s • w) P = r.eval s := by
  refine ⟨MvPolynomial.aeval (fun i => C (p i) + C (w i) * X) P, fun s => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, eval_mul, eval_add, eval_C,
      eval_X, hP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem single_not_mem_span {p : V n} (hn : 2 ≤ n) (hp : p ∈ box n) (i : Fin n) :
    p ∉ Submodule.span ℝ {(Pi.single i 1 : V n)} := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 e.symm⟩
  have := congrFun hc j
  simp [hj] at this
  have := (hp j).1; linarith

/-- **The comparison is a polynomial.** -/
theorem finite_comparison_polynomial (hOP : Cited.OneParameterGroup)
    (hTL : Cited.TensorLagrange) (hn : 2 ≤ n) {F : (V n) → ℝ} (hF : Continuous F)
    [FiniteDimensional ℝ (WF F)] :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ v, F v = MvPolynomial.eval v P := by
  obtain ⟨P, hP⟩ := hTL n (Module.finrank ℝ (WF F)) F fun p hp i =>
    line_poly hOP hF p _ (by simp) (single_not_mem_span hn hp i)
  refine ⟨P, ?_⟩
  -- a point of the box off a given line
  let c : V n := fun _ => 3 / 2
  let c' : V n := c + (1 / 4 : ℝ) • Pi.single ⟨0, by omega⟩ 1
  have hc : c ∈ box n := fun i => by norm_num [c]
  have hc' : c' ∈ box n := fun i => by
    by_cases h : i = ⟨0, by omega⟩
    · subst h; norm_num [c', c]
    · simp [c', c, Pi.single_apply, h]; norm_num
  have key : ∀ q : V n, q ≠ 0 → F q = MvPolynomial.eval q P := by
    intro q hq
    obtain ⟨p, hpbox, hpq⟩ : ∃ p ∈ box n, p ∉ Submodule.span ℝ {q} := by
      by_cases h : c ∈ Submodule.span ℝ {q}
      · refine ⟨c', hc', fun h' => ?_⟩
        have hsub : (1 / 4 : ℝ) • (Pi.single ⟨0, by omega⟩ 1 : V n) ∈ Submodule.span ℝ {q} := by
          have := Submodule.sub_mem _ h' h; simpa [c'] using this
        have hs : (Pi.single ⟨0, by omega⟩ 1 : V n) ∈ Submodule.span ℝ {q} := by
          have := Submodule.smul_mem _ (4 : ℝ) hsub
          rwa [smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul] at this
        -- then c ∈ span{e₀}, contradicting `single_not_mem_span`
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hs
        have hb0 : b ≠ 0 := by rintro rfl; have := congrFun hb ⟨0, by omega⟩; simp at this
        refine single_not_mem_span hn hc ⟨0, by omega⟩ (Submodule.mem_span_singleton.mpr
          ⟨a / b, ?_⟩)
        rw [← hb, smul_smul, div_mul_cancel₀ a hb0, ha]
      · exact ⟨c, hc, h⟩
    have hw : q - p ≠ 0 := by
      intro h; apply hpq; rw [sub_eq_zero] at h; rw [← h]; exact Submodule.mem_span_singleton_self q
    have hpw : p ∉ Submodule.span ℝ {q - p} := by
      intro h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
      have ha1 : a + 1 ≠ 0 := by
        intro h0
        have : a = -1 := by linarith
        rw [this, neg_one_smul, neg_sub, sub_eq_self] at ha
        exact hq ha
      apply hpq
      refine Submodule.mem_span_singleton.mpr ⟨a / (a + 1), ?_⟩
      have : (a + 1) • p = a • q := by linear_combination (norm := module) -ha
      rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← this, smul_smul, inv_mul_cancel₀ ha1, one_smul]
    obtain ⟨r, -, hr⟩ := line_poly hOP hF p (q - p) hw hpw
    obtain ⟨r', hr'⟩ := mvpoly_line P p (q - p)
    have hrr : r = r' := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hopen : IsOpen ((fun s : ℝ => p + s • (q - p)) ⁻¹' box n) :=
        (box_open n).preimage (by fun_prop)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using hpbox)
      refine Set.Infinite.mono (s := Set.Ioo (-ε) ε) ?_ (Set.Ioo_infinite (by linarith))
      intro s hs
      have hsb : p + s • (q - p) ∈ box n := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)
      show r.eval s = r'.eval s
      rw [← hr, ← hr', hP _ hsb]
    have := hr 1
    rw [hrr, ← hr' 1, one_smul, add_sub_cancel] at this
    exact this
  -- the origin, by continuity
  have hPc : Continuous fun v => MvPolynomial.eval v P := MvPolynomial.continuous_eval P
  have hdense : Dense ({0}ᶜ : Set (V n)) := by
    haveI : Nontrivial (V n) := ⟨⟨Pi.single ⟨0, by omega⟩ 1, 0, by simp⟩⟩
    exact dense_compl_singleton 0
  intro v
  exact congrFun (Continuous.ext_on hdense hF hPc fun q hq => key q hq) v

/-! ### Homogeneous degree -/

/-- A polynomial equal to `c tᵐ` (`c ≠ 0`) for all `t > 0` forces `m` to be the order of vanishing
of the polynomial at `0`, a natural number. -/
theorem rpow_degree_nat (r : ℝ[X]) (c m : ℝ) (hc : c ≠ 0)
    (h : ∀ t : ℝ, 0 < t → r.eval t = c * t ^ m) : m = (r.rootMultiplicity 0 : ℝ) := by
  have hr : r ≠ 0 := by
    rintro rfl; have := h 1 one_pos; simp at this; exact hc this.symm
  obtain ⟨r₁, hfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr 0
  set μ := r.rootMultiplicity 0
  have hr₁0 : r₁.eval 0 ≠ 0 := by
    intro h0; apply hndvd; rw [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero]; exact h0
  have hrel : ∀ t : ℝ, 0 < t → r₁.eval t = c * t ^ (m - μ) := by
    intro t ht
    have := h t ht
    rw [hfac, map_zero, sub_zero, eval_mul, eval_pow, eval_X] at this
    rw [Real.rpow_sub ht, Real.rpow_natCast]
    field_simp
    linarith [this]
  have hcont : Filter.Tendsto (fun t => r₁.eval t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (r₁.eval 0)) :=
    (r₁.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  by_contra hne
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
  · -- `m < μ`: `c = r₁(t) t^{μ − m} → 0`
    have hpos : 0 < (μ : ℝ) - m := by linarith
    have hlim : Filter.Tendsto (fun t : ℝ => r₁.eval t * t ^ ((μ : ℝ) - m))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (r₁.eval 0 * 0)) := by
      refine hcont.mul ?_
      have := (Real.continuousAt_rpow_const 0 ((μ : ℝ) - m) (Or.inr hpos.le)).tendsto
      rw [Real.zero_rpow hpos.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hconst : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), r₁.eval t * t ^ ((μ : ℝ) - m) = c := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hrel t ht, mul_assoc, ← Real.rpow_add ht]; simp
    rw [mul_zero] at hlim
    have := tendsto_nhds_unique (hlim.congr' hconst) tendsto_const_nhds
    exact hc this.symm
  · -- `m > μ`: `r₁(t) = c t^{m − μ} → 0`
    have hlim : Filter.Tendsto (fun t : ℝ => c * t ^ (m - μ)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (c * 0)) := by
      refine tendsto_const_nhds.mul ?_
      have := (Real.continuousAt_rpow_const 0 (m - μ) (Or.inr hgt.le)).tendsto
      rw [Real.zero_rpow hgt.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : (fun t => r₁.eval t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun t => c * t ^ (m - μ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht; exact hrel t ht
    rw [mul_zero] at hlim
    exact hr₁0 (tendsto_nhds_unique (hcont.congr' hev) hlim)

/-- **Lemma «Finite comparison data are polynomial»** (lem:qegglfinitepolynomial). Let `n ≥ 2`
and `F : ℝⁿ → ℝ` be continuous with `W_F` finite-dimensional. Then `F` is a polynomial. If moreover
`F ≠ 0` and `F(tv) = tᵐ F(v)` for all `t > 0` with `m > 0`, then `m` is a natural number `k`, `F` is
a homogeneous polynomial of degree `k`, and `F(v)` is the `k`-th Taylor coefficient of `t ↦ F(tv)`
at `0` (its first nonzero germ): `d^k/dt^k F(tv)|₀ = k! F(v)`. -/
theorem finite_comparison_data_polynomial (hOP : Cited.OneParameterGroup)
    (hTL : Cited.TensorLagrange) (hn : 2 ≤ n) {F : (V n) → ℝ} (hF : Continuous F)
    [FiniteDimensional ℝ (WF F)] :
    (∃ P : MvPolynomial (Fin n) ℝ, ∀ v, F v = MvPolynomial.eval v P) ∧
    (∀ m : ℝ, 0 < m → F ≠ 0 → (∀ t : ℝ, 0 < t → ∀ v, F (t • v) = t ^ m * F v) →
      ∃ k : ℕ, (k : ℝ) = m ∧ ∃ Q : MvPolynomial (Fin n) ℝ, Q.IsHomogeneous k ∧
        (∀ v, F v = MvPolynomial.eval v Q) ∧
        ∀ v, iteratedDeriv k (fun t : ℝ => F (t • v)) (0 : ℝ) = k.factorial * F v) := by
  obtain ⟨P, hP⟩ := finite_comparison_polynomial hOP hTL hn hF
  refine ⟨⟨P, hP⟩, fun m hm hF0 hhom => ?_⟩
  -- the degree is an integer
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hF0
  obtain ⟨r₀, hr₀⟩ := mvpoly_line P 0 v₀
  have hk := rpow_degree_nat r₀ (F v₀) m hv₀ fun t ht => by
    rw [← hr₀, zero_add, ← hP, hhom t ht, mul_comm]
  set k := r₀.rootMultiplicity 0
  -- `F` is the degree-`k` homogeneous component of `P`
  have hcomp : ∀ v, F v = MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) := by
      intro v
      set M := P.totalDegree + k + 1
      have hsum : ∀ w, MvPolynomial.eval w P =
          ∑ d ∈ Finset.range M, MvPolynomial.eval w (MvPolynomial.homogeneousComponent d P) := by
        intro w
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
        rw [map_sum]
        refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun d _ hd => ?_
        rw [Finset.mem_range, not_lt] at hd
        rw [MvPolynomial.homogeneousComponent_eq_zero d P (by omega), map_zero]
      let rv : ℝ[X] := ∑ d ∈ Finset.range M,
        C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent d P)) * X ^ d
      have hrv : ∀ t : ℝ, 0 < t → rv.eval t = (C (F v) * X ^ k).eval t := by
        intro t ht
        have h1 : F (t • v) = t ^ m * F v := hhom t ht v
        rw [hP, hsum, hk, Real.rpow_natCast] at h1
        simp only [rv, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
        rw [mul_comm (F v), ← h1]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [(MvPolynomial.homogeneousComponent_isHomogeneous d P).eval_smul, mul_comm]
      have heq : rv = C (F v) * X ^ k := by
        apply Polynomial.eq_of_infinite_eval_eq
        exact Set.Infinite.mono (fun t ht => hrv t ht) (Set.Ioi_infinite 0)
      have := congrArg (fun q => q.coeff k) heq
      simp only [rv, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul, coeff_X_pow,
        if_true, mul_one] at this
      simp only [mul_ite, mul_one, mul_zero] at this
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))] at this
      exact this.symm
  refine ⟨k, hk.symm, MvPolynomial.homogeneousComponent k P,
    MvPolynomial.homogeneousComponent_isHomogeneous k P, hcomp, ?_⟩
  · intro v
    have hQ := MvPolynomial.homogeneousComponent_isHomogeneous k P
    have hline : (fun t : ℝ => F (t • v)) = fun t => F v * t ^ k := by
      funext t
      rw [hcomp, hcomp v, hQ.eval_smul, mul_comm]
    have hfact : ∀ j : ℕ, (∏ i ∈ Finset.range j, ((j : ℝ) - i)) = j.factorial := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.prod_range_succ', Nat.factorial_succ]
        push_cast
        rw [← ih]
        simp only [add_sub_add_right_eq_sub, sub_zero]
        ring
    rw [hline, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_pow, hfact,
      Nat.sub_self, pow_zero, mul_one, mul_comm]

end QEG.PaperI.FinPoly

end
