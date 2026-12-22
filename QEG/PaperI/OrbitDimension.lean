module

public import QEG.PaperI.Rigidity
public import QEG.PaperI.Closure
public import QEG.PaperI.PrimitiveBlock
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paper I, Lemma «Moduli rigidity of grade two» (l. 1157-1210): the orbits

* (i) `symmetric_rigid`: the symmetric forms are a finite union of congruence orbits, so the quadratic level is rigid (`Rigid`) and carries no coupling (`symmetric_no_coupling`).
* (ii) `orbit_dimension`: an orbit of forms of degree `r` lies in the image of `Mat_n` by a smooth map, so its dimension is at most `n²`. For `r ≥ 4` this is less than the dimension of the
  level, so no orbit is open (`no_open_orbit`) and countably many orbits do not cover it (`uncountably_many_orbits`). The dimension is the Hausdorff dimension; no theorem is cited.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix Set Topology

/-! ### (i) -/

/-- symmetric matrices -/
abbrev SymMat (n : ℕ) : Type := {G : Matrix (Fin n) (Fin n) ℝ // Gᵀ = G}

/-- change of chart on symmetric forms, `G ↦ g⁻ᵀ G g⁻¹` -/
instance (n : ℕ) : MulAction (Matrix (Fin n) (Fin n) ℝ)ˣ (SymMat n) where
  smul g G := ⟨(g⁻¹).1ᵀ * G.1 * (g⁻¹).1, by rw [transpose_mul, transpose_mul, transpose_transpose, G.2, mul_assoc]⟩
  one_smul G := Subtype.ext (by show ((1 : (Matrix (Fin n) (Fin n) ℝ)ˣ)⁻¹).1ᵀ * G.1 * ((1 : (Matrix (Fin n) (Fin n) ℝ)ˣ)⁻¹).1 = G.1; simp)
  mul_smul g h G := Subtype.ext (by
    show ((g * h)⁻¹).1ᵀ * G.1 * ((g * h)⁻¹).1 = (g⁻¹).1ᵀ * ((h⁻¹).1ᵀ * G.1 * (h⁻¹).1) * (g⁻¹).1
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]; simp only [mul_assoc])

theorem symMat_smul {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) (G : SymMat n) : (g • G).1 = (g⁻¹).1ᵀ * G.1 * (g⁻¹).1 := rfl

/-- the diagonal form with entries `0, ±1` -/
noncomputable def signForm {n : ℕ} (w : Fin n → SignType) : SymMat n := ⟨Matrix.diagonal fun i => ((w i : SignType) : ℝ), diagonal_transpose _⟩

/-- **Sylvester**: every symmetric form is in the orbit of one of the `3ⁿ` diagonal forms with entries `0, ±1` -/
theorem sylvester_orbit {n : ℕ} (G : SymMat n) : ∃ w : Fin n → SignType, G ∈ MulAction.orbit (Matrix (Fin n) (Fin n) ℝ)ˣ (signForm w) := by
  classical
  have hH : G.1.IsHermitian := by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, G.2]
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hU2 : Uᵀ * U = 1 := mul_eq_one_comm.1 hU1
  have hspec : G.1 = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    simpa [Function.comp_def] using h
  let d : Fin n → ℝ := fun i => if hH.eigenvalues i = 0 then 1 else Real.sqrt |hH.eigenvalues i|
  have hd : ∀ i, d i ≠ 0 := fun i => by
    by_cases h : hH.eigenvalues i = 0
    · simp [d, h]
    · simp [d, h]
  have hdd : ∀ i, d i * ((SignType.sign (hH.eigenvalues i) : SignType) : ℝ) * d i = hH.eigenvalues i := fun i => by
    by_cases h : hH.eigenvalues i = 0
    · simp [h]
    · have h1 : d i * d i = |hH.eigenvalues i| := by simp only [d, h, ite_false]; exact Real.mul_self_sqrt (abs_nonneg _)
      calc _ = ((SignType.sign (hH.eigenvalues i) : SignType) : ℝ) * (d i * d i) := by ring
        _ = _ := by rw [h1]; exact sign_mul_abs _
  let g : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨U * Matrix.diagonal fun i => (d i)⁻¹, Matrix.diagonal d * Uᵀ, by
      rw [mul_assoc, ← mul_assoc (Matrix.diagonal _), diagonal_mul_diagonal]
      simp [hd, hU1], by
      rw [mul_assoc, ← mul_assoc Uᵀ, hU2, one_mul, diagonal_mul_diagonal]
      simp [hd]⟩
  refine ⟨fun i => SignType.sign (hH.eigenvalues i), g, Subtype.ext ?_⟩
  show (Matrix.diagonal d * Uᵀ)ᵀ * Matrix.diagonal _ * (Matrix.diagonal d * Uᵀ) = G.1
  rw [transpose_mul, transpose_transpose, diagonal_transpose, mul_assoc U, mul_assoc U, ← mul_assoc (Matrix.diagonal d * _), diagonal_mul_diagonal, diagonal_mul_diagonal, ← mul_assoc]
  simp only [hdd]
  exact hspec.symm

/-- **(i) The quadratic level is rigid** -/
theorem symmetric_rigid (n : ℕ) : Rigid (Matrix (Fin n) (Fin n) ℝ)ˣ (univ : Set (SymMat n)) := by
  classical
  refine ⟨Finset.univ.image signForm, fun G _ => ?_⟩
  obtain ⟨w, hw⟩ := sylvester_orbit G
  simp only [mem_iUnion]
  exact ⟨signForm w, by simp, hw⟩

/-- **(i) It carries no coupling** -/
theorem symmetric_no_coupling (n : ℕ) : ¬ CarriesCoupling (Matrix (Fin n) (Fin n) ℝ)ˣ (univ : Set (SymMat n)) := rigid_no_coupling _ (symmetric_rigid n)

/-! ### (ii) -/
variable {n r : ℕ}

/-- a form is determined by its values -/
theorem symPoly_injective {v : Sym (Fin n) r → ℝ} (h : ∀ x, symPoly v x = 0) : v = 0 := by
  classical
  let P : MvPolynomial (Fin n) ℝ := ∑ m : Sym (Fin n) r, MvPolynomial.monomial (Multiset.toFinsupp (m : Multiset (Fin n))) (v m)
  have hP : P = 0 := MvPolynomial.funext fun x => by
    rw [map_zero, ← h x]
    simp only [P, map_sum, symPoly, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.prod_multiset_map_count]
    simp [Finsupp.prod, Multiset.toFinsupp_support]
  funext m
  have h1 := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (Multiset.toFinsupp (m : Multiset (Fin n)))) hP
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
  rw [Finset.sum_eq_single m (fun k _ hk => if_neg fun e => hk (Sym.coe_injective (Multiset.toFinsupp.injective e))) (by simp), if_pos rfl] at h1
  exact h1

/-- evaluation at a point, as a functional of the coefficients -/
def evalForm (x : Fin n → ℝ) : (Sym (Fin n) r → ℝ) →ₗ[ℝ] ℝ where
  toFun v := symPoly v x
  map_add' v w := by simp [symPoly, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [symPoly, Finset.mul_sum, mul_assoc]

/-- each coefficient is a finite combination of values -/
theorem coefficient_values (m : Sym (Fin n) r) : ∃ c : (Fin n → ℝ) →₀ ℝ, ∀ w : Sym (Fin n) r → ℝ, w m = c.sum fun x a => a * symPoly w x := by
  have hs : Submodule.span ℝ (range (evalForm (n := n) (r := r))) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    by_contra h
    push Not at h
    exact hz (symPoly_injective fun x => h _ ⟨x, rfl⟩)
  have hm : (LinearMap.proj m : (Sym (Fin n) r → ℝ) →ₗ[ℝ] ℝ) ∈ Submodule.span ℝ (range (evalForm (n := n) (r := r))) := hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hm
  refine ⟨c, fun w => ?_⟩
  have h := congrArg (fun f : (Sym (Fin n) r → ℝ) →ₗ[ℝ] ℝ => f w) hc
  simp only [LinearMap.proj_apply] at h
  rw [← h]
  simp [Finsupp.sum, evalForm]

theorem symPoly_contDiff (v : Sym (Fin n) r → ℝ) (x : Fin n → ℝ) : ContDiff ℝ 1 fun g : Fin n → Fin n → ℝ => symPoly v (Matrix.mulVec (Matrix.of g) x) := by
  unfold symPoly
  refine ContDiff.sum fun m _ => contDiff_const.mul ?_
  have h : ∀ i, ContDiff ℝ 1 fun g : Fin n → Fin n → ℝ => Matrix.mulVec (Matrix.of g) x i := fun i => by
    simp only [mulVec, dotProduct, of_apply]
    fun_prop
  induction (m : Multiset (Fin n)) using Multiset.induction_on with
  | empty => simpa using contDiff_const
  | cons i s ih => simpa using (h i).mul ih

/-- **(ii) An orbit is in the image of `Mat_n` by a smooth map** -/
theorem orbit_image (v : Sym (Fin n) r → ℝ) : ∃ γ : (Fin n → Fin n → ℝ) → (Sym (Fin n) r → ℝ), ContDiff ℝ 1 γ ∧ {w | FormCong w v} ⊆ range γ := by
  choose c hc using coefficient_values (n := n) (r := r)
  refine ⟨fun g m => (c m).sum fun x a => a * symPoly v (Matrix.mulVec (Matrix.of g) x), contDiff_pi.2 fun m => ?_, ?_⟩
  · simp only [Finsupp.sum]
    exact ContDiff.sum fun x _ => contDiff_const.mul (symPoly_contDiff v x)
  · rintro w ⟨g, -, hg⟩
    refine ⟨g, funext fun m => ?_⟩
    rw [hc m w]
    simp only [hg]
    rfl

/-- **(ii) Every orbit has dimension at most `n²`** -/
theorem orbit_dimension (v : Sym (Fin n) r → ℝ) : dimH {w | FormCong w v} ≤ (n ^ 2 : ℕ) := by
  obtain ⟨γ, hγ, hs⟩ := orbit_image v
  refine (dimH_mono hs).trans ((hγ.differentiable one_ne_zero).dimH_range_le.trans (le_of_eq ?_))
  congr 1
  simp [Module.finrank_pi_fintype, sq]

theorem level_finrank : Module.finrank ℝ (Sym (Fin n) r → ℝ) = (n + r - 1).choose r := by
  rw [Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- **(ii) No orbit is open** (it has empty interior) -/
theorem no_open_orbit (hn : 2 ≤ n) (hr : 4 ≤ r) (v : Sym (Fin n) r → ℝ) : interior {w | FormCong w v} = ∅ := by
  by_contra h
  have h1 := Real.dimH_of_nonempty_interior (ne_empty_iff_nonempty.1 h)
  have h2 := orbit_dimension v
  rw [h1, level_finrank] at h2
  exact absurd (level_dimension n r hn hr) (not_lt.2 (by exact_mod_cast h2))

/-- **(ii) Countably many orbits do not cover the level** -/
theorem uncountably_many_orbits (hn : 2 ≤ n) (hr : 4 ≤ r) (S : Set (Sym (Fin n) r → ℝ)) (hS : S.Countable) : ∃ w, ∀ v ∈ S, ¬ FormCong w v := by
  by_contra h
  push Not at h
  have h1 : (univ : Set (Sym (Fin n) r → ℝ)) ⊆ ⋃ v ∈ S, {w | FormCong w v} := fun w _ => by
    obtain ⟨v, hv, hw⟩ := h w
    simp only [mem_iUnion]; exact ⟨v, hv, hw⟩
  have h2 := dimH_mono h1
  rw [dimH_bUnion hS, Real.dimH_univ_eq_finrank, level_finrank] at h2
  have h3 : (((n + r - 1).choose r : ℕ) : ENNReal) ≤ (n ^ 2 : ℕ) := h2.trans (iSup₂_le fun v _ => orbit_dimension v)
  exact absurd (level_dimension n r hn hr) (not_lt.2 (by exact_mod_cast h3))

end QEG.PaperI
