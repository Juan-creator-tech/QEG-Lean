module

public import QEG.PaperI.OrbitDimension

/-!
# Paper I, Lemma «Moduli rigidity of grade two», (ii): the invariants (l. 1170-1200)

* `Cited.Rosenlicht`: Rosenlicht's theorem, as the text cites it: if the orbits have dimension at most `d`, there are `dim Sym^r V* − d` algebraically independent invariant rational
  functions with real coefficients.
* `invariants_exist`: with `orbit_dimension`, the transcendence degree is at least `C(n+r−1, r) − n² ≥ 1`.
* `coupling_of_rosenlicht`: a nonconstant invariant is continuous and nowhere locally constant on the dense open set where it is regular. This was the content of the citation
  `Cited.RosenlichtCoupling`, now derived.
* `level_carries_coupling`: the level of grade `r ≥ 4` carries a coupling in the sense of the definition (`CarriesCoupling`), for the action of `GL(V)` by changes of chart.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix Set Topology MvPolynomial

variable {n r : ℕ}

/-- the polynomials in the coefficients of a form -/
abbrev CoefPoly (n r : ℕ) : Type := MvPolynomial (Sym (Fin n) r) ℝ

/-- `num/den` is invariant under changes of chart -/
def InvariantQuotient (p q : CoefPoly n r) : Prop := ∀ v w : Sym (Fin n) r → ℝ, FormCong w v → eval w p * eval v q = eval v p * eval w q

/-- **Rosenlicht's theorem** (Rosenlicht 1956; Popov–Vinberg 1994, Thm. 2.3 and Cor.), for the action of `GL(V)` on the forms of degree `r`, with the invariants taken with real
coefficients. Cited. The citation includes the passage from the complexified action to real coefficients (l. 1194-1197): the action is defined over `ℝ`, so the conjugate of an
invariant is an invariant. -/
def Cited.Rosenlicht : Prop :=
  ∀ n r d : ℕ, (∀ v : Sym (Fin n) r → ℝ, dimH {w | FormCong w v} ≤ d) →
    ∃ p q : Fin ((n + r - 1).choose r - d) → CoefPoly n r, (∀ i, q i ≠ 0) ∧ (∀ i, InvariantQuotient (p i) (q i)) ∧
      AlgebraicIndependent ℝ fun i => (algebraMap (CoefPoly n r) (FractionRing (CoefPoly n r)) (p i)) / algebraMap (CoefPoly n r) (FractionRing (CoefPoly n r)) (q i)

/-- **The transcendence degree of the invariants is at least `C(n+r−1, r) − n² ≥ 1`** -/
theorem invariants_exist (hR : Cited.Rosenlicht) (hn : 2 ≤ n) (hr : 4 ≤ r) : 1 ≤ (n + r - 1).choose r - n ^ 2 ∧
    ∃ p q : Fin ((n + r - 1).choose r - n ^ 2) → CoefPoly n r, (∀ i, q i ≠ 0) ∧ (∀ i, InvariantQuotient (p i) (q i)) ∧
      AlgebraicIndependent ℝ fun i => (algebraMap (CoefPoly n r) (FractionRing (CoefPoly n r)) (p i)) / algebraMap (CoefPoly n r) (FractionRing (CoefPoly n r)) (q i) :=
  ⟨by have := level_dimension n r hn hr; omega, hR n r _ orbit_dimension⟩

/-- a polynomial that vanishes near a point is zero -/
theorem poly_zero_of_eventually {σ : Type} [Fintype σ] (p : MvPolynomial σ ℝ) (v : σ → ℝ) (h : ∀ᶠ w in 𝓝 v, eval w p = 0) : p = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine MvPolynomial.funext_set (fun i => Metric.ball (v i) ε) (fun i => ?_) fun x hx => ?_
  · rw [Real.ball_eq_Ioo]; exact Ioo_infinite (by linarith)
  · rw [map_zero]
    refine hb x ?_
    rw [ball_pi _ hε]
    exact fun i hi => hx i hi

theorem poly_continuous {σ : Type} [Fintype σ] (p : MvPolynomial σ ℝ) : Continuous fun v : σ → ℝ => eval v p := MvPolynomial.continuous_eval p

/-- the locus where a nonzero polynomial does not vanish is open and dense -/
theorem regular_dense {σ : Type} [Fintype σ] {q : MvPolynomial σ ℝ} (hq : q ≠ 0) : IsOpen {v : σ → ℝ | eval v q ≠ 0} ∧ Dense {v : σ → ℝ | eval v q ≠ 0} := by
  refine ⟨isOpen_ne_fun (poly_continuous q) continuous_const, fun v => ?_⟩
  by_contra h
  rw [mem_closure_iff_frequently, Filter.not_frequently] at h
  exact hq (poly_zero_of_eventually q v (h.mono fun w hw => not_not.1 hw))

/-- **A nonconstant rational function is nowhere locally constant where it is regular** (l. 1178-1180) -/
theorem nowhere_locally_constant {σ : Type} [Fintype σ] (p q : MvPolynomial σ ℝ) (hnc : ∀ k : ℝ, p ≠ C k * q) (v : σ → ℝ) (hv : eval v q ≠ 0) :
    ¬ ∀ᶠ w in 𝓝 v, eval w p / eval w q = eval v p / eval v q := fun hloc => by
  have hq : q ≠ 0 := fun h => hv (by rw [h, map_zero])
  refine hnc (eval v p / eval v q) (sub_eq_zero.1 (poly_zero_of_eventually _ v ?_))
  filter_upwards [hloc, (regular_dense hq).1.mem_nhds hv] with w h2 h3
  have h4 := (div_eq_iff h3).1 h2
  simp [h4]

/-- **A nonconstant invariant is a coupling**: what `Cited.RosenlichtCoupling` cited is a consequence of Rosenlicht's theorem -/
theorem coupling_of_rosenlicht (hR : Cited.Rosenlicht) : Cited.RosenlichtCoupling := by
  intro n r hn hr _
  obtain ⟨h1, p, q, hq, hinv, hind⟩ := invariants_exist hR hn hr
  let i : Fin ((n + r - 1).choose r - n ^ 2) := ⟨0, h1⟩
  obtain ⟨hUo, hUd⟩ := regular_dense (hq i)
  refine ⟨fun v => eval v (p i) / eval v (q i), {v | eval v (q i) ≠ 0}, hUo, hUd,
    (poly_continuous _).continuousOn.div (poly_continuous _).continuousOn fun v hv => hv, fun v hv hloc => ?_, fun g hg v hv w hw hx => ?_⟩
  · -- locally constant: `p = k q` as polynomials, and the quotient would be algebraic
    set k := eval v (p i) / eval v (q i)
    have h0 : p i - C k * q i = 0 := poly_zero_of_eventually _ v (by
      filter_upwards [hloc, hUo.mem_nhds hv] with w h2 h3
      have h4 : eval w (p i) = k * eval w (q i) := (div_eq_iff h3).1 h2
      simp [h4])
    have h5 : algebraMap (CoefPoly n r) (FractionRing (CoefPoly n r)) (p i) / algebraMap (CoefPoly n r) (FractionRing (CoefPoly n r)) (q i)
        = algebraMap ℝ (FractionRing (CoefPoly n r)) k := by
      have h6 : algebraMap (CoefPoly n r) (FractionRing (CoefPoly n r)) (q i) ≠ 0 := by
        simpa using (IsFractionRing.injective (CoefPoly n r) (FractionRing (CoefPoly n r))).ne (hq i)
      rw [div_eq_iff h6, sub_eq_zero.1 h0, map_mul, IsScalarTower.algebraMap_apply ℝ (CoefPoly n r) (FractionRing (CoefPoly n r))]
      rfl
    exact hind.transcendental i (by simp only [h5]; exact isAlgebraic_algebraMap k)
  · have h7 := hinv i v w ⟨g, hg, hx⟩
    show eval w (p i) / eval w (q i) = eval v (p i) / eval v (q i)
    rw [div_eq_div_iff hw hv]; exact h7

/-! ### the action of `GL(V)` on the coefficients -/

/-- the polynomial of a form -/
noncomputable def formPoly (v : Sym (Fin n) r → ℝ) : MvPolynomial (Fin n) ℝ := ∑ m : Sym (Fin n) r, monomial (Multiset.toFinsupp (m : Multiset (Fin n))) (v m)

theorem eval_formPoly (v : Sym (Fin n) r → ℝ) (x : Fin n → ℝ) : eval x (formPoly v) = symPoly v x := by
  classical
  simp only [formPoly, map_sum, symPoly, eval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.prod_multiset_map_count]
  simp [Finsupp.prod, Multiset.toFinsupp_support]

theorem toFinsupp_degree (m : Sym (Fin n) r) : (Multiset.toFinsupp (m : Multiset (Fin n))).degree = r := by
  have h := Finsupp.card_toMultiset (Multiset.toFinsupp (m : Multiset (Fin n)))
  rw [Multiset.toFinsupp_toMultiset] at h
  have hm : Multiset.card (m : Multiset (Fin n)) = r := m.2
  exact h.symm.trans hm

theorem formPoly_homogeneous (v : Sym (Fin n) r → ℝ) : (formPoly v).IsHomogeneous r :=
  IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ (toFinsupp_degree m)

/-- every homogeneous polynomial of degree `r` is a form -/
theorem exists_form {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous r) : ∃ w : Sym (Fin n) r → ℝ, ∀ x, symPoly w x = eval x p := by
  classical
  refine ⟨fun m => p.coeff (Multiset.toFinsupp (m : Multiset (Fin n))), fun x => ?_⟩
  rw [← eval_formPoly]
  congr 1
  ext d
  simp only [formPoly, coeff_sum, coeff_monomial]
  by_cases hd : d.degree = r
  · have hc : Multiset.card (Finsupp.toMultiset d) = r := by rw [Finsupp.card_toMultiset]; exact hd
    let m₀ : Sym (Fin n) r := ⟨Finsupp.toMultiset d, hc⟩
    have hm₀ : Multiset.toFinsupp (m₀ : Multiset (Fin n)) = d := by simp [m₀]
    refine (Finset.sum_eq_single m₀ (fun m _ hm => ite_eq_right fun e => hm (Subtype.ext ?_)) (by simp)).trans ?_
    · show (m : Multiset (Fin n)) = Finsupp.toMultiset d
      rw [← e]; simp
    · rw [ite_eq_left hm₀, hm₀]
  · have h0 : p.coeff d = 0 := by
      by_contra h; exact hd ((DFunLike.congr_fun (Finsupp.degree_eq_weight_one (R := ℕ)) d).trans (hp h))
    rw [h0]
    exact Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ((congrArg Finsupp.degree e).symm.trans (toFinsupp_degree m))

/-- a form in another chart is a form -/
theorem exists_pullback (g : Matrix (Fin n) (Fin n) ℝ) (v : Sym (Fin n) r → ℝ) : ∃ w : Sym (Fin n) r → ℝ, ∀ x, symPoly w x = symPoly v (g.mulVec x) := by
  let L : Fin n → MvPolynomial (Fin n) ℝ := fun i => ∑ j, C (g i j) * X j
  have hL : ∀ i, (L i).IsHomogeneous 1 := fun i => IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin n) (g i j)).mul (isHomogeneous_X ℝ j)
  have hp : (aeval L (formPoly v)).IsHomogeneous r := by simpa using (formPoly_homogeneous v).aeval L hL
  obtain ⟨w, hw⟩ := exists_form hp
  refine ⟨w, fun x => ?_⟩
  rw [hw, ← eval_formPoly v]
  have e : (eval x).comp (aeval L : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ).toRingHom = eval (g.mulVec x) := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
    simp [L, mulVec, dotProduct]
  exact congrArg (fun f : MvPolynomial (Fin n) ℝ →+* ℝ => f (formPoly v)) e

/-- the coefficients of the form in the chart changed by `g` -/
noncomputable def pullForm (g : Matrix (Fin n) (Fin n) ℝ) (v : Sym (Fin n) r → ℝ) : Sym (Fin n) r → ℝ := (exists_pullback g v).choose

theorem pullForm_eval (g : Matrix (Fin n) (Fin n) ℝ) (v : Sym (Fin n) r → ℝ) (x) : symPoly (pullForm g v) x = symPoly v (g.mulVec x) := (exists_pullback g v).choose_spec x

theorem form_ext {v w : Sym (Fin n) r → ℝ} (h : ∀ x, symPoly v x = symPoly w x) : v = w := by
  have : v - w = 0 := symPoly_injective fun x => by
    have : symPoly (v - w) x = symPoly v x - symPoly w x := (evalForm (r := r) x).map_sub v w
    rw [this, h, sub_self]
  exact sub_eq_zero.1 this

/-- the forms of degree `r`, with the action of `GL(V)` by changes of chart, `P ↦ P ∘ g⁻¹` -/
@[implicit_reducible] noncomputable def formAction (n r : ℕ) : MulAction (Matrix (Fin n) (Fin n) ℝ)ˣ (Sym (Fin n) r → ℝ) where
  smul g v := pullForm (g⁻¹).1 v
  one_smul v := form_ext fun x => by
    show symPoly (pullForm ((1 : (Matrix (Fin n) (Fin n) ℝ)ˣ)⁻¹).1 v) x = _
    rw [pullForm_eval]; simp
  mul_smul g h v := form_ext fun x => by
    show symPoly (pullForm ((g * h)⁻¹).1 v) x = symPoly (pullForm (g⁻¹).1 (pullForm (h⁻¹).1 v)) x
    rw [pullForm_eval, pullForm_eval, pullForm_eval, _root_.mul_inv_rev, Units.val_mul, mulVec_mulVec]

theorem pullForm_continuous (g : Matrix (Fin n) (Fin n) ℝ) : Continuous (pullForm (r := r) g) := by
  let L : (Sym (Fin n) r → ℝ) →ₗ[ℝ] (Sym (Fin n) r → ℝ) :=
    { toFun := pullForm g
      map_add' := fun v w => form_ext fun x => by
        have h1 := (evalForm (r := r) (g.mulVec x)).map_add v w
        have h2 := (evalForm (r := r) x).map_add (pullForm g v) (pullForm g w)
        exact (pullForm_eval g _ x).trans (h1.trans ((congrArg₂ (· + ·) (pullForm_eval g v x) (pullForm_eval g w x)).symm.trans h2.symm))
      map_smul' := fun c v => form_ext fun x => by
        have h1 := (evalForm (r := r) (g.mulVec x)).map_smul c v
        have h2 := (evalForm (r := r) x).map_smul c (pullForm g v)
        exact (pullForm_eval g _ x).trans (h1.trans ((congrArg (c • ·) (pullForm_eval g v x)).symm.trans h2.symm)) }
  exact L.continuous_of_finiteDimensional

theorem unit_det (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) : g.1.det ≠ 0 := by
  have := (Matrix.isUnit_iff_isUnit_det g.1).1 g.isUnit
  exact this.ne_zero

/-- **(ii) The level of grade `r ≥ 4` carries a coupling** (Definition l. 758), for the action of `GL(V)` -/
theorem level_carries_coupling (hR : Cited.Rosenlicht) (hn : 2 ≤ n) (hr : 4 ≤ r) :
    @CarriesCoupling (Matrix (Fin n) (Fin n) ℝ)ˣ _ (Sym (Fin n) r → ℝ) (formAction n r) _ univ := by
  classical
  let _ := formAction n r
  have hs : ∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) (v : Sym (Fin n) r → ℝ), g • v = pullForm (g⁻¹).1 v := fun _ _ => rfl
  have hcont : ∀ g : (Matrix (Fin n) (Fin n) ℝ)ˣ, Continuous fun v : Sym (Fin n) r → ℝ => g • v := fun g => pullForm_continuous _
  obtain ⟨c, U, hUo, hUd, hc, hnl, hinv⟩ := coupling_of_rosenlicht hR n r hn hr (level_dimension n r hn hr)
  have hinv' : ∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) v, v ∈ U → g • v ∈ U → c (g • v) = c v := fun g v hv hw =>
    hinv (g⁻¹).1 (unit_det _) v hv (g • v) hw fun x => by rw [hs, pullForm_eval]
  -- the invariant open set generated by `U`, and the invariant extended to it
  let U' : Set (Sym (Fin n) r → ℝ) := {v | ∃ g : (Matrix (Fin n) (Fin n) ℝ)ˣ, g • v ∈ U}
  let c' : (Sym (Fin n) r → ℝ) → ℝ := fun v => if h : ∃ g : (Matrix (Fin n) (Fin n) ℝ)ˣ, g • v ∈ U then c (h.choose • v) else 0
  have hc' : ∀ v (g : (Matrix (Fin n) (Fin n) ℝ)ˣ), g • v ∈ U → c' v = c (g • v) := fun v g hg => by
    have h : ∃ g : (Matrix (Fin n) (Fin n) ℝ)ˣ, g • v ∈ U := ⟨g, hg⟩
    simp only [c', dite_eq_left h]
    have h1 := hinv' (h.choose * g⁻¹) (g • v) hg (by rw [mul_smul, inv_smul_smul]; exact h.choose_spec)
    rwa [mul_smul, inv_smul_smul] at h1
  have hnear : ∀ v (g : (Matrix (Fin n) (Fin n) ℝ)ˣ), g • v ∈ U → ∀ᶠ w in 𝓝 v, g • w ∈ U := fun v g hg => (hcont g).continuousAt.eventually (hUo.mem_nhds hg)
  refine ⟨U', subset_univ _, isOpen_iff_mem_nhds.2 fun v ⟨g, hg⟩ => (hnear v g hg).mono fun w hw => ⟨g, hw⟩, fun g v ⟨h, hh⟩ => ⟨h * g⁻¹, by
    rw [mul_smul, inv_smul_smul]; exact hh⟩, c', fun v ⟨g, hg⟩ => ?_, fun g v ⟨h, hh⟩ => ?_, fun hall => ?_⟩
  · have h1 : ContinuousAt (fun w => c (g • w)) v := ContinuousAt.comp (f := fun w => g • w) (hc.continuousAt (hUo.mem_nhds hg)) (hcont g).continuousAt
    exact (h1.congr ((hnear v g hg).mono fun w hw => (hc' w g hw).symm)).continuousWithinAt
  · have h1 : (h * g⁻¹) • (g • v) ∈ U := by rw [mul_smul, inv_smul_smul]; exact hh
    rw [hc' _ _ h1, hc' v h hh, mul_smul, inv_smul_smul]
  · obtain ⟨u, hu⟩ := hUd.nonempty
    have h1 : ∀ w ∈ U, c' w = c w := fun w hw => by simpa using hc' w 1 (by simpa using hw)
    refine hnl u hu ?_
    filter_upwards [hall u ⟨1, by simpa using hu⟩, hUo.mem_nhds hu] with w h2 h3
    rw [← h1 w h3, ← h1 u hu, h2]

end QEG.PaperI
