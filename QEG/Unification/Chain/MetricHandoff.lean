module

public import QEG.Unification.Chain.StaticConstants
public import QEG.PaperIII.MetricContact

/-!
# The second metric contact `𝒟_G` (Paper III, Theorem 10.37 and 10.42)

**Starting points**: the return `α` of the phase line (`PhaseCarrier.returned`, `PhaseFast`), the homogeneous cell (`static_modulus`, `static_product`), the TT projector (`tt_projector`).

The returned datum has the amplitude `a = α`. In the direction `n` its energy on a strain `S` is `½ q²(1 − ⟨n n, S⟩)` (`datumE`, Lemma 10.36), and the comparison of the TT block is the Gram of the two records of the strain, its own
and that of the returned datum, `δ(P γ P)` for `γ = 1 + 2S` (Lemma 10.34).

* `mixed_leg`: the mixed derivative of `datumE` at the returned datum is `−a ⟨n n, S⟩`.
* `handoff_exchange`: eliminating the phase data of all the directions subtracts `a² C(S)`, `C` the comparison of the homogeneous cell; the directions have one weight from the postulate.
* `record_return`: `δ(P γ P) = P S + S P`, which is `2 S` on the TT block.
* `metric_contact`: the TT form is `1 + (58/15) α²`, the scalar source form `1 − α²/3`, and their quotient is `𝒟_G = 1 − (21/5) α²` up to `17 α⁴`; with it `𝒢 K_e = (3/5) 𝒟_G`.
* `reference_length`: in the units of the joint action the static product is the statement that the unit of length `L` is `L² = (5/24) α² ℓ²/𝒟_G`, `ℓ` the unit of the phase; it is no relation between `G_N` and `α` alone.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperI QEG.PaperII

local notation "S2'" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- the null record of a strain in the direction `n` -/
noncomputable def nullRec (S : Matrix (Fin 3) (Fin 3) ℝ) (n : S2') : ℝ := ∑ i, ∑ j, S i j * co i n * co j n

theorem nullRec_cont (S : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (nullRec S) := by
  have := continuous_co 0; have := continuous_co 1; have := continuous_co 2
  unfold nullRec; simp only [Fin.sum_univ_three]; fun_prop

/-- **The energy of the phase datum `q`** that propagates along `n`, on the strain `S` (Lemma 10.36) -/
noncomputable def datumE (S : Matrix (Fin 3) (Fin 3) ℝ) (n : S2') (q : ℝ) : ℝ := 1 / 2 * q ^ 2 * (1 - nullRec S n)

/-- **The mixed leg** at the returned datum `a`, along the datum `q` and the strain `S`; the second derivative along the datum is one. -/
theorem mixed_leg (S : Matrix (Fin 3) (Fin 3) ℝ) (n : S2') (a q : ℝ) :
    deriv (fun ε : ℝ => deriv (fun η : ℝ => datumE (ε • S) n (a + η * q)) 0) 0 = -(a * q * nullRec S n) ∧ deriv (fun η : ℝ => deriv (fun t : ℝ => datumE 0 n t) η) 0 = 1 := by
  have h1 : ∀ ε : ℝ, nullRec (ε • S) n = ε * nullRec S n := fun ε => by
    unfold nullRec; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∀ (S' : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ), HasDerivAt (fun t : ℝ => datumE S' n t) (t * (1 - nullRec S' n)) t := fun S' t => by
    have := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (1 - nullRec S' n)
    refine this.congr_deriv ?_; simp
  constructor
  · have h3 : (fun ε : ℝ => deriv (fun η : ℝ => datumE (ε • S) n (a + η * q)) 0) = fun ε => a * q - ε * (a * q * nullRec S n) := by
      funext ε
      have k1 : HasDerivAt (fun η : ℝ => a + η * q) q 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add a
      have k2 : HasDerivAt (fun t : ℝ => datumE (ε • S) n t) ((a + 0 * q) * (1 - nullRec (ε • S) n)) (a + 0 * q) := h2 _ _
      have := (k2.comp (0 : ℝ) k1).deriv
      refine this.trans ?_
      rw [h1]; ring
    rw [h3]
    simp
  · have h3 : (fun η : ℝ => deriv (fun t : ℝ => datumE 0 n t) η) = fun η => η := by
      funext η; rw [(h2 0 η).deriv]; simp [nullRec]
    rw [h3]; exact deriv_id 0

/-- the mean over the directions, with the weights of the cell -/
noncomputable def StaticCell.mean {𝒲 : World} (S : StaticCell 𝒲) (f : S2' → ℝ) : ℝ := (∫ n, S.weight n * f n ∂σ) / ∫ n, S.weight n ∂σ

/-- **The exchange through the phase data of all the directions** (Lemma 10.32): with the mixed leg `−a ⟨n n, E⟩` and the unit second derivative of `mixed_leg`, the least value over the data subtracts `a² C(E)` from the direct form `D`. -/
theorem handoff_exchange {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StaticCell 𝒲) (a D : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    IsLeast (Set.range fun q : C(S2', ℝ) => D / 2 - S.mean (fun n => a * q n * nullRec E n) + S.mean (fun n => q n ^ 2) / 2) ((D - a ^ 2 * comparison E) / 2) := by
  let n₀ : S2' := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hw : ∀ n, S.weight n = S.weight n₀ := fun n => one_factor (S.directions.single h𝒲) n n₀
  have hw0 := S.positive n₀
  have hσ : 0 < σu := by
    have h := comparison_sphere SE
    rw [comparison_SE] at h
    have h0 : 0 ≤ σu := measureReal_nonneg
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, div_zero] at h; norm_num at h
  have hm : ∀ f : S2' → ℝ, S.mean f = (∫ n, f n ∂σ) / σu := fun f => by
    unfold StaticCell.mean
    simp_rw [hw]
    rw [integral_const_mul, integral_const, smul_eq_mul]
    field_simp
  have hR : S.mean (fun n => nullRec E n ^ 2) = comparison E := by rw [hm, comparison_sphere]; rfl
  have hc := nullRec_cont E
  have key : ∀ q : C(S2', ℝ), D / 2 - S.mean (fun n => a * q n * nullRec E n) + S.mean (fun n => q n ^ 2) / 2 = (D - a ^ 2 * comparison E) / 2 + S.mean (fun n => (q n - a * nullRec E n) ^ 2) / 2 := fun q => by
    have hq := q.continuous
    have e : S.mean (fun n => (q n - a * nullRec E n) ^ 2) = S.mean (fun n => q n ^ 2) - 2 * S.mean (fun n => a * q n * nullRec E n) + a ^ 2 * S.mean (fun n => nullRec E n ^ 2) := by
      simp only [hm]
      have e1 : (fun n => (q n - a * nullRec E n) ^ 2) = fun n => q n ^ 2 - 2 * (a * q n * nullRec E n) + a ^ 2 * nullRec E n ^ 2 := funext fun n => by ring
      have i1 : Integrable (fun n => q n ^ 2) σ := integrable_cont (by fun_prop)
      have i2 : Integrable (fun n => 2 * (a * q n * nullRec E n)) σ := integrable_cont (by fun_prop)
      have i3 : Integrable (fun n => a ^ 2 * nullRec E n ^ 2) σ := integrable_cont (by fun_prop)
      have i4 : Integrable (fun n => q n ^ 2 - 2 * (a * q n * nullRec E n)) σ := i1.sub i2
      rw [e1, integral_add i4 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [e, hR]; ring
  refine ⟨⟨⟨fun n => a * nullRec E n, by fun_prop⟩, ?_⟩, ?_⟩
  · refine (key _).trans ?_
    have : S.mean (fun n => (a * nullRec E n - a * nullRec E n) ^ 2) = 0 := by rw [hm]; simp
    show _ + S.mean (fun n => (a * nullRec E n - a * nullRec E n) ^ 2) / 2 = _
    rw [this]; ring
  · rintro _ ⟨q, rfl⟩
    show _ ≤ D / 2 - S.mean (fun n => a * q n * nullRec E n) + S.mean (fun n => q n ^ 2) / 2
    rw [key]
    have : 0 ≤ S.mean (fun n => (q n - a * nullRec E n) ^ 2) := by rw [hm]; exact div_nonneg (integral_nonneg fun n => sq_nonneg _) hσ.le
    linarith

/-- the transverse projector -/
def trP (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec n n

/-- **The record of the returned datum** (Lemma 10.34): the first change of its transverse comparison `P γ P`, `γ = 1 + 2εS`, is `P S + S P` when `S` is transverse, and this is `2 S`. -/
theorem record_return {n : Fin 3 → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : Sᵀ = S) (h : S *ᵥ n = 0) (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ => (trP n * (1 + (2 * ε) • S) * trP n) i j) ((trP n * S + S * trP n) i j) 0 ∧ trP n * S + S * trP n = (2 : ℝ) • S := by
  have h1 : S * vecMulVec n n = 0 := by rw [mul_vecMulVec, h]; ext a b; simp [vecMulVec_apply]
  have h2 : vecMulVec n n * S = 0 := by rw [vecMulVec_mul, ← mulVec_transpose, hS, h]; ext a b; simp [vecMulVec_apply]
  have h3 : S * trP n = S := by unfold trP; rw [mul_sub, h1, mul_one, sub_zero]
  have h4 : trP n * S = S := by unfold trP; rw [sub_mul, h2, one_mul, sub_zero]
  have h5 : trP n * S + S * trP n = (2 : ℝ) • S := by rw [h3, h4, two_smul]
  refine ⟨?_, h5⟩
  have h6 : (fun ε : ℝ => (trP n * (1 + (2 * ε) • S) * trP n) i j) = fun ε => (trP n * trP n) i j + ε * (2 * S i j) := by
    funext ε
    rw [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, h4, h3]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h6, h5]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * S i j)).const_add ((trP n * trP n) i j)

/-- **The comparison of the TT block with the returned datum `a`**: the Gram of the records of the strain, its own and that of the datum. -/
def directTT (a : ℝ) (n : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := trace (S * S) + a ^ 2 * trace ((trP n * S + S * trP n) * (trP n * S + S * trP n))

/-- **The second metric contact**: the quotient of the scalar source form and the TT form after the exchange, on unit elements of the two lines -/
noncomputable def contactG (a : ℝ) : ℝ := (1 - a ^ 2 / 3) / (1 + 58 / 15 * a ^ 2)

/-- **The metric contact of the carrier** (Theorems 10.37 and 10.42), from the postulate. -/
theorem metric_contact {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲) :
    -- the TT form in the direction `n`: direct term, minus the exchange
    (∀ (n : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), Eᵀ = E → E *ᵥ n = 0 → trace E = 0 →
      IsLeast (Set.range fun q : C(S2', ℝ) => directTT A.returned n E / 2 - S.mean (fun k => A.returned * q k * nullRec E k) + S.mean (fun k => q k ^ 2) / 2) ((1 + 58 / 15 * A.returned ^ 2) * trace (E * E) / 2)) ∧
    -- the scalar source form: the direct contact has no scalar element, and the exchange is the only term
    (∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 → PaperIII.ttProj n 1 = 0) ∧
    (∀ E : Matrix (Fin 3) (Fin 3) ℝ, Eᵀ = E → traceFree E = 0 →
      IsLeast (Set.range fun q : C(S2', ℝ) => trace (E * E) / 2 - S.mean (fun k => A.returned * q k * nullRec E k) + S.mean (fun k => q k ^ 2) / 2) ((1 - A.returned ^ 2 / 3) * trace (E * E) / 2)) ∧
    -- the quotient
    |contactG A.returned - (1 - 21 / 5 * A.returned ^ 2)| ≤ 17 * A.returned ^ 4 ∧ 0.999776 ≤ contactG A.returned ∧ contactG A.returned ≤ 0.999777 ∧
    -- the completed static product
    ∃ κ : ℝ, 0 < κ ∧ (∀ E, S.energy E = κ * comparison E) ∧ contactG A.returned * (9 / κ) * (κ / 15) = 3 / 5 * contactG A.returned := by
  obtain ⟨κ, hκ, hE⟩ := static_modulus h𝒲 S
  set a := A.returned with ha
  have hw := A.return_window h𝒲
  have ha0 : 0 < a := hw.2.2
  have hD : 0 < 1 + 58 / 15 * a ^ 2 := by positivity
  have a1 : 1 / 137.036 ≤ a := by rw [div_le_iff₀ (by norm_num)]; have := hw.2.1; rw [div_le_iff₀ ha0] at this; linarith
  have a2 : a ≤ 1 / 137.035998 := by rw [le_div_iff₀ (by norm_num)]; have := hw.1; rw [le_div_iff₀ ha0] at this; linarith
  have b1 : (1 / 137.036) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) a1 2
  have b2 : a ^ 2 ≤ (1 / 137.035998) ^ 2 := pow_le_pow_left₀ ha0.le a2 2
  refine ⟨fun n E h1 h2 h3 => ?_, fun n hn => (PaperIII.tt_projector n hn 1).1, fun E h1 h2 => ?_, ?_, ?_, ?_, κ, hκ, hE, by field_simp; ring⟩
  · have h := handoff_exchange h𝒲 S a (directTT a n E) E
    have e : directTT a n E - a ^ 2 * comparison E = (1 + 58 / 15 * a ^ 2) * trace (E * E) := by
      unfold directTT
      rw [(record_return h1 h2 0 0).2, comparison_eq E h1, h3, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]; ring
    rwa [e] at h
  · have h := handoff_exchange h𝒲 S a (trace (E * E)) E
    have e : trace (E * E) - a ^ 2 * comparison E = (1 - a ^ 2 / 3) * trace (E * E) := by
      have h4 : E = (trace E / 3) • 1 := by
        have : E - (trace E / 3) • 1 = 0 := h2
        exact sub_eq_zero.1 this
      have h5 : trace (E * E) = trace E ^ 2 / 3 := by
        conv_lhs => rw [h4]
        simp [trace_smul]; ring
      rw [comparison_eq E h1, h5]; ring
    rwa [e] at h
  · have e : contactG a - (1 - 21 / 5 * a ^ 2) = 406 / 25 * a ^ 4 / (1 + 58 / 15 * a ^ 2) := by
      unfold contactG; rw [eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']; ring
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ hD]
    nlinarith [pow_pos ha0 4, pow_pos ha0 6]
  · unfold contactG; rw [le_div_iff₀ hD]; norm_num at b1 b2 ⊢; linarith
  · unfold contactG; rw [div_le_iff₀ hD]; norm_num at b1 b2 ⊢; linarith

/-! ### The static constants in the units of the joint action -/

/-- **Coulomb's law of the joint action**: the static field of the charge `n ħ` (`static_response`), coupled to the charge `m ħ`, has the energy `n m αħ/r`. -/
theorem coulomb_energy (z ħ n m r : ℝ) : m * ħ * (n * ħ / (4 * Real.pi * (-4 * z)) / r) = n * m * (alphaPh z ħ * ħ) / r := by
  rw [← static_alpha]; ring

/-- **The static product fixes the unit of length, and it is the unit of the phase.** `G_N/c⁴` and `αħc` are the coefficients of Newton's law for energies and of Coulomb's law for characters; their product is a length squared. It has the value
`(3/5) D` in the unit `L` exactly when `L² = (5/24) α² ℓ²/D`, where `ℓ` is the unit of the phase of the two static blocks, `ℓ² = 8ħG_N/(αc³)` (`constants_positive`). -/
theorem reference_length {G α ħ cl ell L D : ℝ} (hG : 0 < G) (hα : 0 < α) (hħ : 0 < ħ) (hcl : 0 < cl) (hL : 0 < L) (hD : 0 < D) (h : ell ^ 2 = 8 * ħ * G / (α * cl ^ 3)) :
    G / cl ^ 4 * (α * ħ * cl) / L ^ 2 = 3 / 5 * D ↔ L ^ 2 = 5 / 24 * α ^ 2 * ell ^ 2 / D := by
  rw [h, div_eq_iff (by positivity), eq_div_iff hD.ne']
  have e1 : G / cl ^ 4 * (α * ħ * cl) = G * α * ħ / cl ^ 3 := by field_simp
  have e2 : 5 / 24 * α ^ 2 * (8 * ħ * G / (α * cl ^ 3)) = 5 / 3 * (G * α * ħ / cl ^ 3) := by field_simp; ring
  rw [e1, e2]
  constructor <;> intro h <;> linarith

end QEG.Unification.Chain
