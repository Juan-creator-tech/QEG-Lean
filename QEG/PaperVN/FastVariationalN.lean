module

public import QEG.PaperVN.FastComplexN

/-!
# The ground energy of the fast block is invariant under the rotations of the shear
(Paper V, Supplement, Lemma S1.44, step «Frozen collective coordinate»)

For real retained field the Feshbach fixed point is the ground energy of the fast block (Supplement: «for real `u`
it is the ground energy `E₀(u)`»), the infimum of its form over the vectors with finitely many quanta
(Rayleigh–Ritz; cited). This module derives that this infimum is invariant under the rotations of the shear:

* `SecondQuant` (cited): the rotation of `L²(vac)` (`Urot`) preserves the free level of the Hermite basis (the
  second quantization of a rotation that commutes with the one-particle frequencies commutes with the free block;
  the shear components of one character share one frequency, `vac_rot`);
* `Uf`, `Uf_fin`: the rotation in the Fock space; it maps vectors with finitely many quanta to such vectors;
* `Dl`, `Uf_Dl`, `lform_rot`: it commutes with the free block on them, so the free part of the form is invariant;
* `Eform`, `Eform_rot`: the form of the fast block at real retained field, `⟨x, h₀x⟩ + ∫ V |x|²`, is invariant
  (`vertC_rot`, measure preservation);
* `Egs`, `Egs_rot`: hence its infimum over unit vectors with finitely many quanta is invariant.
-/

@[expose] public section

namespace QEG.PaperVN.FastVariational

open MeasureTheory Matrix QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite
  QEG.PaperVN.FastCell QEG.PaperVN.FastMult QEG.PaperVN.FastRot QEG.PaperVN.FastComplex
  QEG.PaperVN.EtaRemainder

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

/-- **Second quantization of a rotation within equal frequencies (cited).** The rotation of `L²(vac)` has no matrix
element between Hermite basis vectors of different free level. -/
def SecondQuant : Prop :=
  ∀ (Q : Matrix (Fin 6) (Fin 6) ℝ) (hQ : IsShearRot Q) (k k' : Fin 42 → ℕ),
    inner ℂ (b k') (Urot hQ μτ μS (b k)) ≠ 0 →
      level (QEG.UnifN.fastFreq μτ μS) k' = level (QEG.UnifN.fastFreq μτ μS) k

variable {Q : Matrix (Fin 6) (Fin 6) ℝ}

/-- the rotation in the Fock space -/
noncomputable def Uf (hQ : IsShearRot Q) : Fock →ₗᵢ[ℂ] Fock :=
  b.repr.toLinearIsometry.comp ((Urot hQ μτ μS).comp b.repr.symm.toLinearIsometry)

theorem Uf_repr (hQ : IsShearRot Q) (x : Fock) : b.repr.symm (Uf b hQ x) = Urot hQ μτ μS (b.repr.symm x) := by
  simp [Uf]

theorem Uf_apply_fin (hQ : IsShearRot Q) {M : ℕ} {x : Fock} (hx : HasDeg M x) (k' : Fin 42 → ℕ) :
    Uf b hQ x k' = ∑ k ∈ degSet M, x k * inner ℂ (b k') (Urot hQ μτ μS (b k)) := by
  show b.repr (Urot hQ μτ μS (b.repr.symm x)) k' = _
  rw [b.repr_apply_apply, repr_symm_fin b hx, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_right]

/-- the sum of the frequencies, an upper rate for the level -/
noncomputable def wsum (μτ μS : ℝ) : ℝ := ∑ j, QEG.UnifN.fastFreq μτ μS j

theorem level_le (μτ μS : ℝ) (k : Fin 42 → ℕ) :
    level (QEG.UnifN.fastFreq μτ μS) k ≤ wsum μτ μS * quanta k := by
  unfold level wsum quanta
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hw : 0 ≤ QEG.UnifN.fastFreq μτ μS j := Real.sqrt_nonneg _
  have : (k j : ℝ) ≤ ∑ i, (k i : ℝ) := by exact_mod_cast le_quanta k j
  exact mul_le_mul_of_nonneg_left this hw

theorem quanta_le {m : ℝ} (hm : 0 < m) (hw : ∀ j, m ≤ QEG.UnifN.fastFreq μτ μS j) (k : Fin 42 → ℕ) :
    m * quanta k ≤ level (QEG.UnifN.fastFreq μτ μS) k := by
  unfold level quanta
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (Nat.cast_nonneg _)

/-- **The rotation keeps the number of quanta finite.** -/
theorem Uf_fin (hSQ : SecondQuant b) (hQ : IsShearRot Q) {m : ℝ} (hm : 0 < m)
    (hw : ∀ j, m ≤ QEG.UnifN.fastFreq μτ μS j) {M : ℕ} {x : Fock} (hx : HasDeg M x) :
    HasDeg ⌈wsum μτ μS * M / m⌉₊ (Uf b hQ x) := by
  intro k' hk'
  rw [Uf_apply_fin b hQ hx]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hxk : x k = 0
  · rw [hxk, zero_mul]
  by_cases h : inner ℂ (b k') (Urot hQ μτ μS (b k)) = 0
  · rw [h, mul_zero]
  exfalso
  have hl := hSQ Q hQ k k' h
  have hkM : quanta k ≤ M := by
    by_contra hc; exact hxk (hx k (lt_of_not_ge hc))
  have h1 := quanta_le hm hw k'
  have h2 := level_le μτ μS k
  have hW : 0 ≤ wsum μτ μS := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  have h3 : (quanta k' : ℝ) ≤ wsum μτ μS * M / m := by
    rw [le_div_iff₀ hm]
    have : (quanta k : ℝ) ≤ M := by exact_mod_cast hkM
    calc (quanta k' : ℝ) * m = m * quanta k' := mul_comm _ _
      _ ≤ level (QEG.UnifN.fastFreq μτ μS) k' := h1
      _ = level (QEG.UnifN.fastFreq μτ μS) k := hl
      _ ≤ wsum μτ μS * quanta k := h2
      _ ≤ wsum μτ μS * M := mul_le_mul_of_nonneg_left this hW
  have h4 : (quanta k' : ℝ) ≤ ⌈wsum μτ μS * M / m⌉₊ := h3.trans (Nat.le_ceil _)
  have h5 : quanta k' ≤ ⌈wsum μτ μS * M / m⌉₊ := by exact_mod_cast h4
  omega

/-! ## The free block on vectors with finitely many quanta -/

theorem fin_summable {M : ℕ} {f : (Fin 42 → ℕ) → ℝ} (hf : ∀ k, M < quanta k → f k = 0) : Summable f :=
  summable_of_ne_finset_zero (s := degSet M) fun k hk => by
    by_contra h; exact hk (mem_degSet (le_of_not_gt fun h' => h (hf k h')))

/-- `h₀ x` for `x` with finitely many quanta -/
noncomputable def Dl {M : ℕ} {x : Fock} (hx : HasDeg M x) : Fock :=
  ⟨fun k => (level (QEG.UnifN.fastFreq μτ μS) k : ℂ) * x k, memℓp_of_sq (fin_summable (M := M) fun k hk => by
    simp [hx k hk])⟩

theorem Dl_apply {M : ℕ} {x : Fock} (hx : HasDeg M x) (k : Fin 42 → ℕ) :
    Dl (μτ := μτ) (μS := μS) hx k = (level (QEG.UnifN.fastFreq μτ μS) k : ℂ) * x k := rfl

theorem Dl_deg {M : ℕ} {x : Fock} (hx : HasDeg M x) : HasDeg M (Dl (μτ := μτ) (μS := μS) hx) := by
  intro k hk; rw [Dl_apply, hx k hk, mul_zero]

/-- **The rotation commutes with the free block.** -/
theorem Uf_Dl (hSQ : SecondQuant b) (hQ : IsShearRot Q) {m : ℝ} (hm : 0 < m)
    (hw : ∀ j, m ≤ QEG.UnifN.fastFreq μτ μS j) {M : ℕ} {x : Fock} (hx : HasDeg M x) :
    Uf b hQ (Dl (μτ := μτ) (μS := μS) hx) = Dl (μτ := μτ) (μS := μS) (Uf_fin b hSQ hQ hm hw hx) := by
  ext k'
  rw [Uf_apply_fin b hQ (Dl_deg hx), Dl_apply, Uf_apply_fin b hQ hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Dl_apply]
  by_cases h : inner ℂ (b k') (Urot hQ μτ μS (b k)) = 0
  · rw [h]; ring
  · rw [hSQ Q hQ k k' h]; ring

/-- the free part of the form, `⟨x, h₀ x⟩ = Σ_k level_k |x_k|²` -/
noncomputable def lvl (μτ μS : ℝ) (x : Fock) : ℝ := ∑' k, level (QEG.UnifN.fastFreq μτ μS) k * ‖x k‖ ^ 2

theorem lvl_eq {M : ℕ} {x : Fock} (hx : HasDeg M x) :
    lvl μτ μS x = (inner ℂ x (Dl (μτ := μτ) (μS := μS) hx)).re := by
  have h := (lp.hasSum_inner x (Dl (μτ := μτ) (μS := μS) hx)).mapL Complex.reCLM
  have e : ∀ k, Complex.reCLM (inner ℂ (x k) (Dl (μτ := μτ) (μS := μS) hx k)) =
      level (QEG.UnifN.fastFreq μτ μS) k * ‖x k‖ ^ 2 := by
    intro k
    rw [Dl_apply, Complex.reCLM_apply, RCLike.inner_apply]
    set c : ℂ := x k
    rw [show (level (QEG.UnifN.fastFreq μτ μS) k : ℂ) * c * (starRingEnd ℂ) c =
      (level (QEG.UnifN.fastFreq μτ μS) k : ℂ) * (c * (starRingEnd ℂ) c) by ring, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [e] at h
  exact h.tsum_eq

/-- **The free part of the form is invariant.** -/
theorem lvl_rot (hSQ : SecondQuant b) (hQ : IsShearRot Q) {m : ℝ} (hm : 0 < m)
    (hw : ∀ j, m ≤ QEG.UnifN.fastFreq μτ μS j) {M : ℕ} {x : Fock} (hx : HasDeg M x) :
    lvl μτ μS (Uf b hQ x) = lvl μτ μS x := by
  rw [lvl_eq (Uf_fin b hSQ hQ hm hw hx), lvl_eq hx, ← Uf_Dl b hSQ hQ hm hw hx, LinearIsometry.inner_map_map]

/-! ## The form of the fast block at real retained field and its infimum -/

/-- the rotation of the fast modes as a measurable equivalence -/
noncomputable def rmodeEquiv (hQ : IsShearRot Q) : (Fin 42 → ℝ) ≃ᵐ (Fin 42 → ℝ) where
  toFun := Rmode Qᵀ
  invFun := Rmode Q
  left_inv z := Rmode_inv hQ z
  right_inv z := by
    show Rmode Qᵀ (Rmode Q z) = z
    rw [Rmode_mul, hQ.orth, Rmode_one]
  measurable_toFun := by show Measurable (Rmode Qᵀ); unfold Rmode; fun_prop
  measurable_invFun := by show Measurable (Rmode Q); unfold Rmode; fun_prop

/-- the vertex at the rotated real field, read at counter-rotated modes -/
theorem vertC_rot_real (hQ : IsShearRot Q) (u0 u1 u2 : ℝ) (X : Fin 6 → ℝ) (z : Fin 42 → ℝ) :
    vertC (QEG.N.Gravity.QuarticBeta.Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • (Q *ᵥ X))) z =
      vertC (QEG.N.Gravity.QuarticBeta.Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • X)) (Rmode Qᵀ z) := by
  rw [← mulVec_smul, ← Qc_cpx', ← vertC_rot hQ u0 u1 u2 _ (Rmode Qᵀ z), Rmode_inv hQ]

/-- **The form of the fast block at real retained field**, `⟨x, h₀x⟩ + ∫ Re V |x|²`. -/
noncomputable def Eform (u0 u1 u2 : ℝ) (X : Fin 6 → ℝ) (x : Fock) : ℝ :=
  lvl μτ μS x + ∫ y, (vertC (QEG.N.Gravity.QuarticBeta.Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • X)) y).re *
    ‖(b.repr.symm x : (Fin 42 → ℝ) → ℂ) y‖ ^ 2 ∂vac μτ μS

/-- **The form is invariant under the rotations of the shear.** -/
theorem Eform_rot (hSQ : SecondQuant b) (hQ : IsShearRot Q) {m : ℝ} (hm : 0 < m)
    (hw : ∀ j, m ≤ QEG.UnifN.fastFreq μτ μS j) (u0 u1 u2 : ℝ) (X : Fin 6 → ℝ) {M : ℕ} {x : Fock}
    (hx : HasDeg M x) : Eform b u0 u1 u2 (Q *ᵥ X) (Uf b hQ x) = Eform b u0 u1 u2 X x := by
  unfold Eform
  rw [lvl_rot b hSQ hQ hm hw hx]
  congr 1
  set h : (Fin 42 → ℝ) → ℝ := fun y =>
    (vertC (QEG.N.Gravity.QuarticBeta.Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • X)) y).re *
      ‖(b.repr.symm x : (Fin 42 → ℝ) → ℂ) y‖ ^ 2
  have hint : ∫ y, (vertC (QEG.N.Gravity.QuarticBeta.Lam u0 u1 u2) (cpx ((1 / Real.sqrt 8) • (Q *ᵥ X))) y).re *
      ‖(b.repr.symm (Uf b hQ x) : (Fin 42 → ℝ) → ℂ) y‖ ^ 2 ∂vac μτ μS = ∫ y, h (rmodeEquiv hQ y) ∂vac μτ μS := by
    refine integral_congr_ae ?_
    filter_upwards [Urot_ae hQ (b.repr.symm x)] with y hy
    rw [Uf_repr, hy, vertC_rot_real hQ]
    rfl
  rw [hint, (mp_rot hQ.transpose μτ μS).integral_comp' (f := rmodeEquiv hQ) h]

/-- **The ground energy of the fast block at real retained field** (Rayleigh–Ritz): the infimum of the form over
unit vectors with finitely many quanta. -/
noncomputable def Egs (u0 u1 u2 : ℝ) (X : Fin 6 → ℝ) : ℝ :=
  sInf {e | ∃ (M : ℕ) (x : Fock), HasDeg M x ∧ ‖x‖ = 1 ∧ e = Eform b u0 u1 u2 X x}

/-- **The ground energy is invariant under the rotations of the shear.** -/
theorem Egs_rot (hSQ : SecondQuant b) (hQ : IsShearRot Q) (hμ : -(1 / 4) ≤ min μτ μS) (u0 u1 u2 : ℝ)
    (X : Fin 6 → ℝ) : Egs b u0 u1 u2 (Q *ᵥ X) = Egs b u0 u1 u2 X := by
  have hm := sqrt_pos_of_mass hμ
  have hw := freq_min μτ μS
  unfold Egs
  congr 1
  ext e
  constructor
  · rintro ⟨M, x, hx, hn, rfl⟩
    refine ⟨_, Uf b hQ.transpose x, Uf_fin b hSQ hQ.transpose hm hw hx, by rw [LinearIsometry.norm_map, hn], ?_⟩
    have := Eform_rot b hSQ hQ.transpose hm hw u0 u1 u2 (Q *ᵥ X) hx
    rw [mulVec_mulVec, hQ.orth, one_mulVec] at this
    exact this.symm
  · rintro ⟨M, x, hx, hn, rfl⟩
    exact ⟨_, Uf b hQ x, Uf_fin b hSQ hQ hm hw hx, by rw [LinearIsometry.norm_map, hn],
      (Eform_rot b hSQ hQ hm hw u0 u1 u2 X hx).symm⟩

end QEG.PaperVN.FastVariational
