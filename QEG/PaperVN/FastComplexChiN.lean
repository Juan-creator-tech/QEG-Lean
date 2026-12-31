module

public import QEG.PaperVN.FastComplexVacN

/-!
# The vertex on few-quanta vectors at complex parameters (Paper V, Supplement, Lemma S1.44, step «Dependence on
the block parameters», fifth part)

A complex mass `μ = μ₀ + ζ` near a real `μ₀` is represented on the vacuum of `μ₀` (`FastStdN`): the mode coordinates
of `μ` are `κ_j z_j` with `κ_j = σ_j(μ)/σ_j(μ₀)`, so the vertex is `vertS u (Re κ) (Im κ) w` on `L²(vac μ₀)`, whose
Hermite basis and ladder operators are those of the real lines. On a vector with at most four quanta the vertex raises
the number of quanta by at most four and is bounded as on the real lines, with the factor `(1+δ)⁴ κ̄⁴`:

* `raises_vertS`: `V b(c) = b(c')`, `c'` with at most `M + 4` quanta;
* `vertS_weight`: `|V(z)| ≤ 18(g+ε)((1+δ)⁴κ̄⁴ (Σ z_j²)² + 2)`;
* `vertexS_on_four`: `‖c'‖ ≤ 18(g+ε)((1+δ)⁴κ̄⁴ (42·24/1.72)(42·32/1.72) + 2)‖c‖`.
-/

@[expose] public section

namespace QEG.PaperVN.FastComplexChi

open MeasureTheory Matrix QEG.PaperVN.FastComplex QEG.PaperVN.FastComplexBound QEG.N.Gravity.QuarticBeta
  QEG.PaperVN.FastCell QEG.PaperVN.FastVertex QEG.PaperVN.FastComplexS QEG.PaperVN.FastComplexVac
  QEG.PaperVN.FastPoly QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite QEG.PaperVN.FastMult QEG.PaperVN.FastB
  QEG.PaperVN.EtaRemainder QEG.Unification.Chain

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

theorem raises_ampcell (hr : Rec b) (α : Fin 42 → ℝ) (c : Fin 8) (i : Fin 6) :
    Raises b 1 fun z => (fastEmb (amp α z) c i : ℂ) := by
  have e : (fun z => (fastEmb (amp α z) c i : ℂ)) = fun z => ∑ k ∈ Finset.univ,
      (((1 / √8 : ℝ) * walshR k.succ c * α (fastIndex.symm (k, i)) : ℝ) : ℂ) *
        (z (fastIndex.symm (k, i)) : ℂ) := by
    funext z; unfold fastEmb amp; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [e]
  exact raises_sum b _ fun k _ => Raises.const_mul b (raises_coord b hr _) _

/-- **The vertex at complex parameters raises the number of quanta by at most four.** -/
theorem raises_vertS (hr : Rec b) (u : Fin 3 → ℂ) (α β : Fin 42 → ℝ) (w : Fin 6 → ℂ) :
    Raises b 4 (vertS u α β w) := by
  have hf : ∀ c i, Raises b 1 fun z => xiS α β w z c i := fun c i => by
    have e : (fun z => xiS α β w z c i) = fun z => (w i + (fastEmb (amp α z) c i : ℂ)) +
        Complex.I * (fastEmb (amp β z) c i : ℂ) := by
      funext z; simp [xiS, cpx]
    rw [e]
    exact Raises.add b (Raises.add b ((raises_const b (w i)).mono b (Nat.zero_le 1)) (raises_ampcell b hr α c i))
      (Raises.const_mul b (raises_ampcell b hr β c i) _)
  have hT : ∀ (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (a : ℂ), Raises b 4 fun z => ∑ c,
      a * T4c T (xiS α β w z c) (xiS α β w z c) (xiS α β w z c) (xiS α β w z c) := by
    intro T a
    have e : (fun z => ∑ c, a * T4c T (xiS α β w z c) (xiS α β w z c) (xiS α β w z c) (xiS α β w z c)) =
        fun z => ∑ c ∈ Finset.univ, ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, ∑ k ∈ Finset.univ,
          ∑ l ∈ Finset.univ, (a * (T i j k l : ℂ)) * xiS α β w z c i * xiS α β w z c j *
            xiS α β w z c k * xiS α β w z c l := by
      funext z
      unfold T4c
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact raises_sum b _ fun c _ => raises_sum b _ fun i _ => raises_sum b _ fun j _ =>
      raises_sum b _ fun k _ => raises_sum b _ fun l _ => raises_mul4 b (hf c i) (hf c j) (hf c k) (hf c l)
  have e : vertS u α β w = fun z => (∑ c, (1 / 24 : ℂ) * T4c (Lam (u 0).re (u 1).re (u 2).re)
      (xiS α β w z c) (xiS α β w z c) (xiS α β w z c) (xiS α β w z c)) +
      ∑ c, (Complex.I * (1 / 24 : ℂ)) * T4c (Lam (u 0).im (u 1).im (u 2).im)
      (xiS α β w z c) (xiS α β w z c) (xiS α β w z c) (xiS α β w z c) := by
    funext z; unfold vertS; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [e]
  exact Raises.add b (hT _ _) (hT _ _)

/-- **The pointwise weight of the vertex at complex parameters.** -/
theorem vertS_weight {g ε δ κ : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε) (hδ : 0 < δ) (hκ : 0 ≤ κ) (u : Fin 3 → ℂ)
    (h0 : |(u 0).re| ≤ 9 * g) (h1 : |(u 1).re| ≤ 6 * g) (h2 : |(u 2).re| ≤ g)
    (i0 : |(u 0).im| ≤ 9 * ε) (i1 : |(u 1).im| ≤ 6 * ε) (i2 : |(u 2).im| ≤ ε)
    (α β : Fin 42 → ℝ) (hα : ∀ j, |α j| ≤ κ) (hβ : ∀ j, |β j| ≤ δ * α j)
    {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) (z : Fin 42 → ℝ) :
    ‖vertS u α β w z‖ ≤ 18 * (g + ε) * ((1 + δ) ^ 4 * κ ^ 4 * (∑ j, z j ^ 2) ^ 2 + 2) := by
  have b0 := vertS_le hg hε u h0 h1 h2 i0 i1 i2 α β hw z
  set x : Fin 8 → ℝ := fun c => nrm (fastEmb (amp α z) c)
  set y : Fin 8 → ℝ := fun c => nrm (fastEmb (amp β z) c)
  have ht : (0 : ℝ) ≤ 1 / Real.sqrt 8 := by positivity
  have ht4 : (1 / Real.sqrt 8) ^ 4 = 1 / 64 := by
    rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  -- each cell
  have hcell : ∀ c, (x c + y c + 1 / Real.sqrt 8) ^ 4 ≤ 8 * (x c + y c) ^ 4 + 1 / 8 := by
    intro c
    have hx : 0 ≤ x c + y c := add_nonneg (QEG.PaperVN.FastVertex.nrm_nonneg _)
      (QEG.PaperVN.FastVertex.nrm_nonneg _)
    have := (convexOn_pow 4).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr ht)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : x c + y c + 1 / Real.sqrt 8 = 2 * (1 / 2 * (x c + y c) + 1 / 2 * (1 / Real.sqrt 8)) := by ring
    rw [e, mul_pow]
    nlinarith
  -- the sum of the squares
  have hx2 : ∑ c, x c ^ 2 ≤ κ ^ 2 * ∑ j, z j ^ 2 := by
    simp only [x]; rw [cells_parseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [amp, mul_pow]
    have : α j ^ 2 ≤ κ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hα j) 2
    nlinarith [sq_nonneg (z j)]
  have hy2 : ∑ c, y c ^ 2 ≤ δ ^ 2 * κ ^ 2 * ∑ j, z j ^ 2 := by
    simp only [y]; rw [cells_parseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [amp, mul_pow]
    have hb : β j ^ 2 ≤ (δ * α j) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hβ j) 2
    have : α j ^ 2 ≤ κ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hα j) 2
    have : β j ^ 2 ≤ δ ^ 2 * κ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (z j)]
  have hxy2 : ∑ c, (x c + y c) ^ 2 ≤ (1 + δ) ^ 2 * κ ^ 2 * ∑ j, z j ^ 2 := by
    have pt : ∀ c, (x c + y c) ^ 2 ≤ (1 + δ) * x c ^ 2 + (1 + 1 / δ) * y c ^ 2 := by
      intro c
      have : 2 * x c * y c ≤ δ * x c ^ 2 + 1 / δ * y c ^ 2 := by
        have h0 : 0 ≤ (δ * x c - y c) ^ 2 / δ := by positivity
        have e2 : (δ * x c - y c) ^ 2 / δ = δ * x c ^ 2 - 2 * x c * y c + 1 / δ * y c ^ 2 := by
          field_simp; ring
        linarith
      nlinarith
    have hs := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => pt c)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have hZ : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have e3 : (1 + 1 / δ) * (δ ^ 2 * κ ^ 2 * ∑ j, z j ^ 2) = (δ ^ 2 + δ) * κ ^ 2 * ∑ j, z j ^ 2 := by
      field_simp
    have A := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ 1 + δ)
    have B := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ 1 + 1 / δ)
    rw [e3] at B
    nlinarith [mul_nonneg (sq_nonneg κ) hZ]
  have hxy4 : ∑ c, (x c + y c) ^ 4 ≤ (1 + δ) ^ 4 * κ ^ 4 * (∑ j, z j ^ 2) ^ 2 := by
    have h1 : ∑ c, ((x c + y c) ^ 2) ^ 2 ≤ (∑ c, (x c + y c) ^ 2) ^ 2 :=
      sum_sq_le_sq_sum _ fun c => sq_nonneg _
    have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun c _ => sq_nonneg (x c + y c)) hxy2 2
    simp_rw [← pow_mul] at h1
    calc ∑ c, (x c + y c) ^ 4 ≤ (∑ c, (x c + y c) ^ 2) ^ 2 := h1
      _ ≤ ((1 + δ) ^ 2 * κ ^ 2 * ∑ j, z j ^ 2) ^ 2 := h2
      _ = _ := by ring
  have hsum : ∑ c, (x c + y c + 1 / Real.sqrt 8) ^ 4 ≤ 8 * ((1 + δ) ^ 4 * κ ^ 4 * (∑ j, z j ^ 2) ^ 2) + 1 := by
    have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hcell c)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h8 := mul_le_mul_of_nonneg_left hxy4 (by norm_num : (0 : ℝ) ≤ 8)
    have e8 : ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 := by norm_num
    linarith
  refine b0.trans ?_
  have hge : 0 ≤ 9 / 4 * (g + ε) := by positivity
  calc 9 / 4 * (g + ε) * ∑ c, (x c + y c + 1 / Real.sqrt 8) ^ 4
      ≤ 9 / 4 * (g + ε) * (8 * ((1 + δ) ^ 4 * κ ^ 4 * (∑ j, z j ^ 2) ^ 2) + 1) :=
        mul_le_mul_of_nonneg_left hsum hge
    _ ≤ 18 * (g + ε) * ((1 + δ) ^ 4 * κ ^ 4 * (∑ j, z j ^ 2) ^ 2 + 2) := by nlinarith

/-- **The vertex at complex parameters on a few-quanta vector.** On the vacuum of real masses with
`min μ ≥ −1/4`, for amplitudes `|α_j| ≤ κ`, `|β_j| ≤ δα_j`, and `c` with at most four quanta:
`V b(c) = b(c')` with `c'` of at most eight quanta and
`‖c'‖ ≤ 18(g+ε)((1+δ)⁴κ⁴ (42·24/1.72)(42·32/1.72) + 2)‖c‖`. -/
theorem vertexS_on_four (hr : Rec b) (hμ : -(1 / 4) ≤ min μτ μS) {g ε δ κ : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (u : Fin 3 → ℂ)
    (h0 : |(u 0).re| ≤ 9 * g) (h1 : |(u 1).re| ≤ 6 * g) (h2 : |(u 2).re| ≤ g)
    (i0 : |(u 0).im| ≤ 9 * ε) (i1 : |(u 1).im| ≤ 6 * ε) (i2 : |(u 2).im| ≤ ε)
    (α β : Fin 42 → ℝ) (hα : ∀ j, |α j| ≤ κ) (hβ : ∀ j, |β j| ≤ δ * α j)
    {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) {c : QEG.PaperVN.FastFock.Fock} (hc : HasDeg 4 c) :
    ∃ c' : QEG.PaperVN.FastFock.Fock, HasDeg 8 c' ∧
      (∀ᵐ z ∂vac μτ μS, vertS u α β w z * (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z =
        (b.repr.symm c' : (Fin 42 → ℝ) → ℂ) z) ∧
      ‖c'‖ ≤ 18 * (g + ε) * ((1 + δ) ^ 4 * κ ^ 4 * ((42 * 24 / 1.72) * (42 * 32 / 1.72)) + 2) * ‖c‖ := by
  obtain ⟨c', hc', he⟩ := raises_vertS b hr u α β w 4 c hc
  refine ⟨c', hc', he, ?_⟩
  set K := (1 + δ) ^ 4 * κ ^ 4
  have hK : 0 ≤ K := by positivity
  set d := zz (width μτ μS) (zz_deg (width μτ μS) hc)
  set G : L2vac μτ μS := ((18 * (g + ε) : ℝ) : ℂ) • ((K : ℂ) • b.repr.symm d + (2 : ℂ) • b.repr.symm c)
  have hG : ∀ᵐ z ∂vac μτ μS, (G : (Fin 42 → ℝ) → ℂ) z =
      ((18 * (g + ε) : ℝ) : ℂ) * (((K * (∑ j, z j ^ 2) ^ 2 + 2 : ℝ)) : ℂ) *
        (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z := by
    filter_upwards [mul_zz b hr hc, mul_zz b hr (zz_deg (width μτ μS) hc),
      Lp.coeFn_smul ((18 * (g + ε) : ℝ) : ℂ) ((K : ℂ) • b.repr.symm d + (2 : ℂ) • b.repr.symm c),
      Lp.coeFn_add ((K : ℂ) • b.repr.symm d) ((2 : ℂ) • b.repr.symm c), Lp.coeFn_smul (K : ℂ) (b.repr.symm d),
      Lp.coeFn_smul (2 : ℂ) (b.repr.symm c)]
      with z m1 m2 a1 a2 a3 a4
    rw [a1, Pi.smul_apply, a2, Pi.add_apply, a3, a4, Pi.smul_apply, Pi.smul_apply, ← m2, ← m1]
    simp only [smul_eq_mul]; push_cast; ring
  have hle : ‖b.repr.symm c'‖ ≤ ‖G‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [he, hG] with z hz hgz
    rw [← hz, hgz, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 18 * (g + ε)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ K * (∑ j, z j ^ 2) ^ 2 + 2)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact vertS_weight hg hε hδ hκ u h0 h1 h2 i0 i1 i2 α β hα hβ hw z
  rw [LinearIsometryEquiv.norm_map] at hle
  have hσ := fun j => width_sq_le (μτ := μτ) (μS := μS) hμ j
  have n1 := zz_norm (width_nonneg (μτ := μτ) (μS := μS)) hσ hc
  have n2 := zz_norm (width_nonneg (μτ := μτ) (μS := μS)) hσ (zz_deg (width μτ μS) hc)
  have hGn : ‖G‖ ≤ 18 * (g + ε) * (K * ‖d‖ + 2 * ‖c‖) := by
    simp only [G]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hK]; norm_num
  have hc0 := norm_nonneg c
  have hd : ‖d‖ ≤ (42 * 24 / 1.72) * (42 * 32 / 1.72) * ‖c‖ := by
    have : ‖zz (width μτ μS) hc‖ ≤ 42 * 24 / 1.72 * ‖c‖ := by
      refine n1.trans (le_of_eq ?_); push_cast; ring
    have n2' : ‖d‖ ≤ 42 * 32 / 1.72 * ‖zz (width μτ μS) hc‖ := by
      refine n2.trans (le_of_eq ?_); push_cast; ring
    calc ‖d‖ ≤ 42 * 32 / 1.72 * ‖zz (width μτ μS) hc‖ := n2'
      _ ≤ 42 * 32 / 1.72 * (42 * 24 / 1.72 * ‖c‖) := by gcongr
      _ = _ := by ring
  calc ‖c'‖ ≤ 18 * (g + ε) * (K * ‖d‖ + 2 * ‖c‖) := hle.trans hGn
    _ ≤ 18 * (g + ε) * (K * ((42 * 24 / 1.72) * (42 * 32 / 1.72) * ‖c‖) + 2 * ‖c‖) := by gcongr
    _ = _ := by ring

end QEG.PaperVN.FastComplexChi
