module

public import QEG.PaperI.Bridge

/-!
# Paper I, §4: the carrier-determined primitive tensor pole and linear seed

* `hessian_annihilates_relabellings`: differentiating the relabelling invariance of the action at
  a stationary state, the Hessian annihilates the infinitesimal relabellings (`hinv` of the
  symbol lemma, derived);
* `Cited.FFTOrthogonalSymbols`: the first fundamental theorem of invariant theory for `O(G)` on
  symbols quadratic in `k` and in `h`;
* `tensor_pole`: Theorem «Carrier-determined primitive tensor pole and linear seed»: the
  quadratic symbol is `u · K_FP`, with the Fierz–Pauli ratios `(−1, 2, −2, 1)`;
* `fp_on_TT`: on the transverse traceless block `K_FP(k) = −q_G(k) tr(GhGh)`: the characteristic
  equation of the physical quotient is `q_G(k) = 0`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix QEG.FPGeneral QEG.TT

/-! ## The Hessian annihilates the relabellings -/

/-- **The Hessian annihilates the infinitesimal relabellings.** If `S(φ_t G) = S(G)` for a
one-parameter family of relabellings with generator `L` (so `DS_G(L G) = 0` for every `G`), then
differentiating in the direction `h` gives `D²S_G(h)(L G) + DS_G(L h) = 0`; at a stationary state
`D²S_Ḡ(h)(L Ḡ) = 0`. -/
theorem hessian_annihilates_relabellings {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (DS : E → E →L[ℝ] ℝ) (D2S : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) {Gbar : E}
    (hD2 : HasFDerivAt DS D2S Gbar) (hinv : ∀ G, DS G (L G) = 0) (hstat : DS Gbar = 0) (h : E) :
    D2S h (L Gbar) = 0 := by
  have hf : HasFDerivAt (fun G => DS G (L G)) ((DS Gbar).comp L + D2S.flip (L Gbar)) Gbar :=
    hD2.clm_apply L.hasFDerivAt
  have h0 : HasFDerivAt (fun G => DS G (L G)) (0 : E →L[ℝ] ℝ) Gbar := by
    have : (fun G => DS G (L G)) = fun _ => 0 := funext hinv
    rw [this]; exact hasFDerivAt_const _ _
  have := congrArg (fun T => T h) (hf.unique h0)
  simpa [hstat] using this

/-! ## The first fundamental theorem for `O(G)` -/

variable {n : ℕ}

/-- A symbol quadratic in the covector `k` and in the symmetric tensor `h`. -/
def symbolQ (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ) (k : Idx n → ℝ)
    (H : Matrix (Idx n) (Idx n) ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ ρ, ∑ σ, ∑ α, ∑ β, c μ ν ρ σ α β * k μ * k ν * H ρ σ * H α β

/-- **The first fundamental theorem of invariant theory for `O(G)`** (cited): a symbol quadratic in
`k` and in `h`, invariant under every isometry `B` of the nondegenerate symmetric `G`
(`k ↦ Bk`, `h ↦ BhBᵀ`), is a combination of the four contractions of `QEG.FPGeneral.Lgen`. -/
def Cited.FFTOrthogonalSymbols : Prop :=
  ∀ (n : ℕ) (M : Matrix (Idx n) (Idx n) ℝ), Mᵀ = M → M.det ≠ 0 →
    ∀ c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ,
      (∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * M * B = M → ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
        Hᵀ = H → symbolQ c (B *ᵥ k) (B * H * Bᵀ) = symbolQ c k H) →
      ∃ a : Fin 4 → ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
        symbolQ c k H = Lgen (M := M) a k H

/-- The Fierz–Pauli line: `Lgen a = a₃ · Lgen(−1, 2, −2, 1)` when `a = (−a₃, 2a₃, −2a₃, a₃)`. -/
theorem lgen_fp_line {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (a : Fin 4 → ℝ)
    (ha : a = ![-a 3, 2 * a 3, -2 * a 3, a 3]) (k : ι → ℝ) (H : Matrix ι ι ℝ) :
    Lgen (M := M) a k H = a 3 * Lgen (M := M) ![-1, 2, -2, 1] k H := by
  conv_lhs => rw [ha]
  simp only [Lgen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]
  norm_num
  ring

/-- **Theorem «Carrier-determined primitive tensor pole and linear seed».** A quadratic symbol on
`Sym²` that is invariant under the isometries of the carrier comparison (stage-wise naturality)
and whose polarization annihilates the relabellings `k ⊙ ξ`
(`hessian_annihilates_relabellings`) is `u · K_FP`: the Fierz–Pauli ratios `(−1, 2, −2, 1)`. -/
theorem tensor_pole (hFFT : Cited.FFTOrthogonalSymbols) (hdet : (Gm n).det ≠ 0)
    (c : Idx n → Idx n → Idx n → Idx n → Idx n → Idx n → ℝ)
    (hO : ∀ B : Matrix (Idx n) (Idx n) ℝ, Bᵀ * Gm n * B = Gm n → ∀ k (H : Matrix (Idx n) (Idx n) ℝ),
      Hᵀ = H → symbolQ c (B *ᵥ k) (B * H * Bᵀ) = symbolQ c k H)
    (hgauge : ∀ (k ξ : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k (H + gaugeM k ξ) - symbolQ c k H - symbolQ c k (gaugeM k ξ) = 0) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ c k H = u * Lgen (M := Gm n) ![-1, 2, -2, 1] k H := by
  obtain ⟨a, ha⟩ := hFFT n (Gm n) Gm_symm hdet c hO
  have hgs : ∀ k ξ : Idx n → ℝ, (gaugeM k ξ)ᵀ = gaugeM k ξ := fun k ξ => by
    simp [gaugeM, Matrix.transpose_add, add_comm]
  have hline := symbol_fierz_pauli a (fun k ξ H hH => by
    have := hgauge k ξ H hH
    rwa [ha k _ (by rw [Matrix.transpose_add, hH, hgs]), ha k H hH, ha k _ (hgs k ξ)] at this)
  exact ⟨a 3, fun k H hH => by rw [ha k H hH, lgen_fp_line _ a hline]⟩

/-- **The characteristic equation on the transverse traceless block.** If `h(Mk) = 0` and
`tr(Mh) = 0`, the Fierz–Pauli form is `−q(k) tr(MhMh)`: a nonzero TT amplitude propagates exactly
on `q_G(k) = 0`. -/
theorem fp_on_TT {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ι → ℝ)
    (H : Matrix ι ι ℝ) (hT : H *ᵥ (M *ᵥ k) = 0) (htr : trace (M * H) = 0) :
    Lgen (M := M) ![-1, 2, -2, 1] k H = -(k2 M k * trace (M * H * M * H)) := by
  simp only [Lgen, I1, I2, I3, I4, hT, htr, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct,
    mul_zero, zero_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]
  ring

/-! ## The scale-free Hessian: homogeneity from the carrier -/

namespace Carrier

variable (Car : Carrier)

/-- **The block symbol is homogeneous, from the carrier.** The dilation by `c` acts on the value
`q = q_G(k)` of the block symbol by `c⁻²`; the symbol is a recorded scalar on a unit-free value
line (`UnitFree`); hence `Φ(μ q) = μ^m Φ(q)` for every `μ > 0`. -/
theorem carrier_symbol_homogeneous [MulAction Car.Sym ℝ] (n : ℕ)
    (hact : ∀ (c : ℚˣ) (q : ℝ), Car.dilation c • q = ((c : ℚ) : ℝ) ^ (-2 : ℤ) * q)
    (Φ : ℝ → ℝ) (hU : Car.UnitFree n Φ) (hc : Continuous Φ) {q₀ : ℝ} (hq₀ : Φ q₀ ≠ 0) :
    ∃ m : ℝ, ∀ μ, 0 < μ → ∀ q, Φ (μ * q) = μ ^ m * Φ q := by
  -- the ratio identity at `μ = c⁻²`, `c` a positive rational
  have hrat : ∀ c : ℚ, 0 < c → ∀ q, Φ (((c : ℝ) ^ (-2 : ℤ)) * q) * Φ q₀ =
      Φ (((c : ℝ) ^ (-2 : ℤ)) * q₀) * Φ q := by
    intro c hc0 q
    obtain ⟨u, -, hu⟩ := hU _ (Car.dilation_mem n (Units.mk0 c hc0.ne'))
    have h1 := hu q
    have h2 := hu q₀
    rw [hact] at h1 h2
    simp only [Units.val_mk0] at h1 h2
    rw [h1, h2]; ring
  -- extension to every `μ > 0` by continuity
  have hreal : ∀ μ, 0 < μ → ∀ q, Φ (μ * q) * Φ q₀ = Φ (μ * q₀) * Φ q := by
    intro μ hμ q
    have hcont : ContinuousOn (fun t : ℝ => Φ (t ^ (-2 : ℤ) * q) * Φ q₀ - Φ (t ^ (-2 : ℤ) * q₀) * Φ q)
        (Set.Ioi 0) := by
      have hz : ContinuousOn (fun t : ℝ => t ^ (-2 : ℤ)) (Set.Ioi 0) :=
        fun t ht => (continuousAt_zpow₀ t (-2) (Or.inl (ne_of_gt ht))).continuousWithinAt
      exact ((hc.comp_continuousOn (hz.mul continuousOn_const)).mul continuousOn_const).sub
        ((hc.comp_continuousOn (hz.mul continuousOn_const)).mul continuousOn_const)
    set t := (Real.sqrt μ)⁻¹
    have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hμ)
    have htμ : t ^ (-2 : ℤ) = μ := by
      simp only [t, _root_.zpow_neg, zpow_two]
      rw [← mul_inv, inv_inv, Real.mul_self_sqrt hμ.le]
    have := zero_of_rat_pos hcont (fun c hc0 => by have := hrat c hc0 q; linarith) t ht
    simp only [htμ] at this
    linarith
  set χ : ℝ → ℝ := fun μ => Φ (μ * q₀) / Φ q₀
  have hχ : ∀ μ, 0 < μ → ∀ q, Φ (μ * q) = χ μ * Φ q := fun μ hμ q => by
    simp only [χ]; field_simp; linarith [hreal μ hμ q]
  have hχ1 : χ 1 = 1 := by simp [χ, hq₀]
  have hmul : ∀ s t, 0 < s → 0 < t → χ (s * t) = χ s * χ t := fun s t hs ht => by
    have h1 := hχ (s * t) (mul_pos hs ht) q₀
    rw [mul_assoc, hχ s hs, hχ t ht] at h1
    have : χ (s * t) * Φ q₀ = (χ s * χ t) * Φ q₀ := by rw [← h1]; ring
    exact mul_right_cancel₀ hq₀ this
  have hne : ∀ t, 0 < t → χ t ≠ 0 := fun t ht h0 => by
    have h := hmul t t⁻¹ ht (inv_pos.mpr ht)
    rw [mul_inv_cancel₀ ht.ne', hχ1, h0, zero_mul] at h
    exact one_ne_zero h
  have hχc : ContinuousOn χ (Set.Ioi 0) :=
    ((hc.comp (continuous_id.mul continuous_const)).div_const _).continuousOn
  obtain ⟨m, hm⟩ := mul_char_rpow χ hχ1 hmul hχc hne
  exact ⟨m, fun μ hμ q => by rw [hχ μ hμ q, hm μ hμ]⟩

/-- **Corollary «The scale-free primitive Hessian is the local Fierz–Pauli form», from the
carrier.** With the one-pole factorization `Φ = q U` and the homogeneity derived above, the
exponent is one and the dressing `U` is constant. -/
theorem carrier_scale_free [MulAction Car.Sym ℝ] (n : ℕ)
    (hact : ∀ (c : ℚˣ) (q : ℝ), Car.dilation c • q = ((c : ℚ) : ℝ) ^ (-2 : ℤ) * q)
    (Φ U : ℝ → ℝ) (hU : Car.UnitFree n Φ) (hc : Continuous Φ) (hΦ : ∀ q, Φ q = q * U q)
    (hUc : ContinuousAt U 0) (hU0 : U 0 ≠ 0) :
    ∃ m : ℝ, m = 1 ∧ ∀ q, q ≠ 0 → U q = U 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hUc.eventually_ne hU0)
  have hUq : U (ε / 2) ≠ 0 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have hq₀ : Φ (ε / 2) ≠ 0 := by rw [hΦ]; exact mul_ne_zero (by linarith) hUq
  obtain ⟨m, hm⟩ := Car.carrier_symbol_homogeneous n hact Φ hU hc hq₀
  exact ⟨m, scale_free_quadratic Φ U hΦ hUc hU0 m hm⟩

end Carrier

end QEG.PaperI
