module

public import QEG.PaperI.StaticSource
public import QEG.PaperI.ModeSymplectic

/-!
# Paper I, Proposition «Universal infrared static Green tail» (l. 3229), on the realization

The field `h` is static and smooth, and only its source `J = 𝕂h` has compact support. The relabelling-invariant scalar `φ = h(u, u)` obeys a
Poisson equation that is derived from the density of the realization:

* `lgen_scalar`: the Fierz–Pauli form between the unit tensor `𝟙` and `h`, at a covector orthogonal to `u`, is `2|k|² h(u, u)`;
* `poisson`: hence `J^{uu} + Σ J^{ii} = −2 z Δφ`, in every chart of the relabelling class (no condition `b = ψ = 0` is needed for `φ`);
* `green_tail`: `φ = Q₀/(8πz r) + O(r⁻²)`, `Q₀ = ∫ J^{uu}`.
-/

@[expose] public section

namespace QEG.PaperI.StaticTail

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Density Symplectic
  AnalyticRealization QEG.Green
open scoped ContDiff

local notation "N2" => Fintype.card (Idx 2 × Idx 2)

/-- the unit tensor -/
noncomputable def one2 : Fin N2 → ℝ := fun q => if (eP.symm q).1 = (eP.symm q).2 then 1 else 0

theorem one2_eP (i j : Idx 2) : one2 (eP (i, j)) = if i = j then 1 else 0 := by simp [one2]

theorem tens_one : tens (n := 2) one2 = 1 := by
  ext i j; simp [tens, one2_eP, Matrix.one_apply]

set_option maxHeartbeats 1600000 in
/-- **The Fierz–Pauli form between `𝟙` and `H`** at a covector `k` with `k_z = 0`, in a frame of signs `(s, −s, −s, −s)`. -/
theorem lgen_scalar {s : ℝ} (hs : s = 1 ∨ s = -1) (z : Idx 2) (k : Idx 2 → ℝ) (hk : k z = 0) (H : Matrix (Idx 2) (Idx 2) ℝ)
    (hH : ∀ i j, H i j = H j i) :
    Lgen (M := diagonal fun i => if i = z then s else -s) ![-1, 2, -2, 1] k (1 + H) -
      Lgen (M := diagonal fun i => if i = z then s else -s) ![-1, 2, -2, 1] k 1 -
      Lgen (M := diagonal fun i => if i = z then s else -s) ![-1, 2, -2, 1] k H = 4 * s * (∑ i, k i ^ 2) * H z z := by
  have a1 := hH (.inl 1) (.inl 0)
  have a2 := hH (.inr 0) (.inl 0)
  have a3 := hH (.inr 1) (.inl 0)
  have a4 := hH (.inr 0) (.inl 1)
  have a5 := hH (.inr 1) (.inl 1)
  have a6 := hH (.inr 1) (.inr 0)
  rcases hs with rfl | rfl <;> rcases z with z | z <;> fin_cases z <;>
    simp [Lgen, I1, I2, I3, I4, k2, Matrix.trace, Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, diagonal_apply,
      Matrix.one_apply, a1, a2, a3, a4, a5, a6] at hk ⊢ <;> rw [hk] <;> ring

/-- **The Fierz–Pauli form on static transverse traceless tensors**: `s|k|² Σ h_ij²`. -/
theorem lgen_tt {s : ℝ} (hs : s = 1 ∨ s = -1) (z : Idx 2) (k : Idx 2 → ℝ) (hk : k z = 0) (H : Matrix (Idx 2) (Idx 2) ℝ)
    (hH : ∀ i j, H i j = H j i) (h0 : ∀ i, H i z = 0) (ht : ∑ i, H i i = 0) (hd : ∀ i, ∑ j, H i j * k j = 0) :
    Lgen (M := diagonal fun i => if i = z then s else -s) ![-1, 2, -2, 1] k H = s * (∑ i, k i ^ 2) * ∑ i, ∑ j, H i j ^ 2 := by
  set σ : Idx 2 → ℝ := fun i => if i = z then s else -s
  have h1 : ∀ v : Idx 2 → ℝ, v z = 0 → diagonal σ *ᵥ v = (-s) • v := fun v hv => by
    funext i; rw [mulVec_diagonal]; by_cases h : i = z
    · subst h; simp [hv]
    · simp [σ, h]
  have h2 : diagonal σ * H = (-s) • H := by
    ext i j; rw [diagonal_mul]; by_cases h : i = z
    · subst h; simp [hH i j, h0]
    · simp [σ, h]
  have h3 : H *ᵥ k = 0 := funext hd
  have h4 : trace H = 0 := ht
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h5 : trace (H * H) = ∑ i, ∑ j, H i j ^ 2 := by
    simp only [trace, diag, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH j i]; ring
  have h6 : k ⬝ᵥ k = ∑ i, k i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  have h7 : diagonal σ * H * diagonal σ * H = (s * s) • (H * H) := by
    rw [Matrix.mul_assoc (diagonal σ * H), h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  have h8 : (diagonal σ * H).trace = 0 := by rw [h2, trace_smul, h4, smul_zero]
  have h9 : k2 (M := diagonal σ) k = -s * ∑ i, k i ^ 2 := by unfold k2; rw [h1 k hk, dotProduct_smul, h6, smul_eq_mul]
  have h10 : H *ᵥ (diagonal σ *ᵥ k) = 0 := by rw [h1 k hk, mulVec_smul, h3, smul_zero]
  simp only [Lgen, I1, I2, I3, I4, h7, h8, h9, h10, h5, hs2, zero_dotProduct, one_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

section coeff
variable {C : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ}

/-- the bilinear form of the coefficients at one pair of derivative indices -/
noncomputable def bil (C : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ) (μ ν : Idx 2) (x y : Fin N2 → ℝ) : ℝ := ∑ p, ∑ q, C μ ν p q * x p * y q

theorem coeffForm_polar (h2 : ∀ μ ν p q, C μ ν p q = C μ ν q p) (k : Idx 2 → ℝ) (x y : Fin N2 → ℝ) :
    coeffForm C k (x + y) - coeffForm C k x - coeffForm C k y = 2 * ∑ μ, ∑ ν, bil C μ ν x y * k μ * k ν := by
  have hS : ∀ p q, ∑ μ, ∑ ν, C μ ν p q * k μ * k ν = ∑ μ, ∑ ν, C μ ν q p * k μ * k ν := fun p q => by simp only [h2 _ _ p q]
  have e1 : ∑ μ, ∑ ν, bil C μ ν x y * k μ * k ν = ∑ p, ∑ q, (∑ μ, ∑ ν, C μ ν p q * k μ * k ν) * x p * y q := by
    simp only [bil, Finset.sum_mul]
    calc _ = ∑ μ, ∑ p, ∑ ν, ∑ q, C μ ν p q * x p * y q * k μ * k ν := Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ p, ∑ μ, ∑ ν, ∑ q, C μ ν p q * x p * y q * k μ * k ν := Finset.sum_comm
      _ = ∑ p, ∑ μ, ∑ q, ∑ ν, C μ ν p q * x p * y q * k μ * k ν :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ μ, ∑ ν, C μ ν p q * x p * y q * k μ * k ν := Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have e2 : ∑ p, ∑ q, (∑ μ, ∑ ν, C μ ν p q * k μ * k ν) * y p * x q = ∑ p, ∑ q, (∑ μ, ∑ ν, C μ ν p q * k μ * k ν) * x p * y q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hS q p]; ring
  rw [e1, two_mul]
  nth_rewrite 1 [← e2]
  simp only [coeffForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp only [Pi.add_apply]; ring

/-- a symmetric form in two indices that is `c Σ k_i²` on the covectors with `k_z = 0` is `c δ` on the other indices -/
theorem bil_values {z : Idx 2} {c : ℝ} (A : Idx 2 → Idx 2 → ℝ) (hA : ∀ μ ν, A μ ν = A ν μ)
    (h : ∀ k : Idx 2 → ℝ, k z = 0 → ∑ μ, ∑ ν, A μ ν * k μ * k ν = c * ∑ i, k i ^ 2) {i j : Idx 2} (hi : i ≠ z) (hj : j ≠ z) :
    A i j = if i = j then c else 0 := by
  have hd : ∀ i, i ≠ z → A i i = c := fun i hi => by
    have := h (Pi.single i 1) (Pi.single_eq_of_ne hi.symm _)
    simpa [Pi.single_apply, ite_pow] using this
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, hd i hi]
  · rw [if_neg hij]
    have h1 := h (Pi.single i 1 + Pi.single j 1) (by simp [Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne hj.symm])
    have e1 : ∑ μ, ∑ ν, A μ ν * (Pi.single i 1 + Pi.single j 1 : Idx 2 → ℝ) μ * (Pi.single i 1 + Pi.single j 1 : Idx 2 → ℝ) ν =
        A i i + A i j + A j i + A j j := by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have e2 : ∑ l, (Pi.single i 1 + Pi.single j 1 : Idx 2 → ℝ) l ^ 2 = 2 := by
      have : ∀ l, (Pi.single i 1 + Pi.single j 1 : Idx 2 → ℝ) l ^ 2 = (if l = i then 1 else 0) + if l = j then 1 else 0 := fun l => by
        simp only [Pi.add_apply, Pi.single_apply]
        by_cases hl : l = i
        · subst hl; simp [hij]
        · by_cases h2 : l = j
          · subst h2; rw [ite_eq_right hl]; norm_num
          · simp [hl, h2]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; norm_num
    rw [e1, e2, hd i hi, hd j hj, hA j i] at h1
    linarith
end coeff

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- the scalar `φ = h(u, u)` on the slice -/
noncomputable def phi (e : Idx 2 ≃ Fin 4) (h : ST → Fin N2 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := h (0, x) (eP (e.symm 0, e.symm 0))

/-- the density coefficients between `𝟙` and a symmetric tensor `y`, at two spatial derivative indices: `2z δ_ij y(u, u)` -/
def Scalar (cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ) (e : Idx 2 ≃ Fin 4) (z : ℝ) : Prop :=
  ∀ y : Fin N2 → ℝ, (∀ i j, y (eP (i, j)) = y (eP (j, i))) → ∀ i j, i ≠ e.symm 0 → j ≠ e.symm 0 →
    bil (fullCoeff cd) i j one2 y = if i = j then 2 * z * y (eP (e.symm 0, e.symm 0)) else 0

/-- **`z` is the static transverse traceless stiffness**: `K^TT(k) = z (2π|k|)²` on the amplitudes, the normalization of `z_stat` in the text (`2πk` is the
wave covector). -/
def Stiffness (cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ) (e : Idx 2 ≃ Fin 4) (z : ℝ) : Prop :=
  ∀ (k : Idx 2 → ℝ) (H : Matrix (Idx 2) (Idx 2) ℝ), k (e.symm 0) = 0 → (∀ i j, H i j = H j i) → (∀ i, H i (e.symm 0) = 0) → ∑ i, H i i = 0 →
    (∀ i, ∑ j, H i j * k j = 0) → symbolQ (c6 cd) k H = z * (4 * Real.pi ^ 2 * ∑ i, k i ^ 2) * ∑ i, ∑ j, H i j ^ 2

/-- **The scalar block of the density of the realization**, in flat
coordinates in which the comparison is `s·diag(1, −1, −1, −1)` with `u` the distinguished direction. -/
theorem exists_scalar (R : PrimitiveRealization hODE M 2) (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2)))
    (e : Idx 2 ≃ Fin 4) {s : ℝ} (hs : s = 1 ∨ s = -1) (hG : R.G = diagonal fun i => if i = e.symm 0 then s else -s) :
    ∃ cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ, densitySym cd = R.K ∧ ∃ z : ℝ, z ≠ 0 ∧ Scalar cd e z ∧ Stiffness cd e z := by
  obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hGi : R.G⁻¹ = diagonal fun i => if i = e.symm 0 then s else -s := by
    rw [hG]
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; split_ifs <;> linarith
  have hπ : (4 * Real.pi ^ 2) ≠ 0 := by positivity
  refine ⟨cd, hcd, u * s / (4 * Real.pi ^ 2), div_ne_zero (mul_ne_zero hu0 hs0) hπ, ?_, fun k H hk hH h0 ht hd => ?_⟩
  swap
  · rw [hu k H (by ext i j; exact (hH i j).symm), hGi, lgen_tt hs _ k hk H hH h0 ht hd]; field_simp
  intro y hy i j hi hj
  refine bil_values (fun μ ν => bil (fullCoeff cd) μ ν one2 y) (fun μ ν => by simp only [bil, fullCoeff_deriv cd μ ν]) (fun k hk => ?_) hi hj
  have h1 := coeffForm_polar (fullCoeff_comp cd) k one2 y
  have hyT : (tens (n := 2) y)ᵀ = tens y := by ext i j; exact hy j i
  have a1 : tens (n := 2) (one2 + y) = 1 + tens y := by rw [← tens_one]; rfl
  have b1 := coeffForm_full cd k (one2 + y)
  have b2 := coeffForm_full cd k one2
  have b3 := coeffForm_full cd k y
  rw [a1, hu _ _ (by rw [transpose_add, transpose_one, hyT]), hGi] at b1
  rw [tens_one, hu _ _ transpose_one, hGi] at b2
  rw [hu _ _ hyT, hGi] at b3
  have h2 := lgen_scalar hs (e.symm 0) k hk (tens y) (fun i j => hy i j)
  have hz : tens (n := 2) y (e.symm 0) (e.symm 0) = y (eP (e.symm 0, e.symm 0)) := rfl
  rw [hz] at h2
  refine mul_left_cancel₀ hπ ?_
  have h3 : 4 * Real.pi ^ 2 * (2 * (u * s / (4 * Real.pi ^ 2)) * y (eP (e.symm 0, e.symm 0)) * ∑ i, k i ^ 2) =
      2 * (u * s) * y (eP (e.symm 0, e.symm 0)) * ∑ i, k i ^ 2 := by field_simp
  rw [h3]
  linear_combination (-(4 * Real.pi ^ 2) / 2) * h1 + b1 / 2 - b2 / 2 - b3 / 2 + u / 2 * h2

section static
variable {cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ} {e : Idx 2 ≃ Fin 4} {z : ℝ} {h : ST → Fin N2 → ℝ}

theorem static_d2 (hh : ContDiff ℝ ∞ h) (hstat : ∀ p (t : ℝ), h (p + (t, 0)) = h p) (μ : Fin 4) (p : ST) : d2 h μ 0 p = 0 ∧ d2 h 0 μ p = 0 := by
  -- the time derivatives vanish
  have ht : ∀ p, fderiv ℝ h p (dirv 0) = 0 := fun p => by
    funext a
    have := Modes.d1_comp hh 0 p a
    exact this.trans (time_deriv_zero ((contDiff_pi.1 hh a).differentiable (by simp)) (fun p t => by rw [hstat]) p)
  have d0 : ∀ μ p, d2 h μ 0 p = 0 := fun μ p => by
    have : (fun q => fderiv ℝ h q (dirv 0)) = fun _ => 0 := funext ht
    simp [d2, this]
  exact ⟨d0 μ p, by rw [d2_symm hh]; exact d0 μ p⟩

theorem d2_apply (hh : ContDiff ℝ ∞ h) (μ ν : Fin 4) (p : ST) (a : Fin N2) :
    d2 h μ ν p a = fderiv ℝ (fun q => fderiv ℝ (fun q => h q a) q (dirv ν)) p (dirv μ) := by
  refine (Modes.d1_comp (Modes.d1_smooth hh ν) μ p a).trans ?_
  congr 2; funext q; exact Modes.d1_comp hh ν q a

/-- the pairing of the source with a tensor `w` -/
theorem pair_src (hh : ContDiff ℝ ∞ h) (w : Fin N2 → ℝ) (p : ST) :
    ∑ q, w q * srcJ cd e h p q = -∑ μ, ∑ ν, bil (fullCoeff cd) (e.symm μ) (e.symm ν) w (d2 h μ ν p) := by
  have h1 : ∑ q, w q * srcJ cd e h p q =
      -∑ μ, ∑ ν, bil (symCoeff cd) (e.symm μ) (e.symm ν) w (d2 h μ ν p) := by
    simp only [srcJ, euler, mul_neg, Finset.sum_neg_distrib, bil, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hswap : ∑ μ, ∑ ν, bil (symCoeff cd) (e.symm μ) (e.symm ν) w (d2 h μ ν p) =
      ∑ μ, ∑ ν, bil (symCoeff cd) (e.symm ν) (e.symm μ) w (d2 h μ ν p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [d2_symm hh]
  have hav : ∀ μ ν y, bil (fullCoeff cd) μ ν w y = (bil (symCoeff cd) μ ν w y + bil (symCoeff cd) ν μ w y) / 2 := fun μ ν y => by
    simp only [bil, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp only [fullCoeff, symCoeff]; ring
  rw [h1]
  simp only [hav, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← hswap]; ring

theorem lap_eq (hh : ContDiff ℝ ∞ h) (a : Fin N2) (x : EuclideanSpace ℝ (Fin 3)) :
    lap (fun x => h (0, x) a) x = ∑ i : Fin 3, d2 h i.succ i.succ (0, x) a := by
  have hc := contDiff_pi.1 hh a
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y => fderiv ℝ (fun x => h (0, x) a) y (EuclideanSpace.single i 1)) = fun y => d1 h i.succ (0, y) a :=
    funext fun y => (Modes.space_deriv hc 0 y i).trans (Modes.d1_comp hh _ _ _).symm
  rw [h1, Modes.space_deriv (contDiff_pi.1 (Modes.d1_smooth hh i.succ) _) 0 x i]
  exact (Modes.d1_comp (Modes.d1_smooth hh i.succ) i.succ (0, x) _).symm

/-- the sum over derivative indices, for a static field -/
theorem static_sum (hh : ContDiff ℝ ∞ h) (hstat : ∀ p (t : ℝ), h (p + (t, 0)) = h p) (w : Fin N2 → ℝ) (p : ST) (c : Fin 3 → ℝ)
    (hc : ∀ i j : Fin 3, bil (fullCoeff cd) (e.symm i.succ) (e.symm j.succ) w (d2 h i.succ j.succ p) = if i = j then c i else 0) :
    ∑ μ, ∑ ν, bil (fullCoeff cd) (e.symm μ) (e.symm ν) w (d2 h μ ν p) = ∑ i, c i := by
  have hb0 : ∀ μ ν, bil (fullCoeff cd) μ ν w 0 = 0 := fun μ ν => by simp [bil]
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun ν _ => by rw [(static_d2 hh hstat ν p).2, hb0], zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ, (static_d2 hh hstat _ p).1, hb0, zero_add]
  simp only [hc, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem succ_ne (e : Idx 2 ≃ Fin 4) (i : Fin 3) : e.symm i.succ ≠ e.symm 0 := fun h => Fin.succ_ne_zero i (e.symm.injective h)
theorem succ_iff (e : Idx 2 ≃ Fin 4) (i j : Fin 3) : e.symm i.succ = e.symm j.succ ↔ i = j :=
  ⟨fun h => Fin.succ_injective _ (e.symm.injective h), fun h => by rw [h]⟩

/-- **The Poisson equation of the invariant scalar**: `J^{uu} + Σ J^{ii} = −2zΔφ`, for every static field of symmetric tensors. -/
theorem poisson (hB : Scalar cd e z) (hh : ContDiff ℝ ∞ h) (hstat : ∀ p (t : ℝ), h (p + (t, 0)) = h p)
    (hsym : ∀ p i j, h p (eP (i, j)) = h p (eP (j, i))) (x : EuclideanSpace ℝ (Fin 3)) :
    staticRho cd e h (WithLp.ofLp x) + ∑ i, staticS cd e h (WithLp.ofLp x) i i = -2 * z * lap (phi e h) x := by
  have dsym : ∀ μ ν p i j, d2 h μ ν p (eP (i, j)) = d2 h μ ν p (eP (j, i)) := fun μ ν p i j => by
    rw [d2_apply hh, d2_apply hh]
    have : (fun q => h q (eP (i, j))) = fun q => h q (eP (j, i)) := funext fun q => hsym q i j
    rw [this]
  -- the trace of the source
  have hsum : staticRho cd e h (WithLp.ofLp x) + ∑ i, staticS cd e h (WithLp.ofLp x) i i = ∑ q, one2 q * srcJ cd e h (0, x) q := by
    have h1 : ∑ q, one2 q * srcJ cd e h (0, x) q = ∑ i, srcJ cd e h (0, x) (eP (i, i)) := by
      rw [← Equiv.sum_comp eP, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by simp [one2_eP]
    have h2 : ∑ i, srcJ cd e h (0, x) (eP (i, i)) = srcJ cd e h (0, x) (eP (e.symm 0, e.symm 0)) +
        ∑ i : Fin 3, srcJ cd e h (0, x) (eP (e.symm i.succ, e.symm i.succ)) := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ (n := 3)]
    rw [h1, h2]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    show (srcJ cd e h (0, x) _ + srcJ cd e h (0, x) _) / 2 = _
    rw [add_self_div_two]
  rw [hsum, pair_src hh, static_sum hh hstat one2 (0, x) (fun i => 2 * z * d2 h i.succ i.succ (0, x) (eP (e.symm 0, e.symm 0))) (fun i j => by
      rw [hB _ (dsym _ _ _) _ _ (succ_ne e i) (succ_ne e j)]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hij, ite_eq_right fun h' => hij ((succ_iff e i j).1 h')])]
  rw [← Finset.mul_sum, show lap (phi e h) x = _ from lap_eq hh _ x]; ring

end static

/-- the symmetrized source, which is what a carrier variation pairs with -/
noncomputable def srcSym (cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ) (e : Idx 2 ≃ Fin 4) (h : ST → Fin N2 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i j : Idx 2) : ℝ :=
  srcJ cd e h (0, x) (eP (i, j)) + srcJ cd e h (0, x) (eP (j, i))

/-- **A static response with a source of compact support**: a smooth static field of symmetric tensors whose source `J = 𝕂h` vanishes for `r > Rr`, with
`φ = h(u, u)` bounded by `C/r` at infinity (the Green response). The field itself has no compact support. -/
structure Response (cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ) (e : Idx 2 ≃ Fin 4) (h : ST → Fin N2 → ℝ) (Rr : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  static : ∀ p (t : ℝ), h (p + (t, 0)) = h p
  symm : ∀ p i j, h p (eP (i, j)) = h p (eP (j, i))
  supp : ∀ x, Rr < ‖x‖ → ∀ i j, srcSym cd e h x i j = 0
  decay : ∃ C R' : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R' ≤ ‖x‖ → |phi e h x| ≤ C / ‖x‖

theorem tail_of (hWL : Cited.WeylLiouville) (R : AnalyticRealization M 2) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2)))
    {cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ} (hcd : densitySym cd = R.K) {e : Idx 2 ≃ Fin 4} {z ε : ℝ} (hB : Scalar cd e z) (hεz : 0 < ε * z)
    {h : ST → Fin N2 → ℝ} {Rr : ℝ} (hR : 0 < Rr) (H : Response cd e h Rr) :
    ∃ B : ℝ, ∀ x, 2 * Rr < ‖x‖ →
      |phi e h x - (∫ y, ε * staticRho cd e h y) / (8 * Real.pi * (ε * z) * ‖x‖)| ≤ B / ‖x‖ ^ 2 := by
  obtain ⟨hh, hstat, hsym, hsupp, hdec⟩ := H
  let K : Set (Fin 3 → ℝ) := (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → _) '' Metric.closedBall 0 Rr
  have hK : IsCompact K := (isCompact_closedBall _ _).image (PiLp.continuous_ofLp 2 _)
  have hout : ∀ x ∉ K, Rr < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ := fun x hx => by
    by_contra hc
    exact hx ⟨WithLp.toLp 2 x, by simpa using not_lt.1 hc, rfl⟩
  have hSt := realization_static_stress R hU cd hcd e hh hstat K hK fun x hx => hsupp _ (hout x hx)
  have hSε : QEG.Tail.StaticStress K fun x i j => ε * staticS cd e h x i j :=
    ⟨hK, fun i j => contDiff_const.mul (hSt.smooth i j), fun x i j hx => by rw [hSt.supp x i j hx, mul_zero],
      fun x i j => by rw [hSt.symm], fun x j => by
        have : ∀ l, fderiv ℝ (fun y => ε * staticS cd e h y l j) x (QEG.Moments.e l) = ε * fderiv ℝ (fun y => staticS cd e h y l j) x (QEG.Moments.e l) :=
          fun l => by rw [fderiv_const_mul ((hSt.smooth l j).differentiable (by simp) x)]; rfl
        simp only [this, ← Finset.mul_sum]
        rw [hSt.cons, mul_zero]⟩
  have hφ : ContDiff ℝ ∞ (phi e h) := Modes.slice_smooth (contDiff_pi.1 hh _) 0
  have hφ2 : ContDiff ℝ 2 (phi e h) := contDiff_infty.1 hφ 2
  have key := universal_green_tail hWL hSε (ρ := fun x => ε * staticRho cd e h x) (continuous_const.mul (staticRho_continuous cd e hh) : Continuous fun x => ε * staticRho cd e h x) hR
    (fun x hx => ⟨by
      have h0 : srcJ cd e h (0, WithLp.toLp 2 x) (eP (e.symm 0, e.symm 0)) = 0 := by
        have := hsupp _ hx (e.symm 0) (e.symm 0); simp only [srcSym] at this; linarith
      show ε * srcJ cd e h _ _ = 0; rw [h0, mul_zero], fun i => by
      show ε * (srcSym cd e h _ _ _ / 2) = 0; rw [hsupp _ hx]; norm_num⟩)
    hεz hφ.continuous.locallyIntegrable hdec (fun f hf hcs => by
      have e1 : ∀ y : EuclideanSpace ℝ (Fin 3), ε * staticRho cd e h (WithLp.ofLp y) + ∑ i, ε * staticS cd e h (WithLp.ofLp y) i i =
          -2 * (ε * z) * lap (phi e h) y := fun y => by rw [← Finset.mul_sum, ← mul_add, poisson hB hh hstat hsym]; ring
      have e2 : ∫ x, phi e h x * lap f x = ∫ x, lap (phi e h) x * f x := by
        simp only [lap, Finset.mul_sum, Finset.sum_mul]
        rw [integral_finsetSum _ fun i _ => ?_, integral_finsetSum _ fun i _ => ?_]
        · exact Finset.sum_congr rfl fun i _ => ibp_dir2 hφ2 hf hcs _
        · exact ((continuous_fderiv_apply (lap_term_contDiff hφ2 _) _).mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
        · exact (hφ.continuous.mul (continuous_fderiv_apply (lap_term_contDiff hf _) _)).integrable_of_hasCompactSupport
            ((hcs.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _).mul_left
      calc ∫ x, phi e h x * (-2 * (ε * z) * lap f x) = -2 * (ε * z) * ∫ x, phi e h x * lap f x := by
            rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
        _ = _ := by rw [e2, ← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by beta_reduce; rw [e1]; ring))
  -- from almost everywhere to everywhere outside the ball, by continuity
  set Q := ∫ y, ε * staticRho cd e h y
  set I := ∫ y : EuclideanSpace ℝ (Fin 3), |ε * staticRho cd e h (WithLp.ofLp y) + ∑ i, ε * staticS cd e h (WithLp.ofLp y) i i|
  have hp : 0 < 8 * Real.pi * (ε * z) := by positivity
  refine ⟨2 * Rr * I / (8 * Real.pi * (ε * z)), fun x hx => ?_⟩
  have hiff : ∀ x : EuclideanSpace ℝ (Fin 3), 2 * Rr < ‖x‖ → (|phi e h x - Q / (8 * Real.pi * (ε * z) * ‖x‖)| ≤
      2 * Rr * I / (8 * Real.pi * (ε * z)) / ‖x‖ ^ 2 ↔
      |phi e h x * ‖x‖ ^ 2 - Q / (8 * Real.pi * (ε * z)) * ‖x‖| ≤ 2 * Rr * I / (8 * Real.pi * (ε * z))) := fun x hx => by
    have hn : 0 < ‖x‖ := by linarith
    have e1 : phi e h x * ‖x‖ ^ 2 - Q / (8 * Real.pi * (ε * z)) * ‖x‖ =
        (phi e h x - Q / (8 * Real.pi * (ε * z) * ‖x‖)) * ‖x‖ ^ 2 := by field_simp
    rw [e1, abs_mul, abs_of_pos (pow_pos hn 2), le_div_iff₀ (pow_pos hn 2)]
  rw [hiff x hx]
  by_contra hc
  let V : Set (EuclideanSpace ℝ (Fin 3)) := {x | 2 * Rr < ‖x‖ ∧
    2 * Rr * I / (8 * Real.pi * (ε * z)) < |phi e h x * ‖x‖ ^ 2 - Q / (8 * Real.pi * (ε * z)) * ‖x‖|}
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const
    (((hφ.continuous.mul (continuous_norm.pow 2)).sub (continuous_const.mul continuous_norm)).abs))
  have hV0 : volume V = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 key)
    intro hk
    have h1 := hk hy.1.le
    refine absurd ((hiff y hy.1).1 (h1.trans (le_of_eq ?_))) (not_le.2 hy.2)
    have : ‖y‖ ≠ 0 := (show 0 < ‖y‖ by have := hy.1; linarith).ne'
    field_simp
  exact (hVo.measure_pos volume ⟨x, hx, not_le.1 hc⟩).ne' hV0

end QEG.PaperI.StaticTail
