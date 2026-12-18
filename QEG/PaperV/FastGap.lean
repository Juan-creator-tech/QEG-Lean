module

public import Mathlib
public import QEG.TTKernel

/-!
# Paper V: fast gap, Einstein-pole data and the one-step Jacobian

* Supp. Prop. `qeguvconcretekineticgap`: `kinetic_floor` (`δ_kin = min{1, 4πα} = 4πα`),
  `fast_frequency_floor` (least fast frequency `√(1 + ν min{0, b})`), `eliminated_gap`
  (`Q₂H₀Q₂ ≥ Δ₂Q₂` with a positive quartic compression); the SI value is `si_cell_representative`;
* Supp. Cor. `qegEinsteinPoleCertificate`: `einstein_pole_data` (`dim ker K_TT = 2` from Paper I's
  traceless count, no spectrum below the trace level `√(3νa₀)` off the kernel);
* Supp. Cor. `qeguvjacobian`: `triangular_jacobian`, `gaussian_diagonal`.
-/

@[expose] public section

open Real Polynomial

namespace QEG.PaperV

/-! ### Supp. Prop. `qeguvconcretekineticgap` -/

/-- **Kinetic floor**: the carrier metric is the identity and the compact electric form has
coefficient `g² = 4πα`; on the substrate window `g² < 1`, so `δ_kin^full = min{1, g²} = 4πα > 0`. -/
theorem kinetic_floor {A : ℝ} (h1 : 137.035998 ≤ A) :
    0 < 4 * π / A ∧ 4 * π / A < 1 ∧ min 1 (4 * π / A) = 4 * π / A := by
  have hA : 0 < A := by linarith
  have hp := Real.pi_lt_d2
  have hlt : 4 * π / A < 1 := by rw [div_lt_one hA]; linarith
  exact ⟨by positivity, hlt, min_eq_right hlt.le⟩

/-- **Lowest fast frequency**: over the nonzero cube characters (`|σ| ≥ 1`), the temporal
frequencies `√|σ|` and the spatial ones `√(|σ| + ν m_j)`, `m = (3a, b, b, b, b, b)`, `a ≥ 0`,
`ν ≥ 0`, have least square `1 + ν min{0, b}`. -/
theorem fast_frequency_floor {ν a b : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ a) :
    let m : Fin 6 → ℝ := fun j => if j = 0 then 3 * a else b
    IsLeast ({x : ℝ | ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3 ∧ x = s} ∪
        {x : ℝ | ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3 ∧ ∃ j, x = s + ν * m j}) (1 + ν * min 0 b) := by
  intro m
  constructor
  · rcases le_total 0 b with hb | hb
    · left; exact ⟨1, le_rfl, by norm_num, by rw [min_eq_left hb]; simp⟩
    · right; refine ⟨1, le_rfl, by norm_num, 1, ?_⟩
      simp [m, min_eq_right hb]
  · rintro x (⟨s, hs, -, rfl⟩ | ⟨s, hs, -, j, rfl⟩)
    · have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have : ν * min 0 b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν (min_le_left _ _)
      linarith
    · have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have hm : min 0 b ≤ m j := by
        simp only [m]; split_ifs
        · exact (min_le_left _ _).trans (by positivity)
        · exact min_le_right _ _
      have := mul_le_mul_of_nonneg_left hm hν
      linarith

/-- **First eliminated gap**: an excited state of the fast oscillators (some occupation `nᵢ ≥ 1`)
has excitation energy `Σ ωᵢnᵢ ≥ ω₀` when every frequency is `≥ ω₀ ≥ 0`, and a positive quartic
compression `V ≥ 0` cannot lower it: `Q₂H₀Q₂ ≥ Δ₂ Q₂` on the occupation basis. -/
theorem eliminated_gap {ι : Type*} [Fintype ι] (ω : ι → ℝ) {ω₀ : ℝ} (h0 : 0 ≤ ω₀)
    (hω : ∀ i, ω₀ ≤ ω i) (n : ι → ℕ) (hn : n ≠ 0) {V : ℝ} (hV : 0 ≤ V) :
    ω₀ ≤ ∑ i, ω i * n i + V := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h; push Not at h; exact hn (funext h)
  have hi1 : (1 : ℝ) ≤ n i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have hterm : ω₀ ≤ ω i * n i := by nlinarith [hω i]
  have hrest : ∀ j ∈ Finset.univ, 0 ≤ ω j * n j := fun j _ =>
    mul_nonneg ((h0.trans (hω j))) (Nat.cast_nonneg _)
  have := Finset.single_le_sum hrest (Finset.mem_univ i)
  linarith

/-! ### Supp. Cor. `qegEinsteinPoleCertificate` -/

/-- **Finite Einstein-pole data**: the TT kernel has dimension two (the traceless symmetric
tensors of the transverse plane, Paper I's `finrank_traceless` with `D = 4`); every other physical
frequency is at least the trace level `√(3νa₀)`, so `Spec(K|_{ker⊥}) ∩ (0, Δ_phys) = ∅` with
`Δ_phys = E_* min{1, √(3νa₀)} = E_* √(3νa₀)`, and the fast block starts at `√(1 + ν min{0,b₀})`. -/
theorem einstein_pole_data {ν a₀ b₀ : ℝ} (hν : 0 < ν) (hν1 : ν < 1 / 10) (ha0 : 0 < a₀)
    (ha1 : a₀ ≤ 1) (hb0 : -(1 / 10) < ν * b₀) (hb1 : ν * b₀ ≤ 0) :
    Module.finrank ℝ (LinearMap.ker (QEG.TT.traceQ 2)) = 2 ∧
    min 1 (√(3 * ν * a₀)) = √(3 * ν * a₀) ∧ 0 < √(3 * ν * a₀) ∧
    (∀ s : ℕ, 1 ≤ s → √(3 * ν * a₀) ≤ √(s : ℝ)) ∧
    (∀ s : ℕ, 1 ≤ s → ∀ m : ℝ, min 0 b₀ ≤ m → √(3 * ν * a₀) ≤ √(s + ν * m)) := by
  have hmin : min 0 b₀ = b₀ := by
    have : b₀ ≤ 0 := by
      by_contra h; push Not at h; nlinarith
    exact min_eq_right this
  have h3 : 3 * ν * a₀ < 1 / 2 := by nlinarith
  refine ⟨?_, ?_, Real.sqrt_pos.mpr (by positivity), fun s hs => ?_, fun s hs m hm => ?_⟩
  · rw [QEG.TT.finrank_traceless (by norm_num)]; rfl
  · apply min_eq_right
    rw [Real.sqrt_le_one]; linarith
  · apply Real.sqrt_le_sqrt
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  · apply Real.sqrt_le_sqrt
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [hmin] at hm
    have := mul_le_mul_of_nonneg_left hm hν.le
    linarith

/-! ### Supp. Cor. `qeguvjacobian` -/

/-- **Spectrum of a triangular one-step Jacobian**: an upper-triangular Jacobian (in the coupling
chart ordered by engineering dimension) has characteristic polynomial `∏ (X - Jᵢᵢ)`; with the
Gaussian diagonal `2^{4-2rᵢ}` the relevant and marginal part is `{16, 4, 4, 1, 1, 1, 1}` and every
irrelevant coordinate (`rᵢ ≥ 3`) contracts by at least `1/4`. -/
theorem triangular_jacobian {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsUpperTriangular)
    (r : Fin n → ℕ) (hdiag : ∀ i, J i i = 2 ^ (4 : ℤ) / 2 ^ (2 * r i : ℤ)) :
    J.charpoly = ∏ i, (X - C (J i i)) ∧ ∀ i, 3 ≤ r i → J i i ≤ 1 / 4 := by
  refine ⟨Matrix.charpoly_of_isUpperTriangular J hJ, fun i hi => ?_⟩
  rw [hdiag i]
  have h1 : (2 : ℝ) ^ (6 : ℤ) ≤ 2 ^ (2 * r i : ℤ) := by
    apply zpow_le_zpow_right₀ (by norm_num); push_cast; omega
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
  have : (2 : ℝ) ^ (6 : ℤ) = 64 := by norm_num
  linarith

/-- The relevant–marginal diagonal: `r = (0, 1, 1, 2, 2, 2, 2)` gives `{16, 4, 4, 1, 1, 1, 1}`. -/
theorem gaussian_diagonal :
    (fun r : ℕ => (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * r : ℤ)) '' {0, 1, 2} = {16, 4, 1} := by
  ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr | hr | hr, rfl⟩ <;> subst hr <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩

end QEG.PaperV
