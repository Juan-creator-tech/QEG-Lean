module

public import QEG.Generation

/-!
# Quantum gravity, tanda 30: the square-integrable domain of the order-zero storage

The closed return of the homogeneous vacuum minimizes the order-zero storage of a density of fixed
total charge on a cell. This file derives the form of that storage on the cells of a finite
partition from the principle of generation, so that its domain is the completion of the simple
functions in the norm `∫ρ²`, the square-integrable functions.

The storage is quadratic (the quadratic comparison of Paper I), of order zero, so it carries no
comparison between distinct cells: its coefficient matrix is diagonal. The self-storage coefficient
of a cell is physical at the stage where the cells are not yet distinguished, so it is the same on
every cell (Prop. 3.2(a) of Paper I, `physical_initial_const`).

* `ultralocal_storage`: a diagonal quadratic storage with a physical self-storage coefficient is
  `c Σ f_i²`;
* `storage_refinement`: on cells of equal measure `w`, the storage `c Σ w ρ_i²` is unchanged when
  each cell is split into `k` cells of measure `w/k` carrying the same density, so it is the
  integral `c ∫ρ²` on simple functions, and its domain is the completion `L²`;
* `storage_profile`: `Σ w ρ_i² = Q²/V + Σ w (ρ_i - Q/V)²` with `Q = Σ w ρ_i`, `V = n w`;
* `uniform_profile_unique`: at fixed charge the storage is least exactly on the uniform profile.
-/

@[expose] public section

namespace QEG.Gravity.StorageDomain

open Finset

/-- **Ultralocal storage.** A quadratic storage `S f = Σ_{ij} f_i M_{ij} f_j` of order zero
(`M` diagonal) whose self-storage coefficient `i ↦ M i i` is physical at the stage where the cells
are not yet distinguished is `c Σ f_i²`, with `c` the common self-storage coefficient. -/
theorem ultralocal_storage (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i j, i ≠ j → M i j = 0)
    (hphys : QEG.Physical (QEG.initialStage (Fin n)) (fun i => M i i)) (i₀ : Fin n)
    (f : Fin n → ℝ) :
    ∑ i, ∑ j, f i * M i j * f j = M i₀ i₀ * ∑ i, f i ^ 2 := by
  have hc : ∀ i, M i i = M i₀ i₀ := fun i =>
    QEG.physical_initial_const (fun i => M i i) hphys i i₀
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · rw [hc i]; ring
  · intro j _ hji; rw [hdiag i j (Ne.symm hji)]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Refinement.** Splitting each of the `n` cells of measure `w` into `k` cells of measure
`w/k` that carry the same density leaves the storage unchanged. -/
theorem storage_refinement (n k : ℕ) (hk : 0 < k) (w : ℝ) (ρ : Fin n → ℝ) :
    ∑ i, ∑ _j : Fin k, (w / k) * ρ i ^ 2 = ∑ i, w * ρ i ^ 2 := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Storage profile.** With `Q = Σ w ρ_i` and `V = n w`,
`Σ w ρ_i² = Q²/V + Σ w (ρ_i - Q/V)²`. -/
theorem storage_profile (n : ℕ) (hn : 0 < n) (w : ℝ) (hw : 0 < w) (ρ : Fin n → ℝ) :
    ∑ i, w * ρ i ^ 2 =
      (∑ i, w * ρ i) ^ 2 / (n * w) + ∑ i, w * (ρ i - (∑ j, w * ρ j) / (n * w)) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hV : (n : ℝ) * w ≠ 0 := by positivity
  set Q := ∑ j, w * ρ j with hQ
  have hexp : ∑ i, w * (ρ i - Q / (n * w)) ^ 2 =
      ∑ i, w * ρ i ^ 2 - 2 * (Q / (n * w)) * Q + (n * w) * (Q / (n * w)) ^ 2 := by
    have : ∀ i, w * (ρ i - Q / (n * w)) ^ 2 =
        w * ρ i ^ 2 - 2 * (Q / (n * w)) * (w * ρ i) + w * (Q / (n * w)) ^ 2 := by
      intro i; ring
    have h2 : ∑ i, 2 * (Q / (n * w)) * (w * ρ i) = 2 * (Q / (n * w)) * Q := by
      rw [← Finset.mul_sum]
    have h3 : ∑ _i : Fin n, w * (Q / (n * w)) ^ 2 = (n * w) * (Q / (n * w)) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      h2, h3]
  rw [hexp]
  field_simp
  ring

/-- **The uniform profile is the unique minimizer.** At fixed charge `Q`, every profile stores at
least `Q²/V`, with equality exactly for the uniform profile `ρ_i = Q/V`. -/
theorem uniform_profile_unique (n : ℕ) (hn : 0 < n) (w : ℝ) (hw : 0 < w) (ρ : Fin n → ℝ) :
    (∑ i, w * ρ i) ^ 2 / (n * w) ≤ ∑ i, w * ρ i ^ 2 ∧
      (∑ i, w * ρ i ^ 2 = (∑ i, w * ρ i) ^ 2 / (n * w) ↔
        ∀ i, ρ i = (∑ j, w * ρ j) / (n * w)) := by
  have h := storage_profile n hn w hw ρ
  set Q := ∑ j, w * ρ j
  have hnn : 0 ≤ ∑ i, w * (ρ i - Q / (n * w)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => by positivity)
  refine ⟨by linarith, ⟨fun he => ?_, fun hu => ?_⟩⟩
  · have h0 : ∑ i, w * (ρ i - Q / (n * w)) ^ 2 = 0 := by linarith
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0
    intro i
    have := h0' i (Finset.mem_univ i)
    have hsq : (ρ i - Q / (n * w)) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hw.ne'
      · exact h1
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    linarith
  · have h0 : ∑ i, w * (ρ i - Q / (n * w)) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hu i]; ring)
    linarith

end QEG.Gravity.StorageDomain
