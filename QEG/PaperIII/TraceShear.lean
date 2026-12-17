module

public import Mathlib

/-!
# Paper III, §7: the trace channel, the trace–shear record and the primitive relations

* `det_one_add_smul_deriv`, `jacobi_log_det` (Thm. 7.1): `d/dt det(1 + tM)|₀ = tr M`, and for
  invertible `G`, `d/dt log|det(G + th)|₀ = tr(G⁻¹h)`, so `δ log μ_G = ½ tr(G⁻¹h)`.
* `trace_line_weight`, `trace_contact` (Lemmas 7.2, 7.4): in `d` dimensions the trace line has
  frame weight `d`; with `b = d^{-1/2}(1,…,1)` and `g = ½(1,…,1) = (√d/2) b`, the contact
  `|b⟩⟨g| + |g⟩⟨b|` is `√d |b⟩⟨b|` and reads `√d τ = tr E` on `E = τ b + S`, `S ⟂ b`.
* `dewitt_trace` (Cor. 7.3): the DeWitt form on the spatial trace is `3 - 9/2 = -3/2`.
* `trace_shear_split`, `trace_shear_norm` (Thm. 7.5): `E = (tr E/3) I + S` with `tr S = 0`,
  orthogonal in the Hilbert–Schmidt comparison, `tr E² = (tr E)²/3 + tr S²`; the source map
  `(√ρ τ, S)` has norm `ρ τ² + |S|²`, and the coupling fixes `ρ = |I₁(b)|² = 3`.
* `return_dimension` (Cor. 7.6): `ρ = d` and `2ρ² = 18` with `ρ > 0` hold together iff `d = 3`.
* `series_elimination`, `chain_elimination`, `parallel_relations` (Lemma 7.10): eliminating an
  interior node of two relations gives `κ₁κ₂/(κ₁+κ₂)(I - T)` (minimum attained), a chain of `n`
  equal relations gives `κ/n`, and relations on the same endpoints add.
* `orbit_eigenvalues` (Lemma 7.15): on the Walsh character of Hamming weight `k` the orbit
  Laplacians `A₁, A₂, A₃` have eigenvalues `2k`, `2k(3-k)` and `1 - (-1)^k`.
-/

@[expose] public section

open Polynomial Matrix

namespace QEG.PaperIII

/-! ## The trace channel (Jacobi) -/

theorem det_one_add_smul_deriv {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  set q := (det (1 + (X : ℝ[X]) • M.map C)).divX.divX
  have hfun : (fun t : ℝ => (1 + t • M).det) = fun t => 1 + M.trace * t + q.eval t * t ^ 2 := by
    funext t; exact det_one_add_smul t M
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => 1 + M.trace * t) M.trace 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul M.trace).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => q.eval t * t ^ 2)
      (q.derivative.eval 0 * 0 ^ 2 + q.eval 0 * (↑2 * 0 ^ (2 - 1))) 0 :=
    (q.hasDerivAt 0).fun_mul (hasDerivAt_pow 2 (0 : ℝ))
  convert h1.add h2 using 1
  simp

theorem jacobi_log_det {n : Type*} [Fintype n] [DecidableEq n] (G h : Matrix n n ℝ)
    (hG : G.det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (G + t • h).det) (G⁻¹ * h).trace 0 := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hfac : (fun t : ℝ => (G + t • h).det) = fun t => G.det * (1 + t • (G⁻¹ * h)).det := by
    funext t
    rw [← det_mul, mul_add, mul_one, mul_smul_comm, ← mul_assoc, mul_nonsing_inv G hu, one_mul]
  have hd : HasDerivAt (fun t : ℝ => (G + t • h).det) (G.det * (G⁻¹ * h).trace) 0 := by
    rw [hfac]; exact (det_one_add_smul_deriv (G⁻¹ * h)).const_mul G.det
  have h0 : (G + (0 : ℝ) • h).det = G.det := by simp
  have := hd.log (by rw [h0]; exact hG)
  rw [h0] at this
  convert this using 1
  field_simp

/-! ## Frame record and trace contact -/

theorem trace_line_weight (d : ℕ) : ∑ _i : Fin d, (1 : ℝ) ^ 2 = d := by simp

theorem trace_contact (d : ℕ) (hd : 0 < d) (τ : ℝ) (S : Fin d → ℝ) (hS : ∑ i, S i = 0) :
    let b : Fin d → ℝ := fun _ => (Real.sqrt d)⁻¹
    let g : Fin d → ℝ := fun _ => 1 / 2
    let E : Fin d → ℝ := fun i => τ * b i + S i
    (∀ i, g i = Real.sqrt d / 2 * b i) ∧
    (∀ x : Fin d → ℝ, ∀ i, b i * (∑ j, g j * x j) + g i * (∑ j, b j * x j) =
      Real.sqrt d * (b i * ∑ j, b j * x j)) ∧
    (∑ i, b i * (Real.sqrt d * (b i * ∑ j, b j * E j)) = Real.sqrt d * τ) ∧
    Real.sqrt d * τ = ∑ i, E i := by
  intro b g E
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  have hss : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdpos.le
  have hbE : ∑ j, b j * E j = τ := by
    simp only [b, E, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hS, mul_zero, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hdpos.le]; ring
  refine ⟨fun i => by simp only [g, b]; field_simp, fun x i => ?_, ?_, ?_⟩
  · simp only [g, b, ← Finset.mul_sum]
    field_simp
    ring
  · rw [hbE]
    simp only [b, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hdpos.le]
  · simp only [E, b, Finset.sum_add_distrib, hS, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hdpos.le]; ring

/-- The DeWitt form on the spatial trace, `h·h - ½(tr h)²` with `h·h = 3`, `tr h = -3`. -/
theorem dewitt_trace : (3 : ℝ) - (1 / 2) * (-3) ^ 2 = -3 / 2 := by norm_num

/-! ## The trace–shear source record -/

theorem trace_shear_split (E : Matrix (Fin 3) (Fin 3) ℝ) :
    let S := E - (E.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    E = (E.trace / 3) • 1 + S ∧ S.trace = 0 ∧ ((1 : Matrix (Fin 3) (Fin 3) ℝ) * S).trace = 0 := by
  intro S
  refine ⟨by simp [S], ?_, ?_⟩
  · simp [S, trace_sub, trace_smul, trace_one]
  · rw [one_mul]; simp [S, trace_sub, trace_smul, trace_one]

theorem trace_shear_norm (E : Matrix (Fin 3) (Fin 3) ℝ) :
    let S := E - (E.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (E * E).trace = E.trace ^ 2 / 3 + (S * S).trace := by
  intro S
  simp only [S, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    trace_sub, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin]
  push_cast
  ring

theorem source_family_norm (ρ τ s : ℝ) (hρ : 0 ≤ ρ) :
    (Real.sqrt ρ * τ) ^ 2 + s = ρ * τ ^ 2 + s := by
  rw [mul_pow, Real.sq_sqrt hρ]

/-- The coupling reads `I₁(b) = √3`, so `ρ = 3`. -/
theorem coupling_slot : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The two determinations of the trace slot agree exactly in three spatial dimensions. -/
theorem return_dimension (d ρ : ℝ) (hρ : 0 < ρ) :
    (ρ = d ∧ 2 * ρ ^ 2 = 18) ↔ (d = 3 ∧ ρ = 3) := by
  constructor
  · rintro ⟨h1, h2⟩
    have : ρ = 3 := by nlinarith
    exact ⟨by linarith, this⟩
  · rintro ⟨h1, h2⟩; subst h2; exact ⟨h1.symm, by norm_num⟩

/-! ## One primitive relation per direction -/

/-- Eliminating the interior node of two relations in series. -/
theorem series_elimination (κ₁ κ₂ x₀ x₂ : ℝ) (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    (∀ x₁, κ₁ * κ₂ / (κ₁ + κ₂) * (x₀ - x₂) ^ 2 ≤ κ₁ * (x₀ - x₁) ^ 2 + κ₂ * (x₁ - x₂) ^ 2) ∧
    κ₁ * (x₀ - (κ₁ * x₀ + κ₂ * x₂) / (κ₁ + κ₂)) ^ 2 +
      κ₂ * ((κ₁ * x₀ + κ₂ * x₂) / (κ₁ + κ₂) - x₂) ^ 2 =
      κ₁ * κ₂ / (κ₁ + κ₂) * (x₀ - x₂) ^ 2 := by
  have hs : 0 < κ₁ + κ₂ := by linarith
  constructor
  · intro x₁
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith [sq_nonneg ((κ₁ + κ₂) * x₁ - κ₁ * x₀ - κ₂ * x₂)]
  · field_simp; ring

/-- A chain of `n` equal relations blocks to `κ/n`: the series rule `1/κ_eff = Σ 1/κ_j`. -/
theorem chain_elimination (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (hn : 0 < n) :
    (∑ _j : Fin n, κ⁻¹)⁻¹ = κ / n := by
  simp [Finset.sum_const, Finset.card_univ]
  field_simp

/-- Relations joining the same endpoints add. -/
theorem parallel_relations {ι : Type*} (s : Finset ι) (κ : ι → ℝ) (u : ℝ) :
    ∑ j ∈ s, κ j * u = (∑ j ∈ s, κ j) * u := by
  rw [Finset.sum_mul]

/-! ## Cubic orbit classification -/

/-- Eigenvalues of the orbit Laplacians on the Walsh character `σ`: each translation `u` acts by
`(-1)^{⟨σ,u⟩}`, so `A_r` has eigenvalue `Σ_{|u|=r} (1 - (-1)^{⟨σ,u⟩})`. -/
theorem orbit_eigenvalues (σ : Fin 3 → Fin 2) :
    let s : Fin 3 → ℝ := fun i => if σ i = 0 then 1 else -1
    let k : ℝ := ∑ i, (if σ i = 0 then 0 else 1)
    (∑ i, (1 - s i)) = 2 * k ∧
    ((1 - s 0 * s 1) + (1 - s 0 * s 2) + (1 - s 1 * s 2)) = 2 * k * (3 - k) ∧
    (1 - s 0 * s 1 * s 2) = 1 - (-1) ^ (∑ i, (if σ i = 0 then 0 else 1 : ℕ)) := by
  intro s k
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
  have h2 : σ 2 = 0 ∨ σ 2 = 1 := by omega
  rcases h0 with a | a <;> rcases h1 with b | b <;> rcases h2 with c | c <;>
    simp [s, k, Fin.sum_univ_three, a, b, c] <;> norm_num

end QEG.PaperIII
