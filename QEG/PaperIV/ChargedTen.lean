module

public import Mathlib
public import QEG.PaperIV.MarkedReading
public import QEG.PaperIV.Isotropy
public import QEG.PaperIV.Generations
public import QEG.PaperIV.Series

/-!
# Paper IV, Proposition 10.11: neutral copies of the factor lemmas of `ChargedFactors`

`ChargedFactors` imports `QEG.Principle.SelectedInstances` (old layer); the lemmas used by
Proposition 10.11 are copied here verbatim, together with `first_order_of_bigO`, which reads the
first-order coefficient of an expansion `f(a) = c₀ + c₁a + O(a²)` as a derivative.
-/

@[expose] public section

open Matrix Filter Topology Asymptotics

namespace QEG.PaperIV.ChargedTen

open QEG.PaperIV

theorem legendre_quadratic {g : ℝ} (hg : 0 < g) (s : ℝ) :
    IsGreatest (Set.range fun x : ℝ => s * x - g * x ^ 2 / 2) (s ^ 2 / (2 * g)) := by
  refine ⟨⟨s / g, by field_simp; ring⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have : s ^ 2 / (2 * g) - (s * x - g * x ^ 2 / 2) = (s - g * x) ^ 2 / (2 * g) := by
    field_simp; ring
  have h := div_nonneg (sq_nonneg (s - g * x)) (by positivity : (0 : ℝ) ≤ 2 * g)
  linarith

/-! ### Return factors (C1), (C4), (C5) -/

theorem localization_weight (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≠ 1) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).trace / (1 - vecMulVec n n).trace / α = 3 / (2 * α) ∧
      3 / 2 * α ≠ 3 / (2 * α) ∧ Real.sqrt (3 / 2) ≠ 3 / 2 := by
  obtain ⟨-, h⟩ := transverse_trace n hn
  refine ⟨by rw [h]; field_simp, ?_, ?_⟩
  · intro h'
    have : α ^ 2 = 1 := by field_simp at h'; nlinarith
    have : α = 1 := by nlinarith
    exact hα1 this
  · intro h'
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    rw [h'] at this; norm_num at this

theorem self_return_weight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (y : E) (hy : y ≠ 0) :
    ‖K.starProjection y‖ ^ 2 / ‖y‖ ^ 2 = 1 ↔ y ∈ K := by
  have hy2 : ‖y‖ ^ 2 ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hy2, K.mem_iff_norm_starProjection y]
  constructor
  · intro h; exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · intro h; rw [h]

theorem closed_return {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (y : E) (hy : y ≠ 0) (hyK : y ∈ K)
    (α : ℝ) :
    1 + ‖K.starProjection y‖ ^ 2 / ‖y‖ ^ 2 * (α * α) = 1 + α ^ 2 := by
  rw [(self_return_weight K y hy).2 hyK]; ring

theorem terminal_return (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) {α : ℝ} (hα : α ≠ 0) :
    (1 - vecMulVec n n : Matrix (Fin 3) (Fin 3) ℝ).trace * (4 * Real.pi) = 8 * Real.pi ∧
      Real.exp (2 / 3 * α) * Real.exp (2 / 3 * α) = Real.exp (4 / 3 * α) ∧
      (1 : ℝ) * (4 * Real.pi) ≠ 8 * Real.pi ∧ (3 : ℝ) * (4 * Real.pi) ≠ 8 * Real.pi ∧
      Real.exp (2 * α) * Real.exp (2 * α) ≠ Real.exp (4 / 3 * α) := by
  obtain ⟨h2, -⟩ := transverse_trace n hn
  have hπ := Real.pi_pos
  refine ⟨by rw [h2]; ring, by rw [← Real.exp_add]; ring_nf, by intro h; linarith,
    by intro h; linarith, ?_⟩
  rw [← Real.exp_add]; intro h
  have := Real.exp_injective h
  apply hα; linarith

/-! ### Assembly of the return ratios -/

theorem muon_from_factors (α : ℝ) :
    (3 / (2 * α)) * Real.sqrt (MarkedReading.cayley (α / 5)) * Real.exp α *
        (1 + α ^ 2 / (1 + 3 * α)) =
      3 / (2 * α) * Real.exp α * √((1 - α / 5) / (1 + α / 5)) * (1 + α ^ 2 / (1 + 3 * α)) := by
  simp only [MarkedReading.cayley]; ring

theorem tau_from_factors (α De : ℝ) :
    (8 * Real.pi) * α⁻¹ * (Real.exp (2 / 3 * α) * Real.exp (2 / 3 * α)) / De =
      8 * Real.pi / α * Real.exp (4 / 3 * α) / De := by
  rw [← Real.exp_add]; ring_nf


/-! ### (P1) as a forced identification -/



theorem no_transported_factor {C D : Type*} (dataB : C → D) (f : C → ℝ) (c₁ c₂ : C)
    (hB : dataB c₁ = dataB c₂) (hf : f c₁ ≠ f c₂) : ¬ ∃ g : D → ℝ, f = g ∘ dataB := by
  rintro ⟨g, rfl⟩; exact hf (by simp [hB])

/-- The first-order coefficient of `f(a) = c₀ + c₁a + O(a²)` is `f'(0)`. -/
theorem first_order_of_bigO {f : ℝ → ℝ} {c₀ c₁ : ℝ}
    (h : (fun a => f a - (c₀ + c₁ * a)) =O[𝓝 0] fun a => a ^ 2) (h0 : f 0 = c₀) :
    HasDerivAt f c₁ 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h2 : (fun a : ℝ => a ^ 2) =o[𝓝 0] fun a => a := isLittleO_pow_id (by norm_num)
  refine (h.trans_isLittleO h2).congr_left fun a => ?_
  simp [h0]; ring


/-- The first-order reciprocal amplitude of the radial cochain channel: `(F_Z⁻¹)'(0) = −1/5`. -/
theorem FZinv_deriv : HasDerivAt (fun a : ℝ => √((coreR a)⁻¹)) (-(1 / 5)) 0 := by
  have h3 := FZinv_series
  have h32 : (fun a : ℝ => a ^ 3) =O[𝓝 0] fun a => a ^ 2 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha
    have ha' : |a| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ha
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
    calc |a| ^ 3 = |a| ^ 2 * |a| := by ring
      _ ≤ |a| ^ 2 * 1 := by gcongr
      _ = |a| ^ 2 := mul_one _
  have hq : (fun a : ℝ => (1 + (-1 / 5) * a + (73 / 50) * a ^ 2) - (1 + (-(1 / 5)) * a))
      =O[𝓝 0] fun a => a ^ 2 :=
    (isBigO_refl (fun a : ℝ => a ^ 2) _).const_mul_left (73 / 50) |>.congr_left fun a => by ring
  have h2 : (fun a : ℝ => √((coreR a)⁻¹) - (1 + (-(1 / 5)) * a)) =O[𝓝 0] fun a => a ^ 2 :=
    ((h3.trans h32).add hq).congr_left fun a => by ring
  exact first_order_of_bigO h2 (by simp [coreR])

/-- **(C2) Node impedance from (P2)**: if the one-way amplitude `f(kα)^{1/2}` of the node has the
first-order term of the reciprocal amplitude `F_Z⁻¹` of the radial cochain channel, then
`z_Σ = α/5`. -/
theorem node_impedance_from_core {k : ℝ}
    (hshare : HasDerivAt (fun a => √(MarkedReading.cayley (k * a)))
      (deriv (fun a : ℝ => √((coreR a)⁻¹)) 0) 0) : k = 1 / 5 := by
  rw [FZinv_deriv.deriv] at hshare
  exact MarkedReading.node_impedance hshare


/-- **(P2), positive form**: two factors that are the same function of the same data coincide. -/
theorem shared_data_factor {C D : Type*} (data : C → D) (g : D → ℝ) {c₁ c₂ : C}
    (h : data c₁ = data c₂) : (g ∘ data) c₁ = (g ∘ data) c₂ := by
  simp [Function.comp, h]

/-- **(C5), first common return**: a return that closes the projective director loop (period `π`)
and the spinorial module (`U(2π) = −1`, `U(4π) = 1`, period `4π`) is a positive common multiple of
`π` and `4π`; the least one is `4π`. -/
theorem first_common_return {θ : ℝ} (hθ : 0 < θ) {m n : ℕ} (hm : θ = m * Real.pi)
    (hn : θ = n * (4 * Real.pi)) : 4 * Real.pi ≤ θ := by
  have hpi := Real.pi_pos
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hn; simp at hn; linarith
    · exact h
  rw [hn]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  nlinarith

/-- **Theorem 10.18 with a generic closed-return factor** `c(α) = 1 + α² + O(α³)`. -/
theorem muon_from_factors_gen (α c : ℝ) :
    (3 / (2 * α)) * Real.sqrt (MarkedReading.cayley (α / 5)) * Real.exp α * c =
      3 / (2 * α) * Real.exp α * √((1 - α / 5) / (1 + α / 5)) * c := by
  unfold MarkedReading.cayley; ring


/-- **(C2) composed**: if the first-order factor of the node and of the radial cochain channel are
the same function `g` of their data (pair, gate) and the data coincide, the node amplitude has the
first-order term of `F_Z⁻¹`, so `z_Σ = α/5`. -/
theorem node_impedance_shared {C D : Type*} (data : C → D) (g : D → ℝ) {node chan : C}
    (hdata : data node = data chan) {k : ℝ}
    (hnode : HasDerivAt (fun a => √(MarkedReading.cayley (k * a))) ((g ∘ data) node) 0)
    (hchan : (g ∘ data) chan = deriv (fun a : ℝ => √((coreR a)⁻¹)) 0) : k = 1 / 5 := by
  apply node_impedance_from_core
  rw [← hchan, ← shared_data_factor data g hdata]; exact hnode

end QEG.PaperIV.ChargedTen
