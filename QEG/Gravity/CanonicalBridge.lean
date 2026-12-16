module

public import QEG.Gravity.PositiveRemainder
public import QEG.Gravity.FlowContraction
public import QEG.Gravity.ReturnPositivity
public import QEG.Gravity.RemainderTransfer
public import QEG.Gravity.Remainder

/-!
# Quantum gravity, tanda 35: the signed remainder, the coefficient extraction, parity and the
canonical trajectory

* `second_order_remainder`: for `A ≥ 0`, `B ≥ 0` symmetric, `R₀ = A⁻¹`, `R = (A+B)⁻¹`, the
  remainder of the Feshbach operator after second order has a sign and is bounded by the
  third-order term: `0 ≤ ⟨v, R₀ v⟩ - ⟨v, R v⟩ ≤ ⟨R₀ v, B R₀ v⟩`.
* `second_order_carrier`: at the carrier point its relative size `𝔎 (V/U)(V/Δ)²` is at most
  `1.6·10⁻¹³⁰` for every `𝔎 ≤ 10³⁰`; `carrier_flow_second` gives the window of `143` steps.
* `second_order_moment`, `second_order_alpha`: the closed return moves by less than
  `1.6·10⁻⁶⁸` under the complete remainder after second order.
* `extraction_lipschitz`, `extraction_carrier`: the covariant coefficients `r = E g` read by a
  linear extraction of norm `𝔎` inherit the Lipschitz bound `𝔎 L`; at the carrier point, with
  `𝔎 ≤ 10³⁰` and normalized sensitivities at most one, it is below `10⁻¹³`.
* `octahedral_inversion`, `inverse_commute`, `schur_commute`: the spatial inversion commutes
  with the Laplacian of the cell, and a Feshbach step whose blocks commute with it preserves it.
* `trajectory_step`: comparison of a presentation with the canonical trajectory.
* `mismatch_carrier`, `geometric_half`: two presentations whose sources differ by at most
  `2·4 C B₀²` stay within `2·10⁻⁵⁹` of each other beyond the contracted initial difference.
-/

@[expose] public section

namespace QEG.Gravity.CanonicalBridge

open Real InnerProductSpace Finset

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Signed remainder after second order.** `0 ≤ ⟨v, R₀ v⟩ - ⟨v, R v⟩ ≤ ⟨R₀ v, B R₀ v⟩`. -/
theorem second_order_remainder (A B R R₀ : E →ₗ[ℝ] E)
    (hAs : PositiveRemainder.Symm A) (hAp : PositiveRemainder.Pos A)
    (hBs : PositiveRemainder.Symm B) (hBp : PositiveRemainder.Pos B)
    (hR : ∀ x, (A + B) (R x) = x) (hR' : ∀ x, R ((A + B) x) = x)
    (hR₀ : ∀ x, A (R₀ x) = x) (hR₀' : ∀ x, R₀ (A x) = x) (v : E) :
    0 ≤ ⟪v, R₀ v⟫ - ⟪v, R v⟫ ∧ ⟪v, R₀ v⟫ - ⟪v, R v⟫ ≤ ⟪R₀ v, B (R₀ v)⟫ := by
  have h2 := PositiveRemainder.resolvent_two_step A B R R₀ hR hR' hR₀ hR₀' v
  obtain ⟨t0, t1⟩ :=
    PositiveRemainder.third_order_remainder A B R R₀ hAs hAp hBs hBp hR hR₀ v
  -- `⟨v, R₀ B R₀ v⟩ = ⟨R₀ v, B R₀ v⟩` by symmetry of `R₀`
  have hR₀s : PositiveRemainder.Symm R₀ := PositiveRemainder.inverse_symm A R₀ hAs hR₀
  have hsym : ⟪v, R₀ (B (R₀ v))⟫ = ⟪R₀ v, B (R₀ v)⟫ := (hR₀s v (B (R₀ v))).symm
  have heq : ⟪v, R₀ v⟫ - ⟪v, R v⟫ =
      ⟪R₀ v, B (R₀ v)⟫ - ⟪v, R₀ (B (R (B (R₀ v))))⟫ := by
    rw [h2, inner_add_right, inner_sub_right, hsym]; ring
  rw [heq]
  constructor <;> linarith

end Abstract

/-! ## The carrier point -/

/-- **Relative remainder after second order.** `𝔎 (V/U)(V/Δ)² ≤ 1.6·10⁻¹³⁰` for `𝔎 ≤ 10³⁰`. -/
theorem second_order_carrier (U x Δ K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (hx : x ^ 2 ≤ 18)
    (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U / Δ) ^ 2 ≤ 1.6e-130 := by
  obtain ⟨c0, c1⟩ := ReturnPositivity.coeff_bound x hx
  set c := (42 : ℝ) ^ 4 * (6 * x ^ 4)
  have hΔ0 : 0 < Δ := by linarith
  have he : c * U / Δ ≤ 1.6e-85 := by
    rw [div_le_iff₀ hΔ0]
    have : c * U ≤ 6.05e9 * 5e-95 := mul_le_mul c1 hU hU0 (by norm_num)
    nlinarith
  have he0 : 0 ≤ c * U / Δ := by positivity
  have he2 : (c * U / Δ) ^ 2 ≤ (1.6e-85) ^ 2 := pow_le_pow_left₀ he0 he 2
  calc K * c * (c * U / Δ) ^ 2 ≤ 1e30 * 6.05e9 * (1.6e-85) ^ 2 := by
        apply mul_le_mul (mul_le_mul hK c1 c0 (by norm_num)) he2 (by positivity) (by positivity)
    _ ≤ 1.6e-130 := by norm_num

/-- **Window from the signed remainder.** -/
theorem carrier_flow_second (U x Δ K η : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30) (hη0 : 0 ≤ η)
    (hη : η ≤ K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U / Δ) ^ 2) :
    ∃ M : ℕ, 143 ≤ M ∧ (M : ℝ) * (54 * 9 ^ 2 * U * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ M ≤ 11 / 10 :=
  Remainder.carrier_window U η hUlo hU hη0
    ((hη.trans (second_order_carrier U x Δ K (by linarith) hU hx hΔ hK0 hK)).trans
      (by norm_num))

/-- **Shift of the Cayley generator.** A remainder `|R| ≤ 𝔎₀ V³/Δ²`, `𝔎₀ ≤ 1`, of the trace
quartic coefficient shifts the generator by `|R|/(2𝒥U²) < 1.7·10⁻⁶⁴`. -/
theorem second_order_moment (U x Δ J K₀ R : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (hJ : 8.3e-3 ≤ J) (_hK0 : 0 ≤ K₀) (hK : K₀ ≤ 1)
    (hR : |R| ≤ K₀ * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U) ^ 3 / Δ ^ 2) :
    |R| / (2 * J * U ^ 2) < 1.7e-64 := by
  obtain ⟨c0, c1⟩ := ReturnPositivity.coeff_bound x hx
  set c := (42 : ℝ) ^ 4 * (6 * x ^ 4)
  have hU0 : 0 < U := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hJ0 : 0 < J := by linarith
  have hD : 0 < 2 * J * U ^ 2 := by positivity
  have heq : K₀ * (c * U) ^ 3 / Δ ^ 2 / (2 * J * U ^ 2) = K₀ * c ^ 3 * U / (2 * J * Δ ^ 2) := by
    field_simp
  have h1 : |R| / (2 * J * U ^ 2) ≤ K₀ * c ^ 3 * U / (2 * J * Δ ^ 2) := by
    rw [← heq]; exact div_le_div_of_nonneg_right hR hD.le
  have hc3 : c ^ 3 ≤ (6.05e9) ^ 3 := pow_le_pow_left₀ c0 c1 3
  have hΔ2 : (2 : ℝ) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (by norm_num) hΔ 2
  have hnum : K₀ * c ^ 3 * U ≤ 1 * (6.05e9) ^ 3 * 5e-95 :=
    mul_le_mul (mul_le_mul hK hc3 (by positivity) (by norm_num)) hU hU0.le (by positivity)
  have hden : 2 * 8.3e-3 * (2 : ℝ) ^ 2 ≤ 2 * J * Δ ^ 2 := by
    have := mul_le_mul hJ hΔ2 (by norm_num) hJ0.le
    nlinarith
  have h2 : K₀ * c ^ 3 * U / (2 * J * Δ ^ 2) ≤
      1 * (6.05e9) ^ 3 * 5e-95 / (2 * 8.3e-3 * (2 : ℝ) ^ 2) :=
    div_le_div₀ (by norm_num) hnum (by norm_num) hden
  have h3 : 1 * (6.05e9 : ℝ) ^ 3 * 5e-95 / (2 * 8.3e-3 * (2 : ℝ) ^ 2) < 1.7e-64 := by
    norm_num
  linarith

/-- **The closed return under the complete remainder after second order.** -/
theorem second_order_alpha (z q q' : ℝ) (hz1 : 0.0072451868 ≤ z) (hz2 : z ≤ 0.0072451869)
    (hq : 11.975 ≤ q) (hδ : |q' - q| ≤ 1.7e-64) :
    |(1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))| < 1.6e-68 := by
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  have hq' : 11.97 ≤ q' := by linarith
  have hz0 : 0 < z := by linarith
  have hA : 1.0867 ≤ 1 + z * q := by nlinarith
  have hB : 1.0867 ≤ 1 + z * q' := by nlinarith
  rw [RemainderTransfer.return_shift z q q' (by linarith) (by linarith), abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * z ^ 2),
    abs_of_pos (by positivity : (0 : ℝ) < (1 + z * q) * (1 + z * q'))]
  have hAB : 1.0867 * 1.0867 ≤ (1 + z * q) * (1 + z * q') :=
    mul_le_mul hA hB (by norm_num) (by linarith)
  have hqq : |q - q'| ≤ 1.7e-64 := by rw [abs_sub_comm]; exact hδ
  have hz2' : z ^ 2 ≤ 0.0072451869 ^ 2 := pow_le_pow_left₀ hz0.le hz2 2
  rw [div_lt_iff₀ (by positivity)]
  have hnum : 2 * z ^ 2 * |q - q'| ≤ 2 * 0.0072451869 ^ 2 * 1.7e-64 := by
    have := mul_le_mul hz2' hqq (abs_nonneg _) (by positivity)
    nlinarith
  nlinarith

/-! ## Extraction of the covariant coefficients -/

section Extraction

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- **The extracted coefficients inherit the Lipschitz bound.** If the generated source is
`L`-Lipschitz and the extraction `E` is linear with `‖E y‖ ≤ 𝔎 ‖y‖`, the covariant
coefficients `E (g r)` are `𝔎 L`-Lipschitz. -/
theorem extraction_lipschitz (E : Y →+ Y) (K L : ℝ) (hK : ∀ y, ‖E y‖ ≤ K * ‖y‖) (hK0 : 0 ≤ K)
    (g : X → Y) (hg : ∀ r s, ‖g r - g s‖ ≤ L * ‖r - s‖) (r s : X) :
    ‖E (g r) - E (g s)‖ ≤ K * L * ‖r - s‖ := by
  rw [← map_sub]
  calc ‖E (g r - g s)‖ ≤ K * ‖g r - g s‖ := hK _
    _ ≤ K * (L * ‖r - s‖) := mul_le_mul_of_nonneg_left (hg r s) hK0
    _ = K * L * ‖r - s‖ := by ring

end Extraction

/-- **Lipschitz constant of the covariant coefficients at the carrier point.** With extraction
norm `𝔎 ≤ 10³⁰`, sensitivities to the normalized coefficients at most one, vertices of norm at most
`2·10⁻⁴⁴` and fast floor `Δ ≥ 1/2`, the constant is below `10⁻¹³` and the step contracts with
`1/4 + L ≤ 1/2`. -/
theorem extraction_carrier (K a b c β Δ : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30) (ha0 : 0 ≤ a)
    (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 1) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 2e-44) (hΔ : 1 / 2 ≤ Δ) :
    K * (b * β / Δ + β * a * β / Δ ^ 2 + β * c / Δ) ≤ 1e-13 ∧
      1 / 4 + K * (b * β / Δ + β * a * β / Δ ^ 2 + β * c / Δ) ≤ 1 / 2 := by
  have hKa : K * a ≤ 1e30 := by nlinarith
  have hKb : K * b ≤ 1e30 := by nlinarith
  have hKc : K * c ≤ 1e30 := by nlinarith
  have hΔ0 : 0 < Δ := by linarith
  have key := FlowContraction.source_lipschitz_carrier (K * a) (K * b) (K * c) β Δ
    (by positivity) hKa (by positivity) hKb (by positivity) hKc hβ0 hβ hΔ
  have heq : K * (b * β / Δ + β * a * β / Δ ^ 2 + β * c / Δ) =
      K * b * β / Δ + β * (K * a) * β / Δ ^ 2 + β * (K * c) / Δ := by ring
  rw [heq]; exact key

/-! ## Spatial inversion -/

/-- **The inversion is a symmetry of the cell Laplacian.** On the six faces of the cube, with
faces `2k` and `2k+1` opposite, the Laplacian of the dual octahedron has `4` on the diagonal, `0`
between opposite faces and `-1` between adjacent faces; the inversion exchanges opposite faces and
leaves it invariant. -/
theorem octahedral_inversion (L : Fin 6 → Fin 6 → ℤ)
    (hL : ∀ i j, L i j = if i = j then 4 else if i.val / 2 = j.val / 2 then 0 else -1)
    (σ : Fin 6 → Fin 6) (hσ : ∀ i : Fin 6, (σ i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1)
    (i j : Fin 6) : L (σ i) (σ j) = L i j := by
  rw [hL, hL]
  have hi := hσ i
  have hj := hσ j
  have hi6 := i.isLt
  have hj6 := j.isLt
  have e1 : (σ i = σ j ↔ i = j) := by
    rw [Fin.ext_iff, Fin.ext_iff]; split_ifs at hi hj <;> omega
  have e2 : ((σ i).val / 2 = (σ j).val / 2 ↔ i.val / 2 = j.val / 2) := by
    split_ifs at hi hj <;> omega
  by_cases h1 : i = j
  · rw [ite_eq_left (e1.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 (e1.1 h)), ite_eq_right h1]
    by_cases h2 : i.val / 2 = j.val / 2
    · rw [ite_eq_left (e2.2 h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 (e2.1 h)), ite_eq_right h2]

/-- **The inversion is an involution without fixed faces.** -/
theorem inversion_involution (σ : Fin 6 → Fin 6)
    (hσ : ∀ i : Fin 6, (σ i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1) (i : Fin 6) :
    σ (σ i) = i ∧ σ i ≠ i := by
  have hi := hσ i
  have hii := hσ (σ i)
  have hi6 := i.isLt
  constructor
  · rw [Fin.ext_iff]; split_ifs at hi hii <;> omega
  · intro h; rw [Fin.ext_iff] at h; split_ifs at hi <;> omega

section Ring

variable {𝓡 : Type*} [Ring 𝓡]

/-- **A symmetry of a block commutes with its inverse.** -/
theorem inverse_commute (u A G : 𝓡) (hu : u * A = A * u) (h1 : G * A = 1) (h2 : A * G = 1) :
    u * G = G * u := by
  calc u * G = G * A * (u * G) := by rw [h1, one_mul]
    _ = G * (u * A) * G := by rw [hu]; noncomm_ring
    _ = G * u := by rw [mul_assoc, mul_assoc, h2, mul_one]

/-- **A Feshbach step preserves a reducing symmetry.** If the symmetry commutes with the fast
block and with the two vertices, it commutes with the generated term `B A⁻¹ C`. -/
theorem schur_commute (u A G B C : 𝓡) (hA : u * A = A * u) (hB : u * B = B * u)
    (hC : u * C = C * u) (h1 : G * A = 1) (h2 : A * G = 1) :
    u * (B * G * C) = B * G * C * u := by
  have hG := inverse_commute u A G hA h1 h2
  calc u * (B * G * C) = u * B * G * C := by noncomm_ring
    _ = B * (u * G) * C := by rw [hB]; noncomm_ring
    _ = B * G * (u * C) := by rw [hG]; noncomm_ring
    _ = B * G * C * u := by rw [hC]; noncomm_ring

end Ring

/-! ## The canonical trajectory -/

/-- **Mismatch of the sources at the carrier point.** Two presentations with sources of norm at
most `C B_j² ≤ 4 C B₀²` differ by at most `8 C B₀² < 10⁻⁵⁹` for `C ≤ 10³⁰`, `B₀ ≤ 7·10⁻⁴⁶`. -/
theorem mismatch_carrier (C B₀ : ℝ) (_hC0 : 0 ≤ C) (hC : C ≤ 1e30) (hB0 : 0 ≤ B₀)
    (hB : B₀ ≤ 7e-46) : 2 * (4 * C * B₀ ^ 2) < 1e-59 := by
  have hB2 : B₀ ^ 2 ≤ (7e-46) ^ 2 := pow_le_pow_left₀ hB0 hB 2
  have : C * B₀ ^ 2 ≤ 1e30 * (7e-46) ^ 2 := mul_le_mul hC hB2 (by positivity) (by norm_num)
  have h : (8 : ℝ) * (1e30 * (7e-46) ^ 2) < 1e-59 := by norm_num
  nlinarith

/-- **Geometric sum at contraction one half.** `∑_{j<n} κ^(n-1-j) d ≤ 2 d` for `κ ≤ 1/2`. -/
theorem geometric_half (κ d : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) (hd : 0 ≤ d) (n : ℕ) :
    ∑ j ∈ range n, κ ^ (n - 1 - j) * d ≤ 2 * d := by
  have hsum : ∑ j ∈ range n, κ ^ (n - 1 - j) = ∑ j ∈ range n, κ ^ j := by
    exact Finset.sum_range_reflect (fun j => κ ^ j) n
  rw [← Finset.sum_mul, hsum]
  have hg : ∑ j ∈ range n, κ ^ j ≤ 2 := by
    have h1 : ∀ j, κ ^ j ≤ (1 / 2 : ℝ) ^ j := fun j => pow_le_pow_left₀ hκ0 hκ j
    calc ∑ j ∈ range n, κ ^ j ≤ ∑ j ∈ range n, (1 / 2 : ℝ) ^ j := sum_le_sum fun j _ => h1 j
      _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        nlinarith
  nlinarith

section Trajectory

variable {X : Type*} [NormedAddCommGroup X]

/-- **Comparison with the canonical trajectory.** If the step maps `T n` are `κ`-Lipschitz and
differ from `T' n` by at most `d n` at every point, the trajectories satisfy
`‖r n - r' n‖ ≤ κⁿ‖r 0 - r' 0‖ + ∑_{j<n} κ^(n-1-j) d j`. -/
theorem trajectory_step (T T' : ℕ → X → X) (κ : ℝ) (hκ : 0 ≤ κ)
    (hT : ∀ n x y, ‖T n x - T n y‖ ≤ κ * ‖x - y‖) (d : ℕ → ℝ)
    (hd : ∀ n x, ‖T n x - T' n x‖ ≤ d n) (r r' : ℕ → X)
    (hr : ∀ n, r (n + 1) = T n (r n)) (hr' : ∀ n, r' (n + 1) = T' n (r' n)) (n : ℕ) :
    ‖r n - r' n‖ ≤ κ ^ n * ‖r 0 - r' 0‖ + ∑ j ∈ range n, κ ^ (n - 1 - j) * d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hr, hr']
    have h : T n (r n) - T' n (r' n) = (T n (r n) - T n (r' n)) + (T n (r' n) - T' n (r' n)) := by
      abel
    rw [h]
    have hsum : ∑ j ∈ range (n + 1), κ ^ (n + 1 - 1 - j) * d j =
        κ * ∑ j ∈ range n, κ ^ (n - 1 - j) * d j + d n := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj' : j < n := Finset.mem_range.1 hj
        rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
      · simp
    rw [hsum]
    calc _ ≤ ‖T n (r n) - T n (r' n)‖ + ‖T n (r' n) - T' n (r' n)‖ := norm_add_le _ _
      _ ≤ κ * ‖r n - r' n‖ + d n := add_le_add (hT _ _ _) (hd _ _)
      _ ≤ κ * (κ ^ n * ‖r 0 - r' 0‖ + ∑ j ∈ range n, κ ^ (n - 1 - j) * d j) + d n := by
          gcongr
      _ = κ ^ (n + 1) * ‖r 0 - r' 0‖ + (κ * ∑ j ∈ range n, κ ^ (n - 1 - j) * d j + d n) := by
          ring

end Trajectory

end QEG.Gravity.CanonicalBridge
