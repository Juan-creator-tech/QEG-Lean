module

public import QEG.Gravity.FastPotential

/-!
# The vertices of Paper V's running cell quartic

The retained–fast vertices of one block step are the Taylor coefficients in the retained
coordinates `u` of the running cell quartic `H₄(y + u/√8)` of Paper V (`FastPotential.H4V`): the
vertices of degree one are its gradient, those of degree two its Hessian. For a cell coordinate
`z = (τ, S)` the cell quartic is `¼(λ₁τ⁴ + λ₂τ²s² + λ₃s⁴)`, `s² = |S|²`.

* `cellV_line`, `cellV_deriv`: the cell quartic along a line and its first derivative, the gradient
  `grad1` (`cellV_deriv_eq`);
* `vertex1`, `vertex1_taylor`: the degree-one vertices are the first Taylor coefficients of
  `H₄(y + t u/√8)`;
* `grad1_bound`, `vertex1_bound`: with couplings at most `κ⁺/γ` times their ray values,
  `|vertex₁ᵢ| ≤ κ⁺ (C_ii/√8) Σ_c |y_{c,i}| D_c` (`FuAbs`);
* `FuAbs_split`: the majorant obeys the splitting of Lemma S-dressed (e);
* `hess2`, `vertex2`, `vertex2_bound`: the Hessian entries and `|vertex₂| ≤ (27/16) κ⁺ |y|²`.
-/

@[expose] public section

namespace QEG.Gravity.RunningVertexForms

open CoeffDerived FastPotential

/-- The running cell quartic. -/
noncomputable def cellV (l : Fin 3 → ℝ) (z : Fin 6 → ℝ) : ℝ := 1 / 4 * cellQ (l 0) (l 1) (l 2) z

theorem H4V_eq_cellV (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    H4V l y = ∑ c, cellV l (y c) := by
  rw [H4V_eq, H4_eq_cell, Finset.mul_sum]; rfl

/-- `S(z) = Σ_{i≥1} z_i²`. -/
noncomputable def Ssq (z : Fin 6 → ℝ) : ℝ := ∑ i, mask z i ^ 2

/-- Mixed shear pairing. -/
noncomputable def Sdot (z e : Fin 6 → ℝ) : ℝ := ∑ i, mask z i * mask e i

theorem Ssq_line (z e : Fin 6 → ℝ) (t : ℝ) :
    Ssq (z + t • e) = Ssq z + t * (2 * Sdot z e) + t ^ 2 * Ssq e := by
  simp only [Ssq, Sdot, mask_add_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

/-- The first Taylor coefficient of the cell quartic along `e`. -/
noncomputable def d1 (l : Fin 3 → ℝ) (z e : Fin 6 → ℝ) : ℝ :=
  1 / 4 * (4 * l 0 * z 0 ^ 3 * e 0 + l 1 * (2 * z 0 * e 0 * Ssq z + z 0 ^ 2 * (2 * Sdot z e)) +
    2 * l 2 * Ssq z * (2 * Sdot z e))

/-- The second Taylor coefficient of the cell quartic along `e`. -/
noncomputable def d2 (l : Fin 3 → ℝ) (z e : Fin 6 → ℝ) : ℝ :=
  1 / 4 * (6 * l 0 * z 0 ^ 2 * e 0 ^ 2 + l 1 * (e 0 ^ 2 * Ssq z + 2 * z 0 * e 0 * (2 * Sdot z e) +
    z 0 ^ 2 * Ssq e) + l 2 * ((2 * Sdot z e) ^ 2 + 2 * Ssq z * Ssq e))

noncomputable def d3 (l : Fin 3 → ℝ) (z e : Fin 6 → ℝ) : ℝ :=
  1 / 4 * (4 * l 0 * z 0 * e 0 ^ 3 + l 1 * (e 0 ^ 2 * (2 * Sdot z e) + 2 * z 0 * e 0 * Ssq e) +
      2 * l 2 * (2 * Sdot z e) * Ssq e)

noncomputable def d4 (l : Fin 3 → ℝ) (e : Fin 6 → ℝ) : ℝ :=
  1 / 4 * (l 0 * e 0 ^ 4 + l 1 * e 0 ^ 2 * Ssq e + l 2 * Ssq e ^ 2)

theorem cellV_line' (l : Fin 3 → ℝ) (z e : Fin 6 → ℝ) (t : ℝ) :
    cellV l (z + t • e) = cellV l z + d1 l z e * t + d2 l z e * t ^ 2 + d3 l z e * t ^ 3 +
      d4 l e * t ^ 4 := by
  have hS := Ssq_line z e t
  simp only [cellV, cellQ, d1, d2, d3, d4]
  rw [show (∑ i, mask (z + t • e) i ^ 2) = Ssq (z + t • e) from rfl,
    show (∑ i, mask z i ^ 2) = Ssq z from rfl]
  rw [hS]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cellV_deriv (l : Fin 3 → ℝ) (z e : Fin 6 → ℝ) :
    deriv (fun t : ℝ => cellV l (z + t • e)) 0 = d1 l z e ∧
      deriv (deriv (fun t : ℝ => cellV l (z + t • e))) 0 = 2 * d2 l z e := by
  have h := cellV_line' l z e
  set c3 := d3 l z e; set c4 := d4 l e
  have hf : (fun t : ℝ => cellV l (z + t • e)) =
      fun t => cellV l z + d1 l z e * t + d2 l z e * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 := funext h
  have d1' := quartic_poly_deriv (cellV l z) (d1 l z e) (d2 l z e) c3 c4
  have d2' := cubic_poly_deriv (d1 l z e) (2 * d2 l z e) (3 * c3) (4 * c4)
  rw [hf, d1']
  refine ⟨by simp, ?_⟩
  rw [show (fun t : ℝ => d1 l z e + 2 * d2 l z e * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3) =
    (fun t : ℝ => d1 l z e + (2 * d2 l z e) * t + (3 * c3) * t ^ 2 + (4 * c4) * t ^ 3) from rfl, d2']
  simp

/-- The gradient of the cell quartic. -/
noncomputable def grad1 (l : Fin 3 → ℝ) (z : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then z 0 * (l 0 * z 0 ^ 2 + l 1 / 2 * Ssq z) else z i * (l 1 / 2 * z 0 ^ 2 + l 2 * Ssq z)

theorem d1_eq_grad (l : Fin 3 → ℝ) (z e : Fin 6 → ℝ) : d1 l z e = ∑ i, e i * grad1 l z i := by
  simp only [d1, grad1, Sdot, Ssq, mask, Fin.sum_univ_six]
  simp
  ring

/-- The Hessian of the cell quartic. -/
noncomputable def hess2 (l : Fin 3 → ℝ) (z : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  if i = 0 then (if j = 0 then 3 * l 0 * z 0 ^ 2 + l 1 / 2 * Ssq z else l 1 * z 0 * z j)
  else if j = 0 then l 1 * z 0 * z i
  else (if i = j then l 1 / 2 * z 0 ^ 2 + l 2 * Ssq z else 0) + 2 * l 2 * z i * z j

theorem d2_eq_hess (l : Fin 3 → ℝ) (z e : Fin 6 → ℝ) :
    d2 l z e = 1 / 2 * ∑ i, ∑ j, e i * e j * hess2 l z i j := by
  simp only [d2, hess2, Sdot, Ssq, mask, Fin.sum_univ_six]
  simp
  ring

/-! ## The vertices -/

/-- Degree-one vertex of the running quartic: `(1/√8) Σ_c ∂ᵢ cell(y_c)`. -/
noncomputable def vertex1 (l : Fin 3 → ℝ) (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  1 / Real.sqrt 8 * ∑ c, grad1 l (y c) i

/-- Degree-two vertex entry of the running quartic: `(1/8)` times the Hessian entry, halved on the
diagonal, summed over the cells. -/
noncomputable def vertex2 (l : Fin 3 → ℝ) (p : Fin 6 × Fin 6) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  1 / 8 * (if p.1 = p.2 then 1 / 2 else 1) * ∑ c, hess2 l (y c) p.1 p.2

/-- **The degree-one vertices are the first Taylor coefficients of the running quartic** in the
retained coordinates, `H₄(y + t u/√8)`. -/
theorem vertex1_taylor (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) (u : Fin 6 → ℝ) :
    deriv (fun t : ℝ => H4V l (fun c => y c + t • ((1 / Real.sqrt 8) • u))) 0 =
      ∑ i, u i * vertex1 l i y := by
  set e := (1 / Real.sqrt 8) • u
  have hf : (fun t : ℝ => H4V l (fun c => y c + t • e)) = fun t =>
      (∑ c, cellV l (y c)) + (∑ c, d1 l (y c) e) * t + (∑ c, d2 l (y c) e) * t ^ 2 +
        (∑ c, d3 l (y c) e) * t ^ 3 + (∑ _c : Fin 8, d4 l e) * t ^ 4 := by
    funext t
    rw [H4V_eq_cellV]
    simp only [cellV_line', Finset.sum_add_distrib, Finset.sum_mul]
  rw [hf, quartic_poly_deriv]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  simp only [d1_eq_grad, vertex1, e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro c _
  ring

/-- **The degree-two vertices are the second Taylor coefficients**: `½ ∂_t² H₄(y + t u/√8)|₀ =
Σ_{i,j} uᵢuⱼ (1/16) Σ_c Hess_{ij}`, whose entries for `i ≤ j` are the `vertex2` coefficients. -/
theorem vertex2_taylor (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) (u : Fin 6 → ℝ) :
    1 / 2 * deriv (deriv (fun t : ℝ => H4V l (fun c => y c + t • ((1 / Real.sqrt 8) • u)))) 0 =
      ∑ i, ∑ j, u i * u j * (1 / 16 * ∑ c, hess2 l (y c) i j) := by
  set e := (1 / Real.sqrt 8) • u
  have hf : (fun t : ℝ => H4V l (fun c => y c + t • e)) = fun t =>
      (∑ c, cellV l (y c)) + (∑ c, d1 l (y c) e) * t + (∑ c, d2 l (y c) e) * t ^ 2 +
        (∑ c, d3 l (y c) e) * t ^ 3 + (∑ _c : Fin 8, d4 l e) * t ^ 4 := by
    funext t
    rw [H4V_eq_cellV]
    simp only [cellV_line', Finset.sum_add_distrib, Finset.sum_mul]
  rw [hf, quartic_poly_deriv]
  rw [show (fun t : ℝ => (∑ c, d1 l (y c) e) + 2 * (∑ c, d2 l (y c) e) * t +
      3 * (∑ c, d3 l (y c) e) * t ^ 2 + 4 * (∑ _c : Fin 8, d4 l e) * t ^ 3) =
    (fun t : ℝ => (∑ c, d1 l (y c) e) + (2 * ∑ c, d2 l (y c) e) * t +
      (3 * ∑ c, d3 l (y c) e) * t ^ 2 + (4 * ∑ _c : Fin 8, d4 l e) * t ^ 3) from rfl, cubic_poly_deriv]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  have h8 : (1 / Real.sqrt 8) ^ 2 = 1 / 8 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [d2_eq_hess, e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro c _
  have : 1 / Real.sqrt 8 * u i * (1 / Real.sqrt 8 * u j) = u i * u j * (1 / Real.sqrt 8) ^ 2 := by ring
  rw [show 1 / 2 * (2 * (1 / 2 * (1 / Real.sqrt 8 * u i * (1 / Real.sqrt 8 * u j) * hess2 l (y c) i j))) =
    1 / 2 * (1 / Real.sqrt 8 * u i * (1 / Real.sqrt 8 * u j)) * hess2 l (y c) i j by ring, this, h8]
  ring

/-! ## Pointwise bounds of the running vertices -/

theorem Ssq_nonneg (z : Fin 6 → ℝ) : 0 ≤ Ssq z := Finset.sum_nonneg fun i _ => sq_nonneg _

theorem Dc_eq_Ssq (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : Dc y c = 3 * y c 0 ^ 2 + Ssq (y c) := by
  rw [Dc_eq]; congr 1
  simp only [s2, Ssq, mask]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp

theorem nc_eq_Ssq (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : nc y c = y c 0 ^ 2 + Ssq (y c) := by
  simp only [nc, Ssq, mask, Fin.sum_univ_six]; simp; ring

theorem coord_sq_le_Ssq (z : Fin 6 → ℝ) (i : Fin 6) (hi : i ≠ 0) : z i ^ 2 ≤ Ssq z := by
  have : mask z i ^ 2 = z i ^ 2 := by simp [mask, hi]
  rw [← this]
  exact Finset.single_le_sum (f := fun j => mask z j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- Couplings between zero and `κ⁺` times the ray `(9, 6, 1)`. -/
def InEnv (l : Fin 3 → ℝ) (κp : ℝ) : Prop :=
  0 ≤ l 0 ∧ 0 ≤ l 1 ∧ 0 ≤ l 2 ∧ l 0 ≤ 9 * κp ∧ l 1 ≤ 6 * κp ∧ l 2 ≤ κp

/-- **Gradient bound**: `|∂ᵢ cell(z)| ≤ κ⁺ C_ii |zᵢ| D(z)`. -/
theorem grad1_bound {l : Fin 3 → ℝ} {κp : ℝ} (hl : InEnv l κp) (z : Fin 6 → ℝ) (i : Fin 6) :
    |grad1 l z i| ≤ κp * cw i * |z i| * (3 * z 0 ^ 2 + Ssq z) := by
  obtain ⟨h0, h1, h2, u0, u1, u2⟩ := hl
  have hS := Ssq_nonneg z
  have hz0 := sq_nonneg (z 0)
  unfold grad1 cw
  split_ifs with hi
  · subst hi
    rw [abs_mul]
    have hin : 0 ≤ l 0 * z 0 ^ 2 + l 1 / 2 * Ssq z := by positivity
    rw [abs_of_nonneg hin]
    have : l 0 * z 0 ^ 2 + l 1 / 2 * Ssq z ≤ κp * 3 * (3 * z 0 ^ 2 + Ssq z) := by nlinarith
    nlinarith [abs_nonneg (z 0)]
  · rw [abs_mul]
    have hin : 0 ≤ l 1 / 2 * z 0 ^ 2 + l 2 * Ssq z := by positivity
    rw [abs_of_nonneg hin]
    have : l 1 / 2 * z 0 ^ 2 + l 2 * Ssq z ≤ κp * 1 * (3 * z 0 ^ 2 + Ssq z) := by nlinarith
    nlinarith [abs_nonneg (z i)]

/-- The majorant of the degree-one vertex, `(C_ii/√8) Σ_c |y_{c,i}| D_c`. -/
noncomputable def FuAbs (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  cw i / Real.sqrt 8 * ∑ c, |y c i| * Dc y c

/-- **Vertex bound of degree one**: `|vertex₁ᵢ| ≤ κ⁺ FuAbsᵢ`. -/
theorem vertex1_bound {l : Fin 3 → ℝ} {κp : ℝ} (hl : InEnv l κp) (i : Fin 6)
    (y : Fin 8 → Fin 6 → ℝ) : |vertex1 l i y| ≤ κp * FuAbs i y := by
  unfold vertex1 FuAbs
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.sqrt 8)]
  calc 1 / Real.sqrt 8 * |∑ c, grad1 l (y c) i| ≤ 1 / Real.sqrt 8 * ∑ c, |grad1 l (y c) i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 1 / Real.sqrt 8 * ∑ c, κp * cw i * |y c i| * Dc y c := by
        gcongr with c
        rw [Dc_eq_Ssq]; exact grad1_bound hl (y c) i
    _ = κp * (cw i / Real.sqrt 8 * ∑ c, |y c i| * Dc y c) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _; ring

/-- **Splitting of the majorant** (Lemma S-dressed (e)): `FuAbsᵢ ≤ θ F₀ + (C_*²/(8θ)) |y|²`. -/
theorem FuAbs_split (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) (θ : ℝ) (hθ : 0 < θ) :
    FuAbs i y ≤ θ * F0 y + 9 / (8 * θ) * N y := by
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  set s := Real.sqrt 2 * θ / 3 with hs
  have hs0 : 0 < s := by positivity
  have hterm : ∀ c, |y c i| * Dc y c ≤ s / 2 * Dc y c ^ 2 + 1 / (2 * s) * y c i ^ 2 := fun c => by
    have hD0 : 0 ≤ Dc y c := le_trans (nc_nonneg y c) (Dc_bounds y c).1
    have key : 0 ≤ (s * Dc y c - |y c i|) ^ 2 := sq_nonneg _
    have hsq : |y c i| ^ 2 = y c i ^ 2 := sq_abs _
    have e : s / 2 * Dc y c ^ 2 + 1 / (2 * s) * y c i ^ 2 - |y c i| * Dc y c =
        (s * Dc y c - |y c i|) ^ 2 / (2 * s) := by
      rw [← hsq]; field_simp; ring
    have : 0 ≤ (s * Dc y c - |y c i|) ^ 2 / (2 * s) := by positivity
    linarith
  have hsum : ∑ c, |y c i| * Dc y c ≤ s / 2 * ∑ c, Dc y c ^ 2 + 1 / (2 * s) * N y := by
    calc ∑ c, |y c i| * Dc y c ≤ ∑ c, (s / 2 * Dc y c ^ 2 + 1 / (2 * s) * y c i ^ 2) :=
          Finset.sum_le_sum fun c _ => hterm c
      _ = s / 2 * ∑ c, Dc y c ^ 2 + 1 / (2 * s) * ∑ c, y c i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ s / 2 * ∑ c, Dc y c ^ 2 + 1 / (2 * s) * N y := by
          gcongr; exact coord_sum_le y i
  have hcw := cw_le i
  have hcw0 := cw_pos i
  unfold FuAbs F0
  calc cw i / Real.sqrt 8 * ∑ c, |y c i| * Dc y c
      ≤ 3 / Real.sqrt 8 * (s / 2 * ∑ c, Dc y c ^ 2 + 1 / (2 * s) * N y) :=
        mul_le_mul (div_le_div_of_nonneg_right hcw (by positivity)) hsum
          (Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _)
            (le_trans (nc_nonneg y c) (Dc_bounds y c).1)) (by positivity)
    _ = θ * (1 / 4 * ∑ c, Dc y c ^ 2) + 9 / (8 * θ) * N y := by
        rw [hs8, hs]; field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring

/-- **Hessian entry bound per cell.** -/
theorem hess2_bound {l : Fin 3 → ℝ} {κp : ℝ} (hl : InEnv l κp) (z : Fin 6 → ℝ) (i j : Fin 6) :
    |(if i = j then (1 : ℝ) / 2 else 1) * hess2 l z i j| ≤ 27 / 2 * κp * (z 0 ^ 2 + Ssq z) := by
  obtain ⟨h0, h1, h2, u0, u1, u2⟩ := hl
  have hκ : 0 ≤ κp := by linarith
  have hS := Ssq_nonneg z
  have hz0 := sq_nonneg (z 0)
  unfold hess2
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp only [if_true]
      rw [abs_of_nonneg (by positivity)]; nlinarith
    · have hj' : (0 : Fin 6) ≠ j := fun h => hj h.symm
      simp only [hj', hj, if_false, if_true, one_mul]
      have hzj := coord_sq_le_Ssq z j hj
      rw [abs_mul, abs_mul, abs_of_nonneg h1]
      have hab : |z 0| * |z j| ≤ (z 0 ^ 2 + z j ^ 2) / 2 := by
        nlinarith [sq_nonneg (|z 0| - |z j|), sq_abs (z 0), sq_abs (z j)]
      nlinarith [mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z j))]
  · by_cases hj : j = 0
    · subst hj
      simp only [hi, if_false, if_true, one_mul]
      have hzi := coord_sq_le_Ssq z i hi
      rw [abs_mul, abs_mul, abs_of_nonneg h1]
      have hab : |z 0| * |z i| ≤ (z 0 ^ 2 + z i ^ 2) / 2 := by
        nlinarith [sq_nonneg (|z 0| - |z i|), sq_abs (z 0), sq_abs (z i)]
      nlinarith [mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z i))]
    · simp only [hi, hj, if_false]
      have hzi := coord_sq_le_Ssq z i hi
      have hzj := coord_sq_le_Ssq z j hj
      by_cases hij : i = j
      · subst hij; simp only [if_true]
        have hin : 0 ≤ (l 1 / 2 * z 0 ^ 2 + l 2 * Ssq z) + 2 * l 2 * z i * z i := by
          nlinarith [sq_nonneg (z i)]
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), abs_of_nonneg hin]
        nlinarith [sq_nonneg (z i)]
      · simp only [hij, if_false, zero_add, one_mul]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg h2]
        have hab : |z i| * |z j| ≤ Ssq z := by
          nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
        nlinarith [mul_nonneg (abs_nonneg (z i)) (abs_nonneg (z j))]

/-- **Vertex bound of degree two**: `|vertex₂| ≤ (27/16) κ⁺ |y|²`. -/
theorem vertex2_bound {l : Fin 3 → ℝ} {κp : ℝ} (hl : InEnv l κp) (p : Fin 6 × Fin 6)
    (y : Fin 8 → Fin 6 → ℝ) : |vertex2 l p y| ≤ 27 / 16 * κp * N y := by
  unfold vertex2
  rw [show 1 / 8 * (if p.1 = p.2 then (1 : ℝ) / 2 else 1) * ∑ c, hess2 l (y c) p.1 p.2 =
    1 / 8 * ∑ c, (if p.1 = p.2 then (1 : ℝ) / 2 else 1) * hess2 l (y c) p.1 p.2 by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl
      intro c _; ring]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 8)]
  calc 1 / 8 * |∑ c, (if p.1 = p.2 then (1 : ℝ) / 2 else 1) * hess2 l (y c) p.1 p.2|
      ≤ 1 / 8 * ∑ c, 27 / 2 * κp * nc y c := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [nc_eq_Ssq]; exact hess2_bound hl (y c) p.1 p.2
    _ = 27 / 16 * κp * N y := by unfold N; rw [Finset.mul_sum, Finset.mul_sum]; ring_nf

open MeasureTheory in
/-- **Lemma S-dressed (e) for the running vertex of degree one, in the sense of forms.** -/
theorem form_bound_running {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (yω : Ω → Fin 8 → Fin 6 → ℝ) (Vf H4 : (Fin 8 → Fin 6 → ℝ) → ℝ) {l : Fin 3 → ℝ}
    (κp κm Δ K : ℝ) (hl : InEnv l κp) (hκm : 0 < κm) (hΔ : 0 < Δ)
    (hK : 0 ≤ K) (hVf : ∀ y, Δ ^ 2 / 2 * N y ≤ Vf y) (hH4 : ∀ y, κm * F0 y ≤ H4 y) (i : Fin 6)
    (hiF : Integrable (fun ω => vertex1 l i (yω ω)) μ) (hi0 : Integrable (fun ω => F0 (yω ω)) μ)
    (hiN : Integrable (fun ω => N (yω ω)) μ) (hiV : Integrable (fun ω => Vf (yω ω)) μ)
    (hiH : Integrable (fun ω => H4 (yω ω)) μ) :
    |∫ ω, vertex1 l i (yω ω) ∂μ| ≤
      3 * κp / (2 * Real.sqrt κm * Δ) * (K + ∫ ω, Vf (yω ω) ∂μ + ∫ ω, H4 (yω ω) ∂μ) := by
  have hκp : 0 ≤ κp := by obtain ⟨_, _, h2, _, _, u2⟩ := hl; linarith
  have hsk : 0 < Real.sqrt κm := Real.sqrt_pos.2 hκm
  set θ := 3 / 2 * Real.sqrt κm / Δ with hθ
  have hθ0 : 0 < θ := by positivity
  have hpt : ∀ ω, |vertex1 l i (yω ω)| ≤ κp * (θ * F0 (yω ω) + 9 / (8 * θ) * N (yω ω)) :=
    fun ω => (vertex1_bound hl i (yω ω)).trans
      (mul_le_mul_of_nonneg_left (FuAbs_split i (yω ω) θ hθ0) hκp)
  have hint : |∫ ω, vertex1 l i (yω ω) ∂μ| ≤
      κp * (θ * ∫ ω, F0 (yω ω) ∂μ + 9 / (8 * θ) * ∫ ω, N (yω ω) ∂μ) := by
    calc |∫ ω, vertex1 l i (yω ω) ∂μ| ≤ ∫ ω, |vertex1 l i (yω ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, κp * (θ * F0 (yω ω) + 9 / (8 * θ) * N (yω ω)) ∂μ :=
          integral_mono hiF.abs (((hi0.const_mul _).add (hiN.const_mul _)).const_mul _) hpt
      _ = κp * (θ * ∫ ω, F0 (yω ω) ∂μ + 9 / (8 * θ) * ∫ ω, N (yω ω) ∂μ) := by
          rw [integral_const_mul, integral_add (hi0.const_mul _) (hiN.const_mul _),
            integral_const_mul, integral_const_mul]
  have h0 : κm * ∫ ω, F0 (yω ω) ∂μ ≤ ∫ ω, H4 (yω ω) ∂μ := by
    rw [← integral_const_mul]; exact integral_mono (hi0.const_mul _) hiH fun ω => hH4 _
  have hN : Δ ^ 2 / 2 * ∫ ω, N (yω ω) ∂μ ≤ ∫ ω, Vf (yω ω) ∂μ := by
    rw [← integral_const_mul]; exact integral_mono (hiN.const_mul _) hiV fun ω => hVf _
  have hNp : 0 ≤ ∫ ω, N (yω ω) ∂μ := integral_nonneg fun ω => N_nonneg _
  have e1 : κp * θ * ∫ ω, F0 (yω ω) ∂μ ≤
      3 * κp / (2 * Real.sqrt κm * Δ) * ∫ ω, H4 (yω ω) ∂μ := by
    have : κp * θ * ∫ ω, F0 (yω ω) ∂μ =
        3 * κp / (2 * Real.sqrt κm * Δ) * (κm * ∫ ω, F0 (yω ω) ∂μ) := by
      rw [hθ]; field_simp; rw [Real.sq_sqrt hκm.le]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h0 (by positivity)
  have e2 : κp * (9 / (8 * θ)) * ∫ ω, N (yω ω) ∂μ ≤
      3 * κp / (2 * Real.sqrt κm * Δ) * (K + ∫ ω, Vf (yω ω) ∂μ) := by
    have : κp * (9 / (8 * θ)) * ∫ ω, N (yω ω) ∂μ =
        3 * κp / (2 * Real.sqrt κm * Δ) * (Δ ^ 2 / 2 * ∫ ω, N (yω ω) ∂μ) := by
      rw [hθ]; field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc |∫ ω, vertex1 l i (yω ω) ∂μ|
      ≤ κp * (θ * ∫ ω, F0 (yω ω) ∂μ + 9 / (8 * θ) * ∫ ω, N (yω ω) ∂μ) := hint
    _ = κp * θ * ∫ ω, F0 (yω ω) ∂μ + κp * (9 / (8 * θ)) * ∫ ω, N (yω ω) ∂μ := by ring
    _ ≤ _ := by nlinarith [e1, e2]

/-! ## The degree-two vertex as the coefficients of the unordered pairs -/

theorem hess2_symm (l : Fin 3 → ℝ) (z : Fin 6 → ℝ) (i j : Fin 6) :
    hess2 l z i j = hess2 l z j i := by
  unfold hess2
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj; rfl
  · subst hi; simp [hj]
  · subst hj; simp [hi]
  · simp only [hi, hj, if_false]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, if_false]; ring

/-- A double sum over `Fin 6` as a sum over the 21 unordered pairs `i ≤ j`. -/
theorem pair_sum (u : Fin 6 → ℝ) (a : Fin 6 → Fin 6 → ℝ) :
    ∑ i, ∑ j, u i * u j * a i j =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 ≤ p.2),
        u p.1 * u p.2 * (if p.1 = p.2 then a p.1 p.2 else a p.1 p.2 + a p.2 p.1) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_six]
  simp (config := { decide := true })
  ring

/-- The unordered pairs are 21. -/
theorem card_pairs : (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 ≤ p.2)).card = 21 := by
  decide

/-- **The degree-two vertices are the coefficients of `u_i u_j`, `i ≤ j`, of the second variation
of the running quartic.** -/
theorem vertex2_taylor_pairs (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) (u : Fin 6 → ℝ) :
    1 / 2 * deriv (deriv (fun t : ℝ => H4V l (fun c => y c + t • ((1 / Real.sqrt 8) • u)))) 0
      = ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 ≤ p.2),
          u p.1 * u p.2 * vertex2 l p y := by
  rw [vertex2_taylor, pair_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  unfold vertex2
  split_ifs with h
  · ring
  · rw [show (∑ c, hess2 l (y c) p.2 p.1) = ∑ c, hess2 l (y c) p.1 p.2 from
      Finset.sum_congr rfl fun c _ => hess2_symm l (y c) p.2 p.1]
    ring

/-! ## On the ray the running vertices are the factors of eq. (Sfactors) -/

theorem vertex1_ray {γ : ℝ} {l : Fin 3 → ℝ} (h0 : l 0 = 9 * γ) (h1 : l 1 = 6 * γ) (h2 : l 2 = γ)
    (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) : vertex1 l i y = γ * Fu i y := by
  unfold vertex1 Fu
  simp_rw [Dc_eq_Ssq]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold grad1 cw
  by_cases hi : i = 0
  · subst hi; simp only [if_true, h0, h1]; ring
  · simp only [hi, if_false, h1, h2]; ring

theorem vertex2_ray_diag {γ : ℝ} {l : Fin 3 → ℝ} (h0 : l 0 = 9 * γ) (h1 : l 1 = 6 * γ)
    (h2 : l 2 = γ) (i : Fin 6) (y : Fin 8 → Fin 6 → ℝ) : vertex2 l (i, i) y = γ * Fuu i y := by
  unfold vertex2 Fuu
  simp_rw [Dc_eq_Ssq]
  simp only [if_true]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold hess2 cw
  by_cases hi : i = 0
  · subst hi; simp only [if_true, h0, h1]; ring
  · simp only [hi, if_false, if_true, h1, h2]; ring

theorem vertex2_ray_off {γ : ℝ} {l : Fin 3 → ℝ} (h1 : l 1 = 6 * γ) (h2 : l 2 = γ) (i j : Fin 6)
    (hij : i ≠ j) (y : Fin 8 → Fin 6 → ℝ) : vertex2 l (i, j) y = γ * Fuv i j y := by
  unfold vertex2 Fuv
  simp only [hij, if_false]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold hess2 cw
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · exact absurd (hi.trans hj.symm) hij
  · subst hi; simp only [if_true, hj, if_false, h1]; ring
  · subst hj; simp only [hi, if_true, if_false, h1]; ring
  · simp only [hi, hj, hij, if_false, h2]; ring

/-- **Off-diagonal vertex bound**: `|vertex₂(i, j)| ≤ (3/8) κ⁺|y|² ≤ (C_*²/8) κ⁺|y|²`, `i ≠ j`. -/
theorem vertex2_bound_off {l : Fin 3 → ℝ} {κp : ℝ} (hl : InEnv l κp) (i j : Fin 6) (hij : i ≠ j)
    (y : Fin 8 → Fin 6 → ℝ) : |vertex2 l (i, j) y| ≤ 3 / 8 * κp * N y := by
  obtain ⟨h0, h1, h2, u0, u1, u2⟩ := hl
  have hcell : ∀ z : Fin 6 → ℝ, |hess2 l z i j| ≤ 3 * κp * (z 0 ^ 2 + Ssq z) := fun z => by
    have hS := Ssq_nonneg z
    unfold hess2
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact absurd (hi.trans hj.symm) hij
    · subst hi
      simp only [if_true, hj, if_false]
      have hzj := coord_sq_le_Ssq z j hj
      rw [abs_mul, abs_mul, abs_of_nonneg h1]
      nlinarith [sq_nonneg (|z 0| - |z j|), sq_abs (z 0), sq_abs (z j),
        mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z j))]
    · subst hj
      simp only [hi, if_false, if_true]
      have hzi := coord_sq_le_Ssq z i hi
      rw [abs_mul, abs_mul, abs_of_nonneg h1]
      nlinarith [sq_nonneg (|z 0| - |z i|), sq_abs (z 0), sq_abs (z i),
        mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z i))]
    · simp only [hi, hj, hij, if_false, zero_add]
      have hzi := coord_sq_le_Ssq z i hi
      have hzj := coord_sq_le_Ssq z j hj
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg h2]
      have hab : |z i| * |z j| ≤ Ssq z := by
        nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
      nlinarith [mul_nonneg (abs_nonneg (z i)) (abs_nonneg (z j)), sq_nonneg (z 0)]
  unfold vertex2
  simp only [hij, if_false, mul_one]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 8)]
  calc 1 / 8 * |∑ c, hess2 l (y c) i j| ≤ 1 / 8 * ∑ c, 3 * κp * nc y c := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [nc_eq_Ssq]; exact hcell (y c)
    _ = 3 / 8 * κp * N y := by unfold N; rw [Finset.mul_sum, Finset.mul_sum]; ring_nf

end QEG.Gravity.RunningVertexForms
