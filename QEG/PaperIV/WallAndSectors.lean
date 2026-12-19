module

public import Mathlib
public import QEG.PaperIV.ScalarSector

/-!
# Paper IV: wall energy, sharp walls, unmixed sectors and the induced coupling

Supplemental Proposition `prop:qegIVwallcorrection`, Lemma `lem:qegIVnosharpwall`,
Proposition `prop:s15massnotrank`, Proposition `prop:inducedym`:

* `wall_energy`: the smooth-wall gradient energy is `v²(rI₀/w + I₁)`, affine in the radius;
* `wall_radius`: the wall lowers the stationary radius strictly below the surrogate radius;
* `jump_energy`: across a layer of width `ε` a jump costs gradient energy at least `jump²/ε`;
* `sector_eigenvalues`: without mixing the generalized eigenvalues are `a/k₁` and `b/k₂`;
* `Tgen`, `dynkin_vector`, `induced_coupling`: `T(R) = 2` for the vector representation and
  `c_ind = T(R)/(24(4π)²) log(Λ²/μ₃²)` (the heat-kernel coefficient `a₄` is cited).
-/

@[expose] public section

namespace QEG.PaperIV.WallAndSectors
open Matrix intervalIntegral

/-- **Smooth-wall energy** (Supp. Prop. `prop:qegIVwallcorrection`): for the modulus
`ρ_r(s) = v h((s − r)/w)` with `h'` supported in `[-a, a]`, the substitution `s = r + wu` gives
`∫ |ρ_r'|² s ds = v²(r I₀/w + I₁)`, affine in `r`. -/
theorem wall_energy {h' : ℝ → ℝ} (hc : Continuous h') {v w r a : ℝ} (hw : 0 < w) :
    ∫ s in (r - a * w)..(r + a * w), (v / w * h' ((s - r) / w)) ^ 2 * s =
      v ^ 2 * (r / w * ∫ u in (-a)..a, h' u ^ 2) + v ^ 2 * ∫ u in (-a)..a, u * h' u ^ 2 := by
  set G : ℝ → ℝ := fun s => (v / w * h' ((s - r) / w)) ^ 2 * s
  have hsub := intervalIntegral.integral_comp_mul_add G hw.ne' r (a := -a) (b := a)
  have e1 : w * -a + r = r - a * w := by ring
  have e2 : w * a + r = r + a * w := by ring
  rw [e1, e2] at hsub
  have hG : ∀ u, G (w * u + r) = v ^ 2 / w ^ 2 * (r * h' u ^ 2) + v ^ 2 / w * (u * h' u ^ 2) := by
    intro u; simp only [G]
    have : (w * u + r - r) / w = u := by field_simp; ring
    rw [this]; field_simp; ring
  have hint : ∫ s in (r - a * w)..(r + a * w), G s = w * ∫ u in (-a)..a, G (w * u + r) := by
    rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  rw [hint]
  simp_rw [hG]
  have i1 : IntervalIntegrable (fun u => v ^ 2 / w ^ 2 * (r * h' u ^ 2)) MeasureTheory.volume (-a) a :=
    (by fun_prop : Continuous fun u => v ^ 2 / w ^ 2 * (r * h' u ^ 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => v ^ 2 / w * (u * h' u ^ 2)) MeasureTheory.volume (-a) a :=
    (by fun_prop : Continuous fun u => v ^ 2 / w * (u * h' u ^ 2)).intervalIntegrable _ _
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  field_simp

/-- **The wall lowers the stationary radius**: if `r_*` minimizes `T` on `[r₀, ∞)` with `r_* > r₀`,
and the wall adds an energy whose derivative at `r_*` is positive (`T + E_wall` has derivative
`c > 0` there, `E_wall` nondecreasing), every minimizer of `T + E_wall` lies strictly below `r_*`. -/
theorem wall_radius {T E : ℝ → ℝ} {r₀ rs c m : ℝ} (hrs : r₀ < rs)
    (hT : ∀ r, r₀ ≤ r → T rs ≤ T r) (hE : ∀ r, rs < r → E rs < E r)
    (hd : HasDerivAt (fun r => T r + E r) c rs) (hc : 0 < c) (hm0 : r₀ ≤ m)
    (hmin : ∀ r, r₀ ≤ r → T m + E m ≤ T r + E r) : m < rs := by
  by_contra hge
  push Not at hge
  rcases hge.lt_or_eq with hlt | heq
  · have := hmin rs hrs.le
    have h1 := hT m hm0
    have h2 := hE m hlt
    linarith
  · have hloc : IsLocalMin (fun r => T r + E r) rs := by
      filter_upwards [Ioi_mem_nhds hrs] with r hr
      rw [heq]; exact hmin r (le_of_lt hr)
    have := hloc.hasDerivAt_eq_zero hd
    linarith

/-- **Equivariant sectors without mixing** (Supp. Prop. `prop:s15massnotrank`): for complementary
projectors and `H = aP₁ + bP₂`, `K = k₁P₁ + k₂P₂` with `k₁, k₂ > 0`, every generalized eigenvalue
of `Hx = λKx`, `x ≠ 0`, is `a/k₁` or `b/k₂`. -/
theorem sector_eigenvalues {V : Type*} [AddCommGroup V] [Module ℝ V] (P₁ P₂ : V →ₗ[ℝ] V)
    (hsum : P₁ + P₂ = LinearMap.id) (h11 : P₁ ∘ₗ P₁ = P₁) (h22 : P₂ ∘ₗ P₂ = P₂)
    (h12 : P₁ ∘ₗ P₂ = 0) (h21 : P₂ ∘ₗ P₁ = 0) {a b k₁ k₂ l : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {x : V} (hx : x ≠ 0) (he : (a • P₁ + b • P₂) x = l • (k₁ • P₁ + k₂ • P₂) x) :
    l = a / k₁ ∨ l = b / k₂ := by
  have e1 := congrArg P₁ he
  have e2 := congrArg P₂ he
  have p11 : ∀ y, P₁ (P₁ y) = P₁ y := fun y => LinearMap.congr_fun h11 y
  have p22 : ∀ y, P₂ (P₂ y) = P₂ y := fun y => LinearMap.congr_fun h22 y
  have p12 : ∀ y, P₁ (P₂ y) = 0 := fun y => LinearMap.congr_fun h12 y
  have p21 : ∀ y, P₂ (P₁ y) = 0 := fun y => LinearMap.congr_fun h21 y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, p11, p22, p12, p21,
    smul_zero, add_zero, zero_add] at e1 e2
  have hx' : P₁ x + P₂ x = x := by simpa using LinearMap.congr_fun hsum x
  by_cases h1 : P₁ x = 0
  · have h2 : P₂ x ≠ 0 := by intro h; apply hx; rw [← hx', h1, h, add_zero]
    right
    have : (b - l * k₂) • P₂ x = 0 := by rw [sub_smul, e2, smul_smul]; simp
    rcases smul_eq_zero.mp this with h | h
    · field_simp; linarith
    · exact absurd h h2
  · left
    have : (a - l * k₁) • P₁ x = 0 := by rw [sub_smul, e1, smul_smul]; simp
    rcases smul_eq_zero.mp this with h | h
    · field_simp; linarith
    · exact absurd h h1


/-- The vector generators `(T_a)_{bc} = −ε_{abc}` of `𝔰𝔬(3)`. -/
def Tgen : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![0, 0, 0; 0, 0, -1; 0, 1, 0]
  | 1 => !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | 2 => !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- **Dynkin index of the vector representation** (Supp. Prop. `prop:inducedym`):
`−tr(T_aT_b) = 2δ_{ab}`, i.e. `T(R) = 2`. -/
theorem dynkin_vector (a b : Fin 3) : -(Tgen a * Tgen b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Tgen, Matrix.trace, Fin.sum_univ_three] <;> norm_num

/-- **Induced curvature coefficient**: half the heat-kernel term `tr_R F²/(12(4π)²)` times the
logarithm gives `c_ind = T(R)/(24(4π)²) log(Λ²/μ₃²)`, and `g⁻² = 4c_ind`. -/
theorem induced_coupling (TR L : ℝ) :
    1 / 2 * (TR / (12 * (4 * Real.pi) ^ 2)) * L = TR / (24 * (4 * Real.pi) ^ 2) * L := by
  ring

end QEG.PaperIV.WallAndSectors

namespace QEG.PaperIV.WallAndSectors
open MeasureTheory

/-- **A trace jump forces infinite gradient energy** (Supp. Lemma `lem:qegIVnosharpwall`), across a
layer: a `C¹` profile through a layer of width `ε = b − a` with jump `f(b) − f(a)` has gradient energy
at least `(f(b) − f(a))²/ε`, which diverges as `ε → 0` at fixed jump. -/
theorem jump_energy {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') : (f b - f a) ^ 2 / (b - a) ≤ ∫ x in a..b, f' x ^ 2 := by
  have hftc : ∫ x in a..b, f' x = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hc.intervalIntegrable _ _)
  rw [← hftc, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  have hvol : volume.real (Set.Ioc a b) = b - a := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  have := QEG.PaperIV.ScalarSector.flux_lower (μ := volume) (D := Set.Ioc a b)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by rw [hvol]; linarith)
    (hc.integrableOn_Ioc) ((hc.pow 2).integrableOn_Ioc)
  rwa [hvol] at this

end QEG.PaperIV.WallAndSectors
