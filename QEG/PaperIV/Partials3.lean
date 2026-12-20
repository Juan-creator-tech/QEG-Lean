module

public import Mathlib
public import QEG.PaperIV.Partials2
public import QEG.PaperV.SupplementII
public import QEG.PaperV.SupplementIII

/-!
# Paper IV: completion of partially formalized statements (third batch)

* Convex trace–shear family (Supp. Prop. `prop:qegIVlegacyHessian`): `trace_shear_family`.
* Relative stationary envelope (Supp. Thm. `thm:qegIVv39relativeenvelope`): `relative_curvature`.
* Groupoid holonomy (Supp. Lemma `lem:recoveredcolorpath`): `holonomy_unique`.
* Curvature of the projected triplet connection (Prop. `prop:tripletconnection`):
  `projected_curvature`.
* Regular static metric (Thm. `thm:regularbh`): `regular_curvature_bounded`, `regular_stresses`.
* Overlap index (Supp. Prop. `prop:recoveredoverlap`): `overlap_index_integer`.
* Gauge invariance of the positive ground state (Thm. `thm:qegIVR0CubeGauss`(ii)):
  `positive_ground_invariant`.
-/

@[expose] public section

open Filter Topology Matrix

namespace QEG.PaperIV.Partials

/-! ## A convex trace–shear family (Supp. Prop. `prop:qegIVlegacyHessian`) -/

/-- **(i)–(iii)**: the family `U = ρ[a x²/2 + b‖S‖²/2 + λ(x² + κ‖S‖²)²/4]` is Paper V's `fullV`,
strictly convex (`fullV_strictConvex`) and coercive (`fullV_coercive`); with `κ = 1`, `ρλ = 4c₄`
its quartic part is `c₄ Q_src²` and with `b = 0`, `ρa = 2c₂` it is `c₂x² + c₄Q_src²`; along a TT
direction `U(0, tS) = ρb t²‖S‖²/2 + ρλκ² t⁴‖S‖⁴/4`, so the Hessian at the origin on a TT plane is
`ρb`. -/
theorem trace_shear_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ a b lam κ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 ≤ b) (hl : 0 < lam) (hκ : 0 < κ) :
    StrictConvexOn ℝ Set.univ (QEG.PaperV.fullV (E := E) ρ a b lam κ) ∧
    (∀ M : ℝ, ∃ C, ∀ p : ℝ × E, QEG.PaperV.fullV ρ a b lam κ p ≤ M → ‖p‖ ≤ C) ∧
    (∀ (c₂ c₄ : ℝ) (p : ℝ × E), κ = 1 → ρ * lam = 4 * c₄ → b = 0 → ρ * a = 2 * c₂ →
      QEG.PaperV.fullV ρ a b lam κ p = c₂ * p.1 ^ 2 + c₄ * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ 2) ∧
    (∀ (S : E) (t : ℝ), QEG.PaperV.fullV ρ a b lam κ (0, t • S) =
      ρ * b / 2 * t ^ 2 * ‖S‖ ^ 2 + ρ * lam * κ ^ 2 / 4 * t ^ 4 * ‖S‖ ^ 4) := by
  refine ⟨QEG.PaperV.fullV_strictConvex hρ ha.le hb hl hκ,
    fun M => QEG.PaperV.fullV_coercive hρ ha hb hl hκ M, fun c₂ c₄ p h1 h2 h3 h4 => ?_,
    fun S t => ?_⟩
  · simp only [QEG.PaperV.fullV, QEG.PaperV.srcQ, h1, h3]
    have e1 : ρ * (a / 2 * p.1 ^ 2) = c₂ * p.1 ^ 2 := by
      have : ρ * a / 2 = c₂ := by linarith
      calc ρ * (a / 2 * p.1 ^ 2) = ρ * a / 2 * p.1 ^ 2 := by ring
        _ = c₂ * p.1 ^ 2 := by rw [this]
    have e2 : ρ * (lam / 4) = c₄ := by linarith
    calc ρ * (a / 2 * p.1 ^ 2 + 0 / 2 * ‖p.2‖ ^ 2 + lam / 4 * (p.1 ^ 2 + 1 * ‖p.2‖ ^ 2) ^ 2)
        = ρ * (a / 2 * p.1 ^ 2) + ρ * (lam / 4) * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ 2 := by ring
      _ = _ := by rw [e1, e2]
  · simp only [QEG.PaperV.fullV, QEG.PaperV.srcQ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring

/-! ## Relative stationary envelope (Supp. Thm. `thm:qegIVv39relativeenvelope`) -/

/-- **Curvature of the relative slope**: with `E_j' = ℰ_{j,α}` (envelope) and `E_j'' = A_j`
(`stationary_second`), the relative slope `g_s = 1/α + E_s'/E_s − E_e'/E_e` has derivative
`g_s' = −1/α² + A_s/E_s − (E_s'/E_s)² − A_e/E_e + (E_e'/E_e)²`. -/
theorem relative_curvature {Es Ee Es' Ee' : ℝ → ℝ} {As Ae α : ℝ} (hα : α ≠ 0)
    (hEs : HasDerivAt Es (Es' α) α) (hEe : HasDerivAt Ee (Ee' α) α)
    (hEs' : HasDerivAt Es' As α) (hEe' : HasDerivAt Ee' Ae α) (hs : Es α ≠ 0) (he : Ee α ≠ 0) :
    HasDerivAt (fun a => 1 / a + Es' a / Es a - Ee' a / Ee a)
      (-1 / α ^ 2 + As / Es α - (Es' α / Es α) ^ 2 - Ae / Ee α + (Ee' α / Ee α) ^ 2) α := by
  have h1 : HasDerivAt (fun a : ℝ => 1 / a) (-1 / α ^ 2) α := by
    convert hasDerivAt_inv hα using 1
    · funext a; simp [one_div]
    · field_simp
  have h2 := hEs'.div hEs hs
  have h3 := hEe'.div hEe he
  convert (h1.add h2).sub h3 using 1
  field_simp; ring

/-! ## Groupoid holonomy (Supp. Lemma `lem:recoveredcolorpath`) -/

/-- **Uniqueness of the holonomy functor**: a map from edge paths to a group that sends the empty
path to `1`, a single edge to its assigned value and concatenation to the reversed product is the
ordered product `V_{f_m} ⋯ V_{f_1}`. -/
theorem holonomy_unique {G Edge : Type*} [Monoid G] (V : Edge → G) (F : List Edge → G)
    (h0 : F [] = 1) (h1 : ∀ f, F [f] = V f) (hc : ∀ p q, F (p ++ q) = F q * F p) (p : List Edge) :
    F p = (p.map V).reverse.prod := by
  induction p with
  | nil => simp [h0]
  | cons f p ih =>
    have := hc [f] p
    simp only [List.singleton_append] at this
    rw [this, ih, h1]
    simp [List.prod_append]

/-! ## Curvature of the projected connection (Prop. `prop:tripletconnection`) -/

/-- **Curvature of a projected connection**: for a projector `P` (`P² = P`) and covariant
derivatives `a = ∇_μ`, `b = ∇_ν`, the commutator of `P∇_μP` and `P∇_νP` is
`P[∇_μ, ∇_ν]P + P((∇_μP)(∇_νP) − (∇_νP)(∇_μP))P`, with `∇_μP = [∇_μ, P]`: the curvature of
`∇^{E₃} = P₃∇^{(2)}P₃` is `P₃R^{(2)}P₃ + P₃(∇P₃) ∧ (∇P₃)P₃`. -/
theorem projected_curvature {R : Type*} [Ring R] (P a b : R) (hP : P * P = P) :
    (P * a * P) * (P * b * P) - (P * b * P) * (P * a * P) =
      P * (a * b - b * a) * P +
        P * ((a * P - P * a) * (b * P - P * b) - (b * P - P * b) * (a * P - P * a)) * P := by
  have h : ∀ x : R, x * P * P = x * P := fun x => by rw [mul_assoc, hP]
  have h' : ∀ x y : R, x * P * (P * y) = x * P * y := fun x y => by
    rw [← mul_assoc, h]
  simp only [mul_sub, sub_mul, ← mul_assoc, h, hP]
  abel

/-! ## Regular static metric: stresses and bounded curvature (Thm. `thm:regularbh`) -/

/-- **Bounded curvature components**: for `f = 1 − r_s r²/(r³ + r_c³)` the orthonormal-frame
curvature components `(1 − f)/r²`, `f'/r` and `f''` are bounded on `r > 0` (by `r_s/r_c³`,
`2r_s/r_c³`, `7r_s/r_c³`), so every polynomial curvature invariant is bounded. -/
theorem regular_curvature_bounded {rs rc : ℝ} (hrs : 0 < rs) (hrc : 0 < rc) {r : ℝ} (hr : 0 < r) :
    let D := r ^ 3 + rc ^ 3
    |rs * r ^ 2 / D / r ^ 2| ≤ rs / rc ^ 3 ∧
    |rs * (2 * rc ^ 3 - r ^ 3) / D ^ 2| ≤ 2 * rs / rc ^ 3 ∧
    |rs * (2 * rc ^ 6 - 14 * rc ^ 3 * r ^ 3 + 2 * r ^ 6) / D ^ 3| ≤ 7 * rs / rc ^ 3 := by
  intro D
  have ha : 0 < rc ^ 3 := by positivity
  have hr3 : 0 < r ^ 3 := by positivity
  have hD : 0 < D := by positivity
  have hDa : rc ^ 3 ≤ D := by simp only [D]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show rs * r ^ 2 / D / r ^ 2 = rs / D by field_simp, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left hrs.le ha hDa
  · have hb : |2 * rc ^ 3 - r ^ 3| ≤ 2 * D := by
      rw [abs_le]; constructor <;> simp only [D] <;> linarith
    rw [abs_div, abs_mul, abs_of_pos hrs, abs_of_pos (by positivity : 0 < D ^ 2)]
    calc rs * |2 * rc ^ 3 - r ^ 3| / D ^ 2 ≤ rs * (2 * D) / D ^ 2 := by
          gcongr
      _ = 2 * rs / D := by field_simp
      _ ≤ 2 * rs / rc ^ 3 := div_le_div_of_nonneg_left (by positivity) ha hDa
  · have hb : |2 * rc ^ 6 - 14 * rc ^ 3 * r ^ 3 + 2 * r ^ 6| ≤ 7 * D ^ 2 := by
      have e : D ^ 2 = rc ^ 6 + 2 * rc ^ 3 * r ^ 3 + r ^ 6 := by simp only [D]; ring
      have h6 : 0 ≤ rc ^ 3 * r ^ 3 := by positivity
      have h6' : 0 ≤ rc ^ 6 := by positivity
      have h6'' : 0 ≤ r ^ 6 := by positivity
      rw [abs_le, e]; constructor <;> nlinarith
    rw [abs_div, abs_mul, abs_of_pos hrs, abs_of_pos (by positivity : 0 < D ^ 3)]
    calc rs * |2 * rc ^ 6 - 14 * rc ^ 3 * r ^ 3 + 2 * r ^ 6| / D ^ 3 ≤ rs * (7 * D ^ 2) / D ^ 3 := by
          gcongr
      _ = 7 * rs / D := by field_simp
      _ ≤ 7 * rs / rc ^ 3 := div_le_div_of_nonneg_left (by positivity) ha hDa

/-- **Stresses of the compliance profile**: with `m(r) = Mr³/(r³ + r_c³)`, the Einstein equations
of a static spherically symmetric metric `f = 1 − 2Gm/(c²r)` (`ρ = m'/(4πr²)`, `p_r = −ρc²`,
`p_t = −c²m''/(8πr)`, standard) give `ρ = 3Mr_c³/(4π(r³ + r_c³)²)` and
`p_t/(ρc²) = (2r³ − r_c³)/(r³ + r_c³)`. -/
theorem regular_stresses {M rc c : ℝ} (hM : 0 < M) (hrc : 0 < rc) (hc : 0 < c) {r : ℝ}
    (hr : 0 < r) :
    let D := r ^ 3 + rc ^ 3
    let m := fun s : ℝ => M * s ^ 3 / (s ^ 3 + rc ^ 3)
    let m1 := fun s : ℝ => 3 * M * rc ^ 3 * s ^ 2 / (s ^ 3 + rc ^ 3) ^ 2
    HasDerivAt m (m1 r) r ∧
    HasDerivAt m1 (6 * M * rc ^ 3 * r * (rc ^ 3 - 2 * r ^ 3) / D ^ 3) r ∧
    m1 r / (4 * Real.pi * r ^ 2) = 3 * M * rc ^ 3 / (4 * Real.pi * D ^ 2) ∧
    (-(c ^ 2 * (6 * M * rc ^ 3 * r * (rc ^ 3 - 2 * r ^ 3) / D ^ 3)) / (8 * Real.pi * r)) /
        (c ^ 2 * (m1 r / (4 * Real.pi * r ^ 2))) = (2 * r ^ 3 - rc ^ 3) / D := by
  intro D m m1
  have hD : 0 < D := by positivity
  have hDs : ∀ s : ℝ, 0 < s → 0 < s ^ 3 + rc ^ 3 := fun s hs => by positivity
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnum : HasDerivAt (fun s : ℝ => M * s ^ 3) (M * (3 * r ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).const_mul M
    have hden : HasDerivAt (fun s : ℝ => s ^ 3 + rc ^ 3) (3 * r ^ 2) r := by
      simpa using (hasDerivAt_pow 3 r).add_const (rc ^ 3)
    convert hnum.div hden (hDs r hr).ne' using 1
    simp only [m1]; field_simp; ring
  · have hnum : HasDerivAt (fun s : ℝ => 3 * M * rc ^ 3 * s ^ 2) (3 * M * rc ^ 3 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (3 * M * rc ^ 3)
    have hden : HasDerivAt (fun s : ℝ => (s ^ 3 + rc ^ 3) ^ 2)
        (6 * r ^ 5 + 6 * rc ^ 3 * r ^ 2) r := by
      have h6 := hasDerivAt_pow 6 r
      have h3 := (hasDerivAt_pow 3 r).const_mul (2 * rc ^ 3)
      have := (h6.add h3).add_const (rc ^ 6)
      convert this using 1
      · funext s; simp only [Pi.add_apply]; ring
      · push_cast; ring
    convert hnum.div hden (pow_ne_zero 2 (hDs r hr).ne') using 1
    simp only [D]; field_simp; ring
  · simp only [m1, D]; field_simp
  · simp only [m1, D]; field_simp; ring

/-! ## Overlap index (Supp. Prop. `prop:recoveredoverlap`) -/

/-- **Integrality of the spectral index**: for an involution `ε` (`ε² = 1`) on a balanced module of
dimension `2n`, `ν = −½ tr ε = rank((1 − ε)/2) − n` is an integer. -/
theorem overlap_index_integer (n : ℕ) (ε : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hε : ε * ε = 1) : ∃ k : ℤ, -(1 / 2 : ℂ) * ε.trace = k := by
  set P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := (1 / 2 : ℂ) • (1 - ε)
  have hP : P * P = P := by
    simp only [P, smul_mul_smul_comm, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hε]
    ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; ring
  have hidem : IsIdempotentElem (Matrix.toLin' P) := by
    show Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem (Matrix.toLin' P)).mpr hidem).trace
  rw [Matrix.trace_toLin'_eq] at htr
  have hPtr : P.trace = (1 / 2 : ℂ) * ((2 * n : ℕ) : ℂ) - (1 / 2 : ℂ) * ε.trace := by
    simp [P, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, mul_sub]
  refine ⟨(Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) : ℤ) - n, ?_⟩
  have : -(1 / 2 : ℂ) * ε.trace = P.trace - (n : ℂ) := by rw [hPtr]; push_cast; ring
  rw [this, htr]; push_cast; ring

/-! ## The positive ground state is gauge invariant (Thm. `thm:qegIVR0CubeGauss`(ii)) -/

/-- **Gauge invariance of the positive ground state**: on a finite configuration space, if the ground
eigenspace is spanned by a strictly positive `ψ₀` and a configuration symmetry `σ` maps ground
states to ground states, then `ψ₀ ∘ σ = ψ₀` (the multiplier is `1`, by summing over
configurations); hence `ψ₀` lies in the gauge-invariant sector `ℋ₀`. -/
theorem positive_ground_invariant {X : Type*} [Fintype X] [Nonempty X] (ψ₀ : X → ℝ)
    (hpos : ∀ x, 0 < ψ₀ x) (σ : X ≃ X)
    (hsimple : ∃ c : ℝ, (fun x => ψ₀ (σ x)) = fun x => c * ψ₀ x) :
    (fun x => ψ₀ (σ x)) = ψ₀ := by
  obtain ⟨c, hc⟩ := hsimple
  have hsum : ∑ x, ψ₀ (σ x) = ∑ x, ψ₀ x := Equiv.sum_comp σ ψ₀
  have hsum2 : ∑ x, ψ₀ (σ x) = c * ∑ x, ψ₀ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => congrFun hc x
  have hpos' : 0 < ∑ x, ψ₀ x := Finset.sum_pos (fun x _ => hpos x) Finset.univ_nonempty
  have hc1 : c = 1 := by
    have : c * ∑ x, ψ₀ x = 1 * ∑ x, ψ₀ x := by rw [← hsum2, hsum, one_mul]
    exact mul_right_cancel₀ hpos'.ne' this
  rw [hc, hc1]; funext x; simp

end QEG.PaperIV.Partials
