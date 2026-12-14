module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Section 4: the first reversible comparison is quadratic

Theorem 4.1 of the paper. The primitive pair grade satisfies
`Δ_w Δ_u Δ_v F = 0` (a variation of the comparison of a pair under a third
change belongs to a later grade). With `F 0 = 0`, parity (Prop. 3.6) and
continuity, `F` is exactly the diagonal of a symmetric real bilinear form, and it
is homogeneous of degree two.
-/

namespace QEG

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Third finite difference of `F` at `z` along `u, v, w`. -/
def thirdDiff (F : V → ℝ) (z u v w : V) : ℝ :=
  F (z + u + v + w) - F (z + u + v) - F (z + u + w) - F (z + v + w)
    + F (z + u) + F (z + v) + F (z + w) - F z

/-- The polarization of a comparison. -/
noncomputable def polar (F : V → ℝ) (u v : V) : ℝ := (F (u + v) - F u - F v) / 2

section

variable (F : V → ℝ) (h0 : F 0 = 0) (h3 : ∀ z u v w, thirdDiff F z u v w = 0)

include h0 h3 in
/-- The additivity defect of the polarization is a three-change response. -/
theorem polar_add_left (u v w : V) : polar F (u + v) w = polar F u w + polar F v w := by
  have h := h3 0 u v w
  simp only [thirdDiff, zero_add, h0] at h
  unfold polar
  have e1 : u + v + w = u + (v + w) := by abel
  have e2 : u + w + v = u + v + w := by abel
  rw [show F (u + v + w) = F (u + v + w) from rfl] at h
  linarith [h]

theorem polar_comm (u v : V) : polar F u v = polar F v u := by
  unfold polar; rw [add_comm u v]; ring

include h0 h3 in
theorem polar_add_right (u v w : V) : polar F u (v + w) = polar F u v + polar F u w := by
  rw [polar_comm, polar_add_left F h0 h3, polar_comm F v u, polar_comm F w u]

end

/-- **Theorem 4.1 (quadratic comparison).** A continuous, even comparison with
`F 0 = 0` whose third finite differences vanish is the diagonal of a symmetric
real bilinear form. -/
theorem quadratic_comparison (F : V → ℝ) (hc : Continuous F) (h0 : F 0 = 0)
    (heven : ∀ v, F (-v) = F v) (h3 : ∀ z u v w, thirdDiff F z u v w = 0) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v := by
  -- the polarization, as an additive map in its first argument for fixed second argument
  let L : V → V →+ ℝ := fun w =>
    { toFun := fun u => polar F u w
      map_zero' := by
        have := polar_add_left F h0 h3 0 0 w
        simp only [add_zero] at this
        linarith
      map_add' := fun u v => polar_add_left F h0 h3 u v w }
  have hLc : ∀ w, Continuous (L w) := by
    intro w
    show Continuous (fun u => polar F u w)
    unfold polar
    fun_prop
  have hsmul : ∀ (c : ℝ) u w, polar F (c • u) w = c * polar F u w := by
    intro c u w
    have := map_real_smul (L w) (hLc w) c u
    simpa [L, smul_eq_mul] using this
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u w => polar F u w)
      (fun u v w => polar_add_left F h0 h3 u v w)
      (fun c u w => by simpa [smul_eq_mul] using hsmul c u w)
      (fun u v w => polar_add_right F h0 h3 u v w)
      (fun c u w => by
        rw [polar_comm, hsmul, polar_comm]; simp [smul_eq_mul])
  refine ⟨B, fun u v => polar_comm F u v, fun v => ?_⟩
  -- `B v (-v) = -B v v` by linearity, and `B v (-v) = -F v` by parity
  have hlin : polar F v (-v) = -polar F v v := by
    have := hsmul (-1) v v
    rw [polar_comm F v (-v)]
    simpa using this
  have hpar : polar F v (-v) = -F v := by
    unfold polar; simp [h0, heven]; ring
  show F v = polar F v v
  linarith

/-- **Theorem 4.1, degree.** The primitive comparison is homogeneous of degree
two: `m = 2`. -/
theorem quadratic_homogeneous (F : V → ℝ) (hc : Continuous F) (h0 : F 0 = 0)
    (heven : ∀ v, F (-v) = F v) (h3 : ∀ z u v w, thirdDiff F z u v w = 0)
    (t : ℝ) (v : V) : F (t • v) = t ^ 2 * F v := by
  obtain ⟨B, -, hB⟩ := quadratic_comparison F hc h0 heven h3
  rw [hB, hB]; simp [map_smul, smul_eq_mul]; ring


/-- **First closed grade of the comparison.** A comparison of grade at most one
(vanishing second differences) that is even and vanishes at zero is zero: a
single change carries no reversible scalar comparison, so the first nontrivial
closed grade of an even comparison is the pair grade. -/
theorem even_grade_one_zero (F : V → ℝ) (h0 : F 0 = 0) (heven : ∀ v, F (-v) = F v)
    (h2 : ∀ z u v, F (z + u + v) - F (z + u) - F (z + v) + F z = 0) (v : V) : F v = 0 := by
  have hadd : ∀ u w, F (u + w) = F u + F w := by
    intro u w; have := h2 0 u w; simp only [zero_add, h0] at this; linarith
  have h := hadd v (-v)
  rw [add_neg_cancel, h0, heven] at h
  linarith

/-- **Rigidity of the quadratic level (dimension count).** For `n ≥ 2` the space
of quartic forms in `n` variables, of dimension `C(n+3, 4)`, exceeds `n² = dim GL(n)`,
so a generic quartic form carries continuous orbit invariants (couplings). The
orbit-dimension bound itself is a standard result of invariant theory. -/
theorem quartic_dim_gt (n : ℕ) (hn : 2 ≤ n) : n ^ 2 < (n + 3).choose 4 := by
  have key : 24 * n ^ 2 < n * (n + 1) * (n + 2) * (n + 3) := by
    have h1 : 2 ≤ n := hn
    nlinarith [sq_nonneg (n - 2), h1, Nat.mul_le_mul h1 h1]
  have hc : (n + 3).choose 4 * 24 = (n + 3) * (n + 2) * (n + 1) * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := Nat.choose_mul_factorial_mul_factorial (show 4 ≤ k + 1 + 3 by omega)
    rw [show k + 1 + 3 - 4 = k by omega] at this
    simp only [Nat.factorial, Nat.succ_eq_add_one] at this
    have hk : 0 < k.factorial := Nat.factorial_pos k
    have : ((k + 1 + 3).choose 4 * 24) * k.factorial
        = ((k + 1 + 3) * (k + 1 + 2) * (k + 1 + 1) * (k + 1)) * k.factorial := by
      have e : (k + 1 + 3).choose 4 * 24 * k.factorial
          = (k + 1 + 3).choose 4 * ((3 + 1) * ((2 + 1) * ((1 + 1) * ((0 + 1) * 1)))) * k.factorial := by norm_num
      rw [e, this]; ring
    exact Nat.eq_of_mul_eq_mul_right hk this
  nlinarith [hc, key]


/-! ## Theorem 4.1 without any regularity hypothesis

The increments recorded after finitely many changes, closed under composition
and exact refinement, form a vector space over `ℚ` (Prop. 3.4: every structure is
composed of finitely many changes, and refining an increment into `n` equal
copies records no new distinction). On such a space the quadratic comparison
follows from the vanishing third differences and parity alone: additivity gives
`ℚ`-linearity for free, and no continuity is needed. -/

section Rational

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- Third finite difference on a space of recorded increments. -/
def thirdDiffQ (F : W → ℝ) (z u v w : W) : ℝ :=
  F (z + u + v + w) - F (z + u + v) - F (z + u + w) - F (z + v + w)
    + F (z + u) + F (z + v) + F (z + w) - F z

noncomputable def polarQ (F : W → ℝ) (u v : W) : ℝ := (F (u + v) - F u - F v) / 2

theorem polarQ_add_left (F : W → ℝ) (h0 : F 0 = 0) (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0)
    (u v w : W) : polarQ F (u + v) w = polarQ F u w + polarQ F v w := by
  have h := h3 0 u v w
  simp only [thirdDiffQ, zero_add, h0] at h
  unfold polarQ
  linarith [h]

theorem polarQ_comm (F : W → ℝ) (u v : W) : polarQ F u v = polarQ F v u := by
  unfold polarQ; rw [add_comm u v]; ring

/-- **Theorem 4.1 on recorded increments (no regularity assumed).** An even
comparison with `F 0 = 0` and vanishing third differences is the diagonal of a
symmetric `ℚ`-bilinear form. -/
theorem quadratic_comparison_rat (F : W → ℝ) (h0 : F 0 = 0)
    (heven : ∀ v, F (-v) = F v) (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v := by
  let L : W → W →+ ℝ := fun w =>
    { toFun := fun u => polarQ F u w
      map_zero' := by
        have := polarQ_add_left F h0 h3 0 0 w
        simp only [add_zero] at this
        linarith
      map_add' := fun u v => polarQ_add_left F h0 h3 u v w }
  have hsmul : ∀ (c : ℚ) u w, polarQ F (c • u) w = c • polarQ F u w := by
    intro c u w
    exact map_rat_smul (L w) c u
  have hadd_r : ∀ u v w, polarQ F u (v + w) = polarQ F u v + polarQ F u w := by
    intro u v w
    rw [polarQ_comm, polarQ_add_left F h0 h3, polarQ_comm F v u, polarQ_comm F w u]
  let B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ :=
    LinearMap.mk₂ ℚ (fun u w => polarQ F u w)
      (fun u v w => polarQ_add_left F h0 h3 u v w)
      (fun c u w => hsmul c u w)
      (fun u v w => hadd_r u v w)
      (fun c u w => by rw [polarQ_comm, hsmul, polarQ_comm])
  refine ⟨B, fun u v => polarQ_comm F u v, fun v => ?_⟩
  have hlin : polarQ F v (-v) = -polarQ F v v := by
    have := hsmul (-1) v v
    rw [polarQ_comm F v (-v)]
    simpa using this
  have hpar : polarQ F v (-v) = -F v := by
    unfold polarQ; simp [h0, heven]; ring
  show F v = polarQ F v v
  linarith


/-- **Equation (4.2), the metric by polarization.** For a comparison that is the
diagonal of a symmetric bilinear form, `(F (u + v) - F (u - v)) / 4` recovers the
form: the metric of the substrate is the polarization of its comparison. -/
theorem metric_polarization {M : Type*} [AddCommGroup M] [Module ℚ M]
    (B : M →ₗ[ℚ] M →ₗ[ℚ] ℝ) (hB : ∀ u v, B u v = B v u)
    (F : M → ℝ) (hF : ∀ v, F v = B v v) (u v : M) :
    (F (u + v) - F (u - v)) / 4 = B u v := by
  rw [hF, hF]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hB v u]
  ring

end Rational

end QEG
