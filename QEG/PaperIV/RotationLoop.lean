module

public import Mathlib

/-!
# Paper IV, Section 6: neutral copies of the rotation-loop and Clifford lemmas

Copies (without the imports of `Partials4`/`HypothesisClosure`, whose closure reaches the old layer)
of `rotation_loop_null`, `clifford_even_dim`, `pauli_clifford`, and of the quaternion block
`conjq`, `Gm`, `Gm_equivariant`, `rotAct`, `Gm_fixed`, `qloop`, `qloop_unit`, `rotation_loop_null_Gm`.
-/

@[expose] public section

open Filter Topology Matrix Quaternion

namespace QEG.PaperIV.RotationLoop

/-- **Free null-homotopy of the rotation loop**: if the loop action `A(t, ·)` (with `A(0, ·) =
A(1, ·) = id`) fixes a reference `G_k` and `G` is joined to `G_k` by a path `γ`, then
`H(s, t) = A(t, γ(s))` is a free homotopy of loops from `t ↦ A(t, G)` to the constant loop at `G_k`. -/
theorem rotation_loop_null {X : Type*} [TopologicalSpace X] (A : ℝ × X → X) (hA : Continuous A)
    (Gk G : X) (hfix : ∀ t, A (t, Gk) = Gk) (γ : ℝ → X) (hγ : Continuous γ) (h0 : γ 0 = G)
    (h1 : γ 1 = Gk) :
    Continuous (fun p : ℝ × ℝ => A (p.2, γ p.1)) ∧ (∀ t, A (t, γ 0) = A (t, G)) ∧
      ∀ t, A (t, γ 1) = Gk := by
  refine ⟨hA.comp (continuous_snd.prodMk (hγ.comp continuous_fst)), fun t => by rw [h0],
    fun t => by rw [h1, hfix]⟩

/-- **A Clifford module has even dimension**: matrices with `γ₁² = 1` and `γ₁γ₂ = −γ₂γ₁` (with
`γ₂` invertible) exist only in even dimension; the fewest data carrying the comparison symbol is the
two-dimensional spinor module, on which the lift of the `2π` rotation is `−1`. -/
theorem clifford_even_dim {n : ℕ} (g₁ g₂ : Matrix (Fin n) (Fin n) ℂ) (h₁ : g₁ * g₁ = 1)
    (h₂ : g₂ * g₂ = 1) (hac : g₁ * g₂ = -(g₂ * g₁)) : Even n := by
  have hd1 : g₁.det ≠ 0 := by
    intro h; have := congrArg Matrix.det h₁; rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hd2 : g₂.det ≠ 0 := by
    intro h; have := congrArg Matrix.det h₂; rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have := congrArg Matrix.det hac
  rw [det_mul, det_neg, det_mul, Fintype.card_fin] at this
  have hne : g₂.det * g₁.det ≠ 0 := mul_ne_zero hd2 hd1
  have hpow : ((-1 : ℂ)) ^ n = 1 := by
    have : g₁.det * g₂.det = (-1) ^ n * (g₂.det * g₁.det) := this
    rw [mul_comm g₁.det] at this
    have := mul_right_cancel₀ hne (this.symm.trans (one_mul _).symm)
    exact this
  rcases Nat.even_or_odd n with h | h
  · exact h
  · rw [h.neg_one_pow] at hpow; norm_num at hpow

/-- The Pauli realization: the two-dimensional spinor module carries `γ₁ = σ₁`, `γ₂ = σ₂`. -/
theorem pauli_clifford :
    let s1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let s2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    s1 * s1 = 1 ∧ s2 * s2 = 1 ∧ s1 * s2 = -(s2 * s1) := by
  intro s1 s2
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [s1, s2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Euclidean inner product on `ℍ ≅ ℝ⁴`. -/
def inner4 (a b : ℍ[ℝ]) : ℝ := (a * star b).re

/-- Conjugation by a quaternion: for a unit `q` this is the rotation `x ↦ q x q̄` of `ℝ³ = Im ℍ`
and an orthogonal map `R̂` of `ℝ⁴ = ℍ`. -/
def conjq (q a : ℍ[ℝ]) : ℍ[ℝ] := q * a * star q

/-- The degree-one map `h(x) = (|x|² − 1, 2x)/(1 + |x|²)` (inverse stereographic projection). -/
noncomputable def hq (x : ℍ[ℝ]) : ℍ[ℝ] :=
  (1 + normSq x)⁻¹ • (((normSq x - 1 : ℝ) : ℍ[ℝ]) + (2 : ℝ) • x)

/-- The representative `G_m(x) = −1₄ + 2 h_m h_mᵀ`, `h_m = h(x)^m`, as an operator on `ℍ = ℝ⁴`. -/
noncomputable def Gm (m : ℕ) (x y : ℍ[ℝ]) : ℍ[ℝ] :=
  -y + (2 * inner4 (hq x ^ m) y) • hq x ^ m

theorem re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

variable {q : ℍ[ℝ]}

theorem star_mul_unit (hq1 : q * star q = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, hq1]

theorem conjq_mul (hq1 : q * star q = 1) (a b : ℍ[ℝ]) :
    conjq q (a * b) = conjq q a * conjq q b := by
  have h := star_mul_unit hq1
  simp only [conjq]
  calc q * (a * b) * star q = q * a * (star q * q) * b * star q := by rw [h]; noncomm_ring
    _ = q * a * star q * (q * b * star q) := by noncomm_ring

theorem conjq_one (hq1 : q * star q = 1) : conjq q 1 = 1 := by simp [conjq, hq1]

theorem conjq_pow (hq1 : q * star q = 1) (a : ℍ[ℝ]) (m : ℕ) :
    conjq q (a ^ m) = conjq q a ^ m := by
  induction m with
  | zero => simp [conjq_one hq1]
  | succ n ih => rw [pow_succ, conjq_mul hq1, ih, pow_succ]

theorem conjq_coe (hq1 : q * star q = 1) (r : ℝ) : conjq q (r : ℍ[ℝ]) = r := by
  simp only [conjq]; rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc, hq1, ← Quaternion.coe_mul_eq_smul, mul_one]

theorem conjq_add (a b : ℍ[ℝ]) : conjq q (a + b) = conjq q a + conjq q b := by
  simp [conjq, mul_add, add_mul]

theorem conjq_smul (r : ℝ) (a : ℍ[ℝ]) : conjq q (r • a) = r • conjq q a := by
  simp [conjq]

theorem conjq_neg (a : ℍ[ℝ]) : conjq q (-a) = -conjq q a := by
  simp [conjq]

theorem normSq_conjq (hq1 : q * star q = 1) (a : ℍ[ℝ]) : normSq (conjq q a) = normSq a := by
  have h1 : normSq q * normSq (star q) = 1 := by
    rw [← map_mul, hq1, map_one]
  simp only [conjq, map_mul]
  calc normSq q * normSq a * normSq (star q) = (normSq q * normSq (star q)) * normSq a := by ring
    _ = normSq a := by rw [h1, one_mul]

theorem re_conjq (hq1 : q * star q = 1) (c : ℍ[ℝ]) : (conjq q c).re = c.re := by
  simp only [conjq]
  rw [re_mul_comm, ← mul_assoc, star_mul_unit hq1, one_mul]

theorem inner4_conjq (hq1 : q * star q = 1) (a b : ℍ[ℝ]) :
    inner4 (conjq q a) (conjq q b) = inner4 a b := by
  simp only [inner4]
  have : conjq q a * star (conjq q b) = conjq q (a * star b) := by
    simp only [conjq, star_mul, star_star]
    calc q * a * star q * (q * (star b * star q)) = q * a * (star q * q) * star b * star q := by
          noncomm_ring
      _ = q * (a * star b) * star q := by rw [star_mul_unit hq1]; noncomm_ring
  rw [this, re_conjq hq1]

theorem hq_conjq (hq1 : q * star q = 1) (x : ℍ[ℝ]) : hq (conjq q x) = conjq q (hq x) := by
  simp only [hq, normSq_conjq hq1, conjq_smul, conjq_add, conjq_coe hq1]

/-- **Equivariance of `G_m`** (Lemma `equivariantreps`, derived): for every unit quaternion `q`,
`G_m(q x q̄) R̂ = R̂ G_m(x)` with `R̂ = conj_q`, i.e. `G_m(R x) = R̂ G_m(x) R̂ᵀ`. -/
theorem Gm_equivariant (hq1 : q * star q = 1) (m : ℕ) (x y : ℍ[ℝ]) :
    Gm m (conjq q x) (conjq q y) = conjq q (Gm m x y) := by
  simp only [Gm, hq_conjq hq1, ← conjq_pow hq1, inner4_conjq hq1, conjq_add, conjq_neg,
    conjq_smul]

/-- The rotation action on configurations: `(R·G)(x) = R̂ᵀ G(R x) R̂`. -/
def rotAct (q : ℍ[ℝ]) (G : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]) (x y : ℍ[ℝ]) : ℍ[ℝ] :=
  star q * G (conjq q x) (conjq q y) * q

/-- **The reference `G_m` is fixed by every rotation** (derived from equivariance): this is the
hypothesis `hfix` of the null-homotopy. -/
theorem Gm_fixed (hq1 : q * star q = 1) (m : ℕ) : rotAct q (Gm m) = Gm m := by
  funext x y
  have h := star_mul_unit hq1
  have he := Gm_equivariant hq1 m x y
  unfold rotAct
  rw [he]
  unfold conjq
  calc star q * (q * Gm m x y * star q) * q = (star q * q) * Gm m x y * (star q * q) := by
        noncomm_ring
    _ = Gm m x y := by rw [h, one_mul, mul_one]

/-- The physical rotation loop `q_t = cos(πt) + sin(πt) u` about a unit imaginary axis `u`
(a loop `R_t` in `SO(3)`, `R_0 = R_1 = id`) consists of unit quaternions. -/
noncomputable def qloop (u : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] :=
  ((Real.cos (Real.pi * t) : ℝ) : ℍ[ℝ]) + Real.sin (Real.pi * t) • u

theorem qloop_unit {u : ℍ[ℝ]} (hu0 : u.re = 0) (hu1 : normSq u = 1) (t : ℝ) :
    qloop u t * star (qloop u t) = 1 := by
  rw [Quaternion.self_mul_star]
  have hu : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    rw [Quaternion.normSq_def', hu0] at hu1; linarith
  have : normSq (qloop u t) = 1 := by
    rw [Quaternion.normSq_def']
    simp only [qloop, Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, hu0,
      Quaternion.imI_add, Quaternion.imI_coe, Quaternion.imI_smul, Quaternion.imJ_add,
      Quaternion.imJ_coe, Quaternion.imJ_smul, Quaternion.imK_add, Quaternion.imK_coe,
      Quaternion.imK_smul, smul_eq_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  rw [this]; rfl

/-- **Free null-homotopy of the rotation loop, with no assumed data** (Prop.
`prop:qegIVv35tensorrotation`): on any space `X` of configurations (coordinatised injectively by
`ι`) on which the rotation loop acts continuously by `R̂ᵀ G(R ·) R̂`, every configuration `G` in
the path component `C_k` of the reference `G_k = G_m` is freely homotopic, through `A(t, γ(s))`,
to the constant loop at `G_k`. The reference is fixed by the equivariance of `G_m`, and the path is
the path-component membership itself. -/
theorem rotation_loop_null_Gm {X : Type*} [TopologicalSpace X] (ι : X → ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ])
    (hι : Function.Injective ι) {u : ℍ[ℝ]} (hu0 : u.re = 0) (hu1 : normSq u = 1)
    (A : ℝ × X → X) (hA : Continuous A) (hAdef : ∀ t G, ι (A (t, G)) = rotAct (qloop u t) (ι G))
    (m : ℕ) (Gk G : X) (hGk : ι Gk = Gm m) (hG : G ∈ pathComponent Gk) :
    ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = G ∧ γ 1 = Gk ∧
      Continuous (fun p : ℝ × ℝ => A (p.2, γ p.1)) ∧ (∀ t, A (t, γ 0) = A (t, G)) ∧
        ∀ t, A (t, γ 1) = Gk := by
  have hfix : ∀ t, A (t, Gk) = Gk := fun t =>
    hι (by rw [hAdef, hGk, Gm_fixed (qloop_unit hu0 hu1 t)])
  obtain ⟨p⟩ := (mem_pathComponent_iff.mp hG).symm
  refine ⟨p.extend, p.continuous_extend, p.extend_zero, p.extend_one, ?_⟩
  exact rotation_loop_null A hA Gk G hfix p.extend p.continuous_extend
    p.extend_zero p.extend_one

end QEG.PaperIV.RotationLoop
