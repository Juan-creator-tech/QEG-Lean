module

public import QEG.Quantum

@[expose] public section

/-!
# QEG, Paper I, Section 8: two helicities on one symplectic space

One mode with polarization plane `W ≅ ℝ²`, in Darboux coordinates with `g₀` the
identity: `x = (q₁, q₂, p₁, p₂)`, `Ω(x, y) = p·q' - p'·q`, `H = |p|²/(2m) + mω²|q|²/2`.

* `J_freq (q, p) = (p/(mω), -mω q)` is the frequency structure: `J² = -1`, symplectic,
  and `Ω(x, J x) > 0` for `x ≠ 0` (Eq. 8.2).
* `K_pol (q, p) = (I₊ q, I₊ p)` is the cotangent lift of the quarter-turn `I₊`:
  `K² = -1`, symplectic, commuting with `J`.
* `Γ± = ker(K ∓ J)`: `Z = Γ₊ ⊕ Γ₋`, and the planes are symplectically orthogonal
  (Eq. 8.3).
* The Hamiltonian flow is `x(t) = cos(ωt) x + sin(ωt) J x`, and on `Γ±` it is the
  cotangent lift of the rotation by `±ωt`.
* `character_descends`: a regular character descends to a closed orbit of action `J`
  exactly when `J/ħ ∈ ℤ`.
* `weyl_phase_dilation`: dilations scale `Ω` by `λ²` and carry the kinematics at
  `ħ` into that at `λ²ħ`, preserving every Weyl phase.
-/

namespace QEG.Helicity

open Real

/-- Phase space of one mode: `(q₁, q₂, p₁, p₂)`. -/
abbrev Z := Fin 4 → ℝ

/-- The symplectic form `dp ∧ dq`. -/
def Ω (x y : Z) : ℝ := x 2 * y 0 + x 3 * y 1 - (y 2 * x 0 + y 3 * x 1)

variable (m ω : ℝ)

/-- The frequency structure of the Hamiltonian flow. -/
noncomputable def Jf (x : Z) : Z := ![x 2 / (m * ω), x 3 / (m * ω), -(m * ω) * x 0, -(m * ω) * x 1]

/-- The cotangent lift of the polarization quarter-turn `I₊ (v₁, v₂) = (-v₂, v₁)`. -/
def Kp (x : Z) : Z := ![-x 1, x 0, -x 3, x 2]

/-- The Hamiltonian. -/
noncomputable def H (x : Z) : ℝ :=
  (x 2 ^ 2 + x 3 ^ 2) / (2 * m) + m * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2) / 2

variable {m ω}

theorem Jf_sq (hm : m ≠ 0) (hω : ω ≠ 0) (x : Z) : Jf m ω (Jf m ω x) = -x := by
  funext i; fin_cases i <;> simp [Jf] <;> field_simp

theorem Kp_sq (x : Z) : Kp (Kp x) = -x := by
  funext i; fin_cases i <;> simp [Kp]

theorem Kp_Jf_comm (x : Z) : Kp (Jf m ω x) = Jf m ω (Kp x) := by
  funext i; fin_cases i <;> simp [Kp, Jf] <;> ring

theorem Jf_symplectic (hm : m ≠ 0) (hω : ω ≠ 0) (x y : Z) :
    Ω (Jf m ω x) (Jf m ω y) = Ω x y := by
  simp [Ω, Jf]; field_simp; ring

theorem Kp_symplectic (x y : Z) : Ω (Kp x) (Kp y) = Ω x y := by
  simp [Ω, Kp]; ring

/-- **Eq. (8.2):** `Ω(x, J_freq x) > 0` for `x ≠ 0`. -/
theorem Ω_Jf_pos (hm : 0 < m) (hω : 0 < ω) (x : Z) (hx : x ≠ 0) : 0 < Ω x (Jf m ω x) := by
  have hmω : 0 < m * ω := mul_pos hm hω
  have h : Ω x (Jf m ω x) = (x 2 ^ 2 + x 3 ^ 2) / (m * ω) + m * ω * (x 0 ^ 2 + x 1 ^ 2) := by
    simp [Ω, Jf]; ring
  rw [h]
  have hne : ∃ i, x i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hx (funext hall)
  obtain ⟨i, hi⟩ := hne
  have hsq : 0 < x i ^ 2 := by positivity
  fin_cases i
  · have : 0 < m * ω * (x 0 ^ 2 + x 1 ^ 2) := mul_pos hmω (by simp at hsq; nlinarith [sq_nonneg (x 1)])
    have : 0 ≤ (x 2 ^ 2 + x 3 ^ 2) / (m * ω) := by positivity
    linarith
  · have : 0 < m * ω * (x 0 ^ 2 + x 1 ^ 2) := mul_pos hmω (by simp at hsq; nlinarith [sq_nonneg (x 0)])
    have : 0 ≤ (x 2 ^ 2 + x 3 ^ 2) / (m * ω) := by positivity
    linarith
  · have : 0 < (x 2 ^ 2 + x 3 ^ 2) / (m * ω) := div_pos (by simp at hsq; nlinarith [sq_nonneg (x 3)]) hmω
    have : 0 ≤ m * ω * (x 0 ^ 2 + x 1 ^ 2) := by positivity
    linarith
  · have : 0 < (x 2 ^ 2 + x 3 ^ 2) / (m * ω) := div_pos (by simp at hsq; nlinarith [sq_nonneg (x 2)]) hmω
    have : 0 ≤ m * ω * (x 0 ^ 2 + x 1 ^ 2) := by positivity
    linarith

/-- The helicity planes `Γ± = ker(K_pol ∓ J_freq)`. -/
def Γp (m ω : ℝ) : Set Z := {x | Kp x = Jf m ω x}
def Γm (m ω : ℝ) : Set Z := {x | Kp x = -Jf m ω x}

/-- The projections `x± = ½ (x ∓ J K x)`. -/
noncomputable def projP (m ω : ℝ) (x : Z) : Z := (1 / 2 : ℝ) • (x - Jf m ω (Kp x))
noncomputable def projM (m ω : ℝ) (x : Z) : Z := (1 / 2 : ℝ) • (x + Jf m ω (Kp x))

theorem Kp_smul (c : ℝ) (x : Z) : Kp (c • x) = c • Kp x := by
  funext i; fin_cases i <;> simp [Kp]
theorem Jf_smul (c : ℝ) (x : Z) : Jf m ω (c • x) = c • Jf m ω x := by
  funext i; fin_cases i <;> simp [Jf] <;> ring
theorem Kp_add (x y : Z) : Kp (x + y) = Kp x + Kp y := by
  funext i; fin_cases i <;> simp [Kp] <;> ring
theorem Jf_add (x y : Z) : Jf m ω (x + y) = Jf m ω x + Jf m ω y := by
  funext i; fin_cases i <;> simp [Jf] <;> ring
theorem Kp_neg (x : Z) : Kp (-x) = -Kp x := by
  funext i; fin_cases i <;> simp [Kp]
theorem Jf_neg (x : Z) : Jf m ω (-x) = -Jf m ω x := by
  funext i; fin_cases i <;> simp [Jf] <;> ring

/-- **Eq. (8.3): `Z = Γ₊ ⊕ Γ₋`.** Every phase point splits into the two helicities,
and the splitting is unique. -/
theorem helicity_split (hm : m ≠ 0) (hω : ω ≠ 0) (x : Z) :
    projP m ω x ∈ Γp m ω ∧ projM m ω x ∈ Γm m ω ∧ x = projP m ω x + projM m ω x := by
  refine ⟨?_, ?_, ?_⟩
  · show Kp (projP m ω x) = Jf m ω (projP m ω x)
    funext i; fin_cases i <;> simp [projP, Kp, Jf, Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring
  · show Kp (projM m ω x) = -Jf m ω (projM m ω x)
    funext i; fin_cases i <;> simp [projM, Kp, Jf, Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring
  · funext i; simp [projP, projM]; ring

theorem helicity_inter (hm : m ≠ 0) (hω : ω ≠ 0) (x : Z) (hp : x ∈ Γp m ω) (hn : x ∈ Γm m ω) :
    x = 0 := by
  have h1 : Jf m ω x = -Jf m ω x := hp.symm.trans hn
  have h2 : Jf m ω x = 0 := by
    have : (2 : ℝ) • Jf m ω x = 0 := by rw [two_smul]; nth_rewrite 2 [h1]; simp
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have := Jf_sq hm hω x
  rw [h2] at this
  have h0 : Jf m ω 0 = 0 := by funext i; fin_cases i <;> simp [Jf]
  rw [h0] at this
  exact neg_eq_zero.mp this.symm

/-- **The helicity planes are symplectically orthogonal.** -/
theorem helicity_orthogonal (hm : m ≠ 0) (hω : ω ≠ 0) (x y : Z) (hx : x ∈ Γp m ω)
    (hy : y ∈ Γm m ω) : Ω x y = 0 := by
  have h1 : Ω x y = Ω (Jf m ω x) (Jf m ω y) := (Jf_symplectic hm hω x y).symm
  have h2 : Ω (Kp x) (Kp y) = Ω x y := Kp_symplectic x y
  have hx' : Jf m ω x = Kp x := hx.symm
  have hy' : Jf m ω y = -Kp y := by rw [show Kp y = -Jf m ω y from hy]; simp
  rw [hx', hy'] at h1
  have hneg : Ω (Kp x) (-Kp y) = -Ω (Kp x) (Kp y) := by simp [Ω]; ring
  rw [hneg, h2] at h1
  linarith

/-! ## The Hamiltonian flow and the returns of the two helicities -/

/-- The Hamiltonian flow `x(t) = cos(ωt) x + sin(ωt) J x`. -/
noncomputable def flow (m ω : ℝ) (x : Z) (t : ℝ) : Z :=
  Real.cos (ω * t) • x + Real.sin (ω * t) • Jf m ω x

/-- The flow solves Hamilton's equations `q̇ = p/m`, `ṗ = -mω² q`. -/
theorem flow_hamilton (hm : m ≠ 0) (hω : ω ≠ 0) (x : Z) (t : ℝ) :
    HasDerivAt (fun s => flow m ω x s 0) (flow m ω x t 2 / m) t ∧
    HasDerivAt (fun s => flow m ω x s 1) (flow m ω x t 3 / m) t ∧
    HasDerivAt (fun s => flow m ω x s 2) (-(m * ω ^ 2) * flow m ω x t 0) t ∧
    HasDerivAt (fun s => flow m ω x s 3) (-(m * ω ^ 2) * flow m ω x t 1) t := by
  have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
    have := ((hasDerivAt_id t).const_mul ω).cos; simpa using this
  have hs : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    have := ((hasDerivAt_id t).const_mul ω).sin; simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [flow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Jf]
    convert (hc.mul_const _).add (hs.mul_const _) using 1
    simp
    field_simp
    ring

/-- The cotangent lift of the rotation by angle `θ` of the polarization plane. -/
noncomputable def liftRot (θ : ℝ) (x : Z) : Z := Real.cos θ • x + Real.sin θ • Kp x

/-- **On `Γ±` the Hamiltonian flow is the return of the polarization in the
corresponding orientation**: the cotangent lift of the rotation by `±ωt`. -/
theorem flow_helicity (x : Z) (t : ℝ) :
    (x ∈ Γp m ω → flow m ω x t = liftRot (ω * t) x) ∧
    (x ∈ Γm m ω → flow m ω x t = liftRot (-(ω * t)) x) := by
  constructor
  · intro hx
    simp only [flow, liftRot, show Jf m ω x = Kp x from hx.symm]
  · intro hx
    have : Jf m ω x = -Kp x := by rw [show Kp x = -Jf m ω x from hx]; simp
    simp only [flow, liftRot, this, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]

/-! ## Quantization of closed orbits and the intrinsic action unit -/

/-- **A regular character descends to a closed orbit exactly when `J/ħ ∈ ℤ`**: the
full turn is implemented by the identity, so the phase `e^{2πi J/ħ}` must be `1`. -/
theorem character_descends (ħ J : ℝ) :
    Complex.exp (2 * π * Complex.I * (J / ħ : ℝ)) = 1 ↔ ∃ n : ℤ, J / ħ = n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((J / ħ : ℝ) : ℂ) = (n : ℂ) := by
      have := hn
      rw [show (n : ℂ) * (2 * π * Complex.I) = 2 * π * Complex.I * n by ring] at this
      exact mul_left_cancel₀ hπ this
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; push_cast; ring⟩

/-- **Dilations carry the kinematics at `ħ` into that at `λ²ħ`**: they scale `Ω` by
`λ²`, and every Weyl phase `Ω(z, z')/(2ħ)` is preserved. -/
theorem weyl_phase_dilation (lam ħ : ℝ) (hl : lam ≠ 0) (hħ : ħ ≠ 0) (z z' : Z) :
    Ω (lam • z) (lam • z') = lam ^ 2 * Ω z z' ∧
    Ω (lam • z) (lam • z') / (2 * (lam ^ 2 * ħ)) = Ω z z' / (2 * ħ) := by
  have h : Ω (lam • z) (lam • z') = lam ^ 2 * Ω z z' := by simp [Ω]; ring
  refine ⟨h, ?_⟩
  rw [h]; field_simp

/-- **Corollary «One central action character with two TT helicities».** The frequency complex
structure `J_freq` is the scalar action of `i` (`J_freq² = −1`, symplectic, `Ω(x, J_freq x) > 0`);
the polarization quarter-turn `K_pol` commutes with it, squares to `−1`, is symplectic, and is not
`±J_freq`; the Cauchy space splits into the two helicity summands `K_pol = ±J_freq`, on which the
forward flow is the rotation by `±ωt` of the polarization plane; both summands carry the
restriction of the one boundary form `Ω`. -/
theorem one_character_two_helicities (hm : 0 < m) (hω : 0 < ω) :
    (∀ x, Jf m ω (Jf m ω x) = -x) ∧ (∀ x y, Ω (Jf m ω x) (Jf m ω y) = Ω x y) ∧
    (∀ x, x ≠ 0 → 0 < Ω x (Jf m ω x)) ∧
    (∀ x, Kp (Jf m ω x) = Jf m ω (Kp x)) ∧ (∀ x, Kp (Kp x) = -x) ∧
    (∀ x y, Ω (Kp x) (Kp y) = Ω x y) ∧ Kp ≠ Jf m ω ∧ (Kp ≠ fun x => -Jf m ω x) ∧
    (∀ x, projP m ω x ∈ Γp m ω ∧ projM m ω x ∈ Γm m ω ∧ x = projP m ω x + projM m ω x) ∧
    ∀ x t, (x ∈ Γp m ω → flow m ω x t = liftRot (ω * t) x) ∧
      (x ∈ Γm m ω → flow m ω x t = liftRot (-(ω * t)) x) := by
  have hm0 := hm.ne'
  have hω0 := hω.ne'
  refine ⟨Jf_sq hm0 hω0, Jf_symplectic hm0 hω0, Ω_Jf_pos hm hω, Kp_Jf_comm, Kp_sq, Kp_symplectic,
    ?_, ?_, helicity_split hm0 hω0, flow_helicity⟩
  · intro h
    have := congrFun (congrFun h ![1, 0, 0, 0]) 1
    simp [Kp, Jf] at this
  · intro h
    have := congrFun (congrFun h ![1, 0, 0, 0]) 1
    simp [Kp, Jf] at this

end QEG.Helicity
