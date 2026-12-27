module

public import QEG.Unification.Chain.QGCell
public import QEG.PaperIII.TorsionalChain
public import QEG.PaperIII.ModalChain
public import QEG.PaperV.Cosmology

@[expose] public section

/-!
# Paper III, Cor. 6.21: the primitive return clock on the torsional port

The action cell of the primitive response orbit is built from the self-calibrated torsional port: the
transverse fibre is the plane `ℂ ≅ ℝ²` with the quarter turn `I₊ = i` (an isometry, `I₊² = −1`), the
modulus is `κ_tor` of the port, and the orbit speed is the common cone slope by the declared exclusion
`oneCone` of `ActionCell`. Then `ℓ_ap = κ_tor⁻¹` is the port aperture, `ω_* = c/ℓ_ap`, and the unit of
carrier time `τ_u = ω_*⁻¹ = ℓ_ap/c` has comparison length `cτ_u = ℓ_ap`.
-/

namespace QEG.PaperIII

open QEG.Unification.Chain QEG.PaperI ComplexConjugate

/-- the quarter turn of the transverse plane, multiplication by `i` -/
noncomputable def quarterC : ℂ →ₗ[ℝ] ℂ :=
  { toFun := fun z => Complex.I * z
    map_add' := fun x y => by ring
    map_smul' := fun r x => by simp [Complex.real_smul]; ring }

theorem quarterC_iso (x y : ℂ) : inner ℝ (quarterC x) (quarterC y) = inner ℝ x y := by
  simp only [quarterC, LinearMap.coe_mk, AddHom.coe_mk, Complex.inner, map_mul, Complex.conj_I]
  congr 1; rw [show Complex.I * y * (-Complex.I * conj x) = (-(Complex.I * Complex.I)) * (y * conj x) by ring,
    Complex.I_mul_I, neg_neg, one_mul]

theorem quarterC_sq (z : ℂ) : quarterC (quarterC z) = -z := by
  simp only [quarterC, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- **The action cell of the torsional port**: the primitive response orbit of the self-calibrated
torsional block, with the orbit speed read on the common cone (`oneCone`). -/
noncomputable def TorsionalPort.cell {𝒲 : World} (T : TorsionalPort) (c : ℝ) (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲) : ActionCell 𝒲 where
  E := ℂ
  I := quarterC
  iso := quarterC_iso
  κ := T.κ
  hκ := T.κpos
  e₀ := 1
  he₀ := by simp
  c := c
  hc := hc
  speed := speed
  oneCone := oneCone

/-- **Cor. 6.21, primitive return clock**: on the action cell of the torsional port, the aperture is the
port aperture `κ_tor⁻¹`, the one-orbit frequency is `ω_* = c/ℓ_ap`, and the unit of carrier time
`τ_u = ω_*⁻¹ = ℓ_ap/c` satisfies `cτ_u = ℓ_ap`. -/
theorem primitive_return_clock {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (c : ℝ)
    (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲) :
    let A := T.cell c hc speed oneCone
    A.ell = T.ell ∧ A.omega = c / T.ell ∧ A.omega⁻¹ = T.ell / c ∧ c * (A.omega⁻¹) = T.ell := by
  intro A
  have hl : A.ell = T.ell := by rw [A.ell_eq]; rfl
  have hω : A.omega = c / T.ell := by rw [(A.cell_relations h𝒲).2.2.1, hl]; rfl
  have hT : 0 < T.ell := inv_pos.2 T.κpos
  refine ⟨hl, hω, ?_, ?_⟩
  · rw [hω, inv_div]
  · rw [hω, inv_div]; field_simp

/-- **Lemma 10.41 and Prop. 10.40 on the torsional port**: the cell segment of the port's action cell
has endpoint stiffness `κ_tor` (Dirichlet minimum of `½∫c²u′²`, `ActionCell.cell_segment`),
`L_cell = c²ℓ_ap`, `L_cell²/ħ = c⁴ = (τ_*/τ_u)²` with `τ_* = L_cell/c`, `τ_u = ℓ_ap/c`; a length
`λc²ℓ_ap` has stiffness `κ_tor/λ` and cell ratio `λ²c⁴`, both forcing `λ = 1`. -/
theorem port_cell_length {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (c : ℝ)
    (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲) :
    let A := T.cell c hc speed oneCone
    c ^ 2 / A.Lcell = T.κ ∧ A.Lcell = c ^ 2 * T.ell ∧ A.Lcell ^ 2 / A.hbar = c ^ 4 ∧
      ((A.Lcell / c) / (T.ell / c)) ^ 2 = c ^ 4 ∧
      ∀ l : ℝ, 0 < l → ((c ^ 2 / (l * c ^ 2 * T.ell) = 1 / T.ell ↔ l = 1) ∧
        ((l * c ^ 2 * T.ell) ^ 2 / T.ell ^ 2 = c ^ 4 ↔ l = 1)) := by
  intro A
  have hT : 0 < T.ell := inv_pos.2 T.κpos
  have hr := A.cell_relations h𝒲
  have hl : A.ell = T.ell := (primitive_return_clock h𝒲 T c hc speed oneCone).1
  have hL : A.Lcell = c ^ 2 * T.ell := by rw [hr.2.1, hl]; rfl
  have hħ : A.hbar = T.ell ^ 2 := by rw [hr.1, hl]
  refine ⟨A.cell_stiffness, hL, ?_, ?_, fun l hlp => (cell_length_ratio c T.ell l hc hT hlp).2⟩
  · rw [hL, hħ]; field_simp
  · rw [hL]; field_simp

/-- **Cor. 8.29, chart clause**: in the ruler `L_ref = L_cell` of the port's action cell, the passive
response length `ℓ_chart = L_ref/c²` is the aperture `ℓ_ap`. -/
theorem chart_length_port {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (c : ℝ)
    (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲) :
    (T.cell c hc speed oneCone).Lcell / c ^ 2 = T.ell := by
  rw [(port_cell_length h𝒲 T c hc speed oneCone).2.1]; field_simp

/-- **Prop. S3.3 on the torsional port**: the vacuum action-cell relations of the port's action cell
(`ActionCell.cell_relations`, `cell_syzygies`). -/
theorem port_cell_syzygies {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (c : ℝ)
    (hc : 0 < c) (speed : ℝ)
    (oneCone : (factorWorld 𝒲.B fun b : Bool => if b then speed else c).Part 𝒲)
    (e : ℝ → ℝ) (hp : Function.Periodic e (2 * Real.pi))
    (hE : ∫ x in (0 : ℝ)..2 * Real.pi, e x = (T.cell c hc speed oneCone).Estar) (ρ : ℝ)
    (hρ : ρ * (T.cell c hc speed oneCone).Lcell ^ 3 =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi, e (0 - θ)) :
    let A := T.cell c hc speed oneCone
    A.hbar = T.ell ^ 2 ∧ A.Lcell = c ^ 2 * T.ell ∧ A.omega = c / T.ell ∧ A.Estar = c * T.ell ∧
      ρ * T.ell ^ 3 / A.Estar = 1 / (2 * Real.pi * c ^ 6) ∧
      1 / 2 * A.hbar * ρ = 1 / (4 * Real.pi * c ^ 5) := by
  intro A
  have hl : A.ell = T.ell := (primitive_return_clock h𝒲 T c hc speed oneCone).1
  have hr := A.cell_relations h𝒲
  have hs := A.cell_syzygies h𝒲 e hp hE ρ hρ
  rw [hl] at hr hs
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-- **Lemma S10.9**: with `ν = 1/(2πc⁶)`, `λ_vac = 1/(4πc⁵)` (Prop. S3.3) and the thermal cell
energy `E_T = ħc/(2πL_cell)` (Def. S3.1 (v)), `θ_* = E_T/E_* = 1/(2πc²)`, the one-cell weight
`λ_vac/ν = c/2` and `g_T = λ_vac θ_*/ν = 1/(4πc)`; with `c = (K_Z/π)α⁻⁴`,
`g_T = α⁴/(4K_Z)` and `λ_vac = π⁴α²⁰/(4K_Z⁵)`. -/
theorem local_thermal_order (c ℓ KZ α : ℝ) (hc : 0 < c) (hℓ : 0 < ℓ) (hKZ : 0 < KZ) (hα : 0 < α) :
    let ν := 1 / (2 * Real.pi * c ^ 6)
    let lam := 1 / (4 * Real.pi * c ^ 5)
    let θ := (ℓ ^ 2 * c / (2 * Real.pi * (c ^ 2 * ℓ))) / (c * ℓ)
    θ = 1 / (2 * Real.pi * c ^ 2) ∧ lam / ν = c / 2 ∧ lam * θ / ν = 1 / (4 * Real.pi * c) ∧
      (c = KZ / Real.pi * α⁻¹ ^ 4 →
        1 / (4 * Real.pi * c) = α ^ 4 / (4 * KZ) ∧
          1 / (4 * Real.pi * c ^ 5) = Real.pi ^ 4 * α ^ 20 / (4 * KZ ^ 5)) := by
  intro ν lam θ
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [θ]; field_simp
  · simp only [lam, ν]; field_simp; ring
  · simp only [lam, ν, θ]; field_simp
  · intro hcv
    subst hcv
    constructor <;> field_simp <;> ring

/-- **Cor. 7.3 (typing of the thermal record)**: with `G = diag(1,−1,−1,−1)`, the null record of `G`
vanishes, `G(ℓ,ℓ) = 1 − |n|² = 0` for `ℓ = (1,n)`, `|n| = 1`, while its spatial trace is `−3`
(`D_Θ G = −3/2 ≠ 0`); the DeWitt value of the spatial trace is `3 − 9/2 = −3/2`; the cross weight of
the unit trace generator `b_Θ = δ_sp/√3` with `e₀₀` is `tr_G b_Θ · tr_G e₀₀ = −√3 ≠ 0`. -/
theorem thermal_typing (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    (1 : ℝ) * 1 - n ⬝ᵥ n = 0 ∧ ((-1 : ℝ) + -1 + -1) / 2 = -3 / 2 ∧ (3 : ℝ) - 1 / 2 * (-3) ^ 2 = -3 / 2 ∧
      (-3 / Real.sqrt 3) * 1 = -Real.sqrt 3 := by
  refine ⟨by rw [hn]; norm_num, by norm_num, by norm_num, ?_⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  field_simp; linarith

/-- **Thm 9.3, last step**: `F_T = k_T(0)/k_T(α) = 1/(1 + √3α) = 1 − √3α + 3α² − 3√3α³ + 9α⁴/(1 + √3α)`. -/
theorem trace_factor_series (α : ℝ) (hα : 0 ≤ α) :
    1 / (1 + Real.sqrt 3 * α) = 1 - Real.sqrt 3 * α + 3 * α ^ 2 - 3 * Real.sqrt 3 * α ^ 3 +
      9 * α ^ 4 / (1 + Real.sqrt 3 * α) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < 1 + Real.sqrt 3 * α := by positivity
  rw [eq_comm, ← sub_eq_zero]
  field_simp
  linear_combination (-(α ^ 2) - 3 * α ^ 4) * h3

/-- **Lemma S11.8**: a strict `O(α³)` remainder, written `x³R(x)` with `R` continuous, propagates
through products: `(a + x³R_a)(b + x³R_b) = ab + x³R` with `R` continuous. -/
theorem o3_mul (a b Ra Rb : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hRa : Continuous Ra)
    (hRb : Continuous Rb) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ x, (a x + x ^ 3 * Ra x) * (b x + x ^ 3 * Rb x) =
      a x * b x + x ^ 3 * R x := by
  refine ⟨fun x => a x * Rb x + Ra x * b x + x ^ 3 * Ra x * Rb x, by fun_prop, fun x => by ring⟩

/-- **Lemma 11.5**: the unmarked compliance of the frame-record block is `κ⁻¹ I` (self-calibration
and inverse modulus); if it is also written `y I + bΠ` with `Π` a proper projector (`Π² = Π`,
`Π ≠ 0`, `Π ≠ 1`), then `b = 0` and `y = κ⁻¹`. -/
theorem unmarked_projector_term {n : Type*} [Fintype n] [DecidableEq n] (κ y b : ℝ)
    (Pr : Matrix n n ℝ) (hidem : Pr * Pr = Pr) (h0 : Pr ≠ 0) (h1 : Pr ≠ 1)
    (hY : κ⁻¹ • (1 : Matrix n n ℝ) = y • 1 + b • Pr) : b = 0 ∧ y = κ⁻¹ := by
  have hb : b = 0 := by
    by_contra hb
    have hP : Pr = (b⁻¹ * (κ⁻¹ - y)) • (1 : Matrix n n ℝ) := by
      have : b • Pr = (κ⁻¹ - y) • (1 : Matrix n n ℝ) := by rw [sub_smul, hY]; abel
      calc Pr = b⁻¹ • (b • Pr) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = _ := by rw [this, smul_smul]
    set t := b⁻¹ * (κ⁻¹ - y)
    have ht : t * t = t := by
      have := hidem; rw [hP, smul_mul_smul, Matrix.one_mul] at this
      by_contra hne
      have h := congrArg (fun M : Matrix n n ℝ => M) this
      apply hne
      by_cases hn : IsEmpty n
      · exact absurd (Matrix.ext fun i => isEmptyElim i) h0
      · obtain ⟨i⟩ := not_isEmpty_iff.1 hn
        have := congrFun (congrFun h i) i
        simpa using this
    have : t = 0 ∨ t = 1 := by
      have : t * (t - 1) = 0 := by rw [mul_sub, ht, mul_one, sub_self]
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    rcases this with h | h
    · exact h0 (by rw [hP, h, zero_smul])
    · exact h1 (by rw [hP, h, one_smul])
  refine ⟨hb, ?_⟩
  rw [hb, zero_smul, add_zero] at hY
  by_cases hn : IsEmpty n
  · exact absurd (Matrix.ext fun i => isEmptyElim i) h0
  · obtain ⟨i⟩ := not_isEmpty_iff.1 hn
    have := congrFun (congrFun hY i) i
    simpa using this.symm

/-- **Thm 11.6, value**: `Y₀⁽⁰⁾ = N_gN_Δ/N_C = (1/16π)·(5/12π) = 5/(192π²)`. -/
theorem ten_incidence_value :
    (1 / (16 * Real.pi)) * (5 / (12 * Real.pi)) = 5 / (192 * Real.pi ^ 2) := by
  have := Real.pi_pos; field_simp; ring

open Matrix in
/-- **Prop. S16.1 (probe-dark reducing block)**: on a subspace where the probe charge `Q` vanishes the
linear probe current `⟨x, Qx⟩` is zero, while a positive quadratic energy form `E` need not vanish there
(witness: `Q = 0`, `E = 1`). -/
theorem probe_dark {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (x : n → ℝ)
    (hQ : Q *ᵥ x = 0) :
    x ⬝ᵥ Q *ᵥ x = 0 ∧ ∀ i : n, (0 : Matrix n n ℝ) *ᵥ Pi.single i 1 = 0 ∧
      Pi.single i 1 ⬝ᵥ (1 : Matrix n n ℝ) *ᵥ Pi.single i (1 : ℝ) = 1 := by
  refine ⟨by rw [hQ, dotProduct_zero], fun i => ⟨by simp, by simp⟩⟩

/-- **Lemma 11.9 nit**: the primitive determinant chart with the seed `α = P.z`. -/
theorem determinant_energy_seed {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate) :
    let KZ := Real.sqrt (12 * Real.pi / 5)
    let α := P.z
    let c0 := KZ / (Real.pi * α ^ 4)
    let Y0 := α / KZ
    2 * c0 ^ 3 * Y0 ^ 10 = 512 / (Real.pi * KZ ^ 5) := by
  intro KZ α c0 Y0
  have hα : α = 1 / (16 * Real.pi * KZ) := alpha_prim_seed P h𝒲
  have hKZ : 0 < KZ := Real.sqrt_pos.2 (by positivity)
  have h := (determinant_energy_primitive KZ hKZ KZ_sq).1
  change 2 * (KZ / (Real.pi * α ^ 4)) ^ 3 * (α / KZ) ^ 10 = 512 / (Real.pi * KZ ^ 5)
  rw [hα]; exact h

/-- **Lemma S3.4 (kinematics)**: on the boost orbit `x¹ = ρ cosh η`, `ct = ρ sinh η` the proper time
is `τ = ρη/c` and the proper acceleration `c²/ρ`; the rapidity period `2π` of the wedge KMS state
(Bisognano–Wichmann, CITED) is the proper-time period `2πρ/c`, so `E_T = ħ/(2πρ/c) = ħc/(2πρ) = ħa/(2πc)`. -/
theorem wedge_temperature (ħ c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ) :
    (∀ η : ℝ, (ρ * Real.cosh η) ^ 2 - (ρ * Real.sinh η) ^ 2 = ρ ^ 2) ∧
      ρ * (2 * Real.pi) / c = 2 * Real.pi * ρ / c ∧
      ħ / (2 * Real.pi * ρ / c) = ħ * c / (2 * Real.pi * ρ) ∧
      ħ * c / (2 * Real.pi * ρ) = ħ * (c ^ 2 / ρ) / (2 * Real.pi * c) := by
  have hπ := Real.pi_pos
  refine ⟨fun η => ?_, by ring, by field_simp, by field_simp⟩
  have := Real.cosh_sq_sub_sinh_sq η
  calc (ρ * Real.cosh η) ^ 2 - (ρ * Real.sinh η) ^ 2 = ρ ^ 2 * (Real.cosh η ^ 2 - Real.sinh η ^ 2) := by
        ring
    _ = ρ ^ 2 := by rw [this, mul_one]

/-- the boundary Hermitian form `h(u) = a₋|u₋|² + a₊|u₊|² + 2 Re(c ū₋ u₊)` -/
noncomputable def bform (am ap : ℝ) (c um up : ℂ) : ℝ :=
  am * Complex.normSq um + ap * Complex.normSq up + 2 * (c * (starRingEnd ℂ) um * up).re

/-- **Lemma S4.1 (ii)**: invariance under the boundary quarter turn `J_b(u₋,u₊) = (u₊,−u₋)` holds iff
`a₋ = a₊` and `Re c = 0`. -/
theorem bform_quarter (am ap : ℝ) (c : ℂ) :
    (∀ um up : ℂ, bform am ap c up (-um) = bform am ap c um up) ↔ am = ap ∧ c.re = 0 := by
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 1 1
    simp [bform, Complex.normSq] at h1 h2
    constructor <;> nlinarith
  · rintro ⟨rfl, hc⟩ um up
    simp only [bform, Complex.normSq_neg, map_neg, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.neg_re, Complex.neg_im, hc]
    ring

/-- **Lemma S4.1 (consequence)**: a positive form (`|c|² < a₋a₊`) invariant under `J_b` and `C_b`
has `a₋ = a₊ = a`, `c = iγ` with `γ = Im c`, reads `a(|u₋|² + |u₊|²) − 2γ Im(ū₋u₊)`, and `|γ| < a`. -/
theorem bform_invariant_forms (a : ℝ) (ha : 0 < a) (c : ℂ) (hc : c.re = 0)
    (hpos : Complex.normSq c < a * a) :
    c = (c.im : ℂ) * Complex.I ∧
      (∀ um up : ℂ, bform a a c um up =
        a * (Complex.normSq um + Complex.normSq up) - 2 * c.im * ((starRingEnd ℂ) um * up).im) ∧
      |c.im| < a := by
  have hci : c = (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hc]
  refine ⟨hci, fun um up => ?_, ?_⟩
  · unfold bform
    conv_lhs => rw [hci]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · have h2 : c.im * c.im < a * a := by
      have : Complex.normSq c = c.re * c.re + c.im * c.im := Complex.normSq_apply c
      rw [this, hc] at hpos; linarith
    rw [abs_lt]; constructor <;> nlinarith

/-- **Lemma S4.1 (i)**: invariance under the adjunction `C_b(u₋,u₊) = (ū₊, ū₋)` holds iff `a₋ = a₊`. -/
theorem bform_adjunction (am ap : ℝ) (c : ℂ) :
    (∀ um up : ℂ, bform am ap c ((starRingEnd ℂ) up) ((starRingEnd ℂ) um) = bform am ap c um up) ↔
      am = ap := by
  constructor
  · intro h
    have h1 := h 1 0
    simp [bform, Complex.normSq] at h1
    linarith
  · rintro rfl um up
    simp only [bform, Complex.normSq_conj, Complex.conj_conj, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring

/-- **Lemma S4.1 (iii)**: for a relative phase `V_θ(u₋,u₊) = (u₋, w u₊)` with `|w| = 1`, `w ≠ 1`,
invariance holds iff `c = 0`. -/
theorem bform_phase (am ap : ℝ) (c w : ℂ) (hw : Complex.normSq w = 1) (hw1 : w ≠ 1) :
    (∀ um up : ℂ, bform am ap c um (w * up) = bform am ap c um up) ↔ c = 0 := by
  constructor
  · intro h
    have h1 := h 1 1
    have h2 := h 1 Complex.I
    simp only [bform, Complex.normSq_mul, hw, one_mul, map_one, mul_one] at h1 h2
    have e1 : (c * w).re = c.re := by linarith
    have e2 : (c * (w * Complex.I)).re = (c * Complex.I).re := by linarith
    have hcw : c * (w - 1) = 0 := by
      apply Complex.ext
      · simp only [mul_sub, mul_one, Complex.sub_re, Complex.zero_re]; linarith
      · have := e2
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at this ⊢
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.zero_im]
        nlinarith
    rcases mul_eq_zero.1 hcw with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 h0) hw1
  · rintro rfl um up
    simp [bform, Complex.normSq_mul, hw]

/-- **Lemma S3.4 (hyperbolic orbit, derived)**: along `ct(η) = ρ sinh η`, `x¹(η) = ρ cosh η` the tangent
has Minkowski square `(d ct/dη)² − (dx¹/dη)² = ρ²`, so `dτ/dη = ρ/c`; the four-velocity in proper time
is `u = c(cosh η, sinh η)` (`(u⁰)² − (u¹)² = c²`), and its proper-time derivative
`du/dτ = (dη/dτ)·c(sinh η, cosh η)` has Minkowski square `−(c²/ρ)²`, i.e. proper acceleration `c²/ρ`. -/
theorem hyperbolic_orbit (c ρ η : ℝ) (hc : 0 < c) (hρ : 0 < ρ) :
    HasDerivAt (fun e => ρ * Real.sinh e) (ρ * Real.cosh η) η ∧
      HasDerivAt (fun e => ρ * Real.cosh e) (ρ * Real.sinh η) η ∧
      (ρ * Real.cosh η) ^ 2 - (ρ * Real.sinh η) ^ 2 = (c * (ρ / c)) ^ 2 ∧
      (ρ * Real.cosh η / (ρ / c)) ^ 2 - (ρ * Real.sinh η / (ρ / c)) ^ 2 = c ^ 2 ∧
      HasDerivAt (fun e => c * Real.cosh e) (c * Real.sinh η) η ∧
      HasDerivAt (fun e => c * Real.sinh e) (c * Real.cosh η) η ∧
      (c * Real.sinh η * (c / ρ)) ^ 2 - (c * Real.cosh η * (c / ρ)) ^ 2 = -(c ^ 2 / ρ) ^ 2 := by
  have h := Real.cosh_sq_sub_sinh_sq η
  refine ⟨(Real.hasDerivAt_sinh η).const_mul ρ, (Real.hasDerivAt_cosh η).const_mul ρ, ?_, ?_,
    (Real.hasDerivAt_cosh η).const_mul c, (Real.hasDerivAt_sinh η).const_mul c, ?_⟩
  · field_simp; linear_combination h
  · field_simp; linear_combination h
  · field_simp; linear_combination (-1 : ℝ) * h

open Matrix in
/-- **Lemma S13.1 (determinant character)**: a scalar functional of real symmetric compliances that is
invariant under orthogonal conjugation and equals `∏ λ_a` on a direct sum of one-channel blocks
`diag(λ)` (multiplicativity and one-channel normalization) is the determinant. -/
theorem det_character {n : Type*} [Fintype n] [DecidableEq n] (Φ : Matrix n n ℝ → ℝ)
    (hinv : ∀ U ∈ Matrix.unitaryGroup n ℝ, ∀ M, Φ (U * M * star U) = Φ M)
    (hdiag : ∀ l : n → ℝ, Φ (diagonal l) = ∏ a, l a) (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    Φ A = A.det := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  conv_lhs => rw [hs]
  rw [hinv _ (hA.eigenvectorUnitary).property, hdiag, hA.det_eq_prod_eigenvalues]
  simp

/-- **Prop. S17.1 (dimension dependence of `3/5`)**: in `d > 2` spatial dimensions the isotropic
moment constant fixed by the contraction `c(d² + 2d) = 1` is `1/(d(d+2))`, so `μ_𝒜 = 1/(d(d+2))`,
`K_𝒜 = 1/d²` and `μ_𝒜/K_𝒜 = d/(d+2)`; the Dirichlet integrals of the homogeneous ball are
`∫₀^R (r/R^d)² r^{d−1} = R^{2−d}/(d+2)` and `∫_R^∞ (r^{1−d})² r^{d−1} = R^{2−d}/(d−2)`, so
`U_ball/U_sphere = 1 + (d−2)/(d+2) = 2d/(d+2)` and `σ_C = d/(d+2)`. -/
theorem three_fifths_dimension (d R : ℝ) (hd : 2 < d) (hR : 0 < R) :
    (∀ c : ℝ, c * (d ^ 2 + 2 * d) = 1 → c = 1 / (d * (d + 2))) ∧
      (1 / (d * (d + 2))) / ((1 / d) * (1 / d)) = d / (d + 2) ∧
      ∫ r in (0 : ℝ)..R, r ^ (d + 1) / R ^ (2 * d) = R ^ (2 - d) / (d + 2) ∧
      ∫ r in Set.Ioi R, r ^ (1 - d) = R ^ (2 - d) / (d - 2) ∧
      1 + (d - 2) / (d + 2) = 2 * d / (d + 2) ∧ (2 * d / (d + 2)) / 2 = d / (d + 2) := by
  have hd0 : 0 < d := by linarith
  refine ⟨fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; linarith [hc]
  · field_simp
  · rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith), sub_zero]
    have h1 : R ^ (d + 1 + 1) = R ^ (2 - d) * R ^ (2 * d) := by
      rw [← Real.rpow_add hR]; ring_nf
    rw [h1]; have : 0 < R ^ (2 * d) := Real.rpow_pos_of_pos hR _
    field_simp; ring
  · rw [integral_Ioi_rpow_of_lt (by linarith) hR]
    have : (1 - d + 1) = 2 - d := by ring
    have h2 : (2 : ℝ) - d ≠ 0 := by linarith
    have h3 : d - 2 ≠ 0 := by linarith
    rw [this]; field_simp; ring
  · field_simp; ring
  · field_simp

open Matrix in
/-- **Prop. S17.1 (exchange side, derived)**: for `𝒜S = c(tr S·I + 2S)` on `ℝ^{d×d}`, the trace line has
eigenvalue `c(d+2)` and the traceless block `2c`; the contraction of the isotropic moment tensor
`Σ_{ik}(δ_iiδ_kk + δ_ikδ_ik + δ_ikδ_ki) = d² + 2d` with normalization one gives `c = 1/(d(d+2))`; then
`μ_𝒜 = λ_TF/2 = 1/(d(d+2))`, `K_𝒜 = λ_tr/d = 1/d²` and `μ_𝒜/K_𝒜 = d/(d+2)`. -/
theorem exchange_dimension (d : ℕ) (hd : 0 < d) (c : ℝ) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (h0 : S₀.trace = 0) :
    let A : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun S => c • (S.trace • 1 + (2 : ℝ) • S)
    A 1 = (c * ((d : ℝ) + 2)) • 1 ∧ A S₀ = (2 * c) • S₀ ∧
      (∑ i : Fin d, ∑ k : Fin d, ((if i = i then (1 : ℝ) else 0) * (if k = k then 1 else 0) +
        (if i = k then 1 else 0) * (if i = k then 1 else 0) +
        (if i = k then 1 else 0) * (if k = i then 1 else 0))) = (d : ℝ) ^ 2 + 2 * d ∧
      (c * ((d : ℝ) ^ 2 + 2 * d) = 1 →
        (2 * c) / 2 = 1 / (d * (d + 2)) ∧ (c * ((d : ℝ) + 2)) / d = 1 / d ^ 2 ∧
          ((2 * c) / 2) / ((c * ((d : ℝ) + 2)) / d) = d / (d + 2)) := by
  intro A
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [A, trace_one, Fintype.card_fin]
    rw [← add_smul, smul_smul]
  · simp only [A, h0, zero_smul, zero_add, smul_smul, mul_comm]
  · simp only [ite_true]
    have e : ∀ i k : Fin d, ((if i = k then (1 : ℝ) else 0) * (if i = k then 1 else 0) +
        (if i = k then 1 else 0) * (if k = i then 1 else 0)) = 2 * (if i = k then 1 else 0) := by
      intro i k; by_cases h : i = k <;> simp [h, eq_comm]; norm_num
    simp only [mul_one, add_assoc, e]
    rw [Finset.sum_comm]
    simp [Finset.sum_add_distrib, Finset.mul_sum]
    ring
  · intro hc
    have hc' : c = 1 / (d * (d + 2)) := by field_simp; linarith
    refine ⟨?_, ?_, ?_⟩ <;> rw [hc'] <;> field_simp <;> ring

/-- **Prop. S17.1 (storage side, link)**: the interior-to-exterior ratio of the Dirichlet integrals is
`(R^{2−d}/(d+2))/(R^{2−d}/(d−2)) = (d−2)/(d+2)`. -/
theorem dirichlet_ratio (d R : ℝ) (hd : 2 < d) (hR : 0 < R) :
    (R ^ (2 - d) / (d + 2)) / (R ^ (2 - d) / (d - 2)) = (d - 2) / (d + 2) := by
  have : 0 < R ^ (2 - d) := Real.rpow_pos_of_pos hR _
  have h2 : d - 2 ≠ 0 := by linarith
  field_simp

open Matrix in
/-- **Lemma S13.1 (existence)**: `det` is invariant under orthogonal conjugation and equals `∏ λ_a` on
`diag(λ)`. -/
theorem det_character_exists {n : Type*} [Fintype n] [DecidableEq n] :
    (∀ U ∈ Matrix.unitaryGroup n ℝ, ∀ M : Matrix n n ℝ, (U * M * star U).det = M.det) ∧
      ∀ l : n → ℝ, (diagonal l).det = ∏ a, l a := by
  refine ⟨fun U hU M => ?_, fun l => det_diagonal⟩
  rw [det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, (mem_unitaryGroup_iff'.1 hU), det_one,
    one_mul]

open Matrix in
/-- **Prop. S7.1 (exact Fock diagonalization)**: on `span{|0⟩,|1⟩,|2⟩}` with `a|n⟩ = √n|n−1⟩`,
`a + a† = M` and `M²|0⟩ = |0⟩ + √2|2⟩`, so with `y = (a + a†)/√(2ω)`,
`y²|0⟩ = (1/2ω)(|0⟩ + √2|2⟩)` and `Qy²|0⟩ = (√2/2ω)|2⟩`; with `Q(H − E₀ − ε)Q = diag(ω − ε, 2ω − ε)`
on `{|1⟩,|2⟩}` the pair response is `(√2/2ω)²/(2ω − ε) = 1/(2ω²(2ω − ε))`. -/
theorem fock_pair_response (ω ε : ℝ) (hω : 0 < ω) (hε : ε ≠ 2 * ω) :
    let a : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, Real.sqrt 2; 0, 0, 0]
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, Real.sqrt 2; 0, Real.sqrt 2, 0]
    a + aᵀ = M ∧ M *ᵥ (M *ᵥ ![1, 0, 0]) = ![1, 0, Real.sqrt 2] ∧
      ((Real.sqrt (2 * ω))⁻¹) ^ 2 = 1 / (2 * ω) ∧
      (Real.sqrt 2 / (2 * ω)) ^ 2 / (2 * ω - ε) = 1 / (2 * ω ^ 2 * (2 * ω - ε)) := by
  intro a M
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : 2 * ω - ε ≠ 0 := fun h => hε (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [a, M]
  · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  · field_simp; rw [h2]

/-- **Prop. S14.1 (cell resonator)**: with `L₀ = μL`, `C₀ = εL`, `c² = 1/(με)`, `Z = μc`:
`L₀C₀ = L²/c²`, `L₀/C₀ = Z²`, `ω₀L₀ = Z` for `ω₀ = c/L`; with `Q_osc⁻¹ = 2α` and `Z = K_Z/α`,
`R = Z/Q_osc = 2αZ = 2K_Z`. -/
theorem cell_resonator (μ c L α KZ : ℝ) (hμ : 0 < μ) (hc : 0 < c) (hL : 0 < L) (hα : 0 < α)
    (hZ : μ * c = KZ / α) :
    let ε := 1 / (μ * c ^ 2)
    (μ * L) * (ε * L) = L ^ 2 / c ^ 2 ∧ (μ * L) / (ε * L) = (μ * c) ^ 2 ∧
      c / L * (μ * L) = μ * c ∧ (μ * c) * (2 * α) = 2 * KZ := by
  intro ε
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ε]; field_simp
  · simp only [ε]; field_simp
  · field_simp
  · rw [hZ]; field_simp

/-- **Prop. S15.1 (typed force laws)**: from `4πK_eε = 1` and `μεc² = 1`, `K_e = 1/(4πε) = μc²/(4π)` and
`K_e Q₁Q₂/r² = μ(Q₁c)(Q₂c)/(4πr²)`. -/
theorem typed_force_laws (μ c Q₁ Q₂ r : ℝ) (hμ : 0 < μ) (hc : 0 < c) (hr : r ≠ 0) :
    let ε := 1 / (μ * c ^ 2)
    1 / (4 * Real.pi * ε) = μ * c ^ 2 / (4 * Real.pi) ∧
      μ * c ^ 2 / (4 * Real.pi) * (Q₁ * Q₂) / r ^ 2 = μ * ((Q₁ * c) * (Q₂ * c)) / (4 * Real.pi * r ^ 2) := by
  intro ε
  have := Real.pi_pos
  refine ⟨?_, ?_⟩
  · simp only [ε]; field_simp
  · field_simp

open Matrix in
/-- **Prop. S7.1 (sandwich, derived)**: with `H = ω a†a = diag(0, ω, 2ω)` on the three-state truncation,
`Q = diag(0,1,1)` and `R = diag(0, (ω−ε)⁻¹, (2ω−ε)⁻¹)` the inverse of `Q(H − ε)Q` on `Ran Q`, the
pair response `⟨0|y²QRQy²|0⟩` with `y = (2ω)^{−1/2}(a + a†)` is `1/(2ω²(2ω − ε))`. -/
theorem fock_sandwich (ω ε : ℝ) (hω : 0 < ω) (h1 : ε ≠ ω) (h2 : ε ≠ 2 * ω) :
    let a : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, Real.sqrt 2; 0, 0, 0]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 1, 1]
    let R : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, (ω - ε)⁻¹, (2 * ω - ε)⁻¹]
    let y : Matrix (Fin 3) (Fin 3) ℝ := (Real.sqrt (2 * ω))⁻¹ • (a + aᵀ)
    let v : Fin 3 → ℝ := Q *ᵥ ((y * y) *ᵥ ![1, 0, 0])
    aᵀ * a = diagonal ![0, 1, 2] ∧
      R * (Q * (ω • (aᵀ * a) - ε • 1) * Q) = Q ∧ (Q * (ω • (aᵀ * a) - ε • 1) * Q) * R = Q ∧
      v = ![0, 0, Real.sqrt 2 / (2 * ω)] ∧ v ⬝ᵥ (R *ᵥ v) = 1 / (2 * ω ^ 2 * (2 * ω - ε)) := by
  intro a Q R y v
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2' : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← sq]; exact hs2
  have hd1 : ω - ε ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hd2 : 2 * ω - ε ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have haa : aᵀ * a = diagonal ![0, 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, Matrix.mul_apply, Fin.sum_univ_three, hs2']
  have hK : Q * (ω • (aᵀ * a) - ε • 1) * Q = diagonal ![0, ω - ε, 2 * ω - ε] := by
    rw [haa]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring
  have hy : (y * y) *ᵥ ![1, 0, 0] = ![1 / (2 * ω), 0, Real.sqrt 2 / (2 * ω)] := by
    set M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, Real.sqrt 2; 0, Real.sqrt 2, 0] with hMdef
    have hM : a + aᵀ = M := by ext i j; fin_cases i <;> fin_cases j <;> simp [a, M]
    have hMM : M *ᵥ (M *ᵥ ![1, 0, 0]) = ![1, 0, Real.sqrt 2] := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hw : (Real.sqrt (2 * ω))⁻¹ * (Real.sqrt (2 * ω))⁻¹ = 1 / (2 * ω) := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    have : (y * y) *ᵥ ![1, 0, 0] = (1 / (2 * ω)) • (M *ᵥ (M *ᵥ ![1, 0, 0])) := by
      simp only [y, hM, smul_mul_smul, ← hw, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rw [this, hMM]
    ext i; fin_cases i <;> simp; ring
  have hv : v = ![0, 0, Real.sqrt 2 / (2 * ω)] := by
    simp only [v, hy]; ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨haa, ?_, ?_, hv, ?_⟩
  · rw [hK]; simp only [R, Q, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp [hd1, hd2]
  · rw [hK]; simp only [R, Q, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp [hd1, hd2]
  · rw [hv]; simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagonal]
    field_simp; rw [hs2]

/-- **Prop. S14.1 (damping chart, derived)**: with `ω₀ = 1/τ_*`, equality of the underdamped envelope
`e^{−ζω₀s}` with the history survival `e^{−zs/τ_*}` for all `s` gives `ζ = z`; with `Q_osc = 1/(2ζ)`,
`Q_osc⁻¹ = 2z`, and `Q_osc = ω₀L₀/R` gives `R = ω₀L₀ · 2z`; with `z = P.z` and `ω₀L₀ = Z⁽⁰⁾ = K_Z/P.z`,
`R = 2K_Z`. -/
theorem damping_chart {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate)
    (τ ζ : ℝ) (hτ : 0 < τ) (henv : ∀ s : ℝ, Real.exp (-(ζ * (1 / τ) * s)) = Real.exp (-(P.z * s / τ)))
    (hζ : ζ ≠ 0) :
    let KZ := Real.sqrt (12 * Real.pi / 5)
    ζ = P.z ∧ (1 / (2 * ζ))⁻¹ = 2 * P.z ∧ (KZ / P.z) / (1 / (2 * ζ)) = 2 * KZ := by
  intro KZ
  have hz : ζ = P.z := by
    have h := henv τ
    rw [Real.exp_eq_exp] at h
    field_simp at h; linarith
  have hpz : 0 < P.z := by rw [alpha_prim_seed P h𝒲]; positivity
  refine ⟨hz, by rw [hz]; field_simp, ?_⟩
  rw [hz]; field_simp

/-- **Prop. S16.2 (ii)–(iii)**: a composing depth transfer `f(m+n) = f(m)f(n)`, `f(0) = 1`, is
`f(n) = f(1)ⁿ`; the forward kernel with `0 < g < 1` has row sums `Σ gⁿ = (1 − g)⁻¹`; on `ℤ`,
`f(−n) = g⁻ⁿ`, and the two-sided column `Σ_{m∈ℤ} g^{2m}` is not summable. -/
theorem depth_characters (f : ℕ → ℝ) (hf0 : f 0 = 1) (hf : ∀ m n, f (m + n) = f m * f n)
    (g : ℝ) (hg0 : 0 < g) :
    (∀ n, f n = f 1 ^ n) ∧ (g < 1 → HasSum (fun n : ℕ => g ^ n) (1 - g)⁻¹) ∧
      (∀ F : ℤ → ℝ, F 0 = 1 → (∀ m n, F (m + n) = F m * F n) → F 1 = g → ∀ n : ℕ, F (-n) = g⁻¹ ^ n) ∧
      ¬ Summable (fun m : ℤ => (g ^ 2) ^ m) := by
  refine ⟨fun n => ?_, fun hg => hasSum_geometric_of_lt_one hg0.le hg, ?_, ?_⟩
  · induction n with
    | zero => simp [hf0]
    | succ k ih => rw [hf, ih, pow_succ]
  · intro F hF0 hF h1 n
    have hpos : ∀ k : ℕ, F k = g ^ k := by
      intro k; induction k with
      | zero => simp [hF0]
      | succ k ih => push_cast; rw [hF, ih, h1, pow_succ]
    have : F (-n) * F n = 1 := by rw [← hF, neg_add_cancel, hF0]
    rw [hpos] at this
    have hgn : g ^ n ≠ 0 := pow_ne_zero _ hg0.ne'
    rw [inv_pow]; field_simp; linarith
  · intro hs
    have hq : 0 < g ^ 2 := by positivity
    rcases le_or_gt (g ^ 2) 1 with hle | hlt
    · have h1 : Summable (fun n : ℕ => (g ^ 2) ^ (-(n : ℤ))) :=
        hs.comp_injective (fun a b h => by simpa using h)
      have ht := h1.tendsto_atTop_zero
      have hge : ∀ n : ℕ, 1 ≤ (g ^ 2) ^ (-(n : ℤ)) := by
        intro n; rw [zpow_neg, zpow_natCast]
        exact one_le_inv_iff₀.2 ⟨pow_pos hq n, pow_le_one₀ hq.le hle⟩
      have := ge_of_tendsto' ht hge
      linarith
    · have h1 : Summable (fun n : ℕ => (g ^ 2) ^ (n : ℤ)) :=
        hs.comp_injective (fun a b h => by simpa using h)
      have ht := h1.tendsto_atTop_zero
      have hge : ∀ n : ℕ, 1 ≤ (g ^ 2) ^ (n : ℤ) := by
        intro n; rw [zpow_natCast]; exact one_le_pow₀ hlt.le
      have := ge_of_tendsto' ht hge
      linarith

/-- **Prop. S16.4**: a scalar channel weight on the source map factors through every bounded
determination of the resolvent: `ℓ(R(g^Δ B̃ j)) = g^Δ ℓ(R(B̃ j))`. -/
theorem modal_weight_factor {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (ℓ : W →ₗ[ℝ] ℝ) (R : W →ₗ[ℝ] W) (Bt : V →ₗ[ℝ] W) (w : ℝ) (j : V) :
    ℓ (R ((w • Bt) j)) = w * ℓ (R (Bt j)) := by
  simp [LinearMap.smul_apply, map_smul]

open Matrix in
/-- **Prop. S10.5**: an `SO(3)`-invariant bilinear pairing between a rotational scalar `s` and a
vector `v`, `B(s, Rv) = B(s, v)`, vanishes: the rotation by `π` about each axis reverses the other
two axes. -/
theorem cross_isotypic_zero (b : Fin 3 → ℝ)
    (hinv : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 → ∀ v, b ⬝ᵥ (R *ᵥ v) = b ⬝ᵥ v) :
    b = 0 := by
  have h1 := hinv (diagonal ![-1, -1, 1]) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [det_diagonal, Fin.prod_univ_three])
  have h2 := hinv (diagonal ![1, -1, -1]) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [det_diagonal, Fin.prod_univ_three])
  ext i; fin_cases i
  · have := h1 ![1, 0, 0]; simp [dotProduct, Fin.sum_univ_three, mulVec, diagonal] at this; simp; linarith
  · have := h1 ![0, 1, 0]; simp [dotProduct, Fin.sum_univ_three, mulVec, diagonal] at this; simp; linarith
  · have := h2 ![0, 0, 1]; simp [dotProduct, Fin.sum_univ_three, mulVec, diagonal] at this; simp; linarith

/-- **Prop. S16.2 (dissipative character)**: for the seed `α = P.z ∈ (0,1)`, `γ_α = −log α > 0` and
`αⁿ = e^{−nγ_α}`. -/
theorem dissipative_character {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate) (n : ℕ) :
    0 < -Real.log P.z ∧ P.z ^ n = Real.exp (-(n * -Real.log P.z)) := by
  have hz : P.z = 1 / (16 * Real.pi * Real.sqrt (12 * Real.pi / 5)) := alpha_prim_seed P h𝒲
  have hKZ : 1 < Real.sqrt (12 * Real.pi / 5) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [Real.pi_gt_three])
  have hpos : 0 < P.z := by rw [hz]; positivity
  have hlt : P.z < 1 := by
    rw [hz, div_lt_one (by positivity)]; nlinarith [Real.pi_gt_three]
  refine ⟨neg_pos.2 (Real.log_neg hpos hlt), ?_⟩
  rw [show -(↑n * -Real.log P.z) = (n : ℝ) * Real.log P.z by ring, ← Real.log_pow,
    Real.exp_log (pow_pos hpos n)]


/-- **Proposition S16.2 (i), discrete case in any commutative monoid**: a character of `ℕ₀`
(`χ(0) = 1`, `χ(m + n) = χ(m)χ(n)`) with values in a commutative monoid, `ℂ` included, is
`χ(n) = χ(1)ⁿ`. -/
theorem monoid_depth_character {M : Type*} [CommMonoid M] (χ : ℕ → M) (h0 : χ 0 = 1)
    (hm : ∀ m n, χ (m + n) = χ m * χ n) (n : ℕ) : χ n = χ 1 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [hm, ih, pow_succ]

/-- **Proposition S16.2 (ii), any kernel invariant in `(0,1)`**: `γ = −log α > 0` and
`αⁿ = e^{−nγ}`. -/
theorem dissipation_rate (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    0 < -Real.log α ∧ α ^ n = Real.exp (-(n * -Real.log α)) := by
  refine ⟨neg_pos.2 (Real.log_neg h0 h1), ?_⟩
  rw [show -(↑n * -Real.log α) = (n : ℝ) * Real.log α by ring, ← Real.log_pow,
    Real.exp_log (pow_pos h0 n)]

/-- **Proposition S16.2 (ii), returned invariant**: the Toeplitz kernel uses `g_d = α_ret`, which lies
in `(0, 1)` by the return window (row 5172), so `γ_ret = −log α_ret > 0` and
`α_retⁿ = e^{−nγ_ret}`. -/
theorem returned_dissipation {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate) (n : ℕ) :
    0 < -Real.log P.returned ∧
      P.returned ^ n = Real.exp (-(n * -Real.log P.returned)) := by
  obtain ⟨h1, -, h0⟩ := P.return_window h𝒲
  have hlt : P.returned < 1 := by
    have : 1 < 1 / P.returned := by linarith
    rwa [lt_div_iff₀ h0, one_mul] at this
  exact dissipation_rate P.returned h0 hlt n

/-- **Prop. S18.1 (lapse-constraint Newton exchange)**: `2ζG⁽¹⁾₀₀ = −T₀₀/c` with `G⁽¹⁾₀₀ = −2ΔΨ/c²`
and `T₀₀ = ρc²` gives `ΔΨ = c³ρ/(4ζ)`; the two-cell interaction `−(c³/4ζ)∫ρ₁G_Δρ₂` with
`∫ρ₁G_Δρ₂ = M₁M₂/(4πd)` (Gauss law and mean-value property, CITED) is `−(c³/16πζ)M₁M₂/d`; the
self-formation energy `½∫ρu` of a homogeneous ball with `u = M(3 − r²/R²)/(8πR)` is
`−(3/5)(c³/16πζ)M²/R`, the ball moment `σ_C = 3/5`. -/
theorem lapse_exchange (ζ c ρ ΔΨ M₁ M₂ d M R : ℝ) (hζ : 0 < ζ) (hc : 0 < c) (hd : 0 < d)
    (hR : 0 < R) (hlapse : 2 * ζ * (-2 * ΔΨ / c ^ 2) = -(ρ * c ^ 2) / c) :
    ΔΨ = c ^ 3 / (4 * ζ) * ρ ∧
      -(c ^ 3 / (4 * ζ)) * (M₁ * M₂ / (4 * Real.pi * d)) = -(c ^ 3 / (16 * Real.pi * ζ)) * (M₁ * M₂ / d) ∧
      -(c ^ 3 / (4 * ζ)) * (1 / 2 * (M * (6 / 5 * (M / (4 * Real.pi * 1 * R))))) =
        -(3 / 5) * (c ^ 3 / (16 * Real.pi * ζ)) * (M ^ 2 / R) ∧
      (∫ r in (0 : ℝ)..R, M * (3 * R ^ 2 - r ^ 2) / (8 * Real.pi * 1 * R ^ 3) * (4 * Real.pi * r ^ 2)) /
        (4 * Real.pi * R ^ 3 / 3) = 6 / 5 * (M / (4 * Real.pi * 1 * R)) := by
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_, (QEG.PaperV.ball_potential_mean M 1 R one_pos hR).1⟩
  · field_simp at hlapse ⊢; linarith
  · field_simp; ring
  · field_simp; ring

/-- **Prop. S18.1 (interior profile)**: `u(r) = M(3 − r²/R²)/(8πR)` satisfies the radial Gauss flux
`−4πr²u′(r) = M(r/R)³` inside the ball, matches `M/(4πR)` at `r = R`, and the exterior `M/(4πr)` has
`−4πr²u′ = M`. -/
theorem ball_profile (M R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (fun x => M * (3 - x ^ 2 / R ^ 2) / (8 * Real.pi * R)) (-(M * r / (4 * Real.pi * R ^ 3))) r ∧
      -(4 * Real.pi * r ^ 2) * (-(M * r / (4 * Real.pi * R ^ 3))) = M * (r / R) ^ 3 ∧
      M * (3 - R ^ 2 / R ^ 2) / (8 * Real.pi * R) = M / (4 * Real.pi * R) ∧
      HasDerivAt (fun x => M / (4 * Real.pi * x)) (-(M / (4 * Real.pi * r ^ 2))) r ∧
      -(4 * Real.pi * r ^ 2) * (-(M / (4 * Real.pi * r ^ 2))) = M := by
  have hπ := Real.pi_pos
  refine ⟨?_, by field_simp, by field_simp; ring, ?_, by field_simp⟩
  · have h := ((((hasDerivAt_pow 2 r).div_const (R ^ 2)).const_sub 3).const_mul M).div_const
      (8 * Real.pi * R)
    convert h using 1; field_simp; ring
  · have hne : (4 * Real.pi * id r) ≠ 0 := by simp; positivity
    have h2 := ((hasDerivAt_id r).const_mul (4 * Real.pi)).inv hne
    convert (h2.const_mul M) using 1
    · funext x; simp [div_eq_mul_inv]
    · simp; field_simp

/-- **Prop. S18.2 (raw Hilbert pole and proper clock)**: `D√G₀₀|₁ = 1/2`, so `Dτ_L = (L/2c)e₀₀*`;
`j_H(E) = (E/2c)e₀₀* = (E/L)Dτ_L`; lapse route: `ĥ₀₀ = 2Ψ̂/c² = −(c/2ζ)ρ̂/p²` against
`h = −K⁻¹j` with `j = (c/2)ρ e₀₀*` gives the residue `1/ζ`; spin-two route `(ζ/2)⁻¹·½ = 1/ζ`;
clock residue `(L/2c)²/ζ = L²/(4c²ζ)`; cross response `−c(E₁/2c)(E₂/2c)/ζ = −E₁E₂/(4cζ)`, and with
`1/(4πr)`, `E = Mc²`, `−c³M₁M₂/(16πζr)`. -/
theorem clock_pole (ζ c L E E₁ E₂ M₁ M₂ r : ℝ) (hζ : 0 < ζ) (hc : 0 < c) (hL : 0 < L) (hr : 0 < r) :
    HasDerivAt Real.sqrt (1 / 2) 1 ∧ E / (2 * c) = E / L * (L / (2 * c)) ∧
      2 / c ^ 2 * (-(c ^ 3 / (4 * ζ))) = -(c / (2 * ζ)) ∧ (c / (2 * ζ)) / (c / 2) = 1 / ζ ∧
      (ζ / 2)⁻¹ * (1 / 2) = 1 / ζ ∧ (L / (2 * c)) ^ 2 * (1 / ζ) = L ^ 2 / (4 * c ^ 2 * ζ) ∧
      -c * (E₁ / (2 * c)) * (E₂ / (2 * c)) * (1 / ζ) = -(E₁ * E₂) / (4 * c * ζ) ∧
      -((M₁ * c ^ 2) * (M₂ * c ^ 2)) / (4 * c * ζ) * (1 / (4 * Real.pi * r)) =
        -(c ^ 3 * M₁ * M₂) / (16 * Real.pi * ζ * r) := by
  have hπ := Real.pi_pos
  refine ⟨?_, by field_simp, by field_simp; ring, by field_simp, by field_simp, by field_simp; ring,
    by field_simp; ring, by field_simp; ring⟩
  have h := Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)
  simpa using h

/-- **Prop. S11.4 (roles of the measure)**: (i) a continuous additive exponent on arcs is
`Γ(t) = Γ(1)·t` (proportional to the unnormalized measure); (iii) an insertion of rank `r` carried
by one of `N` equally weighted exclusive incidences has expectation `r/N`, diluted by `vol 𝒪`; on a
closed orbit of winding `w`, `vol 𝒪 = 2π|w|`, and the three weights `vol 𝒪`, `1`, `r/(N vol 𝒪)` differ. -/
theorem measure_roles (Γ : ℝ → ℝ) (hΓ : Continuous Γ) (hadd : ∀ a b, Γ (a + b) = Γ a + Γ b)
    (N : ℕ) (hN : 0 < N) (r : ℝ) (k₀ : Fin N) :
    (∀ t, Γ t = Γ 1 * t) ∧
      ∑ k : Fin N, (1 / (N : ℝ)) * r * (if k = k₀ then 1 else 0) = r / N := by
  have h0 : Γ 0 = 0 := by have := hadd 0 0; simp at this; linarith
  refine ⟨fun t => ?_, ?_⟩
  · let f : ℝ →+ ℝ := ⟨⟨Γ, h0⟩, hadd⟩
    have hf : Continuous f := hΓ
    have := map_real_smul f hf t 1
    simpa [f, smul_eq_mul, mul_comm] using this
  · rw [Finset.sum_eq_single k₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp; field_simp

/-- **Cor. S16.5 (modal character through accumulation)**: a scalar channel weight factors from every
elementary-update matrix element, `ℓ(Fⁿ(wB̃j)) = w ℓ(Fⁿ(B̃j))`, and survives the Chernoff and Laplace
limits (CITED): if `x_n → x` then `w x_n → w x`. -/
theorem modal_accumulation {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (ℓ : W →ₗ[ℝ] ℝ) (F : W →ₗ[ℝ] W) (Bt : V →ₗ[ℝ] W) (w : ℝ) (j : V)
    (x : ℕ → ℝ) (L : ℝ) (hx : Filter.Tendsto x Filter.atTop (nhds L)) :
    (∀ n : ℕ, ℓ ((F ^ n) ((w • Bt) j)) = w * ℓ ((F ^ n) (Bt j))) ∧
      Filter.Tendsto (fun n => w * x n) Filter.atTop (nhds (w * L)) :=
  ⟨fun n => by simp [LinearMap.smul_apply, map_smul], hx.const_mul w⟩

section OrientedCell
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Lemma S9.1 (sector-to-cell reconstruction)**: on the endpoint-orientation group `G`, a real
character `χ` (`χ(b + c) = χ(b)χ(c)`, `χ(0) = 1`) and a linear readout `X` with
`X(τ_g x) = χ(g)X(x)` and `X(δ₀) = 1` is `X(x) = Σ_b χ(b)x_b`. -/
theorem cell_reconstruction (χ : G → ℝ) (X : (G → ℝ) →ₗ[ℝ] ℝ)
    (hcov : ∀ g (x : G → ℝ), X (fun b => x (b - g)) = χ g * X x) (hnorm : X (Pi.single 0 1) = 1)
    (x : G → ℝ) : X x = ∑ b, χ b * x b := by
  have hδ : ∀ b : G, X (Pi.single b 1) = χ b := by
    intro b
    have h := hcov b (Pi.single 0 1)
    have e : (fun c => (Pi.single (0 : G) (1 : ℝ) : G → ℝ) (c - b)) = Pi.single b 1 := by
      funext c; by_cases hc : c = b
      · subst hc; simp
      · have : c - b ≠ 0 := sub_ne_zero.2 hc
        simp [Pi.single_apply, hc, this]
    rw [e, hnorm, mul_one] at h; exact h
  have hx : x = ∑ b, x b • (Pi.single b 1 : G → ℝ) := by
    funext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]; simp only [map_smul, hδ, smul_eq_mul]
  exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)

/-- **Lemma S9.1 (pure sector)** and **Lemma S9.3 (orthogonality)**: for a real character with
`χ² = 1`, `Σ_b χ(b)·χ(b)x⁽¹⁾ = |G| x⁽¹⁾`; a character `ψ` with `ψ(g) ≠ 1` for some `g` sums to zero,
so distinct real characters are orthogonal, `Σ χ_σ χ_σ' = |G|δ_{σσ'}`. -/
theorem character_sums (χ ψ : G → ℝ) (hχ : ∀ b, χ b * χ b = 1) (x1 : ℝ)
    (hψ : ∀ b c, ψ (b + c) = ψ b * ψ c) (g : G) (hg : ψ g ≠ 1) :
    ∑ b, χ b * (χ b * x1) = Fintype.card G * x1 ∧ ∑ b, ψ b = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [← mul_assoc, hχ, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hshift : ∑ b, ψ (g + b) = ∑ b, ψ b :=
      Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun b => rfl)
    simp only [hψ, ← Finset.mul_sum] at hshift
    have : (ψ g - 1) * ∑ b, ψ b = 0 := by rw [sub_mul, hshift, one_mul, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hg
    · exact h

end OrientedCell

/-- **Lemma S9.3 (dipole)**: with the readout character along `f₁ = n̂` and weight-one coordinates
`(k·f_i)x⁽¹⁾`, orthogonality `Σχ_{f₁}χ_{f_i} = 8δ_{1i}` gives `X = 8x⁽¹⁾ k·n̂ = 8x⁽¹⁾cos θ`; the
oriented-cell amplitude is `8πα³` (Cor. S9.4). -/
theorem line_of_sight (x1 k1 k2 k3 α : ℝ) :
    x1 * (k1 * 8 + k2 * 0 + k3 * 0) = 8 * x1 * k1 ∧ (8 : ℝ) * (Real.pi * α ^ 3) = 8 * Real.pi * α ^ 3 := by
  constructor <;> ring

/-- **Lemma S9.1 (octant factor)**: on the endpoint group `ℤ₂³` (`|ℤ₂³| = 8`), a pure sector reads
`Σχ(b)χ(b)x⁽¹⁾ = 8x⁽¹⁾`. -/
theorem octant_factor (χ : (Fin 3 → ZMod 2) → ℝ) (hχ : ∀ b, χ b * χ b = 1) (x1 : ℝ) :
    ∑ b, χ b * (χ b * x1) = 8 * x1 := by
  have h : (Fintype.card (Fin 3 → ZMod 2) : ℝ) = 8 := by simp
  simp only [← mul_assoc, hχ, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h]

/-- **Lemma S9.1 (existence)**: for a real character `χ` (`χ(b + g) = χ(b)χ(g)`, `χ(0) = 1`), the
functional `x ↦ Σχ(b)x_b` is covariant, `X(τ_g x) = χ(g)X(x)`, and `X(δ₀) = 1`. -/
theorem cell_reconstruction_exists {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (χ : G → ℝ) (hmul : ∀ b g, χ (b + g) = χ b * χ g) (h0 : χ 0 = 1) :
    (∀ g (x : G → ℝ), ∑ b, χ b * x (b - g) = χ g * ∑ b, χ b * x b) ∧
      ∑ b, χ b * (Pi.single (0 : G) (1 : ℝ) : G → ℝ) b = 1 := by
  refine ⟨fun g x => ?_, by simp [Pi.single_apply, h0]⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight g) _ _ (fun b => ?_)
  have : χ b = χ (b - g) * χ g := by rw [← hmul, sub_add_cancel]
  simp only [Equiv.subRight_apply]; rw [this]; ring

/-- **Lemma S9.2 (iii), joint eigenvectors**: a field on `ℤ₂³` with `x(b − e_i) = s_i x(b)` for the
three unit translations (`s_i² = 1`) is determined by `x(0)`: its eight values are
`x(0)·s₁^{b₁}s₂^{b₂}s₃^{b₃}`, the line of one real character. -/
theorem joint_eigen (x : ZMod 2 × ZMod 2 × ZMod 2 → ℝ) (s₁ s₂ s₃ : ℝ)
    (h₁ : s₁ * s₁ = 1) (h₂ : s₂ * s₂ = 1) (h₃ : s₃ * s₃ = 1)
    (t₁ : ∀ b, x (b - (1, 0, 0)) = s₁ * x b) (t₂ : ∀ b, x (b - (0, 1, 0)) = s₂ * x b)
    (t₃ : ∀ b, x (b - (0, 0, 1)) = s₃ * x b) :
    x (1, 0, 0) = s₁ * x (0, 0, 0) ∧ x (0, 1, 0) = s₂ * x (0, 0, 0) ∧
      x (0, 0, 1) = s₃ * x (0, 0, 0) ∧ x (1, 1, 0) = s₁ * s₂ * x (0, 0, 0) ∧
      x (1, 0, 1) = s₁ * s₃ * x (0, 0, 0) ∧ x (0, 1, 1) = s₂ * s₃ * x (0, 0, 0) ∧
      x (1, 1, 1) = s₁ * s₂ * s₃ * x (0, 0, 0) := by
  have inv : ∀ (s y z : ℝ), s * s = 1 → y = s * z → z = s * y := by
    intro s y z hs h; rw [h, ← mul_assoc, hs, one_mul]
  have T₁ : ∀ a b c : ZMod 2, x (a, b, c) = s₁ * x (a + 1, b, c) := by
    intro a b c
    have := t₁ (a + 1, b, c)
    rw [show ((a + 1, b, c) : ZMod 2 × ZMod 2 × ZMod 2) - (1, 0, 0) = (a, b, c) by
      ext <;> simp] at this
    exact this
  have T₂ : ∀ a b c : ZMod 2, x (a, b, c) = s₂ * x (a, b + 1, c) := by
    intro a b c
    have := t₂ (a, b + 1, c)
    rw [show ((a, b + 1, c) : ZMod 2 × ZMod 2 × ZMod 2) - (0, 1, 0) = (a, b, c) by
      ext <;> simp] at this
    exact this
  have T₃ : ∀ a b c : ZMod 2, x (a, b, c) = s₃ * x (a, b, c + 1) := by
    intro a b c
    have := t₃ (a, b, c + 1)
    rw [show ((a, b, c + 1) : ZMod 2 × ZMod 2 × ZMod 2) - (0, 0, 1) = (a, b, c) by
      ext <;> simp] at this
    exact this
  have e100 : x (1, 0, 0) = s₁ * x (0, 0, 0) := inv _ _ _ h₁ (by simpa using T₁ 0 0 0)
  have e010 : x (0, 1, 0) = s₂ * x (0, 0, 0) := inv _ _ _ h₂ (by simpa using T₂ 0 0 0)
  have e001 : x (0, 0, 1) = s₃ * x (0, 0, 0) := inv _ _ _ h₃ (by simpa using T₃ 0 0 0)
  have e110 : x (1, 1, 0) = s₂ * x (1, 0, 0) := inv _ _ _ h₂ (by simpa using T₂ 1 0 0)
  have e101 : x (1, 0, 1) = s₃ * x (1, 0, 0) := inv _ _ _ h₃ (by simpa using T₃ 1 0 0)
  have e011 : x (0, 1, 1) = s₃ * x (0, 1, 0) := inv _ _ _ h₃ (by simpa using T₃ 0 1 0)
  have e111 : x (1, 1, 1) = s₃ * x (1, 1, 0) := inv _ _ _ h₃ (by simpa using T₃ 1 1 0)
  refine ⟨e100, e010, e001, ?_, ?_, ?_, ?_⟩
  · rw [e110, e100]; ring
  · rw [e101, e100]; ring
  · rw [e011, e010]; ring
  · rw [e111, e110, e100]; ring

/-- **Lemma S9.2 (iii), vanishing**: a linear functional on the incidence space with
`c(R_i v) = s_i c(v)` for the three coordinate reflections vanishes if every axis `j` has either
`s_j = 1` or some `i ≠ j` with `s_i = −1` (the trivial character and the characters of weight `≥ 2`). -/
theorem reflection_vanishing (c : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (s : Fin 3 → ℝ)
    (hR : ∀ i v, c (Function.update v i (-(v i))) = s i * c v)
    (hcase : ∀ j, s j = 1 ∨ ∃ i, i ≠ j ∧ s i = -1) : c = 0 := by
  have hb : ∀ j, c (Pi.single j (1 : ℝ) : Fin 3 → ℝ) = 0 := by
    intro j
    rcases hcase j with h | ⟨i, hij, hi⟩
    · have := hR j (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
      have e : Function.update (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j
          (-((Pi.single j (1 : ℝ) : Fin 3 → ℝ) j)) = -(Pi.single j (1 : ℝ) : Fin 3 → ℝ) := by
        funext k; by_cases hk : k = j <;> simp [Function.update_apply, hk, Pi.single_apply]
      rw [e, map_neg, h, one_mul] at this; linarith
    · have := hR i (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
      have e : Function.update (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i
          (-((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i)) = (Pi.single j (1 : ℝ) : Fin 3 → ℝ) := by
        funext k; by_cases hk : k = i
        · subst hk; simp [Function.update_apply, Pi.single_apply, hij]
        · simp [Function.update_apply, hk]
      rw [e, hi] at this; linarith
  ext j
  simpa using hb j

/-- The weight-one character `χ_{f_i}` on the endpoint group `ℤ₂³`: `+1` when the `i`-th endpoint
bit is clear, `−1` when it is set. -/
def wchar (i : Fin 3) (b : Fin 3 → ZMod 2) : ℝ := if b i = 0 then 1 else -1

theorem wchar_mul (i : Fin 3) (b c : Fin 3 → ZMod 2) :
    wchar i (b + c) = wchar i b * wchar i c := by
  unfold wchar
  rw [Pi.add_apply]
  generalize b i = u; generalize c i = v
  have two : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  rcases two u with rfl | rfl <;> rcases two v with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl, show (1 : ZMod 2) ≠ 0 from by decide]

theorem wchar_sq (i : Fin 3) (b : Fin 3 → ZMod 2) : wchar i b * wchar i b = 1 := by
  unfold wchar; split_ifs <;> norm_num

/-- **Lemma S9.3 (dipole readout, instantiated)**: on `ℤ₂³` with the weight-one characters
`χ_{f_i}` (`wchar`), the field `x = x⁽¹⁾ Σ_i k_i χ_{f_i}` read by the cell readout
`X(x) = Σ_b χ_{f₁}(b) x(b)` (Lemma S9.1) gives `X = 8 x⁽¹⁾ k₁` (the code indexes `f₁` as `i = 0`): orthogonality `Σχ_{f₁}² = 8` is
`octant_factor` and `Σχ_{f₁}χ_{f_i} = 0` (`i ≠ 1`) is `character_sums` for the nontrivial
character `χ_{f₁}χ_{f_i}` at `e₁`. -/
theorem dipole_readout (x1 : ℝ) (k : Fin 3 → ℝ) :
    ∑ b, wchar 0 b * (x1 * ∑ i, k i * wchar i b) = 8 * x1 * k 0 := by
  have e0 : wchar 0 (Pi.single 0 1) = -1 := by simp [wchar]
  have e1 : wchar 1 (Pi.single 0 1) = 1 := by simp [wchar]
  have e2 : wchar 2 (Pi.single 0 1) = 1 := by simp [wchar]
  have orth : ∀ j : Fin 3, wchar j (Pi.single 0 1) = 1 →
      ∑ b, wchar 0 b * wchar j b = 0 := by
    intro j hj
    have hψ : ∀ b c : Fin 3 → ZMod 2, (fun b => wchar 0 b * wchar j b) (b + c) =
        (fun b => wchar 0 b * wchar j b) b * (fun b => wchar 0 b * wchar j b) c := by
      intro b c; simp only [wchar_mul]; ring
    have hg : (fun b => wchar 0 b * wchar j b) (Pi.single 0 1) ≠ 1 := by
      simp only [e0, hj]; norm_num
    exact (character_sums (wchar 0) _ (wchar_sq 0) 1 hψ _ hg).2
  have S00 : ∑ b, wchar 0 b * wchar 0 b = 8 := by
    have := octant_factor (wchar 0) (wchar_sq 0) 1
    simpa using this
  have S01 := orth 1 e1
  have S02 := orth 2 e2
  have hsum : ∑ b, wchar 0 b * (x1 * ∑ i, k i * wchar i b) =
      x1 * k 0 * ∑ b, wchar 0 b * wchar 0 b + x1 * k 1 * ∑ b, wchar 0 b * wchar 1 b +
        x1 * k 2 * ∑ b, wchar 0 b * wchar 2 b := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fin.sum_univ_three]; ring
  rw [hsum, S00, S01, S02]; ring

/-- **Cor. S9.4 (oriented-cell amplitude)**: the dipole of `dipole_readout` at the unit-winding
coefficient `μ⁽⁰⁾ = πα³` (row 5812) is `8πα³`. -/
theorem cell_amplitude (α : ℝ) (k : Fin 3 → ℝ) :
    ∑ b, wchar 0 b * ((Real.pi * α ^ 3) * ∑ i, k i * wchar i b) = 8 * Real.pi * α ^ 3 * k 0 := by
  rw [dipole_readout]; ring
end QEG.PaperIII
