module

public import QEG.PaperI.NewtonHooke
public import QEG.Commutant
public import QEG.Return

/-!
# Paper I, §4: joint selection of signature, history direction and dimension

Theorem «Joint selection of signature, history direction and dimension by the reflexive return».

* `skew_of_invariant`: differentiating `R(s)ᵀ g₀ R(s) = g₀` gives `A*g₀ + g₀ A = 0`;
* `square_of_history`: the one-pole equation along the returned orbits gives `A² = −ω²`;
* `character_trivial_on_connected`, `Cited.SOConnected`: the sign character of the naturality is
  trivial on `SO(d−1)`;
* `tt_block_zero` (`d − 1 ≤ 1`), `tt_no_return` (`d − 1 ≥ 3`, real commutant),
  `tt_return_dimension` (`d − 1 = 2`, `D = 4`);
* `tt_plane_phase`: on the surviving TT plane, `I₊ = A/ω`, `I₊² = −1`, the phase
  `cos(ωs) + sin(ωs) I₊` is a one-parameter group with generator `ω I₊` solving the pole
  equation; the converse: `tt_plane_converse`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix Filter Topology

/-! ## Skewness and the square of the generator -/

/-- **Skewness of the generator.** If `R(0) = 1`, the entries of `R` have derivative `A` at `0`,
and `R(s)ᵀ g₀ R(s) = g₀` for all `s`, then `Aᵀ g₀ + g₀ A = 0`. -/
theorem skew_of_invariant {n : ℕ} (R : ℝ → Matrix (Fin n) (Fin n) ℝ) (A g₀ : Matrix (Fin n) (Fin n) ℝ)
    (hR0 : R 0 = 1) (hR : ∀ i j, HasDerivAt (fun s => R s i j) (A i j) 0)
    (hinv : ∀ s, (R s)ᵀ * g₀ * R s = g₀) : Aᵀ * g₀ + g₀ * A = 0 := by
  ext i j
  have hent : ∀ s, ((R s)ᵀ * g₀ * R s) i j = ∑ k, ∑ l, R s k i * g₀ k l * R s l j := fun s => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hd : HasDerivAt (fun s => ∑ k, ∑ l, R s k i * g₀ k l * R s l j)
      (∑ k, ∑ l, (A k i * g₀ k l * R 0 l j + R 0 k i * g₀ k l * A l j)) 0 :=
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => by
      have := ((hR k i).mul_const (g₀ k l)).mul (hR l j)
      convert this using 1
  have hconst : HasDerivAt (fun s => ∑ k, ∑ l, R s k i * g₀ k l * R s l j) 0 0 := by
    have : (fun s => ∑ k, ∑ l, R s k i * g₀ k l * R s l j) = fun _ => g₀ i j := by
      funext s; rw [← hent, hinv]
    rw [this]; exact hasDerivAt_const _ _
  have h := hd.unique hconst
  rw [hR0] at h
  have e1 : ∑ k, ∑ l, A k i * g₀ k l * (1 : Matrix (Fin n) (Fin n) ℝ) l j = ∑ k, A k i * g₀ k j := by
    simp [Matrix.one_apply]
  have e2 : ∑ k, ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) k i * g₀ k l * A l j = ∑ l, g₀ i l * A l j := by
    rw [Finset.sum_comm]; simp [Matrix.one_apply]
  simp only [Finset.sum_add_distrib] at h
  rw [e1, e2] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  linarith

/-- **The square of the generator.** If the orbits `R(s) w` of the group with generator `A`
(`d/ds R(s)w = R(s)(Aw)`, `R 0 = 1`) satisfy the one-pole equation `ü = −ω² u`, then
`A(Aw) = −ω² w`. -/
theorem square_of_history {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : ℝ → V →L[ℝ] V) (A : V →L[ℝ] V) (ω2 : ℝ) (hR0 : R 0 = ContinuousLinearMap.id ℝ V)
    (hgen : ∀ s w, HasDerivAt (fun s => R s w) (R s (A w)) s)
    (hhist : ∀ w, ∃ v : ℝ → V, ∀ s, HasDerivAt (fun s => R s w) (v s) s ∧
      HasDerivAt v (-(ω2 • R s w)) s) (w : V) : A (A w) = -(ω2 • w) := by
  obtain ⟨v, hv⟩ := hhist w
  have hveq : v = fun s => R s (A w) := funext fun s => (hv s).1.unique (hgen s w)
  have h1 := (hv 0).2
  rw [hveq] at h1
  have h2 := h1.unique (hgen 0 (A w))
  simpa [hR0] using h2.symm

/-! ## The sign character on the connected stabilizer -/

/-- **A continuous `±1`-valued function on a connected set is constant.** -/
theorem character_trivial_on_connected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (χ : X → ℝ) (hχ : ContinuousOn χ S) (hval : ∀ x ∈ S, χ x = 1 ∨ χ x = -1)
    {x₀ : X} (hx₀ : x₀ ∈ S) (h1 : χ x₀ = 1) : ∀ x ∈ S, χ x = 1 := by
  intro x hx
  rcases hval x hx with h | h
  · exact h
  · exfalso
    have hI := (hS.image χ hχ).Icc_subset (Set.mem_image_of_mem χ hx) (Set.mem_image_of_mem χ hx₀)
    rw [h, h1] at hI
    obtain ⟨y, hy, hy0⟩ := hI (show (0 : ℝ) ∈ Set.Icc (-1) 1 from ⟨by norm_num, by norm_num⟩)
    rcases hval y hy with h' | h' <;> rw [h'] at hy0 <;> norm_num at hy0

/-- **The rotation groups are connected** (cited). -/
def Cited.SOConnected : Prop :=
  ∀ n : ℕ, IsConnected (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))

/-- **Naturality with a continuous sign character gives commutation with `SO(d−1)`.** -/
theorem commutes_with_rotations (hSO : Cited.SOConnected) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (χ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hχc : ContinuousOn χ (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (hχv : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, χ R = 1 ∨ χ R = -1) (hχ1 : χ 1 = 1)
    (hnat : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ h : Matrix (Fin n) (Fin n) ℝ,
      hᵀ = h → h.trace = 0 → T (R * h * Rᵀ) = χ R • (R * T h * Rᵀ)) :
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ h : Matrix (Fin n) (Fin n) ℝ,
      hᵀ = h → h.trace = 0 → T (R * h * Rᵀ) = R * T h * Rᵀ := by
  intro R hR h hs ht
  have h1mem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    Submonoid.one_mem _
  have := character_trivial_on_connected (hSO n).isPreconnected χ hχc hχv h1mem hχ1 R hR
  rw [hnat R hR h hs ht, this, one_smul]

/-! ## The dimension -/

/-- **`d − 1 ≤ 1`: the TT block vanishes.** -/
theorem tt_block_zero {n : ℕ} (hn : n ≤ 1) (h : Matrix (Fin n) (Fin n) ℝ) (hs : hᵀ = h)
    (ht : h.trace = 0) : h = 0 := by
  interval_cases n
  · ext i; exact Fin.elim0 i
  · ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simpa [Matrix.trace, Fin.sum_univ_one] using ht

/-- **`d − 1 ≥ 3`: no return on the TT block.** The return commutes with `SO(d−1)` and preserves
the TT block, so it is a real multiple of the identity (real commutant); its square would be
`c² ≥ 0`, not `−ω² < 0`. -/
theorem tt_no_return {n : ℕ} (hn : 3 ≤ n)
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hpres : ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
      (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ h : Matrix (Fin n) (Fin n) ℝ,
      hᵀ = h → h.trace = 0 → T (R * h * Rᵀ) = R * T h * Rᵀ)
    (ω : ℝ) (hω : ω ≠ 0)
    (hsq : ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 → T (T h) = -(ω ^ 2) • h) :
    False := by
  obtain ⟨c, hc⟩ := QEG.Commutant.commutant (by simpa using hn) hpres hcomm
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  set h0 := QEG.Commutant.S i0 i1
  have hs := QEG.Commutant.S_symm i0 i1
  have ht := QEG.Commutant.S_trace h01
  have e := hsq h0 hs ht
  rw [hc h0 hs ht, map_smul, hc h0 hs ht, smul_smul] at e
  have hentry : h0 i0 i1 = 1 := by
    simp [h0, QEG.Commutant.S_apply, h01]
  have := congrFun (congrFun e i0) i1
  simp only [Matrix.smul_apply, smul_eq_mul, hentry, mul_one] at this
  have hω2 : 0 < ω ^ 2 := by positivity
  nlinarith [sq_nonneg c]

/-- **The dimension selected by the return: `d − 1 = 2`, `D = 4`.** A nonzero TT block
(`d − 1 ≥ 2`) carrying a return with these properties has `d − 1 = 2`. -/
theorem tt_return_dimension {n : ℕ} (hnz : ∃ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h ∧ h.trace = 0 ∧ h ≠ 0)
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hpres : ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
      (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ h : Matrix (Fin n) (Fin n) ℝ,
      hᵀ = h → h.trace = 0 → T (R * h * Rᵀ) = R * T h * Rᵀ)
    (ω : ℝ) (hω : ω ≠ 0)
    (hsq : ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 → T (T h) = -(ω ^ 2) • h) :
    n = 2 ∧ n + 2 = 4 := by
  have h2 : n = 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain ⟨h0, hs, ht, hne⟩ := hnz
      exact absurd (tt_block_zero (by omega) h0 hs ht) hne
    · rcases Nat.lt_or_ge n 3 with h' | h'
      · omega
      · exact (tt_no_return h' T hpres hcomm ω hω hsq).elim
  exact ⟨h2, by omega⟩

/-! ## The surviving TT plane -/

open QEG.Return in
/-- **The compact phase on the TT plane.** With `I₊` the quarter-turn (`I₊² = −1`), the phase
`R(s) = cos(ωs) + sin(ωs) I₊` is a one-parameter group (`R(s+t) = R(s)R(t)`) with generator
`ω I₊`, and every orbit solves `ü = −ω² u`. -/
theorem tt_plane_phase (ω a b : ℝ) :
    let Rp : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
      Real.cos (ω * s) • tt a b + Real.sin (ω * s) • Iplus (tt a b)
    (∀ s t, Rp (s + t) = Real.cos (ω * t) • Rp s + Real.sin (ω * t) • Iplus (Rp s)) ∧
      ∀ s i j, HasDerivAt (fun s => Rp s i j) (ω * Iplus (Rp s) i j) s ∧
        HasDerivAt (fun s => ω * Iplus (Rp s) i j) (-(ω ^ 2) * Rp s i j) s := by
  intro Rp
  have hI : ∀ c d : ℝ, Iplus (c • tt a b + d • Iplus (tt a b)) = c • Iplus (tt a b) - d • tt a b := by
    intro c d
    have hlin : ∀ (x y : Matrix (Fin 2) (Fin 2) ℝ) (c d : ℝ),
        Iplus (c • x + d • y) = c • Iplus x + d • Iplus y := by
      intros; simp [Iplus, Matrix.mul_add, Matrix.mul_smul]
    rw [hlin, Iplus_sq, smul_neg, sub_eq_add_neg]
  refine ⟨fun s t => ?_, fun s i j => ?_⟩
  · simp only [Rp, hI, mul_add, Real.cos_add, Real.sin_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · have hc := ((hasDerivAt_id s).const_mul ω).cos
    have hs := ((hasDerivAt_id s).const_mul ω).sin
    simp only [id, mul_one] at hc hs
    constructor
    · have := (hc.mul_const (tt a b i j)).add (hs.mul_const (Iplus (tt a b) i j))
      convert this using 1
      · funext s; simp [Rp, Matrix.add_apply, Matrix.smul_apply]
      · simp only [Rp, hI, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · have := ((hs.mul_const (tt a b i j)).neg.add (hc.mul_const (Iplus (tt a b) i j))).const_mul ω
      convert this using 1
      · funext s
        simp only [Rp, hI, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
          Pi.neg_apply]
        ring
      · simp only [Rp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

open QEG.Return in
/-- **The converse.** In `D = 4` the quarter-turn phase preserves the positive comparison of the TT
plane, commutes with every transverse rotation, and is reversed by the transverse reflections:
the history clause holds. -/
theorem tt_plane_converse (θ a b c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    trace ((Real.cos θ • tt a b + Real.sin θ • Iplus (tt a b)) *
      (Real.cos θ • tt a b + Real.sin θ • Iplus (tt a b))) = trace (tt a b * tt a b) ∧
    Iplus (rot c s * tt a b * (rot c s)ᵀ) = rot c s * Iplus (tt a b) * (rot c s)ᵀ ∧
    refl * Iplus (tt a b) * reflᵀ = -Iplus (refl * tt a b * reflᵀ) ∧
    Iplus (Iplus (tt a b)) = -tt a b ∧ trace (tt a b * Iplus (tt a b)) = 0 :=
  ⟨pol_phase_preserves θ a b, Iplus_comm_rot c s a b hcs, refl_conj_Iplus a b, Iplus_sq a b,
    Iplus_skew a b⟩

end QEG.PaperI
