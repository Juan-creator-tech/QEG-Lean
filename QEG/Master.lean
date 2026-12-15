module

public import QEG.Generation
public import QEG.Quadratic
public import QEG.Extension
public import QEG.Quantum
public import QEG.Return
public import QEG.StandardResults
public import QEG.Pole
public import QEG.FierzPauli
public import QEG.Action

@[expose] public section

/-!
# QEG, Paper I: master theorems

Each theorem below chains the results of the formalization, so that the
hypotheses of a later step are discharged by the conclusions of an earlier one.
The only inputs are the principle of generation (as hypotheses on stages and
physical objects) and the data of each statement; the standard results of
`StandardResults` are proved, not assumed.
-/

namespace QEG.Master

open Matrix

/-! ## Chain A: from the principle of generation to the metric (Secs. 3, 3.3, 4) -/

section ChainA

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- Recorded increments are acted on by their `ℚ`-linear automorphisms;
comparisons by precomposition. -/
instance instComparisonAction : MulAction (W ≃ₗ[ℚ] W) (W → ℝ) where
  smul g F := fun v => F (g.symm v)
  one_smul F := by funext v; rfl
  mul_smul g h F := by funext v; rfl

/-- **Master theorem A.** On the recorded increments at a state:
* reversal is an automorphism of the recorded data (Prop. 3.6);
* the comparison `F` is physical (principle of generation), vanishes at zero and
  lies in the pair grade (vanishing third differences, Thm. 3.8 with Prop. 3.5).

Then `F` is the diagonal of a symmetric `ℚ`-bilinear form `B`, `F(tv) = t²F(v)`
for rational `t`, and the metric obtained by polarization is `B` (Thm. 4.1,
Eq. 4.2). The real chart carries at most one real-bilinear comparison agreeing
with these values (Sec. 3.3, `real_bilinear_ext`). -/
theorem chainA (S : Stage (W ≃ₗ[ℚ] W)) (hrev : (LinearEquiv.neg ℚ : W ≃ₗ[ℚ] W) ∈ S.Aut)
    (F : W → ℝ) (hF : Physical S F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ v, F v = B v v) ∧
      (∀ (t : ℚ) v, F (t • v) = t ^ 2 * F v) ∧
      (∀ u v, (F (u + v) - F (u - v)) / 4 = B u v) := by
  -- parity from the principle of generation (Prop. 3.6)
  have heven : ∀ v, F (-v) = F v := by
    intro v
    have h := congrFun (hF _ hrev) v
    simpa [HSMul.hSMul, SMul.smul] using h
  obtain ⟨B, hBs, hBF⟩ := quadratic_comparison_rat F h0 heven h3
  refine ⟨B, hBs, hBF, fun t v => ?_, fun u v => metric_polarization B hBs F hBF u v⟩
  rw [hBF, hBF]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show ((t : ℚ) • (t • B v v) : ℝ) = (t : ℝ) * ((t : ℝ) * B v v) from by
    simp [Rat.smul_def]]
  ring

end ChainA

/-! ## Chain B: `ħ ≠ 0` (Sec. 8) -/

/-- **Master theorem B.** For a biadditive antisymmetric action form `Ω` and any
`ħ ≠ 0`, a Weyl realization exists (standard result), and in it conjugation by
`W z` multiplies `W z'` by `exp(i Ω(z, z') / ħ)`. Whenever this factor is not `1`
the product implements a nontrivial return, which no commutative product does.
So the one-operation realization that implements the returns, the primitive one
by economy, is noncommutative and has a nontrivial central character. -/
theorem chainB (Z : Type) [AddCommGroup Z] (Ω : Z → Z → ℝ)
    (hΩl : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z)
    (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z)
    (hanti : ∀ x y, Ω y x = -Ω x y)
    (ħ : ℝ) (hħ : ħ ≠ 0) (z z' : Z)
    (hne : Complex.exp (Complex.I * ((Ω z z' / ħ : ℝ) : ℂ)) ≠ 1) :
    ∃ ws : Std.WeylSystem Z Ω ħ,
      letI := ws.ring; letI := ws.alg; letI := ws.nontriv
      ((ws.W z : ws.A) * ws.W z' * ↑(ws.W z)⁻¹ ≠ (ws.W z' : ws.A)) ∧
      ¬ (∀ a b : ws.A, a * b = b * a) := by
  obtain ⟨ws⟩ := Std.weyl_exists Z Ω hΩl hΩr ħ hħ
  letI := ws.ring; letI := ws.alg; letI := ws.nontriv
  let c : Z → Z → ℂ := fun x y => Complex.exp (Complex.I * ((Ω x y / (2 * ħ) : ℝ) : ℂ))
  have hc0 : ∀ x y, c y x ≠ 0 := fun x y => Complex.exp_ne_zero _
  have hratio : c z z' / c z' z = Complex.exp (Complex.I * ((Ω z z' / ħ : ℝ) : ℂ)) := by
    simp only [c]
    rw [← Complex.exp_sub, hanti z z']
    congr 1
    push_cast
    field_simp
    ring
  have hrel : ∀ x y, (ws.W x : ws.A) * ws.W y = c x y • (ws.W (x + y) : ws.A) := ws.rel
  refine ⟨ws, weyl_conj_ne ws.W c hrel z z' (hc0 z z') (hratio ▸ hne),
    weyl_not_comm ws.W c hrel z z' (hc0 z z') (hratio ▸ hne)⟩

/-! ## Chain C: the return selects `D = 4` (Sec. 7) -/

/-- **Master theorem C, `D ≥ 5`.** For `n = D - 2 ≥ 3` there is no quarter-turn
of the traceless symmetric block commuting with the transverse rotations: a
commuting map is a real scalar `c` (standard result), and `c² = -1` has no real
solution. -/
theorem no_return_high (n : ℕ) (hn : 3 ≤ n)
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hpres : ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
      (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
        T (R * h * Rᵀ) = R * T h * Rᵀ)
    (h : Matrix (Fin n) (Fin n) ℝ) (hs : hᵀ = h) (ht : h.trace = 0) (hne : h ≠ 0) :
    T (T h) ≠ -h := by
  obtain ⟨c, hc⟩ := Std.commutant_sym_traceless n hn T hpres hcomm
  intro hsq
  have hTh := hc h hs ht
  have hTTh : T (T h) = c • T h := by
    have ⟨hs', ht'⟩ := hpres h hs ht
    exact hc (T h) hs' ht'
  rw [hTTh, hTh, smul_smul] at hsq
  have : (c * c + 1) • h = 0 := by rw [add_smul, one_smul, hsq, neg_add_cancel]
  rcases smul_eq_zero.mp this with h1 | h1
  · nlinarith [sq_nonneg c]
  · exact hne h1

/-- **Master theorem C, `D = 4`.** For `n = D - 2 = 2` the quarter-turn `I₊`
exists: it squares to `-1`, commutes with every transverse rotation, is skew for
the positive comparison and is reversed by a reflection (`Return`). -/
theorem return_D4 (c s a b : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    QEG.Return.Iplus (QEG.Return.Iplus (QEG.Return.tt a b)) = -QEG.Return.tt a b ∧
    QEG.Return.Iplus (QEG.Return.rot c s * QEG.Return.tt a b * (QEG.Return.rot c s)ᵀ)
      = QEG.Return.rot c s * QEG.Return.Iplus (QEG.Return.tt a b) * (QEG.Return.rot c s)ᵀ ∧
    trace (QEG.Return.tt a b * QEG.Return.Iplus (QEG.Return.tt a b)) = 0 :=
  ⟨QEG.Return.Iplus_sq a b, QEG.Return.Iplus_comm_rot c s a b hcs, QEG.Return.Iplus_skew a b⟩

end QEG.Master

namespace QEG.Master

/-! ## Chain A, with the pair grade derived from minimal closure -/

section ChainA2

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- The comparison grading: an even comparison has grade `2` when its third
differences vanish (pair grade) and grade `4` otherwise (a response to three or
more changes, Prop. 3.5). -/
noncomputable def compGrade (F : W → ℝ) : ℕ :=
  by classical exact if ∀ z u v w, thirdDiffQ F z u v w = 0 then 2 else 4

theorem compGrade_two {F : W → ℝ} (h : compGrade F ≤ 2) :
    ∀ z u v w, thirdDiffQ F z u v w = 0 := by
  classical
  unfold compGrade at h
  split_ifs at h with h3
  · exact h3
  · omega

/-- **Master theorem A (pair grade derived).** Let the comparisons be graded by
`compGrade`, with the pair grade `2` closed (a nonzero quadratic comparison
exists) and the factor property for this grading (the higher grade carries
continuous invariants: the count `C(n+3,4) > n²` of `quartic_dim_gt` with the
orbit-dimension bound). If the comparison `F` is primitive (Thm. 3.8), physical
under an automorphism group containing the reversal, and vanishes at zero, then
it is the diagonal of a symmetric `ℚ`-bilinear form whose polarization is the
metric. -/
theorem chainA_derived (S : Stage (W ≃ₗ[ℚ] W)) (hrev : (LinearEquiv.neg ℚ : W ≃ₗ[ℚ] W) ∈ S.Aut)
    (C : ClosureGrading (W → ℝ)) (hgrade : C.grade = compGrade) (hclosed2 : C.closed 2)
    (F : W → ℝ) (hprim : C.Primitive F) (hF : Physical S F) (h0 : F 0 = 0) :
    ∃ B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ v, F v = B v v) ∧
      (∀ u v, (F (u + v) - F (u - v)) / 4 = B u v) := by
  have hle : C.grade F ≤ 2 := C.primitive_le hprim hclosed2
  rw [hgrade] at hle
  have h3 := compGrade_two hle
  obtain ⟨B, hBs, hBF, -, hpol⟩ := chainA S hrev F hF h0 h3
  exact ⟨B, hBs, hBF, hpol⟩

end ChainA2

/-! ## Chain of Section 6: one simple zero from minimal closure -/

/-- The pole-count grading on symbols given by their nonzero zeros: a list of
zeros, graded by its length. Dilations act by scaling every zero. -/
def poleGrade (zs : List ℝ) : ℕ := zs.length

/-- **Proposition 6.1 as a chain.** Grade `1` (one zero) is closed, and it is
determined: two nonzero zeros of the same sign are related by a dilation
(`one_zero_congruent`). Grade `2` carries a continuous invariant, the ratio of the
zeros, which takes every real value (`two_zeros_invariant`); with the factor
property every higher grade is undetermined. Then a primitive symbol has exactly
one zero. -/
theorem chain_one_pole (C : ClosureGrading (List ℝ)) (hgrade : C.grade = poleGrade)
    (hclosed1 : C.closed 1) (hnontriv : ∀ zs, C.Primitive zs → 1 ≤ poleGrade zs)
    (zs : List ℝ) (hprim : C.Primitive zs) : zs.length = 1 := by
  have hle : C.grade zs ≤ 1 := C.primitive_le hprim hclosed1
  rw [hgrade] at hle
  have hge := hnontriv zs hprim
  unfold poleGrade at hle hge
  omega

end QEG.Master

namespace QEG.Master

/-! ## The hypotheses of the chains are satisfiable -/

/-- A closure grading for the pole count: grade `1` closed and determined, every
higher grade undetermined. -/
def poleClosure : ClosureGrading (List ℝ) where
  grade := poleGrade
  closed := fun k => k = 1
  determined := fun k => k ≤ 1
  factor := by intro k k' hk hlt; omega

/-- The chain of Section 6 is not vacuous: a single nonzero zero is primitive. -/
theorem one_pole_witness : poleClosure.Primitive [1] := by
  refine ⟨rfl, ?_⟩
  show poleGrade [1] ≤ 1
  simp [poleGrade]

/-- A closure grading for comparisons: the pair grade closed and determined, the
higher grade undetermined. -/
noncomputable def compClosure (W : Type*) [AddCommGroup W] [Module ℚ W] :
    ClosureGrading (W → ℝ) where
  grade := compGrade
  closed := fun k => k = 2
  determined := fun k => k ≤ 2
  factor := by intro k k' hk hlt; omega

/-- The stage whose only automorphisms are the identity and the reversal. -/
def reversalStage (W : Type*) [AddCommGroup W] [Module ℚ W] : Stage (W ≃ₗ[ℚ] W) :=
  ⟨Subgroup.zpowers (LinearEquiv.neg ℚ)⟩

/-- Chain A is not vacuous: on `W = ℚ`, the comparison `F v = v²` satisfies all its
hypotheses. -/
theorem chainA_witness :
    (compClosure ℚ).Primitive (fun v : ℚ => (v : ℝ) ^ 2) ∧
    Physical (reversalStage ℚ) (fun v : ℚ => (v : ℝ) ^ 2) := by
  have h3 : ∀ z u v w : ℚ, thirdDiffQ (fun v : ℚ => (v : ℝ) ^ 2) z u v w = 0 := by
    intro z u v w; simp only [thirdDiffQ]; push_cast; ring
  have hg2 : compGrade (fun v : ℚ => (v : ℝ) ^ 2) = 2 := by
    classical
    unfold compGrade
    exact if_pos h3
  refine ⟨⟨hg2, by show compGrade _ ≤ 2; omega⟩, ?_⟩
  -- powers of the reversal act as `(-1)^m`
  have hpow : ∀ (m : ℤ) (x : ℚ),
      ((LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ) ^ m) x = (-1 : ℚ) ^ m * x := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [zpow_add_one, mul_apply_eq_comp, ih, zpow_add_one₀ (by norm_num : (-1 : ℚ) ≠ 0)]
      simp
    | pred m ih =>
      intro x
      rw [zpow_sub_one, mul_apply_eq_comp, ih, zpow_sub_one₀ (by norm_num : (-1 : ℚ) ≠ 0)]
      have : ((LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ)⁻¹) x = -x := rfl
      rw [this]; field_simp
  intro g hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  funext v
  show (((LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ) ^ k).symm v : ℝ) ^ 2 = (v : ℝ) ^ 2
  have e : ((LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ) ^ k).symm v
      = ((LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ) ^ (-k)) v := by
    rw [zpow_neg]; rfl
  rw [e, hpow]
  have h1 : ((-1 : ℚ) ^ (-k)) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have : (((-1 : ℚ) ^ (-k) * v : ℚ) : ℝ) ^ 2 = (((((-1 : ℚ) ^ (-k)) ^ 2 * v ^ 2 : ℚ)) : ℝ) := by
    push_cast; ring
  rw [this, h1]; push_cast; ring

end QEG.Master

namespace QEG.Master

/-! ## Chain of Section 6: from one pole to the DeWitt form -/

/-- **DeWitt as a chain.** If the comparison of strains `g_b` makes the
Fierz–Pauli diagonal on the transversal proportional to it (`2b² + 3b + 1 = 0`)
and the transversal at a non-null `k` contains no relabelling direction, then
`b = -1/2`. The root `b = -1` is excluded because the relabelling along `ξ = k`
lies inside its transversal (`dewitt_minus_one`). -/
theorem dewitt_chain {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (k : V) (hk : B k k ≠ 0) (b : ℝ)
    (hroot : 2 * b ^ 2 + 3 * b + 1 = 0)
    (hfree : ∀ ξ, QEG.Pole.GaugeInTransversal B b k ξ → ξ = 0) : b = -1/2 := by
  rcases (QEG.FP.dewitt_roots b).mp hroot with h | h
  · exact h
  · exfalso
    subst h
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    exact hk0 (hfree k (QEG.Pole.dewitt_minus_one B k))

/-- **Master theorem of Section 6.** Under the closure grading by number of poles
(grade one closed, the factor property above it), and for the momentum-space
quadratic Lagrangian of a symmetric tensor in `D = 4`:
1. a primitive symbol has exactly one zero (Prop. 6.1);
2. a polynomial symbol homogeneous of degree `m` under dilation is the single
   monomial of degree `m`, so `U` is constant (Thm. 6.2);
3. the Lagrangian is relabelling invariant exactly for the Fierz–Pauli
   coefficients `∝ (-1, 2, -2, 1)` (Thm. 6.2);
4. the bare return fixes the Hessian of every retained block to `κ g`
   (Prop. 6.3);
5. the comparison of strains is the DeWitt form, `b = -1/2`. -/
theorem chain_section6
    (C : ClosureGrading (List ℝ)) (hgrade : C.grade = poleGrade) (hclosed1 : C.closed 1)
    (hnontriv : ∀ zs, C.Primitive zs → 1 ≤ poleGrade zs) (zs : List ℝ) (hprim : C.Primitive zs)
    (p : Polynomial ℝ) (m : ℕ)
    (hhom : ∀ l : ℝ, 0 < l → ∀ x : ℝ, p.eval (l * x) = l ^ m * p.eval x)
    (a : Fin 4 → ℝ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (h g : V ≃ₗ[ℝ] V) (κ : ℝ)
    (hret : ∀ v, h.symm (κ • g v) = v)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (k : V) (hk : B k k ≠ 0) (b : ℝ)
    (hroot : 2 * b ^ 2 + 3 * b + 1 = 0)
    (hfree : ∀ ξ, QEG.Pole.GaugeInTransversal B b k ξ → ξ = 0) :
    zs.length = 1 ∧
    (∀ n, n ≠ m → p.coeff n = 0) ∧
    ((∀ p' k' ξ', QEG.FP.firstVar k' ξ' a (QEG.FP.sym p') = 0) ↔
      a 0 = -a 3 ∧ a 1 = 2 * a 3 ∧ a 2 = -2 * a 3) ∧
    (∀ v, h v = κ • g v) ∧
    b = -1/2 :=
  ⟨chain_one_pole C hgrade hclosed1 hnontriv zs hprim,
   fun n hn => QEG.Pole.homogeneous_monomial p m hhom n hn,
   QEG.FP.gauge_invariant_iff a,
   QEG.Pole.one_normalization h g κ hret,
   dewitt_chain B k hk b hroot hfree⟩

end QEG.Master

namespace QEG.Master

/-- **DeWitt, fully chained.** If the comparison of strains `g_b` matches the
Fierz–Pauli diagonal on a transversal `h` with nonzero trace at a non-null `k`
(`D = 4`), and the transversal admits no relabelling direction, then `b = -1/2`.
The equation `2b² + 3b + 1 = 0` is now derived (`dewitt_equation`), not assumed. -/
theorem dewitt_chain_full (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (b : ℝ)
    (htr : ∀ ν, QEG.FP.hK k h ν = -b * k ν * QEG.FP.tr h)
    (hk : QEG.FP.k2 k ≠ 0) (htrace : QEG.FP.tr h ≠ 0)
    (heq : QEG.FP.Lag k ![-1/2, 1, -1, 1/2] h
      = -(1/2) * QEG.FP.k2 k * (QEG.FP.hh h + b * QEG.FP.tr h ^ 2))
    {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (κv : V)
    (hκ : B κv κv ≠ 0)
    (hfree : ∀ ξ, QEG.Pole.GaugeInTransversal B b κv ξ → ξ = 0) : b = -1/2 :=
  dewitt_chain B κv hκ b (QEG.FP.dewitt_equation k h b htr hk htrace heq) hfree

end QEG.Master
