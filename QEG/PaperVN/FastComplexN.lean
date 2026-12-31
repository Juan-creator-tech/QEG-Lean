module

public import QEG.PaperVN.FastRotN

/-!
# The vertex of the fast block at complex retained field (Paper V, Supplement, Lemma S1.44, step «Positivity»:
«for complex `u` with `|u| ≤ 1` write `ξ_c = x_c + i w_c`»)

* `T4c`: the four-linear form of a real tensor on complex vectors; multilinearity, symmetry, `T4c_cpx`;
* `Qfc_add`: the binomial expansion of a symmetric quartic at complex arguments;
* `vertC`: the vertex `V(w)(z) = Σ_c (1/24) Q(T)(w + y_c)` at complex retained field `w`;
* `vertC_line`: on a complex line through a real direction it is the vertex `vfun` of the step;
* `T4c_Lam`, `T4c_Lam_rot`, `vertC_rot`: the chart and the complex vertex are invariant under the rotations of
  the shear (complexified);
* `vertC_raises`, `memLp_vertC`: the complex vertex is a vector of `L²(vac)` with at most four quanta.
-/

@[expose] public section

namespace QEG.PaperVN.FastComplex

open Matrix QEG.PaperVN.FastSector QEG.N.Gravity.QuarticBeta QEG.Unification.Chain QEG.PaperVN.FastCell
  QEG.PaperVN.FastHermite QEG.PaperVN.FastRot QEG.PaperVN.QuarticStep MeasureTheory QEG.PaperVN.EtaRemainder

/-- the four-linear form of a real tensor on complex vectors -/
noncomputable def T4c (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (a b c d : Fin 6 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (T i j k l : ℂ) * a i * b j * c k * d l

variable (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ)

theorem T4c_add1 (a a' b c d : Fin 6 → ℂ) : T4c T (a + a') b c d = T4c T a b c d + T4c T a' b c d := by
  simp only [T4c, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem T4c_add2 (a b b' c d : Fin 6 → ℂ) : T4c T a (b + b') c d = T4c T a b c d + T4c T a b' c d := by
  simp only [T4c, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem T4c_add3 (a b c c' d : Fin 6 → ℂ) : T4c T a b (c + c') d = T4c T a b c d + T4c T a b c' d := by
  simp only [T4c, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem T4c_add4 (a b c d d' : Fin 6 → ℂ) : T4c T a b c (d + d') = T4c T a b c d + T4c T a b c d' := by
  simp only [T4c, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem T4c_smul1 (s : ℂ) (a b c d : Fin 6 → ℂ) : T4c T (s • a) b c d = s * T4c T a b c d := by
  simp only [T4c, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
theorem T4c_smul2 (s : ℂ) (a b c d : Fin 6 → ℂ) : T4c T a (s • b) c d = s * T4c T a b c d := by
  simp only [T4c, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
theorem T4c_smul3 (s : ℂ) (a b c d : Fin 6 → ℂ) : T4c T a b (s • c) d = s * T4c T a b c d := by
  simp only [T4c, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
theorem T4c_smul4 (s : ℂ) (a b c d : Fin 6 → ℂ) : T4c T a b c (s • d) = s * T4c T a b c d := by
  simp only [T4c, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem T4c_cpx (a b c d : Fin 6 → ℝ) : T4c T (cpx a) (cpx b) (cpx c) (cpx d) = (T4 T a b c d : ℂ) := by
  simp only [T4c, T4, cpx]; push_cast; rfl

variable {T}

theorem T4c_s12 (hT : Sym4 T) (a b c d : Fin 6 → ℂ) : T4c T a b c d = T4c T b a c d := by
  unfold T4c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hT.s12]; ring
theorem T4c_s23 (hT : Sym4 T) (a b c d : Fin 6 → ℂ) : T4c T a b c d = T4c T a c b d := by
  unfold T4c
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [hT.s23]; ring
theorem T4c_s34 (hT : Sym4 T) (a b c d : Fin 6 → ℂ) : T4c T a b c d = T4c T a b d c := by
  unfold T4c
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hT.s34]; ring

/-- **Binomial expansion of a symmetric quartic at complex arguments.** -/
theorem Qfc_add (hT : Sym4 T) (x y : Fin 6 → ℂ) :
    T4c T (x + y) (x + y) (x + y) (x + y) = T4c T x x x x + 4 * T4c T x x x y + 6 * T4c T x x y y +
      4 * T4c T x y y y + T4c T y y y y := by
  simp only [T4c_add1, T4c_add2, T4c_add3, T4c_add4]
  have s12 := T4c_s12 hT; have s23 := T4c_s23 hT; have s34 := T4c_s34 hT
  have h1 : T4c T x x y x = T4c T x x x y := s34 _ _ _ _
  have h2 : T4c T x y x x = T4c T x x x y := (s23 _ _ _ _).trans h1
  have h3 : T4c T y x x x = T4c T x x x y := (s12 _ _ _ _).trans h2
  have h8 : T4c T x y x y = T4c T x x y y := s23 _ _ _ _
  have h7 : T4c T x y y x = T4c T x x y y := (s34 _ _ _ _).trans h8
  have h6 : T4c T y x x y = T4c T x x y y := (s12 _ _ _ _).trans h8
  have h5 : T4c T y x y x = T4c T x x y y := (s12 _ _ _ _).trans h7
  have h4 : T4c T y y x x = T4c T x x y y := (s23 _ _ _ _).trans h5
  have h11 : T4c T y x y y = T4c T x y y y := s12 _ _ _ _
  have h10 : T4c T y y x y = T4c T x y y y := (s23 _ _ _ _).trans h11
  have h9 : T4c T y y y x = T4c T x y y y := (s34 _ _ _ _).trans h10
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

/-- **The vertex at complex retained field** `w` (the collective field divided by `√8`). -/
noncomputable def vertC (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (w : Fin 6 → ℂ) (z : Fin 42 → ℝ) : ℂ :=
  ∑ c, (1 / 24 : ℂ) * T4c T (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c))
    (w + cpx (fastEmb z c))

/-- **On a complex line through a real direction the complex vertex is the vertex of the step.** -/
theorem vertC_line (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ) (z : Fin 42 → ℝ) :
    vertC (Lam utt uts uss) (s • cpx v) z = vfun utt uts uss v s z := by
  unfold vertC vfun QEG.PaperVN.FastVertex.vert
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Qfc_add (Lam_sym4 utt uts uss)]
  simp only [T4c_smul1, T4c_smul2, T4c_smul3, T4c_smul4, T4c_cpx]
  push_cast
  ring

/-! ## Rotations -/

/-- the complex shear product (bilinear) -/
def shc (a b : Fin 6 → ℂ) : ℂ := a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 + a 5 * b 5

/-- one pairing channel of the chart at complex arguments -/
def Ppairc (utt uts uss : ℝ) (a b c d : Fin 6 → ℂ) : ℂ :=
  2 * utt * (a 0 * b 0 * (c 0 * d 0)) + uts * (a 0 * b 0 * shc c d + shc a b * (c 0 * d 0)) +
    2 * uss * (shc a b * shc c d)

set_option maxHeartbeats 4000000 in
theorem T4c_Lam (utt uts uss : ℝ) (a b c d : Fin 6 → ℂ) :
    T4c (Lam utt uts uss) a b c d = Ppairc utt uts uss a b c d + Ppairc utt uts uss a c b d +
      Ppairc utt uts uss a d b c := by
  simp only [T4c, Fin.sum_univ_six, Lam, S3, dl, ntr, Ppairc, shc]
  norm_num
  ring

variable {Q : Matrix (Fin 6) (Fin 6) ℝ}

theorem Qc_zero (hQ : IsShearRot Q) (a : Fin 6 → ℂ) : Qc Q a 0 = a 0 := by
  simp [Qc, mulVec, dotProduct, hQ.row0, Fin.sum_univ_six]

theorem Qc_dot (hQ : IsShearRot Q) (a b : Fin 6 → ℂ) : Qc Q a ⬝ᵥ Qc Q b = a ⬝ᵥ b := by
  have ho : ∀ i j, ∑ k, Q k i * Q k j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hQ.orth i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have e : ∀ k, (∑ i, (Q k i : ℂ) * a i) * (∑ j, (Q k j : ℂ) * b j) =
      ∑ i, ∑ j, ((Q k i * Q k j : ℝ) : ℂ) * (a i * b j) := by
    intro k; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [Qc, mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_congr rfl (fun k _ => e k)]
  calc ∑ k, ∑ i, ∑ j, ((Q k i * Q k j : ℝ) : ℂ) * (a i * b j)
      = ∑ i, ∑ k, ∑ j, ((Q k i * Q k j : ℝ) : ℂ) * (a i * b j) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ((Q k i * Q k j : ℝ) : ℂ) * (a i * b j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, a i * b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ho]
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
        simp

theorem shc_eq (a b : Fin 6 → ℂ) : shc a b = a ⬝ᵥ b - a 0 * b 0 := by
  simp [shc, dotProduct, Fin.sum_univ_six]; ring

theorem Qc_shc (hQ : IsShearRot Q) (a b : Fin 6 → ℂ) : shc (Qc Q a) (Qc Q b) = shc a b := by
  rw [shc_eq, shc_eq, Qc_dot hQ, Qc_zero hQ, Qc_zero hQ]

/-- **The chart is invariant under the complexified rotations of the shear.** -/
theorem T4c_Lam_rot (hQ : IsShearRot Q) (utt uts uss : ℝ) (a b c d : Fin 6 → ℂ) :
    T4c (Lam utt uts uss) (Qc Q a) (Qc Q b) (Qc Q c) (Qc Q d) = T4c (Lam utt uts uss) a b c d := by
  simp only [T4c_Lam, Ppairc, Qc_zero hQ, Qc_shc hQ]

theorem Qc_add (a b : Fin 6 → ℂ) : Qc Q (a + b) = Qc Q a + Qc Q b := by
  unfold Qc; rw [mulVec_add]

theorem Qc_cpx' (y : Fin 6 → ℝ) : Qc Q (cpx y) = cpx (Q *ᵥ y) := by
  have := Qc_cpx Q 1 y; simpa using this

/-- **The complex vertex is invariant**: rotating the retained field and the fast modes together. -/
theorem vertC_rot (hQ : IsShearRot Q) (utt uts uss : ℝ) (w : Fin 6 → ℂ) (z : Fin 42 → ℝ) :
    vertC (Lam utt uts uss) (Qc Q w) (Rmode Q z) = vertC (Lam utt uts uss) w z := by
  unfold vertC
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [fastEmb_rot, ← Qc_cpx', ← Qc_add, T4c_Lam_rot hQ]

/-! ## The complex vertex as a vector of `L²(vac)` -/

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

open QEG.PaperVN.FastPoly QEG.PaperVN.FastMult QEG.PaperVN.FastSecond

/-- the complex vertex raises the number of quanta by at most four -/
theorem vertC_raises (hr : Rec b) (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (w : Fin 6 → ℂ) :
    Raises b 4 (vertC T w) := by
  have hf : ∀ c i, Raises b 1 fun z => w i + (fastEmb z c i : ℂ) := fun c i =>
    Raises.add b ((raises_const b (w i)).mono b (Nat.zero_le 1)) (raises_cell b hr c i)
  have e : vertC T w = fun z => ∑ c ∈ Finset.univ, ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, ∑ k ∈ Finset.univ,
      ∑ l ∈ Finset.univ, ((1 / 24 : ℂ) * (T i j k l : ℂ)) * (w i + (fastEmb z c i : ℂ)) *
        (w j + (fastEmb z c j : ℂ)) * (w k + (fastEmb z c k : ℂ)) * (w l + (fastEmb z c l : ℂ)) := by
    funext z
    unfold vertC T4c
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Finset.mul_sum, Pi.add_apply, cpx]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact raises_sum b _ fun c _ => raises_sum b _ fun i _ => raises_sum b _ fun j _ =>
    raises_sum b _ fun k _ => raises_sum b _ fun l _ => raises_mul4 b (hf c i) (hf c j) (hf c k) (hf c l)

/-- the complex vertex is square integrable on the free vacuum -/
theorem memLp_vertC (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ)
    (w : Fin 6 → ℂ) : MemLp (vertC T w) 2 (vac μτ μS) := by
  obtain ⟨c, -, hc⟩ := rep_of_raises b hb0 (vertC_raises b hr T w)
  have h : (b.repr.symm c : (Fin 42 → ℝ) → ℂ) =ᵐ[vac μτ μS] vertC T w := by
    filter_upwards [hc] with z hz using hz.symm
  exact (Lp.memLp _).ae_eq h

end QEG.PaperVN.FastComplex
