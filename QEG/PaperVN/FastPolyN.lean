module

public import QEG.PaperVN.FastMultN

/-!
# Polynomial multiplication operators raise the number of quanta by their degree
(Paper V, Supplement, Lemma S1.44, step «Explicit remainder»)

A function `g` of the mode amplitudes *raises by `d`* (`Raises b d g`) when multiplication by `g` sends every
vector of `L²(vac)` with at most `M` quanta to a vector with at most `M + d` quanta. Constants raise by `0`, a mode
coordinate by `1` (`mul_mode`), and the class is closed under sums, products (degrees add) and finite sums. The cell
fields raise by `1` and the vertex `V(s)` by `4` (`vfun_raises`); hence `V(s)|0⟩` has at most four quanta
(`vac_vector_quanta`), the property of the text on which the constant `b` rests.
-/

@[expose] public section

namespace QEG.PaperVN.FastPoly

open MeasureTheory QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite QEG.PaperVN.FastCell
  QEG.PaperVN.FastMult

variable {μτ μS : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS))

/-- multiplication by `g` raises the number of quanta by at most `d` -/
def Raises (d : ℕ) (g : (Fin 42 → ℝ) → ℂ) : Prop :=
  ∀ (M : ℕ) (c : Fock), HasDeg M c → ∃ c' : Fock, HasDeg (M + d) c' ∧
    ∀ᵐ z ∂vac μτ μS, g z * (b.repr.symm c : (Fin 42 → ℝ) → ℂ) z = (b.repr.symm c' : (Fin 42 → ℝ) → ℂ) z

theorem Raises.mono {d e : ℕ} {g : (Fin 42 → ℝ) → ℂ} (h : Raises b d g) (hde : d ≤ e) : Raises b e g := by
  intro M c hc
  obtain ⟨c', hc', he⟩ := h M c hc
  exact ⟨c', hc'.mono (by omega), he⟩

theorem raises_const (a : ℂ) : Raises b 0 fun _ => a := by
  intro M c hc
  refine ⟨a • c, hc.smul a, ?_⟩
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul a (b.repr.symm c)] with z hz
  rw [hz]; rfl

theorem raises_coord (hr : Rec b) (j : Fin 42) : Raises b 1 fun z => (z j : ℂ) := by
  intro M c hc
  exact ⟨_, xop_deg hc _ j, mul_mode b hr hc j⟩

theorem Raises.add {d : ℕ} {g h : (Fin 42 → ℝ) → ℂ} (hg : Raises b d g) (hh : Raises b d h) :
    Raises b d (g + h) := by
  intro M c hc
  obtain ⟨c1, h1, e1⟩ := hg M c hc
  obtain ⟨c2, h2, e2⟩ := hh M c hc
  refine ⟨c1 + c2, h1.add h2, ?_⟩
  rw [map_add]
  filter_upwards [e1, e2, Lp.coeFn_add (b.repr.symm c1) (b.repr.symm c2)] with z z1 z2 z3
  rw [z3]; simp only [Pi.add_apply]; rw [← z1, ← z2]; ring

theorem Raises.mul {d e : ℕ} {g h : (Fin 42 → ℝ) → ℂ} (hg : Raises b d g) (hh : Raises b e h) :
    Raises b (d + e) (g * h) := by
  intro M c hc
  obtain ⟨c1, h1, e1⟩ := hh M c hc
  obtain ⟨c2, h2, e2⟩ := hg (M + e) c1 h1
  refine ⟨c2, h2.mono (by omega), ?_⟩
  filter_upwards [e1, e2] with z z1 z2
  rw [← z2, ← z1, Pi.mul_apply]; ring

theorem raises_sum {ι : Type*} (s : Finset ι) {d : ℕ} {g : ι → (Fin 42 → ℝ) → ℂ}
    (hg : ∀ i ∈ s, Raises b d (g i)) : Raises b d fun z => ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := Raises.mono b (raises_const b 0) (Nat.zero_le d)
    simpa using this
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have := Raises.add b h1 h2
    convert this using 1
    funext z; simp [Finset.sum_insert ha]

theorem Raises.const_mul {d : ℕ} {g : (Fin 42 → ℝ) → ℂ} (hg : Raises b d g) (a : ℂ) :
    Raises b d fun z => a * g z := by
  have := Raises.mul b (raises_const b a) hg
  rw [zero_add] at this
  exact this

/-- products of raising functions -/
theorem raises_mul4 {p q r t : ℕ} {a : ℂ} {f1 f2 f3 f4 : (Fin 42 → ℝ) → ℂ} (h1 : Raises b p f1)
    (h2 : Raises b q f2) (h3 : Raises b r f3) (h4 : Raises b t f4) :
    Raises b (p + q + r + t) fun z => a * f1 z * f2 z * f3 z * f4 z := by
  have := Raises.mul b (Raises.mul b (Raises.mul b (Raises.mul b (raises_const b a) h1) h2) h3) h4
  rw [zero_add] at this
  convert this using 1

/-- **The quadrilinear form of raising vector fields raises by the sum of the degrees.** -/
theorem raises_T4 (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) {A B C D : (Fin 42 → ℝ) → Fin 6 → ℝ}
    {p q r t : ℕ} (hA : ∀ i, Raises b p fun z => (A z i : ℂ)) (hB : ∀ i, Raises b q fun z => (B z i : ℂ))
    (hC : ∀ i, Raises b r fun z => (C z i : ℂ)) (hD : ∀ i, Raises b t fun z => (D z i : ℂ)) :
    Raises b (p + q + r + t) fun z => ((QEG.PaperVN.FastSector.T4 T (A z) (B z) (C z) (D z) : ℝ) : ℂ) := by
  have e : (fun z => ((QEG.PaperVN.FastSector.T4 T (A z) (B z) (C z) (D z) : ℝ) : ℂ)) =
      fun z => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, ∑ k ∈ Finset.univ, ∑ l ∈ Finset.univ,
        (T i j k l : ℂ) * (A z i : ℂ) * (B z j : ℂ) * (C z k : ℂ) * (D z l : ℂ) := by
    funext z; unfold QEG.PaperVN.FastSector.T4; push_cast; rfl
  rw [e]
  refine raises_sum b _ fun i _ => raises_sum b _ fun j _ => raises_sum b _ fun k _ => raises_sum b _ fun l _ => ?_
  exact raises_mul4 b (hA i) (hB j) (hC k) (hD l)

/-- a cell field component raises by one -/
theorem raises_cell (hr : Rec b) (c : Fin 8) (i : Fin 6) : Raises b 1 fun z => (fastEmb z c i : ℂ) := by
  have e : (fun z => (fastEmb z c i : ℂ)) = fun z => ∑ k ∈ Finset.univ,
      (((1 / √8 : ℝ) * QEG.Unification.Chain.walshR k.succ c : ℝ) : ℂ) *
        (z (QEG.Unification.Chain.fastIndex.symm (k, i)) : ℂ) := by
    funext z; unfold fastEmb; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [e]
  exact raises_sum b _ fun k _ => Raises.const_mul b (raises_coord b hr _) _

/-- a constant vector raises by zero -/
theorem raises_vec (v : Fin 6 → ℝ) (i : Fin 6) : Raises b 0 fun _ => (v i : ℂ) := raises_const b _

/-- one term of the vertex -/
theorem raises_term {n : ℕ} (hn : n ≤ 4) {f : (Fin 42 → ℝ) → ℂ} (hf : Raises b n f) (a : ℂ) :
    Raises b 4 fun z => a * f z := Raises.mono b (Raises.const_mul b hf a) hn

/-- **The vertex raises by four.** -/
theorem vfun_raises (hr : Rec b) (utt uts uss : ℝ) (v : Fin 6 → ℝ) (s : ℂ) :
    Raises b 4 (vfun utt uts uss v s) := by
  set T := QEG.N.Gravity.QuarticBeta.Lam utt uts uss
  have hy : ∀ c, ∀ i, Raises b 1 fun z => (fastEmb z c i : ℂ) := raises_cell b hr
  have hv : ∀ i, Raises b 0 fun (_ : Fin 42 → ℝ) => (v i : ℂ) := raises_vec b v
  have e : vfun utt uts uss v s = fun z => ∑ c ∈ Finset.univ,
      ((1 / 24 : ℂ) * ((QEG.PaperVN.FastSector.T4 T (fastEmb z c) (fastEmb z c) (fastEmb z c) (fastEmb z c) : ℝ) : ℂ) +
       (4 / 24 * s) * ((QEG.PaperVN.FastSector.T4 T v (fastEmb z c) (fastEmb z c) (fastEmb z c) : ℝ) : ℂ) +
       (6 / 24 * s ^ 2) * ((QEG.PaperVN.FastSector.T4 T v v (fastEmb z c) (fastEmb z c) : ℝ) : ℂ) +
       (4 / 24 * s ^ 3) * ((QEG.PaperVN.FastSector.T4 T v v v (fastEmb z c) : ℝ) : ℂ) +
       (1 / 24 * s ^ 4) * ((QEG.PaperVN.FastSector.T4 T v v v v : ℝ) : ℂ)) := by
    funext z
    unfold vfun QEG.PaperVN.FastVertex.vert
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast; ring
  rw [e]
  refine raises_sum b _ fun c _ => ?_
  refine Raises.add b (Raises.add b (Raises.add b (Raises.add b ?_ ?_) ?_) ?_) ?_
  · exact raises_term b le_rfl (raises_T4 b T (hy c) (hy c) (hy c) (hy c)) _
  · exact raises_term b (by norm_num) (raises_T4 b T hv (hy c) (hy c) (hy c)) _
  · exact raises_term b (by norm_num) (raises_T4 b T hv hv (hy c) (hy c)) _
  · exact raises_term b (by norm_num) (raises_T4 b T hv hv hv (hy c)) _
  · exact raises_term b (by norm_num) (raises_T4 b T hv hv hv hv) _

theorem single_deg0 : HasDeg 0 (lp.single 2 (0 : Fin 42 → ℕ) (1 : ℂ)) := by
  intro k hk
  have : k ≠ 0 := by rintro rfl; simp [quanta] at hk
  classical
  simp [lp.single_apply, Pi.single_apply, this]

/-- **The vacuum vector has at most four quanta**: `V(s)|0⟩ = b(c)` with `c` supported on at most four quanta. -/
theorem vac_vector_quanta (hb0 : b 0 = vacOne μτ μS) (hr : Rec b) {utt uts uss : ℝ} {v : Fin 6 → ℝ} {s : ℂ}
    (hm : MemLp (vfun utt uts uss v s) 2 (vac μτ μS)) :
    ∃ c : Fock, HasDeg 4 c ∧ hm.toLp _ = b.repr.symm c := by
  obtain ⟨c, hc, he⟩ := vfun_raises b hr utt uts uss v s 0 _ single_deg0
  refine ⟨c, by simpa using hc, ?_⟩
  rw [b.repr_symm_single, hb0] at he
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp hm, he, (memLp_const (1 : ℂ) (p := 2) (μ := vac μτ μS)).coeFn_toLp]
    with z h1 h2 h3
  rw [h1, ← h2]
  unfold vacOne at *
  rw [h3, mul_one]

end QEG.PaperVN.FastPoly
