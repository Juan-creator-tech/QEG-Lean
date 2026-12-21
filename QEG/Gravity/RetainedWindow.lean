module

public import Mathlib

/-!
# The retained window: bounds of the compressed retained coordinates

CJP supplement, after Lemma S-dressed: on the retained window `Π_w` of at most four quanta the
compressed retained coordinates obey `‖Π_w u_j Π_w‖ ≤ 3 U₂^{1/2}` and the degree-two monomials
`‖Π_w u_i u_j Π_w‖ ≤ 12 U₂`, with `U₂` the ground-window value `⟨0|u_j²|0⟩`.

In units of the ground-window width, `u_j = a_j + a_j†` on the occupation basis of the window
`W4` (configurations of the retained modes with at most four quanta). Every compressed operator is
a kernel of edges between configurations (`edgeK`), and its form is bounded by weighted AM–GM on
each edge (`edge_bound`) with the edges reindexed by raising and lowering (`up`, `dn`):

* `ladK_bound`: `|⟨f, Π(a_j + a_j†)Π f⟩| ≤ 3|f|²`, weights `(1, 5/3, 9/5, 4/3)`;
* `sqK_bound`: `|⟨f, Π(a_j + a_j†)²Π f⟩| ≤ 12|f|²`, weights `(1, 2, 4)`;
* `mixK_bound`: `|⟨f, Π(a_i + a_i†)(a_j + a_j†)Π f⟩| ≤ 12|f|²` for `i ≠ j`.
-/

@[expose] public section

namespace QEG.Gravity.RetainedWindow

open Matrix

set_option linter.unusedSectionVars false

section Edges

variable {X : Type*} [DecidableEq X]

/-- Kernel of one family of edges `c → σ c` with weight `w`, symmetrized. -/
noncomputable def edgeK (P : X → Prop) [DecidablePred P] (σ : X → X) (w : X → ℝ) (c c' : X) : ℝ :=
  (if c' = σ c ∧ P c then w c else 0) + (if c = σ c' ∧ P c' then w c' else 0)

/-- The form of a kernel on a finite window. -/
noncomputable def kform (W : Finset X) (K : X → X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ c ∈ W, ∑ c' ∈ W, K c c' * f c * f c'

theorem kform_add (W : Finset X) (K L : X → X → ℝ) (f : X → ℝ) :
    kform W (fun c c' => K c c' + L c c') f = kform W K f + kform W L f := by
  simp only [kform, add_mul, Finset.sum_add_distrib]

theorem kform_edge (W : Finset X) (P : X → Prop) [DecidablePred P] (σ : X → X) (w : X → ℝ)
    (f : X → ℝ) :
    kform W (edgeK P σ w) f =
      2 * ∑ c ∈ W.filter (fun c => P c ∧ σ c ∈ W), w c * f c * f (σ c) := by
  have h1 : ∀ c ∈ W, ∑ c' ∈ W, (if c' = σ c ∧ P c then w c else 0) * f c * f c' =
      if P c ∧ σ c ∈ W then w c * f c * f (σ c) else 0 := by
    intro c _
    by_cases hP : P c
    · simp only [hP, and_true, true_and, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' W (σ c) (fun c' => w c * f c * f c')]
    · simp [hP]
  have h2 : ∑ c ∈ W, ∑ c' ∈ W, (if c = σ c' ∧ P c' then w c' else 0) * f c * f c' =
      ∑ c' ∈ W, if P c' ∧ σ c' ∈ W then w c' * f c' * f (σ c') else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c' _
    by_cases hP : P c'
    · simp only [hP, and_true, true_and, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' W (σ c') (fun c => w c' * f c * f c')]
      split_ifs <;> ring
    · simp [hP]
  simp only [kform, edgeK, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl h1, h2, Finset.sum_filter]
  ring

theorem edge_amgm (k t a b : ℝ) (hk : 0 ≤ k) (ht : 0 < t) :
    |2 * Real.sqrt k * a * b| ≤ t * a ^ 2 + k / t * b ^ 2 := by
  have hs := Real.sq_sqrt hk
  have ep : t * (t * a ^ 2 + k / t * b ^ 2 + 2 * Real.sqrt k * a * b) =
      (t * a + Real.sqrt k * b) ^ 2 := by
    rw [show (t * a + Real.sqrt k * b) ^ 2 =
      t ^ 2 * a ^ 2 + 2 * t * Real.sqrt k * a * b + Real.sqrt k ^ 2 * b ^ 2 by ring, hs]
    field_simp; ring
  have em : t * (t * a ^ 2 + k / t * b ^ 2 - 2 * Real.sqrt k * a * b) =
      (t * a - Real.sqrt k * b) ^ 2 := by
    rw [show (t * a - Real.sqrt k * b) ^ 2 =
      t ^ 2 * a ^ 2 - 2 * t * Real.sqrt k * a * b + Real.sqrt k ^ 2 * b ^ 2 by ring, hs]
    field_simp; ring
  have hp := (mul_nonneg_iff_of_pos_left ht).mp (ep ▸ sq_nonneg _)
  have hm := (mul_nonneg_iff_of_pos_left ht).mp (em ▸ sq_nonneg _)
  rw [abs_le]; constructor <;> linarith

/-- **Edge bound.** With `σ` a bijection from the edge set `F` onto `G` with inverse `τ`, weights
`√K`, and AM–GM weights `t > 0`, the edge form is bounded by `Σ_F t f² + Σ_G (K∘τ)/(t∘τ) f²`. -/
theorem edge_bound (W : Finset X) (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (σ τ : X → X) (K t : X → ℝ) (hK : ∀ c, 0 ≤ K c) (ht : ∀ c, 0 < t c)
    (hσ : ∀ c ∈ W, P c → σ c ∈ W → Q (σ c)) (hτ : ∀ c ∈ W, Q c → τ c ∈ W ∧ P (τ c) ∧ σ (τ c) = c)
    (hτσ : ∀ c, P c → τ (σ c) = c) (f : X → ℝ) :
    |2 * ∑ c ∈ W.filter (fun c => P c ∧ σ c ∈ W), Real.sqrt (K c) * f c * f (σ c)| ≤
      ∑ c ∈ W.filter (fun c => P c ∧ σ c ∈ W), t c * f c ^ 2 +
        ∑ c ∈ W.filter Q, K (τ c) / t (τ c) * f c ^ 2 := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ c ∈ W.filter (fun c => P c ∧ σ c ∈ W),
      |2 * (Real.sqrt (K c) * f c * f (σ c))| ≤
        t c * f c ^ 2 + K c / t c * f (σ c) ^ 2 := fun c _ => by
    rw [show 2 * (Real.sqrt (K c) * f c * f (σ c)) = 2 * Real.sqrt (K c) * f c * f (σ c) by ring]
    exact edge_amgm _ _ _ _ (hK c) (ht c)
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_nbij' σ τ
  · intro c hc; simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.2.2, hσ c hc.1 hc.2.1 hc.2.2⟩
  · intro c hc; simp only [Finset.mem_filter] at hc ⊢
    obtain ⟨h1, h2, h3⟩ := hτ c hc.1 hc.2
    exact ⟨h1, h2, by rw [h3]; exact hc.1⟩
  · intro c hc; simp only [Finset.mem_filter] at hc
    exact hτσ c hc.2.1
  · intro c hc; simp only [Finset.mem_filter] at hc
    exact (hτ c hc.1 hc.2).2.2
  · intro c hc; simp only [Finset.mem_filter] at hc
    rw [hτσ c hc.2.1]

end Edges

section Window

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def up (i : ι) (c : ι → ℕ) : ι → ℕ := Function.update c i (c i + 1)
def dn (i : ι) (c : ι → ℕ) : ι → ℕ := Function.update c i (c i - 1)

/-- The retained window: configurations with at most four quanta in total. -/
def W4 : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range 5).filter (fun c => ∑ i, c i ≤ 4)

theorem sum_update' (c : ι → ℕ) (j : ι) (x : ℕ) :
    ∑ i, Function.update c j x i + c j = ∑ i, c i + x := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.sum_sdiff (Finset.subset_univ {j}) (f := c)]
  simp; ring

theorem le_sum_coord (c : ι → ℕ) (j : ι) : c j ≤ ∑ i, c i :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (c i)) (Finset.mem_univ j)

theorem mem_W4 (c : ι → ℕ) : c ∈ W4 ↔ ∑ i, c i ≤ 4 := by
  simp only [W4, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨fun i => by have := le_sum_coord c i; omega, h⟩

theorem coord_le_W4 {c : ι → ℕ} (hc : c ∈ W4) (j : ι) : c j ≤ 4 :=
  (le_sum_coord c j).trans ((mem_W4 c).mp hc)

theorem up_apply (i : ι) (c : ι → ℕ) : up i c i = c i + 1 := by simp [up]
theorem dn_apply (i : ι) (c : ι → ℕ) : dn i c i = c i - 1 := by simp [dn]
theorem up_ne (i j : ι) (h : j ≠ i) (c : ι → ℕ) : up i c j = c j := by simp [up, h]
theorem dn_ne (i j : ι) (h : j ≠ i) (c : ι → ℕ) : dn i c j = c j := by simp [dn, h]

theorem sum_up (i : ι) (c : ι → ℕ) : ∑ k, up i c k = ∑ k, c k + 1 := by
  have := sum_update' c i (c i + 1); simp only [up]; omega
theorem sum_dn (i : ι) (c : ι → ℕ) (h : 1 ≤ c i) : ∑ k, dn i c k + 1 = ∑ k, c k := by
  have := sum_update' c i (c i - 1); simp only [dn]; omega

theorem dn_up (i : ι) (c : ι → ℕ) : dn i (up i c) = c := by
  funext k; by_cases h : k = i
  · subst h; simp [up, dn]
  · simp [up, dn, h]
theorem up_dn (i : ι) (c : ι → ℕ) (h : 1 ≤ c i) : up i (dn i c) = c := by
  funext k; by_cases hk : k = i
  · subst hk; simp [up, dn]; omega
  · simp [up, dn, hk]

theorem dn_mem {c : ι → ℕ} (hc : c ∈ W4) (i : ι) (h : 1 ≤ c i) : dn i c ∈ W4 := by
  rw [mem_W4] at hc ⊢; have := sum_dn i c h; omega

/-- Weights of the ladder edges. -/
noncomputable def tseq : ℕ → ℝ
  | 0 => 1 | 1 => 5 / 3 | 2 => 9 / 5 | 3 => 4 / 3 | _ => 1

theorem tseq_pos (k : ℕ) : 0 < tseq k := by
  rcases k with _ | _ | _ | _ | k <;> simp [tseq] <;> norm_num

theorem tseq_coeff (k : ℕ) (hk : k ≤ 4) :
    (if k ≤ 3 then tseq k else 0) + (if 1 ≤ k then (k : ℝ) / tseq (k - 1) else 0) ≤ 3 := by
  interval_cases k <;> simp [tseq] <;> norm_num

/-- Kernel of `a_j + a_j†` on the occupation basis. -/
noncomputable def ladK (j : ι) : (ι → ℕ) → (ι → ℕ) → ℝ :=
  edgeK (fun _ => True) (up j) (fun c => Real.sqrt ((c j : ℝ) + 1))

/-- **Compressed coordinate**: `|⟨f, Π(a_j + a_j†)Π f⟩| ≤ 3 |f|²` on the window. -/
theorem ladK_bound (j : ι) (f : (ι → ℕ) → ℝ) :
    |kform W4 (ladK j) f| ≤ 3 * ∑ c ∈ W4, f c ^ 2 := by
  rw [ladK, kform_edge]
  have hb := edge_bound W4 (fun _ => True) (fun c => 1 ≤ c j) (up j) (dn j)
    (fun c => (c j : ℝ) + 1) (fun c => tseq (c j)) (fun c => by positivity) (fun c => tseq_pos _)
    (fun c _ _ _ => by simp [up_apply])
    (fun c hc h1 => ⟨dn_mem hc j h1, trivial, up_dn j c h1⟩) (fun c _ => dn_up j c) f
  refine hb.trans ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum; intro c hc
  have hk := coord_le_W4 hc j
  have hco := tseq_coeff (c j) hk
  have h0 := sq_nonneg (f c)
  by_cases hu : up j c ∈ W4
  · have h3 : c j ≤ 3 := by have := coord_le_W4 hu j; rw [up_apply] at this; omega
    by_cases h1 : 1 ≤ c j
    · have e : ((dn j c j : ℕ) : ℝ) + 1 = (c j : ℝ) := by
        rw [dn_apply]; push_cast [Nat.cast_sub h1]; ring
      simp only [hu, h1, h3, and_self, if_true, true_and, dn_apply] at hco ⊢
      rw [show ((c j - 1 : ℕ) : ℝ) + 1 = (c j : ℝ) by push_cast [Nat.cast_sub h1]; ring]
      nlinarith
    · simp only [hu, h1, h3, and_self, if_true, if_false, true_and] at hco ⊢
      nlinarith
  · by_cases h1 : 1 ≤ c j
    · simp only [hu, h1, and_false, if_true, if_false, true_and, dn_apply] at hco ⊢
      rw [show ((c j - 1 : ℕ) : ℝ) + 1 = (c j : ℝ) by push_cast [Nat.cast_sub h1]; ring]
      have : (c j : ℝ) / tseq (c j - 1) ≤ 3 := by
        split_ifs at hco <;> linarith [(tseq_pos (c j)).le]
      nlinarith
    · simp [hu, h1]; nlinarith

theorem kform_diag (W : Finset (ι → ℕ)) (d : (ι → ℕ) → ℝ) (f : (ι → ℕ) → ℝ) :
    kform W (fun c c' => if c = c' then d c else 0) f = ∑ c ∈ W, d c * f c ^ 2 := by
  simp only [kform, ite_mul, zero_mul]
  apply Finset.sum_congr rfl; intro c hc
  rw [Finset.sum_ite_eq W c (fun c' => d c * f c * f c')]
  simp [hc]; ring

theorem sum_filter_le (W : Finset (ι → ℕ)) (p : (ι → ℕ) → Prop) [DecidablePred p]
    (g f : (ι → ℕ) → ℝ) {a : ℝ} (ha : 0 ≤ a) (hg : ∀ c ∈ W, p c → g c ≤ a * f c ^ 2) :
    ∑ c ∈ W.filter p, g c ≤ a * ∑ c ∈ W, f c ^ 2 := by
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum; intro c hc
  split_ifs with h
  · exact hg c hc h
  · exact mul_nonneg ha (sq_nonneg _)

/-- Weights of the two-step edges. -/
noncomputable def sseq : ℕ → ℝ
  | 0 => 1 | 1 => 2 | 2 => 4 | _ => 1

theorem sseq_pos (k : ℕ) : 0 < sseq k := by
  rcases k with _ | _ | _ | k <;> simp [sseq] <;> norm_num

theorem sseq_coeff (k : ℕ) (hk : k ≤ 4) :
    (2 * (k : ℝ) + 1) + (if k ≤ 2 then sseq k else 0) +
      (if 2 ≤ k then ((k : ℝ) - 1) * k / sseq (k - 2) else 0) ≤ 12 := by
  interval_cases k <;> simp [sseq] <;> norm_num

/-- Kernel of `(a_j + a_j†)²` compressed to the window. -/
noncomputable def sqK (j : ι) : (ι → ℕ) → (ι → ℕ) → ℝ := fun c c' =>
  (if c = c' then 2 * (c j : ℝ) + 1 else 0) +
    edgeK (fun _ => True) (fun c => up j (up j c))
      (fun c => Real.sqrt (((c j : ℝ) + 1) * ((c j : ℝ) + 2))) c c'

/-- **Compressed squared coordinate**: `|⟨f, Π(a_j + a_j†)²Π f⟩| ≤ 12 |f|²` on the window. -/
theorem sqK_bound (j : ι) (f : (ι → ℕ) → ℝ) :
    |kform W4 (sqK j) f| ≤ 12 * ∑ c ∈ W4, f c ^ 2 := by
  have e : kform W4 (sqK j) f =
      kform W4 (fun c c' => if c = c' then 2 * (c j : ℝ) + 1 else 0) f +
        kform W4 (edgeK (fun _ => True) (fun c => up j (up j c))
          (fun c => Real.sqrt (((c j : ℝ) + 1) * ((c j : ℝ) + 2)))) f :=
    kform_add W4 _ _ f
  rw [e, kform_diag, kform_edge]
  have hb := edge_bound W4 (fun _ => True) (fun c => 2 ≤ c j) (fun c => up j (up j c))
    (fun c => dn j (dn j c)) (fun c => ((c j : ℝ) + 1) * ((c j : ℝ) + 2))
    (fun c => sseq (c j)) (fun c => by positivity) (fun c => sseq_pos _)
    (fun c _ _ _ => by simp [up_apply])
    (fun c hc h2 => ⟨dn_mem (dn_mem hc j (by omega)) j (by rw [dn_apply]; omega), trivial,
      by rw [up_dn j _ (by rw [dn_apply]; omega), up_dn j c (by omega)]⟩)
    (fun c _ => by rw [dn_up, dn_up]) f
  have hd : 0 ≤ ∑ c ∈ W4, (2 * (c j : ℝ) + 1) * f c ^ 2 :=
    Finset.sum_nonneg fun c _ => by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hd]
  refine (add_le_add_right hb _).trans ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_le_sum; intro c hc
  have hk := coord_le_W4 hc j
  have hco := sseq_coeff (c j) hk
  have h0 := sq_nonneg (f c)
  have hA : (if True ∧ up j (up j c) ∈ W4 then sseq (c j) * f c ^ 2 else 0) ≤
      (if c j ≤ 2 then sseq (c j) else 0) * f c ^ 2 := by
    by_cases hu : up j (up j c) ∈ W4
    · have : c j ≤ 2 := by
        have := coord_le_W4 hu j; rw [up_apply, up_apply] at this; omega
      simp [hu, this]
    · simp only [hu, and_false, if_false]; split_ifs <;> nlinarith [(sseq_pos (c j)).le]
  have hB : (if 2 ≤ c j then ((dn j (dn j c) j : ℕ) + 1 : ℝ) * ((dn j (dn j c) j : ℕ) + 2) /
        sseq (dn j (dn j c) j) * f c ^ 2 else 0) =
      (if 2 ≤ c j then ((c j : ℝ) - 1) * c j / sseq (c j - 2) else 0) * f c ^ 2 := by
    split_ifs with h2
    · rw [dn_apply, dn_apply, show c j - 1 - 1 = c j - 2 by omega]
      push_cast [Nat.cast_sub h2]; ring
    · simp
  rw [hB]
  nlinarith [hA]

theorem pair_le_sum (c : ι → ℕ) {i j : ι} (hij : i ≠ j) : c i + c j ≤ ∑ k, c k := by
  rw [← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem ratio_le (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hxy : 0 < x + y) :
    x * y / ((x + y) / 2) ≤ (x + y) / 2 := by
  rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (x - y)]

/-- Kernel of `(a_i + a_i†)(a_j + a_j†)`, `i ≠ j`, compressed to the window: edges raising both
modes and edges raising `i` while lowering `j`. -/
noncomputable def mixK (i j : ι) : (ι → ℕ) → (ι → ℕ) → ℝ := fun c c' =>
  edgeK (fun _ => True) (fun c => up i (up j c))
      (fun c => Real.sqrt (((c i : ℝ) + 1) * ((c j : ℝ) + 1))) c c' +
    edgeK (fun c => 1 ≤ c j) (fun c => up i (dn j c))
      (fun c => Real.sqrt (((c i : ℝ) + 1) * (c j : ℝ))) c c'

/-- **Compressed mixed monomial**: `|⟨f, Π(a_i + a_i†)(a_j + a_j†)Π f⟩| ≤ 12 |f|²`, `i ≠ j`. -/
theorem mixK_bound {i j : ι} (hij : i ≠ j) (f : (ι → ℕ) → ℝ) :
    |kform W4 (mixK i j) f| ≤ 12 * ∑ c ∈ W4, f c ^ 2 := by
  have hji : j ≠ i := fun h => hij h.symm
  have hsum : ∀ c ∈ W4, (c i : ℝ) + c j ≤ 4 := fun c hc => by
    have := (pair_le_sum c hij).trans ((mem_W4 c).mp hc); exact_mod_cast this
  have e : kform W4 (mixK i j) f =
      kform W4 (edgeK (fun _ => True) (fun c => up i (up j c))
        (fun c => Real.sqrt (((c i : ℝ) + 1) * ((c j : ℝ) + 1)))) f +
      kform W4 (edgeK (fun c => 1 ≤ c j) (fun c => up i (dn j c))
        (fun c => Real.sqrt (((c i : ℝ) + 1) * (c j : ℝ)))) f :=
    kform_add W4 _ _ f
  rw [e, kform_edge, kform_edge]
  -- family A: raise both
  have hA := edge_bound W4 (fun _ => True) (fun c => 1 ≤ c i ∧ 1 ≤ c j)
    (fun c => up i (up j c)) (fun c => dn i (dn j c))
    (fun c => ((c i : ℝ) + 1) * ((c j : ℝ) + 1)) (fun c => ((c i : ℝ) + 1 + ((c j : ℝ) + 1)) / 2)
    (fun c => by positivity) (fun c => by positivity)
    (fun c _ _ _ => by simp [up_apply, up_ne i j hji])
    (fun c hc h => ⟨dn_mem (dn_mem hc j h.2) i (by rw [dn_ne j i hij]; exact h.1), trivial, by
      funext k; by_cases hk : k = i
      · subst hk; simp [up, dn, hij]; omega
      · by_cases hk' : k = j
        · subst hk'; simp [up, dn, hk]; omega
        · simp [up, dn, hk, hk']⟩)
    (fun c _ => by
      funext k; by_cases hk : k = i
      · subst hk; simp [up, dn, hij]
      · by_cases hk' : k = j
        · subst hk'; simp [up, dn, hk]
        · simp [up, dn, hk, hk']) f
  -- family B: raise `i`, lower `j`
  have hB := edge_bound W4 (fun c => 1 ≤ c j) (fun c => 1 ≤ c i)
    (fun c => up i (dn j c)) (fun c => dn i (up j c))
    (fun c => ((c i : ℝ) + 1) * (c j : ℝ)) (fun c => ((c i : ℝ) + 1 + (c j : ℝ)) / 2)
    (fun c => by positivity) (fun c => by positivity)
    (fun c _ _ _ => by simp [up_apply])
    (fun c hc h => ⟨by
        have hc' := (mem_W4 c).mp hc
        rw [mem_W4]
        have e1 := sum_dn i (up j c) (by rw [up_ne j i hij]; exact h)
        have e2 := sum_up j c
        omega,
      by rw [dn_ne i j hji, up_apply]; omega, by
      funext k; by_cases hk : k = i
      · subst hk; simp [up, dn, hij]; omega
      · by_cases hk' : k = j
        · subst hk'; simp [up, dn, hk]
        · simp [up, dn, hk, hk']⟩)
    (fun c h => by
      funext k; by_cases hk : k = i
      · subst hk; simp [up, dn, hij]
      · by_cases hk' : k = j
        · subst hk'; simp [up, dn, hk]; omega
        · simp [up, dn, hk, hk']) f
  have b1 : ∑ c ∈ W4.filter (fun c => True ∧ up i (up j c) ∈ W4),
      ((c i : ℝ) + 1 + ((c j : ℝ) + 1)) / 2 * f c ^ 2 ≤ 3 * ∑ c ∈ W4, f c ^ 2 :=
    sum_filter_le _ _ _ _ (by norm_num) fun c hc _ => by
      have := hsum c hc; nlinarith [sq_nonneg (f c)]
  have b2 : ∑ c ∈ W4.filter (fun c => 1 ≤ c i ∧ 1 ≤ c j),
      (((dn i (dn j c) i : ℕ) : ℝ) + 1) * (((dn i (dn j c) j : ℕ) : ℝ) + 1) /
        ((((dn i (dn j c) i : ℕ) : ℝ) + 1 + (((dn i (dn j c) j : ℕ) : ℝ) + 1)) / 2) * f c ^ 2 ≤
      3 * ∑ c ∈ W4, f c ^ 2 :=
    sum_filter_le _ _ _ _ (by norm_num) fun c hc h => by
      have hr := ratio_le (((dn i (dn j c) i : ℕ) : ℝ) + 1) (((dn i (dn j c) j : ℕ) : ℝ) + 1)
        (by positivity) (by positivity) (by positivity)
      have e1 : (((dn i (dn j c) i : ℕ) : ℝ) + 1) = c i := by
        rw [dn_apply, dn_ne j i hij]; push_cast [Nat.cast_sub h.1]; ring
      have e2 : (((dn i (dn j c) j : ℕ) : ℝ) + 1) = c j := by
        rw [dn_ne i j hji, dn_apply]; push_cast [Nat.cast_sub h.2]; ring
      rw [e1, e2] at hr ⊢
      have := hsum c hc
      have hq : (c i : ℝ) * c j / (((c i : ℝ) + c j) / 2) ≤ 3 := by linarith
      nlinarith [sq_nonneg (f c), hq]
  have b3 : ∑ c ∈ W4.filter (fun c => 1 ≤ c j ∧ up i (dn j c) ∈ W4),
      ((c i : ℝ) + 1 + (c j : ℝ)) / 2 * f c ^ 2 ≤ 3 * ∑ c ∈ W4, f c ^ 2 :=
    sum_filter_le _ _ _ _ (by norm_num) fun c hc _ => by
      have := hsum c hc; nlinarith [sq_nonneg (f c)]
  have b4 : ∑ c ∈ W4.filter (fun c => 1 ≤ c i),
      (((dn i (up j c) i : ℕ) : ℝ) + 1) * ((dn i (up j c) j : ℕ) : ℝ) /
        ((((dn i (up j c) i : ℕ) : ℝ) + 1 + ((dn i (up j c) j : ℕ) : ℝ)) / 2) * f c ^ 2 ≤
      3 * ∑ c ∈ W4, f c ^ 2 :=
    sum_filter_le _ _ _ _ (by norm_num) fun c hc h => by
      have hr := ratio_le (((dn i (up j c) i : ℕ) : ℝ) + 1) ((dn i (up j c) j : ℕ) : ℝ)
        (by positivity) (by positivity) (by positivity)
      have e1 : (((dn i (up j c) i : ℕ) : ℝ) + 1) = c i := by
        rw [dn_apply, up_ne j i hij]; push_cast [Nat.cast_sub h]; ring
      have e2 : ((dn i (up j c) j : ℕ) : ℝ) = c j + 1 := by
        rw [dn_ne i j hji, up_apply]; push_cast; ring
      rw [e1, e2] at hr ⊢
      have := hsum c hc
      have hq : (c i : ℝ) * (c j + 1) / (((c i : ℝ) + (c j + 1)) / 2) ≤ 3 := by linarith
      nlinarith [sq_nonneg (f c), hq]
  calc |2 * ∑ c ∈ W4.filter (fun c => True ∧ up i (up j c) ∈ W4),
          Real.sqrt (((c i : ℝ) + 1) * ((c j : ℝ) + 1)) * f c * f (up i (up j c)) +
        2 * ∑ c ∈ W4.filter (fun c => 1 ≤ c j ∧ up i (dn j c) ∈ W4),
          Real.sqrt (((c i : ℝ) + 1) * (c j : ℝ)) * f c * f (up i (dn j c))|
      ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hA hB
    _ ≤ 12 * ∑ c ∈ W4, f c ^ 2 := by linarith

/-- Configurations of the window, as an index type. -/
abbrev Win (ι : Type*) [Fintype ι] [DecidableEq ι] := {c : ι → ℕ // c ∈ (W4 : Finset (ι → ℕ))}

/-- The matrix of a kernel on the window. -/
def winMat (K : (ι → ℕ) → (ι → ℕ) → ℝ) : Matrix (Win ι) (Win ι) ℝ := fun c c' => K c.1 c'.1

/-- Extension by zero of a vector on the window. -/
noncomputable def ext (v : Win ι → ℝ) (c : ι → ℕ) : ℝ := if h : c ∈ W4 then v ⟨c, h⟩ else 0

theorem sum_win (g : (ι → ℕ) → ℝ) : ∑ c : Win ι, g c.1 = ∑ c ∈ W4, g c :=
  (Finset.sum_subtype W4 (fun _ => Iff.rfl) g).symm

theorem winMat_form (K : (ι → ℕ) → (ι → ℕ) → ℝ) (v : Win ι → ℝ) :
    v ⬝ᵥ (winMat K *ᵥ v) = kform W4 K (ext v) := by
  have hv : ∀ c : Win ι, v c = ext v c.1 := fun c => by simp [ext, c.2]
  simp only [dotProduct, mulVec, winMat, kform, Finset.mul_sum]
  rw [← sum_win]
  apply Finset.sum_congr rfl; intro c _
  rw [← sum_win (fun c' => K c.1 c' * ext v c.1 * ext v c')]
  apply Finset.sum_congr rfl; intro c' _
  rw [hv c, hv c']; ring

theorem win_norm (v : Win ι → ℝ) : v ⬝ᵥ v = ∑ c ∈ W4, ext v c ^ 2 := by
  have hv : ∀ c : Win ι, v c = ext v c.1 := fun c => by simp [ext, c.2]
  simp only [dotProduct]
  rw [← sum_win]; apply Finset.sum_congr rfl; intro c _; rw [hv c]; ring

theorem winMat_herm (K : (ι → ℕ) → (ι → ℕ) → ℝ) (hK : ∀ c c', K c c' = K c' c) :
    (winMat K).IsHermitian := by
  ext c c'; simp [winMat, hK]

theorem edgeK_symm {X : Type*} [DecidableEq X] (P : X → Prop) [DecidablePred P] (σ : X → X)
    (w : X → ℝ) (c c' : X) : edgeK P σ w c c' = edgeK P σ w c' c := by
  simp only [edgeK]; ring

theorem ladK_symm (j : ι) (c c' : ι → ℕ) : ladK j c c' = ladK j c' c := edgeK_symm _ _ _ _ _

theorem sqK_symm (j : ι) (c c' : ι → ℕ) : sqK j c c' = sqK j c' c := by
  simp only [sqK, edgeK_symm _ _ _ c c']
  by_cases h : c = c'
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem mixK_symm (i j : ι) (c c' : ι → ℕ) : mixK i j c c' = mixK i j c' c := by
  simp only [mixK, edgeK_symm _ _ _ c c']

/-- The kernel of a degree-two monomial `u_i u_j` of the retained coordinates. -/
noncomputable def pairK (p : ι × ι) : (ι → ℕ) → (ι → ℕ) → ℝ :=
  if p.1 = p.2 then sqK p.1 else mixK p.1 p.2

theorem pairK_symm (p : ι × ι) (c c' : ι → ℕ) : pairK p c c' = pairK p c' c := by
  unfold pairK; split_ifs
  · exact sqK_symm _ _ _
  · exact mixK_symm _ _ _ _

theorem pairK_bound (p : ι × ι) (f : (ι → ℕ) → ℝ) :
    |kform W4 (pairK p) f| ≤ 12 * ∑ c ∈ W4, f c ^ 2 := by
  unfold pairK; split_ifs with h
  · exact sqK_bound _ f
  · exact mixK_bound h f

/-- Eigenvalues from a form bound. -/
theorem eig_of_form {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℝ)
    (hA : A.IsHermitian) {a : ℝ} (hf : ∀ v : d → ℝ, |v ⬝ᵥ (A *ᵥ v)| ≤ a * (v ⬝ᵥ v)) (k : d) :
    |hA.eigenvalues k| ≤ a := by
  set b := hA.eigenvectorBasis k
  have hv := hA.mulVec_eigenvectorBasis k
  have hn : (⇑b : d → ℝ) ⬝ᵥ ⇑b = 1 := by
    have h1 : ‖b‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    have h2 := @real_inner_self_eq_norm_sq _ _ _ b
    rw [h1, one_pow] at h2
    rw [← h2, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have := hf ⇑b
  rw [hv, dotProduct_smul, hn] at this
  simpa using this

/-- **Window bound of a retained coordinate**: `u_j = σ (a_j + a_j†)`, `σ² = U₂`, has eigenvalues
of modulus at most `3 U₂^{1/2}` on the window. -/
theorem coord_eig {U : ℝ} (hU : 0 ≤ U) (j : ι)
    (h : (Real.sqrt U • winMat (ladK j) : Matrix (Win ι) (Win ι) ℝ).IsHermitian) (k : Win ι) :
    |h.eigenvalues k| ≤ 3 * Real.sqrt U :=
  eig_of_form _ h (fun v => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg U),
      winMat_form, win_norm]
    have := ladK_bound j (ext v)
    nlinarith [Real.sqrt_nonneg U]) k

/-- **Window bound of a degree-two monomial**: `u_i u_j = U₂ (a_i + a_i†)(a_j + a_j†)` has
eigenvalues of modulus at most `12 U₂` on the window. -/
theorem pair_eig {U : ℝ} (hU : 0 ≤ U) (p : ι × ι)
    (h : (U • winMat (pairK p) : Matrix (Win ι) (Win ι) ℝ).IsHermitian) (k : Win ι) :
    |h.eigenvalues k| ≤ 12 * U :=
  eig_of_form _ h (fun v => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hU,
      winMat_form, win_norm]
    have := pairK_bound p (ext v)
    nlinarith) k

theorem coord_herm (U : ℝ) (j : ι) :
    (Real.sqrt U • winMat (ladK j) : Matrix (Win ι) (Win ι) ℝ).IsHermitian :=
  by ext c c'; simp [winMat, ladK_symm j]

theorem pair_herm (U : ℝ) (p : ι × ι) :
    (U • winMat (pairK p) : Matrix (Win ι) (Win ι) ℝ).IsHermitian :=
  by ext c c'; simp [winMat, pairK_symm p]

end Window

end QEG.Gravity.RetainedWindow
