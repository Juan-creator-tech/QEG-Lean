module

public import QEG.Readings
public import QEG.Master
public import QEG.VacuumPrimitive

@[expose] public section

/-!
# QEG, Paper I: the pole and vacuum gradings with the derived reading of "determined"

`Readings` derived that a grade is determined exactly when the congruence class of
each of its realizations is fixed by a finite record of distinctions
(`DeterminedByRecords`). Here the two gradings that still used a reading of their own
are rebuilt on it, with no grading hypothesis:

* `undetermined_of_invariant`: a value that every automorphism preserves and that runs
  over a continuum on the realizations of a grade leaves the grade undetermined
  (Proposition 3.7 in its formal form: a coupling cannot be fixed by finite records).
* Section 6: on nonzero zeros acted on by positive dilations, a grade is determined
  exactly when it has at most one zero (`pole_determined_iff`); `poleClosureDerived`,
  `one_pole_derived`.
* Section 8.3: on centred quasi-free states, at every stage whose automorphisms
  preserve the recorded flow and polarization, a grade is determined exactly when it
  is the vacuum grade (`vacuum_determined_iff`); `vacuumClosureDerived`,
  `vacuum_primitive_derived`.
-/

namespace QEG.Readings

open Cardinal

/-! ## A continuum of invariant values leaves a grade undetermined -/

theorem not_countable_ne_zero : ¬ {r : ℝ | r ≠ 0}.Countable := by
  intro h
  apply not_countable_real
  have : (Set.univ : Set ℝ) = insert 0 {r | r ≠ 0} := by
    ext r; by_cases hr : r = 0 <;> simp [hr]
  rw [this]; exact h.insert 0

theorem not_countable_pos : ¬ (Set.Ioi (0 : ℝ)).Countable := by
  intro h
  apply not_countable_real
  have : (Set.univ : Set ℝ) = Real.log '' Set.Ioi 0 := by
    ext r
    simp only [Set.mem_univ, Set.mem_image, Set.mem_Ioi, true_iff]
    exact ⟨Real.exp r, Real.exp_pos r, Real.log_exp r⟩
  rw [this]; exact h.image _

variable {G : Type*} [Group G] {A : Type*} [MulAction G A]

/-- With countably many classes, an invariant value takes countably many values on
the realizations of the grade. -/
theorem invariant_image_countable {B : Type*} (S : Stage G) {Cand : Set A} (f : A → B)
    (hf : ∀ g ∈ S.Aut, ∀ a ∈ Cand, f (g • a) = f a) (h : CountableClasses S Cand) :
    (f '' Cand).Countable := by
  obtain ⟨s, hs, hc⟩ := h
  apply (hs.image f).mono
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨x, hx, g, hg, rfl⟩ := hc a ha
  refine ⟨x, hx, ?_⟩
  have := hf g⁻¹ (S.Aut.inv_mem hg) (g • x) ha
  rw [inv_smul_smul] at this
  exact this

/-- **A coupling leaves the grade undetermined.** If an invariant value runs over an
uncountable set of reals on the realizations of a grade, no finite record fixes their
classes. -/
theorem undetermined_of_invariant [Nonempty A] (S : Stage G) {Cand : Set A} (f : A → ℝ)
    (hf : ∀ g ∈ S.Aut, ∀ a ∈ Cand, f (g • a) = f a) {U : Set ℝ} (hU : ¬ U.Countable)
    (hcov : U ⊆ f '' Cand) : ¬ DeterminedByRecords S Cand := by
  rintro ⟨-, hrec⟩
  exact hU ((invariant_image_countable S f hf
    ((fixedByRecords_iff_countable S Cand).mp hrec)).mono hcov)

/-! ## Section 6: nonzero zeros under positive dilations -/

section Pole

/-- The nonzero zeros of a symbol, listed. -/
@[ext] structure Zeros where
  zs : List ℝ

/-- Dilations scale every zero. -/
instance instZerosAction : MulAction ℝˣ Zeros where
  smul u z := ⟨List.map (fun x => (u : ℝ) * x) z.zs⟩
  one_smul z := by
    obtain ⟨l⟩ := z
    show (⟨List.map (fun x => ((1 : ℝˣ) : ℝ) * x) l⟩ : Zeros) = ⟨l⟩
    simp
  mul_smul u v z := by
    obtain ⟨l⟩ := z
    show (⟨List.map (fun x => ((u * v : ℝˣ) : ℝ) * x) l⟩ : Zeros) =
      ⟨List.map (fun x => (u : ℝ) * x) (List.map (fun x => (v : ℝ) * x) l)⟩
    rw [List.map_map]
    congr 2; funext x; simp [mul_assoc]

@[simp] theorem smul_zs (u : ℝˣ) (z : Zeros) :
    (u • z).zs = List.map (fun x => (u : ℝ) * x) z.zs := rfl

/-- The unmarked substrate records no length, so the positive dilations are
automorphisms of its data. -/
noncomputable def dilationStage : Stage ℝˣ := ⟨Units.posSubgroup ℝ⟩

/-- The realizations of the grade `n`: `n` nonzero zeros. -/
def poleCand (n : ℕ) : Set Zeros := {z | z.zs.length = n ∧ ∀ x ∈ z.zs, x ≠ 0}

/-- The ratio of the first two zeros. -/
noncomputable def ratio (z : Zeros) : ℝ := z.zs.getD 1 0 / z.zs.getD 0 1

theorem ratio_invariant (u : ℝˣ) (z : Zeros) (hz : z ∈ poleCand n) (hn : 2 ≤ n) :
    ratio (u • z) = ratio z := by
  obtain ⟨hl, hnz⟩ := hz
  obtain ⟨l⟩ := z
  simp only at hl hnz
  match l, hl, hnz with
  | z₀ :: z₁ :: rest, _, hnz =>
    have h0 : z₀ ≠ 0 := hnz z₀ (by simp)
    have hu : (u : ℝ) ≠ 0 := u.ne_zero
    simp only [ratio, smul_zs, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
    field_simp
  | [], hl, _ => simp at hl; omega
  | [_], hl, _ => simp at hl; omega

theorem poleCand_nonempty (n : ℕ) : (poleCand n).Nonempty :=
  ⟨⟨List.replicate n 1⟩, by simp [poleCand, List.mem_replicate]⟩

/-- **Section 6, determined grades derived.** A grade of nonzero zeros is determined
exactly when it has at most one zero: one zero is fixed by its sign, two or more zeros
carry their ratio, a continuous invariant. -/
theorem pole_determined_iff (n : ℕ) : DeterminedByRecords dilationStage (poleCand n) ↔ n ≤ 1 := by
  haveI : Nonempty Zeros := ⟨⟨[]⟩⟩
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    refine undetermined_of_invariant dilationStage ratio
      (fun g _ a ha => ratio_invariant g a ha hn) not_countable_ne_zero ?_ h
    intro r hr
    refine ⟨⟨1 :: r :: List.replicate (n - 2) 1⟩, ⟨?_, ?_⟩, ?_⟩
    · simp; omega
    · intro x hx
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨-, rfl⟩
      · norm_num
      · exact hr
      · norm_num
    · simp [ratio]
  · intro hn
    refine ⟨poleCand_nonempty n, (fixedByRecords_iff_countable _ _).mpr ?_⟩
    refine ⟨{⟨[]⟩, ⟨[1]⟩, ⟨[-1]⟩}, by simp, ?_⟩
    rintro ⟨l⟩ ⟨hl, hnz⟩
    simp only at hl hnz
    interval_cases n
    · match l, hl with
      | [], _ => exact ⟨⟨[]⟩, by simp, 1, Subgroup.one_mem _, one_smul _ _⟩
    · match l, hl, hnz with
      | [x], _, hnz =>
        have hx : x ≠ 0 := hnz x (by simp)
        rcases lt_or_gt_of_ne hx with h | h
        · refine ⟨⟨[-1]⟩, by simp, Units.mk0 (-x) (by linarith), ?_, ?_⟩
          · show (0 : ℝ) < ((Units.mk0 (-x) _ : ℝˣ) : ℝ); simp; linarith
          · ext1; simp
        · refine ⟨⟨[1]⟩, by simp, Units.mk0 x hx, ?_, ?_⟩
          · show (0 : ℝ) < ((Units.mk0 x hx : ℝˣ) : ℝ); simpa using h
          · ext1; simp

/-- **The pole grading, derived.** Grade `1` is closed; a grade is determined when
finite records fix its classes; the factor property is `pole_determined_iff`. -/
def poleClosureDerived : ClosureGrading Zeros where
  grade := fun z => z.zs.length
  closed := fun k => k = 1
  determined := fun n => DeterminedByRecords dilationStage (poleCand n)
  factor := by
    intro k k' hk hlt hdet
    have := (pole_determined_iff k').mp hdet
    omega

/-- **Proposition 6.1, with no grading hypothesis.** A primitive realization with at
least one zero has exactly one. -/
theorem one_pole_derived (z : Zeros) (hprim : poleClosureDerived.Primitive z)
    (hnt : 1 ≤ z.zs.length) : z.zs.length = 1 := by
  have := poleClosureDerived.primitive_le hprim (k := 1) rfl
  exact le_antisymm this hnt

/-- One nonzero zero is primitive (non-vacuity). -/
theorem one_pole_derived_witness : poleClosureDerived.Primitive ⟨[1]⟩ :=
  ⟨rfl, (pole_determined_iff 1).mpr le_rfl⟩

end Pole

/-! ## Section 8.3: the vacuum grade -/

section Vacuum

open Matrix QEG.Vacuum QEG.VacuumPrimitive

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Covariances, acted on by the invertible linear maps of the phase plane. -/
@[ext] structure Cov where
  m : M4

instance : MulAction M4ˣ Cov where
  smul g N := ⟨(g : M4) * N.m * ((g⁻¹ : M4ˣ) : M4)⟩
  one_smul N := by ext1; show (1 : M4) * N.m * 1 = N.m; simp
  mul_smul g h N := by
    ext1
    show ((g * h : M4ˣ) : M4) * N.m * (((g * h)⁻¹ : M4ˣ) : M4) =
      (g : M4) * ((h : M4) * N.m * ((h⁻¹ : M4ˣ) : M4)) * ((g⁻¹ : M4ˣ) : M4)
    simp [_root_.mul_inv_rev, Matrix.mul_assoc]

@[simp] theorem smul_m (g : M4ˣ) (N : Cov) : (g • N).m = (g : M4) * N.m * ((g⁻¹ : M4ˣ) : M4) := rfl

/-- The automorphisms of the recorded data preserve the recorded flow and polarization. -/
def PreservesData (k : ℝ) (S : Stage M4ˣ) : Prop :=
  ∀ g ∈ S.Aut, (g : M4) * Jm k = Jm k * g ∧ (g : M4) * Km = Km * g

/-- The candidate states of grade `g`. -/
def vacCand (k : ℝ) (g : ℕ) : Set Cov :=
  {N | Candidate k N.m ∧ VacuumPrimitive.grade k N.m = g}

/-- Every automorphism of the data fixes every invariant covariance. -/
theorem fixes_invariant (hk : k ≠ 0) {S : Stage M4ˣ} (hS : PreservesData k S) {h : M4ˣ}
    (hh : h ∈ S.Aut) {N : Cov} (hN : Invariant k N.m) : h • N = N := by
  obtain ⟨hJ, hK⟩ := hS h hh
  have hL : (h : M4) * Lm k = Lm k * h := by
    have hLJK : Lm k = -(Jm k * Km) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Lm, Jm, Km, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hLJK, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hJ, Matrix.mul_assoc, hK,
      Matrix.mul_assoc]
  have hform := invariant_form k N.m hN.1 hN.2.1 hN.2.2
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hcomm : (h : M4) * N.m = N.m * h := by
    have e : (h : M4) * (k ^ 2 • N.m) = (k ^ 2 • N.m) * h := by
      rw [hform, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, hL, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.mul_smul, Matrix.smul_mul] at e
    exact smul_right_injective _ hk2 e
  ext1
  rw [smul_m, hcomm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- The total occupation. -/
noncomputable def totalOcc (k : ℝ) (N : Cov) : ℝ := occ k N.m 1 + occ k N.m (-1)

/-- **Section 8.3, determined grades derived.** At every stage whose automorphisms
preserve the recorded flow and polarization, a grade of candidate states is determined
exactly when it is the vacuum grade: grades `1` and `2` carry a continuum of
occupations, higher grades have no candidate. -/
theorem vacuum_determined_iff (hk : k ≠ 0) {S : Stage M4ˣ} (hS : PreservesData k S) (g : ℕ) :
    DeterminedByRecords S (vacCand k g) ↔ g = 0 := by
  have : Nonempty Cov := ⟨⟨0⟩⟩
  have hcand : ∀ np nm : ℝ, 0 ≤ np → 0 ≤ nm → Candidate k (mk k np nm) := fun np nm h1 h2 =>
    ⟨mk_invariant k np nm, by rw [(occ_mk hk np nm).1]; exact h1,
      by rw [(occ_mk hk np nm).2]; exact h2⟩
  have hgrade : ∀ np nm : ℝ, VacuumPrimitive.grade k (mk k np nm) =
      (if np = 0 then 0 else 1) + (if nm = 0 then 0 else 1) := by
    intro np nm; unfold VacuumPrimitive.grade; rw [(occ_mk hk np nm).1, (occ_mk hk np nm).2]
  have hinv : ∀ h ∈ S.Aut, ∀ N ∈ vacCand k g, totalOcc k (h • N) = totalOcc k N := by
    intro h hh N hN
    rw [fixes_invariant hk hS hh hN.1.1]
  constructor
  · intro hdet
    by_contra hg
    have hg2 : g ≤ 2 := by
      obtain ⟨N, -, hN⟩ := hdet.1
      exact hN ▸ grade_le N.m
    interval_cases g
    · exact hg rfl
    · refine undetermined_of_invariant S (totalOcc k) hinv not_countable_pos ?_ hdet
      intro r hr
      have hr' : (0 : ℝ) < r := hr
      refine ⟨⟨mk k r 0⟩, ⟨hcand r 0 hr'.le le_rfl, by rw [hgrade]; simp [hr'.ne']⟩, ?_⟩
      simp [totalOcc, (occ_mk hk r 0).1, (occ_mk hk r 0).2]
    · refine undetermined_of_invariant S (totalOcc k) hinv not_countable_pos ?_ hdet
      intro r hr
      have hr' : (0 : ℝ) < r := hr
      refine ⟨⟨mk k (r / 2) (r / 2)⟩, ⟨hcand _ _ (by linarith) (by linarith),
        by rw [hgrade]; simp [hr'.ne']⟩, ?_⟩
      simp only [totalOcc, (occ_mk hk _ _).1, (occ_mk hk _ _).2]; ring
  · rintro rfl
    obtain ⟨N₀, hN₀, huniq⟩ := (determined_iff hk 0).mpr rfl
    refine ⟨⟨⟨N₀⟩, hN₀⟩, (fixedByRecords_iff_countable _ _).mpr
      ⟨{(⟨N₀⟩ : Cov)}, Set.countable_singleton _, ?_⟩⟩
    intro a ha
    refine ⟨⟨N₀⟩, rfl, 1, S.Aut.one_mem, ?_⟩
    rw [one_smul]; ext1; exact (huniq a.m ha).symm

/-- **The vacuum closure grading, derived.** -/
noncomputable def vacuumClosureDerived (k : ℝ) (hk : k ≠ 0) (S : Stage M4ˣ)
    (hS : PreservesData k S) : ClosureGrading Cov where
  grade := fun N => VacuumPrimitive.grade k N.m
  closed := fun g => g = 0
  determined := fun g => DeterminedByRecords S (vacCand k g)
  factor := by
    intro g g' hg hlt hdet
    have := (vacuum_determined_iff hk hS g').mp hdet
    omega

/-- **The represented state is the vacuum, with the derived reading.** -/
theorem vacuum_primitive_derived (hk : k ≠ 0) {S : Stage M4ˣ} (hS : PreservesData k S)
    (N : Cov) (hN : Candidate k N.m) (hprim : (vacuumClosureDerived k hk S hS).Primitive N) :
    N.m = 0 := by
  have hle := (vacuumClosureDerived k hk S hS).primitive_le hprim (k := 0) rfl
  have hg : VacuumPrimitive.grade k N.m = 0 := Nat.le_zero.mp hle
  obtain ⟨_, -, huniq⟩ := (determined_iff hk 0).mpr rfl
  have h0 : Candidate k (0 : M4) ∧ VacuumPrimitive.grade k (0 : M4) = 0 :=
    ⟨⟨⟨by simp, by simp, by simp⟩, by simp [occ], by simp [occ]⟩,
      by simp [VacuumPrimitive.grade, occ]⟩
  exact (huniq N.m ⟨hN, hg⟩).trans (huniq 0 h0).symm

theorem trivialStage_preserves (k : ℝ) : PreservesData k ⟨⊥⟩ := by
  intro g hg; rw [Subgroup.mem_bot] at hg; subst hg; simp

/-- The trivial stage preserves the data, and the vacuum is primitive (non-vacuity). -/
theorem vacuum_primitive_derived_witness (hk : k ≠ 0) :
    (vacuumClosureDerived k hk ⟨⊥⟩ (trivialStage_preserves k)).Primitive ⟨0⟩ := by
  have hg0 : VacuumPrimitive.grade k (0 : M4) = 0 := by simp [VacuumPrimitive.grade, occ]
  refine ⟨hg0, ?_⟩
  show DeterminedByRecords _ (vacCand k (VacuumPrimitive.grade k (0 : M4)))
  rw [hg0]
  exact (vacuum_determined_iff hk (trivialStage_preserves k) 0).mpr rfl

end Vacuum

end QEG.Readings
