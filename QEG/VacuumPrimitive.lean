module

public import QEG.Vacuum
public import QEG.Generation

@[expose] public section

/-!
# QEG, Paper I, Section 8.3: the vacuum is the primitive state

Candidate states: centred quasi-free states with covariance `T = I + 2N`, `N` an
invariant occupation operator (commuting with the flow and the polarization return,
symmetric for the positive form) with occupations `n± ≥ 0` on the helicity planes.
Their grade is the number of nonzero occupations: how many data the state records.
A grade is determined when the data of the stage fix a single candidate of that grade
(principle of generation: a value supplied by no datum is excluded).

* `determined_iff`: only grade `0` is determined. The vacuum is the unique candidate of
  grade `0`; grades `1` and `2` carry a continuum of occupations; higher grades are
  empty.
* `vacuumClosure`: the closure grading of candidate states, with the factor property
  derived from `determined_iff`.
* `vacuum_is_primitive`: a primitive candidate (Theorem 3.8) has `N = 0`: `T = I`.
-/

namespace QEG.VacuumPrimitive

open Matrix QEG.Vacuum

variable {k : ℝ}

/-- An invariant occupation operator. -/
def Invariant (k : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  N * Jm k = Jm k * N ∧ N * Km = Km * N ∧ (Gm k * N)ᵀ = Gm k * N

/-- A candidate state: invariant, with nonnegative occupations. -/
def Candidate (k : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Invariant k N ∧ 0 ≤ occ k N 1 ∧ 0 ≤ occ k N (-1)

/-- The grade: the number of nonzero occupations recorded by the state. -/
noncomputable def grade (k : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) : ℕ :=
  by classical exact (if occ k N 1 = 0 then 0 else 1) + (if occ k N (-1) = 0 then 0 else 1)

/-- The candidate with occupations `n₊`, `n₋`. -/
noncomputable def mk (k np nm : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((np + nm) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + ((np - nm) / (2 * k)) • Lm k

theorem mk_invariant (k np nm : ℝ) : Invariant k (mk k np nm) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mk, Jm, Km, Lm, Gm, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
      Matrix.vecMul, dotProduct, Matrix.transpose_apply] <;> ring

theorem occ_mk (hk : k ≠ 0) (np nm : ℝ) : occ k (mk k np nm) 1 = np ∧ occ k (mk k np nm) (-1) = nm := by
  constructor <;> simp [occ, mk, Lm, Matrix.one_apply] <;> field_simp <;> ring

theorem grade_le (N : Matrix (Fin 4) (Fin 4) ℝ) : grade k N ≤ 2 := by
  unfold grade; split_ifs <;> simp

/-- **Only grade `0` is determined.** -/
theorem determined_iff (hk : k ≠ 0) (g : ℕ) :
    (∃! N, Candidate k N ∧ grade k N = g) ↔ g = 0 := by
  constructor
  · rintro ⟨N, ⟨hN, hg⟩, huniq⟩
    by_contra hne
    have hg2 : g ≤ 2 := hg ▸ grade_le N
    -- two distinct candidates of the same grade
    have hgr : ∀ np nm : ℝ, 0 ≤ np → 0 ≤ nm → Candidate k (mk k np nm) := by
      intro np nm h1 h2
      exact ⟨mk_invariant k np nm, by rw [(occ_mk hk np nm).1]; exact h1,
        by rw [(occ_mk hk np nm).2]; exact h2⟩
    have hgrade : ∀ np nm : ℝ, grade k (mk k np nm) =
        (if np = 0 then 0 else 1) + (if nm = 0 then 0 else 1) := by
      intro np nm; unfold grade; rw [(occ_mk hk np nm).1, (occ_mk hk np nm).2]
    have hne_mk : ∀ a b c d : ℝ, a ≠ c → mk k a b ≠ mk k c d := by
      intro a b c d hac heq
      have := congrArg (fun M => occ k M 1) heq
      simp only [(occ_mk hk a b).1, (occ_mk hk c d).1] at this
      exact hac this
    interval_cases g
    · exact hne rfl
    · have e1 := huniq (mk k 1 0) ⟨hgr 1 0 (by norm_num) le_rfl, by rw [hgrade]; simp⟩
      have e2 := huniq (mk k 2 0) ⟨hgr 2 0 (by norm_num) le_rfl, by rw [hgrade]; simp⟩
      exact hne_mk 1 0 2 0 (by norm_num) (e1.trans e2.symm)
    · have e1 := huniq (mk k 1 1) ⟨hgr 1 1 (by norm_num) (by norm_num), by rw [hgrade]; simp⟩
      have e2 := huniq (mk k 2 2) ⟨hgr 2 2 (by norm_num) (by norm_num), by rw [hgrade]; simp⟩
      exact hne_mk 1 1 2 2 (by norm_num) (e1.trans e2.symm)
  · rintro rfl
    refine ⟨0, ⟨⟨⟨by simp, by simp, by simp⟩, by simp [occ], by simp [occ]⟩, by simp [grade, occ]⟩, ?_⟩
    rintro N ⟨⟨⟨h1, h2, h3⟩, -, -⟩, hg⟩
    have hp : occ k N 1 = 0 := by
      by_contra h; unfold grade at hg; split_ifs at hg <;> simp_all
    have hm : occ k N (-1) = 0 := by
      by_contra h; unfold grade at hg; split_ifs at hg <;> simp_all
    exact (vacuum_unique k hk N h1 h2 h3 hp hm).1

/-- **The closure grading of candidate states.** Grade `0` is closed (the vacuum
realizes it); a grade is determined when the stage fixes a unique candidate of that
grade; the factor property is derived from `determined_iff`. -/
noncomputable def vacuumClosure (k : ℝ) (hk : k ≠ 0) : ClosureGrading (Matrix (Fin 4) (Fin 4) ℝ) where
  grade := grade k
  closed := fun g => g = 0
  determined := fun g => ∃! N, Candidate k N ∧ grade k N = g
  factor := by
    intro g g' hg hlt hdet
    have := (determined_iff hk g').mp hdet
    omega

/-- **The represented state is the vacuum (Theorem 3.8 applied to states).** A
primitive candidate has `N = 0`, i.e. covariance `T = I`. -/
theorem vacuum_is_primitive (hk : k ≠ 0) (N : Matrix (Fin 4) (Fin 4) ℝ) (hN : Candidate k N)
    (hprim : (vacuumClosure k hk).Primitive N) : N = 0 := by
  have hle : (vacuumClosure k hk).grade N ≤ 0 := (vacuumClosure k hk).primitive_le hprim rfl
  have hg : grade k N = 0 := Nat.le_zero.mp hle
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := hN
  have hp : occ k N 1 = 0 := by
    by_contra h; unfold grade at hg; split_ifs at hg <;> simp_all
  have hm : occ k N (-1) = 0 := by
    by_contra h; unfold grade at hg; split_ifs at hg <;> simp_all
  exact (vacuum_unique k hk N h1 h2 h3 hp hm).1

/-- The vacuum is primitive (non-vacuity). -/
theorem vacuum_primitive_witness (hk : k ≠ 0) : (vacuumClosure k hk).Primitive 0 := by
  refine ⟨by show grade k 0 = 0; simp [grade, occ], ?_⟩
  show ∃! N, Candidate k N ∧ grade k N = grade k 0
  have : grade k 0 = 0 := by simp [grade, occ]
  rw [this]
  exact (determined_iff hk 0).mpr rfl

end QEG.VacuumPrimitive
