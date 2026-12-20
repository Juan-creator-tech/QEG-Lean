module

public import QEG.Principle.Instances
public import QEG.Coeffs

/-!
# The selected identifications at the stages of single substrates

The identifications selected by a closure predicate are restated at stages of single substrates,
so that the stage on which the predicate is read comes from the clauses of the principle.

* `poleSubstrate`: the zeros of a primitive response carry no recorded scale; every stage has all
  nonzero dilations as automorphisms. A grade of zeros with at least one zero is determined by
  records at such a stage exactly when it has one zero (`one_pole_selected_substrate`).
* `vacuumSubstrate`: before the first change nothing is recorded, afterwards the flow and the
  polarization. The stages after the first change preserve the recorded data, and the vacuum is
  selected there (`vacuum_selected_substrate`).
* `transverseSubstrate`: the transverse block records no direction, so every rotation is an
  automorphism. A persistent return physical at a stage of it exists exactly in transverse
  dimension `2` (`return_selected_substrate`).
* `regionSubstrate`: the regions of one carrier are relabellings of one another. An assignment of
  action units physical at a stage is constant, so one action unit is forced
  (`action_unit_forced_substrate`).
-/

@[expose] public section

namespace QEG.Principle

open QEG.Readings

/-! ## Determination is monotone in the automorphism group -/

theorem determinedByRecords_mono {G : Type*} [Group G] {A : Type*} [MulAction G A]
    {S S' : Stage G} (h : S.Aut ≤ S'.Aut) {Cand : Set A} (hd : DeterminedByRecords S Cand) :
    DeterminedByRecords S' Cand := by
  obtain ⟨hne, read, hr⟩ := hd
  exact ⟨hne, read, fun a ha => by
    obtain ⟨w, g, hg, e⟩ := hr a ha
    exact ⟨w, g, h hg, e⟩⟩

/-! ## One pole -/

section Pole

/-- At any stage containing the positive dilations, a grade of nonzero zeros is determined by
records exactly when it has at most one zero. -/
theorem pole_determined_iff_of (S : Stage ℝˣ) (hS : Units.posSubgroup ℝ ≤ S.Aut) (n : ℕ) :
    DeterminedByRecords S (poleCand n) ↔ n ≤ 1 := by
  have : Nonempty Zeros := ⟨⟨[]⟩⟩
  constructor
  · intro h
    by_contra hn
    push Not at hn
    refine undetermined_of_invariant S ratio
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
    exact determinedByRecords_mono hS ((pole_determined_iff n).mpr hn)

/-- The single substrate of the zeros of a primitive response: nothing about their scale is
recorded. -/
noncomputable def poleSubstrate : SingleSubstrate ℝˣ Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := -1
  reversal_fixes _ := rfl
  dilation := Units.map ((Rat.castHom ℝ : ℚ →+* ℝ) : ℚ →* ℝ)
  dilation_fixes _ _ := rfl

theorem poleSubstrate_stage_top (n : ℕ) : (poleSubstrate.stage n).Aut = ⊤ := by
  ext g; simp [SingleSubstrate.mem_stage]

/-- **One pole at every stage of the zeros.** -/
theorem one_pole_selected_substrate (n : ℕ) :
    Selected (fun k => 1 ≤ k ∧ DeterminedByRecords (poleSubstrate.stage n) (poleCand k)) 1 := by
  have hS : Units.posSubgroup ℝ ≤ (poleSubstrate.stage n).Aut := by
    rw [poleSubstrate_stage_top]; exact le_top
  refine ⟨⟨le_rfl, (pole_determined_iff_of _ hS 1).mpr le_rfl⟩, fun k ⟨hk, hd⟩ => ?_⟩
  have := (pole_determined_iff_of _ hS k).mp hd
  omega

end Pole

/-! ## The vacuum -/

section Vacuum

open Matrix QEG.Vacuum QEG.VacuumPrimitive

/-- The recorded flow and polarization of the phase plane. -/
@[ext]
structure FlowRecord where
  /-- The recorded flow. -/
  flow : M4
  /-- The recorded polarization. -/
  pol : M4

noncomputable instance flowSMul : SMul M4ˣ FlowRecord :=
  ⟨fun g r => ⟨(g : M4) * r.flow * ((g⁻¹ : M4ˣ) : M4), (g : M4) * r.pol * ((g⁻¹ : M4ˣ) : M4)⟩⟩

theorem flow_smul (g : M4ˣ) (r : FlowRecord) :
    g • r = ⟨(g : M4) * r.flow * ((g⁻¹ : M4ˣ) : M4), (g : M4) * r.pol * ((g⁻¹ : M4ˣ) : M4)⟩ :=
  rfl

noncomputable instance flowAction : MulAction M4ˣ FlowRecord where
  one_smul r := by rw [flow_smul]; ext <;> simp
  mul_smul g h r := by
    simp only [flow_smul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- A frame commuting with a matrix fixes it under conjugation. -/
theorem conj_eq_of_commute (g : M4ˣ) {X : M4} (h : (g : M4) * X = X * g) :
    (g : M4) * X * ((g⁻¹ : M4ˣ) : M4) = X := by
  rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem commute_of_conj_eq (g : M4ˣ) {X : M4} (h : (g : M4) * X * ((g⁻¹ : M4ˣ) : M4) = X) :
    (g : M4) * X = X * g := by
  calc (g : M4) * X = (g : M4) * X * ((g⁻¹ : M4ˣ) : M4) * g := by
        rw [Matrix.mul_assoc _ _ (g : M4), Units.inv_mul, Matrix.mul_one]
    _ = X * g := by rw [h]

/-- The scalar frames of the phase plane. -/
noncomputable def scalarFrame4 : ℚˣ →* M4ˣ :=
  Units.map ((algebraMap ℚ M4 : ℚ →+* M4) : ℚ →* M4)

theorem scalar_commute (c : ℚˣ) (X : M4) :
    ((scalarFrame4 c : M4ˣ) : M4) * X = X * scalarFrame4 c := by
  simp [scalarFrame4, Algebra.algebraMap_eq_smul_one]

theorem fixes_of_commute (g : M4ˣ) (r : FlowRecord) (h1 : (g : M4) * r.flow = r.flow * g)
    (h2 : (g : M4) * r.pol = r.pol * g) : g • r = r := by
  rw [flow_smul]; ext1 <;> simp only [conj_eq_of_commute g h1, conj_eq_of_commute g h2]

/-- The single substrate of the phase plane: before the first change nothing is recorded,
afterwards the flow `Jm k` and the polarization `Km`. -/
noncomputable def vacuumSubstrate (k : ℝ) : SingleSubstrate M4ˣ FlowRecord where
  record n := if n = 0 then ⟨0, 0⟩ else ⟨Jm k, Km⟩
  uniform g := by simp only [↓reduceIte]; exact fixes_of_commute g _ (by simp) (by simp)
  accumulate n g h := by
    rcases n with _ | n
    · simp only [↓reduceIte]; exact fixes_of_commute g _ (by simp) (by simp)
    · simpa using h
  reversal := -1
  reversal_fixes n := fixes_of_commute _ _ (by simp) (by simp)
  dilation := scalarFrame4
  dilation_fixes n c := fixes_of_commute _ _ (scalar_commute c _) (scalar_commute c _)

/-- The stages after the first change preserve the recorded flow and polarization. -/
theorem vacuumSubstrate_preserves (k : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    PreservesData k ((vacuumSubstrate k).stage n) := by
  intro g hg
  have hrec : (vacuumSubstrate k).record n = ⟨Jm k, Km⟩ := by
    have : n ≠ 0 := by omega
    simp [vacuumSubstrate, this]
  have h := (SingleSubstrate.mem_stage _ n g).mp hg
  rw [hrec, flow_smul] at h
  have h1 := congrArg FlowRecord.flow h
  have h2 := congrArg FlowRecord.pol h
  exact ⟨commute_of_conj_eq g h1, commute_of_conj_eq g h2⟩

/-- **The vacuum at every stage of the phase plane after the first change.** -/
theorem vacuum_selected_substrate {k : ℝ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Selected (fun m : M4 => ∃ N : Cov, N.m = m ∧ Candidate k m ∧
      (vacuumClosureDerived k hk _ (vacuumSubstrate_preserves k hn)).Primitive N) 0 :=
  vacuum_selected hk (vacuumSubstrate_preserves k hn)

end Vacuum

/-! ## The persistent return -/

section Return

open Matrix QEG.Substrate

/-- A return operator on the transverse matrices. -/
@[ext]
structure ReturnOp (n : ℕ) where
  /-- The operator. -/
  T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ

/-- The transverse rotations. -/
abbrev SO (n : ℕ) := ↥(specialOrthogonalGroup (Fin n) ℝ)

theorem SO_mul_transpose {n : ℕ} (R : SO n) :
    (R : Matrix (Fin n) (Fin n) ℝ) * (R : Matrix _ _ ℝ)ᵀ = 1 := by
  have := (mem_specialOrthogonalGroup_iff.mp R.property).1
  rw [mem_orthogonalGroup_iff] at this; exact this

theorem SO_transpose_mul {n : ℕ} (R : SO n) :
    (R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (R : Matrix _ _ ℝ) = 1 := by
  have := (mem_specialOrthogonalGroup_iff.mp R.property).1
  rw [mem_orthogonalGroup_iff'] at this; exact this

theorem SO_inv_val {n : ℕ} (R : SO n) :
    ((R⁻¹ : SO n) : Matrix (Fin n) (Fin n) ℝ) = (R : Matrix _ _ ℝ)ᵀ := by
  rw [show ((R⁻¹ : SO n) : Matrix (Fin n) (Fin n) ℝ) = star (R : Matrix _ _ ℝ) from rfl,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- Rotations act on transverse matrices by `h ↦ R h Rᵀ`. -/
def rotLin {n : ℕ} (R : SO n) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (LinearMap.mulLeft ℝ (R : Matrix _ _ ℝ)).comp (LinearMap.mulRight ℝ (R : Matrix _ _ ℝ)ᵀ)

theorem rotLin_apply {n : ℕ} (R : SO n) (h : Matrix (Fin n) (Fin n) ℝ) :
    rotLin R h = (R : Matrix _ _ ℝ) * (h * (R : Matrix _ _ ℝ)ᵀ) := rfl

noncomputable instance returnSMul (n : ℕ) : SMul (SO n) (ReturnOp n) :=
  ⟨fun R A => ⟨(rotLin R).comp (A.T.comp (rotLin R⁻¹))⟩⟩

theorem return_smul_T {n : ℕ} (R : SO n) (A : ReturnOp n) (h : Matrix (Fin n) (Fin n) ℝ) :
    (R • A).T h = rotLin R (A.T (rotLin R⁻¹ h)) := rfl

theorem rotLin_mul {n : ℕ} (R S : SO n) (h : Matrix (Fin n) (Fin n) ℝ) :
    rotLin (R * S) h = rotLin R (rotLin S h) := by
  simp only [rotLin_apply, Submonoid.coe_mul, transpose_mul, Matrix.mul_assoc]

theorem rotLin_one {n : ℕ} (h : Matrix (Fin n) (Fin n) ℝ) : rotLin (1 : SO n) h = h := by
  simp [rotLin_apply]

noncomputable instance returnAction (n : ℕ) : MulAction (SO n) (ReturnOp n) where
  one_smul A := by
    ext1; refine LinearMap.ext fun h => ?_
    rw [return_smul_T, inv_one, rotLin_one, rotLin_one]
  mul_smul R S A := by
    ext1; refine LinearMap.ext fun h => ?_
    rw [return_smul_T, return_smul_T, return_smul_T, _root_.mul_inv_rev, rotLin_mul, rotLin_mul]

/-- The transverse block records no direction. -/
noncomputable def transverseSubstrate (n : ℕ) : SingleSubstrate (SO n) Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := 1
  reversal_fixes _ := rfl
  dilation := 1
  dilation_fixes _ _ := rfl

theorem transverse_stage_top (n k : ℕ) : ((transverseSubstrate n).stage k).Aut = ⊤ := by
  ext g; simp [SingleSubstrate.mem_stage]

/-- A physical return commutes with every rotation. -/
theorem physical_return_commute {n k : ℕ} {A : ReturnOp n}
    (hA : Physical ((transverseSubstrate n).stage k) A) (R : SO n)
    (h : Matrix (Fin n) (Fin n) ℝ) : A.T (rotLin R h) = rotLin R (A.T h) := by
  have hR : R ∈ ((transverseSubstrate n).stage k).Aut := by rw [transverse_stage_top]; trivial
  have e := congrArg (fun B : ReturnOp n => B.T (rotLin R h)) (hA R hR)
  simp only [return_smul_T, ← rotLin_mul, inv_mul_cancel, rotLin_one] at e
  exact e.symm

/-- The conditions of a persistent return besides physicality: it preserves the transverse
traceless tensors, squares to `-1` and is skew on them, on a nonzero block. -/
def ReturnConditions {n : ℕ} (A : ReturnOp n) : Prop :=
  (∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
      (A.T h)ᵀ = A.T h ∧ (A.T h).trace = 0) ∧
    (∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 → A.T (A.T h) = -h) ∧
    (∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 → (h * A.T h).trace = 0) ∧
    ∃ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h ∧ h.trace = 0 ∧ h ≠ 0

/-- **`D = 4` at every stage of the transverse block.** A persistent return physical at a stage
of the transverse block exists exactly in transverse dimension `2`. -/
theorem return_selected_substrate (k : ℕ) :
    Selected (fun n => ∃ A : ReturnOp n,
      Physical ((transverseSubstrate n).stage k) A ∧ ReturnConditions A) 2 := by
  refine ⟨⟨⟨LinearMap.mulLeft ℝ QEG.Return.J⟩, fun R _ => ?_, ?_⟩,
    fun n ⟨A, hA, h1, h2, h3, h4⟩ => ?_⟩
  · ext1; refine LinearMap.ext fun h => ?_
    rw [return_smul_T]
    simp only [rotLin_apply, SO_inv_val, LinearMap.mulLeft_apply, transpose_transpose]
    have hRJ : (R : Matrix (Fin 2) (Fin 2) ℝ) * QEG.Return.J =
        QEG.Return.J * (R : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [so2_rot (R : Matrix (Fin 2) (Fin 2) ℝ) R.property]
      exact (J_mul_rot _ _).symm
    calc (R : Matrix (Fin 2) (Fin 2) ℝ) * (QEG.Return.J * ((R : Matrix _ _ ℝ)ᵀ *
          (h * (R : Matrix _ _ ℝ))) * (R : Matrix _ _ ℝ)ᵀ)
        = QEG.Return.J * ((R : Matrix _ _ ℝ) * (R : Matrix _ _ ℝ)ᵀ) * h *
            ((R : Matrix _ _ ℝ) * (R : Matrix _ _ ℝ)ᵀ) := by
          simp only [← Matrix.mul_assoc, hRJ]
      _ = QEG.Return.J * h := by rw [SO_mul_transpose, Matrix.mul_one, Matrix.mul_one]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h hs ht
      have e10 : h 1 0 = h 0 1 := by simpa using congrFun (congrFun hs 0) 1
      have e11 : h 1 1 = -h 0 0 := by
        simp [Matrix.trace, Fin.sum_univ_two] at ht; linarith
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [QEG.Return.J, Matrix.vecMul, dotProduct, Fin.sum_univ_two, e10, e11]
      · simp [Matrix.trace, Fin.sum_univ_two, QEG.Return.J, Matrix.vecMul, dotProduct, e10, e11]
    · intro h _ _
      simp only [LinearMap.mulLeft_apply, ← Matrix.mul_assoc, J_mul_J, neg_one_mul]
    · intro h hs ht
      have e10 : h 1 0 = h 0 1 := by simpa using congrFun (congrFun hs 0) 1
      have e11 : h 1 1 = -h 0 0 := by
        simp [Matrix.trace, Fin.sum_univ_two] at ht; linarith
      simp [Matrix.trace, Fin.sum_univ_two, QEG.Return.J, Matrix.mul_apply, Matrix.vecMul,
        dotProduct, e10, e11]
      ring
    · refine ⟨!![1, 0; 0, -1], ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · simp [Matrix.trace, Fin.sum_univ_two]
      · intro h0; have := congrFun (congrFun h0 0) 0; simp at this
  · refine (return_iff n).mp ⟨A.T, h1, fun Rm hRm h _ _ => ?_, h2, h3, h4⟩
    have := physical_return_commute hA ⟨Rm, hRm⟩ h
    simpa [rotLin_apply, Matrix.mul_assoc] using this

end Return

/-! ## One action unit -/

section ActionUnit

/-- An assignment of action units to the regions of a carrier. -/
@[ext]
structure UnitAssignment (ι : Type*) where
  /-- The unit of each region. -/
  unit : ι → ℝ

noncomputable instance unitSMul (ι : Type*) : SMul (Equiv.Perm ι) (UnitAssignment ι) :=
  ⟨fun σ a => ⟨fun i => a.unit (σ⁻¹ i)⟩⟩

theorem unit_smul_apply {ι : Type*} (σ : Equiv.Perm ι) (a : UnitAssignment ι) (i : ι) :
    (σ • a).unit i = a.unit (σ⁻¹ i) := rfl

noncomputable instance unitAction (ι : Type*) : MulAction (Equiv.Perm ι) (UnitAssignment ι) where
  one_smul a := by ext i; rfl
  mul_smul σ τ a := by ext i; rfl

/-- The regions of one carrier: no region is recorded as distinct from another (clause (a)), so
every relabelling of regions is an automorphism. -/
def regionSubstrate (ι : Type*) : SingleSubstrate (Equiv.Perm ι) Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := 1
  reversal_fixes _ := rfl
  dilation := 1
  dilation_fixes _ _ := rfl

theorem region_stage_top (ι : Type*) (k : ℕ) : ((regionSubstrate ι).stage k).Aut = ⊤ := by
  ext g; simp [SingleSubstrate.mem_stage]

/-- **One action unit at every stage of a carrier.** An assignment of action units physical at a
stage of the regions of one carrier, with the unit `ħ` in a region `i₀`, is the constant
assignment `ħ`. -/
theorem action_unit_forced_substrate {ι : Type*} (i₀ : ι) (ħ : ℝ) (k : ℕ) :
    Forced ((regionSubstrate ι).stage k) (fun a : UnitAssignment ι => a.unit i₀ = ħ)
      ⟨fun _ => ħ⟩ := by
  classical
  refine ⟨fun σ _ => rfl, rfl, fun a ha hi => ?_⟩
  ext i
  have hσ : Equiv.swap i i₀ ∈ ((regionSubstrate ι).stage k).Aut := by
    rw [region_stage_top]; trivial
  have := congrArg (fun b : UnitAssignment ι => b.unit i) (ha _ hσ)
  simp only [unit_smul_apply, Equiv.swap_inv, Equiv.swap_apply_left] at this
  rw [← this, hi]

/-- The analytic form of the same statement on an overlap: two nonzero units whose central
characters agree near the identity are equal (`single_action_character`). Together with
`action_unit_forced_substrate`, the carrier has one action unit. -/
theorem action_unit_overlap {ħA ħB : ℝ} (hA : ħA ≠ 0) (hB : ħB ≠ 0)
    (h : ∀ᶠ s : ℝ in nhds (0 : ℝ),
      Complex.exp ((Complex.I / ħA) * (s : ℂ)) = Complex.exp ((Complex.I / ħB) * (s : ℂ))) :
    ħA = ħB := by
  first
  | exact QEG.PaperII.Scaling.single_action_character
  | apply QEG.PaperII.Scaling.single_action_character <;> assumption

end ActionUnit

/-! ## The pair grade at the uniform stage -/

section PairGrade

open QEG.Forms Matrix

/-- The invertible substitutions of `n` increments. -/
abbrev GLn (n : ℕ) := (Matrix (Fin n) (Fin n) ℝ)ˣ

/-- A form of degree `d` in `n` increments. -/
@[ext]
structure Form (n d : ℕ) where
  /-- The coefficients. -/
  q : FormN n d

noncomputable instance formSMul (n d : ℕ) : SMul (GLn n) (Form n d) :=
  ⟨fun g x => ⟨formAct (fun a b => ((g⁻¹ : GLn n) : Matrix (Fin n) (Fin n) ℝ) a b) x.q⟩⟩

theorem form_smul_q {n d : ℕ} (g : GLn n) (x : Form n d) :
    (g • x).q = formAct (fun a b => ((g⁻¹ : GLn n) : Matrix (Fin n) (Fin n) ℝ) a b) x.q := rfl

theorem formAct_formAct {n d : ℕ} (a b : Matrix (Fin n) (Fin n) ℝ) (q : FormN n d) :
    formAct (fun i j => a i j) (formAct (fun i j => b i j) q) =
      formAct (fun i j => (b * a) i j) q := by
  apply evalForm_injective
  funext z
  rw [evalForm_formAct, evalForm_formAct, evalForm_formAct]
  congr 1
  funext i
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem formAct_one {n d : ℕ} (q : FormN n d) :
    formAct (fun i j => (1 : Matrix (Fin n) (Fin n) ℝ) i j) q = q := by
  apply evalForm_injective
  funext z
  rw [evalForm_formAct]
  congr 1
  funext i
  simp [Matrix.one_apply]

/-- Invertible substitutions act on forms. -/
noncomputable instance formAction (n d : ℕ) : MulAction (GLn n) (Form n d) where
  one_smul x := by ext1; rw [form_smul_q, inv_one, Units.val_one, formAct_one]
  mul_smul g h x := by
    ext1
    rw [form_smul_q, form_smul_q, form_smul_q, formAct_formAct, _root_.mul_inv_rev,
      Units.val_mul]

/-- The uniform stage of `n` increments: before any change nothing is recorded. -/
noncomputable def uniformSubstrate (n : ℕ) : SingleSubstrate (GLn n) Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := -1
  reversal_fixes _ := rfl
  dilation := Units.map ((algebraMap ℚ (Matrix (Fin n) (Fin n) ℝ) : ℚ →+* _) : ℚ →* _)
  dilation_fixes _ _ := rfl

theorem uniform_stage_top (n k : ℕ) : ((uniformSubstrate n).stage k).Aut = ⊤ := by
  ext g; simp [SingleSubstrate.mem_stage]

/-- Determination at a stage of the uniform substrate gives countably many substitution classes. -/
theorem countablyCovered_of_determined {n d k : ℕ}
    (h : DeterminedByRecords ((uniformSubstrate n).stage k) (Set.univ : Set (Form n d))) :
    CountablyCovered n d := by
  obtain ⟨-, read, hr⟩ := h
  refine ⟨Set.range (fun w => (read w).q), Set.countable_range _, fun y => ?_⟩
  obtain ⟨w, g, -, hg⟩ := hr ⟨y⟩ trivial
  refine ⟨(read w).q, ⟨w, rfl⟩, fun a b => ((g⁻¹ : GLn n) : Matrix (Fin n) (Fin n) ℝ) a b, ?_⟩
  have := congrArg Form.q hg
  rw [form_smul_q] at this
  exact this

/-- Sylvester's law of inertia with invertible substitutions: the quadratic forms are covered by
the classes of finitely many diagonal forms under invertible substitutions. -/
theorem quad_classes_units (n : ℕ) :
    ∃ s : Set (FormN n 2), s.Countable ∧
      ∀ y, ∃ x ∈ s, ∃ u : GLn n, formAct (fun a b => (u : Matrix (Fin n) (Fin n) ℝ) a b) x = y := by
  classical
  refine ⟨Set.range (fun w : Fin n → SignType => diagForm (fun i => (w i : ℝ))),
    Set.countable_range _, fun y => ?_⟩
  obtain ⟨w, ⟨f⟩⟩ :=
    QuadraticForm.equivalent_signType_weighted_sum_squared (bilinOf y).toQuadraticMap
  have hr : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  let c : Fin n ≃ Fin (Module.finrank ℝ (Fin n → ℝ)) := finCongr hr.symm
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    f.toLinearEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ c)
  have hL : ∀ z a, L z a = f z (c a) := fun z a => rfl
  let u : GLn n := ⟨LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
    LinearMap.toMatrix' (L.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
    by rw [← LinearMap.toMatrix'_comp]; simp,
    by rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨diagForm (fun i => (w (c i) : ℝ)), ⟨fun i => w (c i), rfl⟩, u, ?_⟩
  rw [formAct_eq_iff]
  intro z
  rw [← quadOf_apply, ← f.map_app, QuadraticMap.weightedSumSquares_apply, evalForm_diagForm]
  have hlin : ∀ a, ∑ b, (u : Matrix (Fin n) (Fin n) ℝ) a b * z b = f z (c a) := by
    intro a
    have := congrFun (LinearMap.toMatrix'_mulVec (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) z) a
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← hL]
    exact this
  simp only [hlin, smul_eq_mul]
  exact (Fintype.sum_equiv c (fun i => (w (c i) : ℝ) * (f z (c i) * f z (c i)))
    (fun i => (w i : ℝ) * (f z i * f z i)) (fun _ => rfl)).symm

/-- The quadratic forms are determined by records at every stage of the uniform substrate. -/
theorem quad_determined_uniform (n k : ℕ) :
    DeterminedByRecords ((uniformSubstrate n).stage k) (Set.univ : Set (Form n 2)) := by
  have : Nonempty (Form n 2) := ⟨⟨0⟩⟩
  refine ⟨⟨⟨0⟩, trivial⟩, (fixedByRecords_iff_countable _ _).mpr ?_⟩
  obtain ⟨s, hs, hc⟩ := quad_classes_units n
  refine ⟨(fun q => (⟨q⟩ : Form n 2)) '' s, hs.image _, fun y _ => ?_⟩
  obtain ⟨x, hx, u, hu⟩ := hc y.q
  refine ⟨⟨x⟩, ⟨x, hx, rfl⟩, u⁻¹, by rw [uniform_stage_top]; trivial, ?_⟩
  ext1
  rw [form_smul_q, inv_inv]
  exact hu

/-- **The pair grade at the uniform stage.** Among the grades at least `2`, the pair grade is the
only one whose forms, in every number of increments, are determined by records at a stage of the
uniform substrate. -/
theorem pair_grade_selected_substrate (k : ℕ) :
    Selected (fun d => 2 ≤ d ∧ ∀ n, DeterminedByRecords ((uniformSubstrate n).stage k)
      (Set.univ : Set (Form n d))) 2 :=
  ⟨⟨le_rfl, fun n => quad_determined_uniform n k⟩, fun d ⟨h2, hd⟩ => by
    by_contra hne
    exact QEG.Substrate.minimal_determined_grade.2 d (by omega)
      (fun n => countablyCovered_of_determined (hd n))⟩

end PairGrade

end QEG.Principle
