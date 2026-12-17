module

public import QEG.Principle.GlobalSubstrate
public import QEG.PaperII.CurvatureResponse

/-!
# Three more readings of the principle on single substrates

* **Isotropic curvature response (Paper II).** Four-index coefficient tensors carry the frame
  action `C ↦ act4 gᵀ C` (`act4_act4`: it is an action). A tensor physical at a stage of the frame
  sector after the first change is isotropic for `η` (`frame_isotropic`): the hypothesis `hC` of
  `linear_curvature_response` is discharged, and on `qegSubstrate` the first curvature response
  is the scalar curvature (`qeg_linear_curvature_response`).
* **Unmarked section (Paper II, quartic closure).** `portSubstrate D`: the isometries of the port;
  before any change nothing is recorded, afterwards the determination `D`. A preparation of the
  datum `a` physical at a later stage is `B D a` (`unmarked_section_stage`): the hypothesis `hinv`
  of `unmarked_section` is the physicality of the preparation.
* **Localized source from generation (Paper I, Cor. 7.5).** `relabSubstrate M`: the translations
  of configurations; before any change nothing is recorded, afterwards the class of
  configurations modulo the relabelling modes. A functional physical there is physical for the
  relabelling stage (`relab_physical`), which discharges `hphys` of
  `localizedSource_of_generation` (`localizedSource_of_substrate`). With every translation a
  relabelling (no origin), a physical coefficient is constant (`homogeneous_coefficient_stage`).
-/

@[expose] public section

open Matrix

namespace QEG.Principle

/-! ## Four-index tensors in the frame sector -/

section Tensor4

open QEG.Connection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum4_prod (f g h k : ι → ℝ) :
    ∑ x : ι × ι × ι × ι, f x.1 * g x.2.1 * h x.2.2.1 * k x.2.2.2 =
      (∑ p, f p) * (∑ q, g q) * (∑ r, h r) * (∑ s, k s) := by
  simp only [mul_assoc]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [Fintype.sum_prod_type]

theorem act4_eq (A : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    act4 A R a b c d = ∑ x : ι × ι × ι × ι,
      A x.1 a * A x.2.1 b * A x.2.2.1 c * A x.2.2.2 d * R x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [act4, Fintype.sum_prod_type]

theorem act4_act4 (A B : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) :
    act4 A (act4 B R) = act4 (B * A) R := by
  funext a b c d
  rw [act4_eq, act4_eq]
  simp only [act4_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := sum4_prod (fun p => B y.1 p * A p a) (fun q => B y.2.1 q * A q b)
    (fun r => B y.2.2.1 r * A r c) (fun s => B y.2.2.2 s * A s d)
  simp only [Matrix.mul_apply]
  rw [← this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem act4_one (R : ι → ι → ι → ι → ℝ) : act4 (1 : Matrix ι ι ℝ) R = R := by
  funext a b c d
  simp [act4, Matrix.one_apply, ite_mul, Finset.sum_ite_eq']

end Tensor4

open QEG.Readings QEG.Connection

/-- Four-index coefficient tensors of the frame. -/
@[ext] structure Tensor4 where
  /-- The components. -/
  R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

instance : MulAction M4ˣ Tensor4 where
  smul g T := ⟨act4 (g : M4)ᵀ T.R⟩
  one_smul T := by
    change Tensor4.mk _ = T
    ext1; simp [act4_one]
  mul_smul g h T := by
    change Tensor4.mk _ = Tensor4.mk _
    ext1
    simp only [Units.val_mul, Matrix.transpose_mul]
    exact (act4_act4 _ _ _).symm

theorem tensor4_smul_R (g : M4ˣ) (T : Tensor4) : (g • T).R = act4 (g : M4)ᵀ T.R := rfl

/-- **A four-index tensor physical in the frame sector is isotropic.** -/
theorem frame_isotropic {n : ℕ} (hn : 1 ≤ n) (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hC : Physical (frameSubstrate.stage n) (⟨C⟩ : Tensor4)) :
    Isotropic (diagonal ![1, -1, -1, -1]) C := by
  intro A hA a b c d
  have hL : Aᵀ * QEG.PaperII.gmat * Aᵀᵀ = QEG.PaperII.gmat := by
    rw [Matrix.transpose_transpose]; exact hA
  have h := congrArg Tensor4.R (hC _ (mem_frame_stage hn Aᵀ hL))
  rw [tensor4_smul_R, lorentzUnit_val, Matrix.transpose_transpose] at h
  exact congrFun (congrFun (congrFun (congrFun h a) b) c) d

section Global

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W] {k : ℝ}
  {ρ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E} {Γ : Type}
  {rev : Equiv.Perm Γ} {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

/-- **The first curvature response on the substrate.** A coefficient tensor physical in the
frame sector of `qegSubstrate` after the first change pairs with every curvature as a multiple of
the scalar curvature. -/
theorem qeg_linear_curvature_response {n : ℕ} (hn : 1 ≤ n) (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hC : Physical (stageMap (sFrame ι W k ρ ψ rev Hp).proj ((qegSubstrate ι W k ρ ψ rev Hp).stage n))
      (⟨C⟩ : Tensor4)) :
    ∃ K : ℝ, ∀ R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, PairAntisymm R →
      QEG.PaperII.pairing C R =
        K * ∑ a, ∑ b, (![1, -1, -1, -1] : Fin 4 → ℝ) a * ![1, -1, -1, -1] b * R a b a b := by
  rw [(sFrame ι W k ρ ψ rev Hp).stage_eq] at hC
  exact QEG.PaperII.linear_curvature_response _ (fun i => by fin_cases i <;> simp)
    C (frame_isotropic hn C hC)

end Global

/-! ## The port of a determination -/

section Port

open QEG.PaperII.Quartic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Unmarked section from the substrate.** A preparation of the datum `a` physical at a stage
after the first change of the port substrate is `B D a`. -/
theorem unmarked_section_stage {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} {v : H} (hv : D v = a)
    {n : ℕ} (hn : 1 ≤ n) (hphys : Physical ((portSubstrate D).stage n) (⟨v⟩ : PortVec H)) :
    v = B D a := by
  have hn0 : n ≠ 0 := by omega
  refine unmarked_section hD hv fun R hR => ?_
  have hmem : R ∈ ((portSubstrate D).stage n).Aut := by
    rw [SingleSubstrate.mem_stage]
    simp only [portSubstrate, hn0, ↓reduceIte]
    ext; exact hR
  exact congrArg PortVec.v (hphys R hmem)

end Port


/-! ## Configurations modulo relabelling -/

section Relab

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Physical for the substrate, physical for the relabelling stage.** -/
theorem relab_physical {Ξ : Type*} (δ : Ξ → V) {n : ℕ} (hn : 1 ≤ n) (F : V → ℝ)
    (hF : Physical ((relabSubstrate (AddSubgroup.closure (Set.range δ))).stage n) F) :
    Physical (QEG.Coupling.relabellingStage δ) F := by
  intro g hg
  have hle : (QEG.Coupling.relabellingStage δ).Aut ≤
      ((relabSubstrate (AddSubgroup.closure (Set.range δ))).stage n).Aut := by
    rw [QEG.Coupling.relabellingStage, Subgroup.closure_le]
    rintro _ ⟨ξ, rfl⟩
    exact relab_mem_stage _ hn (AddSubgroup.subset_closure ⟨ξ, rfl⟩)
  exact hF g (hle hg)

/-- **No origin (Paper III, Thm. 7.16).** On the substrate whose relabellings are all the
translations of the carrier, a coefficient physical at any stage is constant. -/
theorem homogeneous_coefficient_stage (n : ℕ) (c : V → ℝ)
    (hc : Physical ((relabSubstrate (⊤ : AddSubgroup V)).stage n) c) : ∀ x, c x = c 0 := by
  intro x
  have hmem : Multiplicative.ofAdd (-x) ∈ ((relabSubstrate (⊤ : AddSubgroup V)).stage n).Aut := by
    rw [SingleSubstrate.mem_stage]
    by_cases h0 : n = 0
    · exact (relabSubstrate (⊤ : AddSubgroup V)).uniform _ |> fun h => by simpa [h0] using h
    · simp only [relabSubstrate, h0, ↓reduceIte]; ext h; simp [configPred_smul]
  have h := congrFun (hc _ hmem) 0
  change c (0 - Multiplicative.toAdd (Multiplicative.ofAdd (-x))) = c 0 at h
  simpa using h

end Relab


section Source

open QEG.Coupling QEG.Moments QEG.Conservation Function MeasureTheory

variable {D : ℕ}

/-- **Corollary 7.5 from the substrate.** The source-free action physical at a stage after the
first change of the relabelling substrate of spacetime configurations makes every sourced
solution's free source a conserved localized source. -/
theorem localizedSource_of_substrate {K : Set (Fin D → ℝ)} (hK : IsCompact K)
    (ρ : ℝ → (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ)
    (S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j)
    (hρs : ∀ t x, x ∉ K → ρ t x = 0) (hPs : ∀ t x i, x ∉ K → P t x i = 0)
    (hSs : ∀ t x j i, x ∉ K → S t x j i = 0)
    (B : LinearMap.BilinForm ℝ (Config D)) (hB : ∀ x y, B x y = B y x) {n : ℕ} (hn : 1 ≤ n)
    (hphys : Physical ((relabSubstrate (AddSubgroup.closure
      (Set.range fun ξ : TestParam D => relabMode ξ.1))).stage n) (fun h => B h h))
    (h : Config D)
    (hsrc : ∀ ξ : TestParam D, B h (relabMode ξ.1) +
      ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * relabMode ξ.1 p μ ν = 0) :
    LocalizedSource K ρ P S (fun _ _ _ => 0) :=
  localizedSource_of_generation hK ρ P S hρ hP hS hSsym hρs hPs hSs B hB
    (relab_physical _ hn _ hphys) h hsrc

end Source


/-! ## On the single substrate -/

section GlobalReadings

open QEG.Coupling QEG.Moments QEG.Conservation Function MeasureTheory QEG.PaperII.Quartic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W] {k : ℝ}
  {ρ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E} {Γ : Type}
  {rev : Equiv.Perm Γ} {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

local notation "Q" => qegSubstrate ι W k ρ ψ rev Hp

open Classical in
/-- The port of the determination `D` inside `qegSubstrate`. -/
noncomputable def sPortAt (D : StrongDual ℝ Hp) :
    Sector (qegSubstrate ι W k ρ ψ rev Hp) (portSubstrate D) :=
  (sPort ι W k ρ ψ rev Hp).comp (sectorEval _ D)

/-- **Unmarked section on the substrate.** -/
theorem qeg_unmarked_section {D : StrongDual ℝ Hp} (hD : D ≠ 0) {a : ℝ} {v : Hp} (hv : D v = a)
    {n : ℕ} (hn : 1 ≤ n)
    (hphys : Physical (stageMap (sPortAt (ι := ι) (W := W) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev)
      D).proj ((Q).stage n)) (⟨v⟩ : PortVec Hp)) : v = B D a := by
  rw [Sector.stage_eq] at hphys
  exact unmarked_section_stage hD hv hn hphys

/-- **Corollary 7.5 on the substrate.** -/
theorem qeg_localizedSource {K : Set (Fin 4 → ℝ)} (hK : IsCompact K)
    (ρ' : ℝ → (Fin 4 → ℝ) → ℝ) (P : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (S : ℝ → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hρ : ContDiff ℝ 1 (uncurry ρ')) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j)
    (hρs : ∀ t x, x ∉ K → ρ' t x = 0) (hPs : ∀ t x i, x ∉ K → P t x i = 0)
    (hSs : ∀ t x j i, x ∉ K → S t x j i = 0)
    (B : LinearMap.BilinForm ℝ (Config 4)) (hB : ∀ x y, B x y = B y x) {n : ℕ} (hn : 1 ≤ n)
    (hphys : Physical (stageMap (sRelab ι W k ρ ψ rev Hp).proj ((Q).stage n)) (fun h => B h h))
    (h : Config 4)
    (hsrc : ∀ ξ : TestParam 4, B h (relabMode ξ.1) +
      ∫ p, ∑ μ, ∑ ν, stSource ρ' P S p μ ν * relabMode ξ.1 p μ ν = 0) :
    LocalizedSource K ρ' P S (fun _ _ _ => 0) := by
  rw [Sector.stage_eq] at hphys
  exact localizedSource_of_substrate hK ρ' P S hρ hP hS hSsym hρs hPs hSs B hB hn hphys h hsrc

/-- **No origin on the substrate (Paper III, Thm. 7.16).** -/
theorem qeg_homogeneous_coefficient (n : ℕ) (c : (Fin 3 → ℝ) → ℝ)
    (hc : Physical (stageMap (sOrigin ι W k ρ ψ rev Hp).proj ((Q).stage n)) c) :
    ∀ x, c x = c 0 := by
  rw [Sector.stage_eq] at hc
  exact homogeneous_coefficient_stage n c hc

end GlobalReadings

end QEG.Principle
