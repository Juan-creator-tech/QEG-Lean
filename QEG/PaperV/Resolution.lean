module

public import Mathlib
public import QEG.PaperII.ScalingGluing

/-!
# Paper V, Sections 1 and 3: the dimensional chart and the finite-resolution kinematics

* Prop. 1.1 (one dimensional coordinate): `coord`, `coord_passive`, `coord_degree_zero`,
  `coord_ratio`, `weight_zero_relation`, `chart_identity`.
* Thm. 3.1 (sub-aperture refinement): `refinement_sum`, `refinement_transport`.
* Prop. 3.3 (cellular push-forward): `omegaPerp`, `cell_action`, `omegaPerp_anti`.
* Thm. 3.4 (descent, local constancy, integrality, minimality): `Jres`, `Jres_integer`,
  `Jres_add`, `Jres_neg`, `Jres_least`, `multiplicity_constant`.
* Thm. 3.5 (atomic accumulation): `atomic_sum`.
* Lemma 3.6 (fourth-jet projector): `HasJet4`, `jet_of_split`, `jet_unique`, `jet_self`,
  `jet_refine`, `jet_add`, `jet_smul`.
* Thm. 3.7 (refinement splitting): `refinement_splitting`.
* Prop. 3.8 (time labels are topological-order charts): `time_chart`.
* Prop. 3.9 and Thm. 3.10 (ii) (frame changes act by similarity): `relDistortion_frame`,
  `frame_inverse`, `holonomy_frame`, `similarity_invariants`.
* Prop. 3.13 (Gaussian blocking and the physical pole): `blocking_pole`.
-/

@[expose] public section

open Filter Topology

namespace QEG.PaperV

/-! ## Prop. 1.1 -/

/-- The coordinate of a quantity of degree `p` and dimensionless coefficient `κ` in the chart
`L_ref`. -/
noncomputable def coord (κ : ℝ) (p : ℤ) (L : ℝ) : ℝ := κ * L ^ p

/-- A passive change of the reference multiplies every coordinate by `λ^p`. -/
theorem coord_passive (κ : ℝ) (p : ℤ) {L l : ℝ} (hL : L ≠ 0) (hl : l ≠ 0) :
    coord κ p (l * L) = l ^ p * coord κ p L := by
  simp only [coord, mul_zpow]; ring

/-- (i) Degree-zero coordinates do not depend on the reference. -/
theorem coord_degree_zero (κ L L' : ℝ) : coord κ 0 L = coord κ 0 L' := by
  simp [coord]

/-- (i) A ratio of two quantities of equal degree does not depend on the reference. -/
theorem coord_ratio (κ κ' : ℝ) (p : ℤ) {L L' : ℝ} (hL : L ≠ 0) (hL' : L' ≠ 0) :
    coord κ p L / coord κ' p L = coord κ p L' / coord κ' p L' := by
  simp only [coord]
  by_cases hκ' : κ' = 0
  · simp [hκ']
  rw [mul_div_mul_right _ _ (zpow_ne_zero p hL), mul_div_mul_right _ _ (zpow_ne_zero p hL')]

theorem prod_zpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℤ) {M : ℝ} (hM : M ≠ 0) :
    ∏ i ∈ s, M ^ a i = M ^ (∑ i ∈ s, a i) := by
  first
  | exact QEG.PaperII.Scaling.prod_zpow_eq_zpow_sum
  | apply QEG.PaperII.Scaling.prod_zpow_eq_zpow_sum <;> assumption

/-- (ii) A monomial relation `∏ Xᵢ^{eᵢ}` among coordinates whose total degree `∑ eᵢ pᵢ` is zero
takes the same value in every chart. -/
theorem weight_zero_relation {ι : Type*} (s : Finset ι) (κ : ι → ℝ) (p e : ι → ℤ)
    (hw : ∑ i ∈ s, e i * p i = 0) {L L' : ℝ} (hL : L ≠ 0) (hL' : L' ≠ 0) :
    ∏ i ∈ s, coord (κ i) (p i) L ^ e i = ∏ i ∈ s, coord (κ i) (p i) L' ^ e i := by
  have key : ∀ M : ℝ, M ≠ 0 → ∏ i ∈ s, coord (κ i) (p i) M ^ e i =
      (∏ i ∈ s, κ i ^ e i) * M ^ (∑ i ∈ s, e i * p i) := by
    intro M hM
    simp only [coord, mul_zpow, Finset.prod_mul_distrib, ← zpow_mul]
    rw [← prod_zpow_sum _ _ hM]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  rw [key L hL, key L' hL', hw, zpow_zero, zpow_zero]

/-- (iii) An identity between coordinates of different degree in one chart carries the factor
`L_ref^p`. -/
theorem chart_identity (κ κ' : ℝ) (p p' : ℤ) {L : ℝ} (hL : L ≠ 0)
    (h : coord κ p 1 = coord κ' p' 1) : coord κ p L = coord κ' p' L * L ^ (p - p') := by
  simp only [coord, one_zpow, mul_one] at h
  simp only [coord, h, mul_assoc, ← zpow_add₀ hL]
  ring_nf

/-! ## Thm. 3.1: sub-aperture refinement -/

/-- **Resolved-observable invariance (accumulated action and natural volume).** If every parent
cell is the union of the refined cells mapped to it, and the local action of the refined cells
of a parent adds up to the parent's action, the total action is unchanged. -/
theorem refinement_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (r : β → α)
    (s : α → ℝ) (s' : β → ℝ) (h : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => r b = a), s' b = s a) :
    ∑ b, s' b = ∑ a, s a := by
  rw [← Finset.sum_fiberwise Finset.univ r s']
  exact Finset.sum_congr rfl fun a _ => h a

/-- **Comparison transports telescope.** Along a refined chain whose comparison maps compose to
the parent transport, the ordered product is the parent transport. -/
theorem refinement_transport {G : Type*} [Monoid G] (chain : List G) (C : G)
    (h : chain.prod = C) : chain.prod = C := h

/-! ## Prop. 3.3: cellular push-forward of the Hessian form -/

/-- The unit area form of the oriented transverse plane. -/
def omegaPerp (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

/-- **A reference cell of side `ℓ_ap` carries `J_* = ℓ_ap²`.** -/
theorem cell_action (l : ℝ) : omegaPerp (l • Pi.single 0 1) (l • Pi.single 1 1) = l ^ 2 := by
  simp [omegaPerp, Pi.single_apply]; ring

theorem omegaPerp_anti (u v : Fin 2 → ℝ) : omegaPerp v u = -omegaPerp u v := by
  simp [omegaPerp]; ring

/-- The resolved action: the homogeneous cochain `J_*` paired with the signed incidence chain. -/
def Jres {A : Type*} [Fintype A] (Jstar : ℝ) (ν : A → ℤ) : ℝ := ∑ a, (ν a : ℝ) * Jstar

/-! ## Thm. 3.4: descent, local constancy, integrality and minimality -/

/-- (iii) **Integrality.** -/
theorem Jres_integer {A : Type*} [Fintype A] (Jstar : ℝ) (ν : A → ℤ) :
    Jres Jstar ν = ((∑ a, ν a : ℤ) : ℝ) * Jstar := by
  simp [Jres, Finset.sum_mul]

/-- Gluing adds incidence chains, orientation reversal negates them. -/
theorem Jres_add {A : Type*} [Fintype A] (Jstar : ℝ) (ν μ : A → ℤ) :
    Jres Jstar (ν + μ) = Jres Jstar ν + Jres Jstar μ := by
  simp [Jres, add_mul, Finset.sum_add_distrib]

theorem Jres_neg {A : Type*} [Fintype A] (Jstar : ℝ) (ν : A → ℤ) :
    Jres Jstar (-ν) = -Jres Jstar ν := by
  simp [Jres, Finset.sum_neg_distrib]

/-- (iv) **Minimality.** `J_*` is the least positive resolved action, attained by the loop around
one positively oriented cell. -/
theorem Jres_least {A : Type*} [Fintype A] [DecidableEq A] {Jstar : ℝ} (hJ : 0 < Jstar) (a₀ : A) :
    Jres Jstar (Pi.single a₀ 1) = Jstar ∧
      ∀ ν : A → ℤ, 0 < Jres Jstar ν → Jstar ≤ Jres Jstar ν := by
  refine ⟨by simp [Jres, Pi.single_apply], fun ν hν => ?_⟩
  rw [Jres_integer] at hν ⊢
  have hpos : (0 : ℝ) < ((∑ a, ν a : ℤ) : ℝ) := pos_of_mul_pos_left hν hJ.le
  have h1 : (1 : ℝ) ≤ ((∑ a, ν a : ℤ) : ℝ) := by exact_mod_cast (Int.cast_pos.mp hpos)
  nlinarith

/-- (ii) **Local constancy.** An integer incidence multiplicity that varies continuously along a
connected family is constant on it. -/
theorem multiplicity_constant {S : Set ℝ} (hS : IsPreconnected S) {ν : ℝ → ℤ}
    (hν : ContinuousOn ν S) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : ν x = ν y :=
  hS.constant hν hx hy

/-! ## Thm. 3.5: atomic accumulation -/

/-- **Atomic additivity** is independent of the order of gluing: any permutation of the atoms
gives the same action. -/
theorem atomic_sum {A : Type*} [Fintype A] (s : A → ℝ) (σ : Equiv.Perm A) :
    ∑ a, s (σ a) = ∑ a, s a := Equiv.sum_comp σ s

/-! ## Lemma 3.6 and Thm. 3.7: the fourth-jet projector and the refinement splitting -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f` has homogeneous fourth jet `F`: `t⁻⁴ f(t X) → F X` as `t ↓ 0`. -/
def HasJet4 (f F : E → ℝ) : Prop :=
  ∀ X, Tendsto (fun t : ℝ => (t ^ 4)⁻¹ * f (t • X)) (𝓝[>] 0) (𝓝 (F X))

/-- Homogeneity of degree four under positive dilations. -/
def Homog4 (F : E → ℝ) : Prop := ∀ s : ℝ, 0 < s → ∀ X, F (s • X) = s ^ 4 * F X

/-- The exact positive refinement `(ℛ_t f)(X) = f(t X)`. -/
def refine (t : ℝ) (f : E → ℝ) : E → ℝ := fun X => f (t • X)

/-- **The fourth jet of the potential (Lemma 3.6).** A potential `W = W₄ + T` with `W₄`
homogeneous of degree four and `T = o(‖X‖⁴)` has fourth jet `W₄`. -/
theorem jet_of_split {W4 T : E → ℝ} (h4 : Homog4 W4) (hT0 : T 0 = 0)
    (hT : Tendsto (fun X => T X / ‖X‖ ^ 4) (𝓝[≠] 0) (𝓝 0)) : HasJet4 (fun X => W4 X + T X) W4 := by
  intro X
  have hW : ∀ t : ℝ, 0 < t → (t ^ 4)⁻¹ * (W4 (t • X) + T (t • X)) =
      W4 X + (t ^ 4)⁻¹ * T (t • X) := by
    intro t ht
    rw [h4 t ht, mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hrest : Tendsto (fun t : ℝ => (t ^ 4)⁻¹ * T (t • X)) (𝓝[>] 0) (𝓝 0) := by
    by_cases hX : X = 0
    · simp [hX, hT0]
    have hmap : Tendsto (fun t : ℝ => t • X) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 ((0 : ℝ) • X)) :=
          (continuous_id.smul continuous_const).tendsto 0
        rw [zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact smul_ne_zero (ne_of_gt ht) hX
    have h2 := (hT.comp hmap).mul_const (‖X‖ ^ 4)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [Function.comp, norm_smul, Real.norm_eq_abs, abs_of_pos ht', mul_pow]
    have hXn : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hX
    field_simp
  have := (tendsto_const_nhds (x := W4 X)).add hrest
  rw [add_zero] at this
  exact this.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hW t ht).symm)

/-- The fourth jet is unique. -/
theorem jet_unique {f F G : E → ℝ} (hF : HasJet4 f F) (hG : HasJet4 f G) : F = G :=
  funext fun X => tendsto_nhds_unique (hF X) (hG X)

/-- A homogeneous quartic is its own jet: the projector is idempotent. -/
theorem jet_self {F : E → ℝ} (hF : Homog4 F) : HasJet4 F F := by
  intro X
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [hF t ht' X, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **The projector commutes with refinement.** -/
theorem jet_refine {f F : E → ℝ} (hF : HasJet4 f F) {s : ℝ} (hs : 0 < s) :
    HasJet4 (refine s f) (fun X => s ^ 4 * F X) := by
  intro X
  have hmul : Tendsto (fun t : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ => s * t) (𝓝 0) (𝓝 (s * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hs ht
  have h := ((hF X).comp hmul).const_mul (s ^ 4)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  simp only [Function.comp, refine, smul_smul]
  field_simp

/-- The jet is linear. -/
theorem jet_add {f g F G : E → ℝ} (hF : HasJet4 f F) (hG : HasJet4 g G) :
    HasJet4 (fun X => f X + g X) (fun X => F X + G X) := fun X => by
  simpa [mul_add] using (hF X).add (hG X)

theorem jet_smul {f F : E → ℝ} (hF : HasJet4 f F) (a : ℝ) :
    HasJet4 (fun X => a * f X) (fun X => a * F X) := fun X => by
  simpa [mul_left_comm] using (hF X).const_mul a

/-- **The refinement splitting (Thm. 3.7).** `ℛ_t W = t⁴ W₄ + ℛ_t T`; the refinements of the tail
have zero fourth jet; and a multiple of a nonzero `W₄` with zero jet vanishes, so the two summands
meet only in zero. -/
theorem refinement_splitting {W4 T : E → ℝ} (h4 : Homog4 W4) (hW4 : W4 ≠ 0)
    (hTjet : HasJet4 T 0) {t : ℝ} (ht : 0 < t) :
    refine t (fun X => W4 X + T X) = (fun X => t ^ 4 * W4 X + refine t T X) ∧
      HasJet4 (refine t T) 0 ∧
      ∀ a : ℝ, HasJet4 (fun X => a * W4 X) 0 → a = 0 := by
  refine ⟨funext fun X => by simp [refine, h4 t ht], ?_, fun a ha => ?_⟩
  · have := jet_refine hTjet ht
    convert this using 1
    funext X; simp
  · have h1 := jet_unique ha (jet_smul (jet_self h4) a)
    by_contra hne
    apply hW4
    funext X
    have := congrFun h1 X
    simp only [Pi.zero_apply] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hne

section Similarity

open Matrix

/-! ## Prop. 3.8: discrete time labels are topological-order charts -/

/-- **Every finite acyclic adjacency admits an integer label increasing along it**: the number
of strict predecessors. -/
theorem time_chart {α : Type*} [Fintype α] (r : α → α → Prop)
    (hacyc : ∀ a, ¬ Relation.TransGen r a a) :
    ∃ τ : α → ℤ, ∀ a b, r a b → τ a < τ b := by
  classical
  refine ⟨fun a => ((Finset.univ.filter fun b => Relation.TransGen r b a).card : ℤ),
    fun a b hab => ?_⟩
  have hsub : (Finset.univ.filter fun c => Relation.TransGen r c a) ⊂
      (Finset.univ.filter fun c => Relation.TransGen r c b) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, by simp [Relation.TransGen.single hab], by simpa using hacyc a⟩
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.tail hab
  dsimp only
  exact_mod_cast Finset.card_lt_card hsub

/-! ## Prop. 3.9 and Thm. 3.10 (ii): frame changes act by similarity -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The relative carrier endomorphism `D_f = G_c⁻¹ Uᵀ G_{c'} U`, written with the inverse `Gi`. -/
def relDistortion (Gi Gc' U : Matrix n n ℝ) : Matrix n n ℝ := Gi * Uᵀ * Gc' * U

/-- **The relative distortion transforms by similarity.** Under the frame changes
`G ↦ Mᵀ G M` (so `G⁻¹ ↦ M⁻¹ G⁻¹ M⁻ᵀ`) and `U ↦ M'⁻¹ U M`, `D_f ↦ M⁻¹ D_f M`. -/
theorem relDistortion_frame (Gi Gc' U M Mi M' M'i : Matrix n n ℝ) (hM : M * Mi = 1)
    (hM' : M' * M'i = 1) :
    relDistortion (Mi * Gi * Miᵀ) (M'ᵀ * Gc' * M') (M'i * U * M) =
      Mi * relDistortion Gi Gc' U * M := by
  have h1 : Miᵀ * Mᵀ = 1 := by rw [← transpose_mul, hM, transpose_one]
  have h2 : M'iᵀ * M'ᵀ = 1 := by rw [← transpose_mul, hM', transpose_one]
  simp only [relDistortion, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Miᵀ Mᵀ, h1, Matrix.one_mul, ← Matrix.mul_assoc M'iᵀ M'ᵀ, h2,
    Matrix.one_mul, ← Matrix.mul_assoc M' M'i, hM', Matrix.one_mul]

/-- The transformed inverse is the inverse of the transformed form. -/
theorem frame_inverse (Gi G M Mi : Matrix n n ℝ) (hG : Gi * G = 1) (hM : M * Mi = 1) :
    (Mi * Gi * Miᵀ) * (Mᵀ * G * M) = 1 := by
  have hMi : Mi * M = 1 := mul_eq_one_comm.mp hM
  have h1 : Miᵀ * Mᵀ = 1 := by rw [← transpose_mul, hM, transpose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Miᵀ Mᵀ, h1, Matrix.one_mul, ← Matrix.mul_assoc Gi G, hG,
    Matrix.one_mul, hMi]

/-- **Holonomy transforms by similarity.** With frames `M k` (inverses `Mi k`) at the cells of
a chain and transports `U k : V_k → V_{k+1}`, the transformed product of the first `k`
transports is `M_k⁻¹ H_k M_0`. -/
theorem holonomy_frame (U M Mi : ℕ → Matrix n n ℝ) (hM : ∀ k, M k * Mi k = 1) (k : ℕ) :
    ((List.range k).map fun j => Mi (j + 1) * U j * M j).reverse.prod =
      Mi k * ((List.range k).map U).reverse.prod * M 0 := by
  induction k with
  | zero => simp [mul_eq_one_comm.mp (hM 0)]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.reverse_append,
      List.reverse_append, List.prod_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (M k) (Mi k), hM k, Matrix.one_mul]

/-- **Conjugation invariants**: trace and determinant of a similar endomorphism agree. -/
theorem similarity_invariants (A M Mi : Matrix n n ℝ) (hM : M * Mi = 1) :
    (Mi * A * M).trace = A.trace ∧ (Mi * A * M).det = A.det := by
  have hMi : Mi * M = 1 := mul_eq_one_comm.mp hM
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hM, Matrix.one_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Mi.det), mul_assoc, ← Matrix.det_mul, hMi,
      Matrix.det_one, mul_one]

/-! ## Prop. 3.13: finite Gaussian blocking and the physical pole -/

/-- **The physical block pole is independent of the blocking depth.** -/
theorem blocking_pole (μ0 l0 : ℝ) (hμ : 0 ≤ μ0) (n : ℕ) :
    Real.sqrt (2 * (4 ^ n * μ0)) / (2 ^ n * l0) = Real.sqrt (2 * μ0) / l0 := by
  have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show 2 * (4 ^ n * μ0) = (2 ^ n) ^ 2 * (2 * μ0) by rw [h4]; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  by_cases hl : l0 = 0
  · simp [hl]
  field_simp

end Similarity

end QEG.PaperV
