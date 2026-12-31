module

public import QEG.PaperVN.FastFeshbachN

/-!
# The Gaussian moments of the cell fields and the vacuum expectation of the vertex (Paper V, Supplement,
Lemma S1.44, step «Tree term»)

* `StdWick` (cited, Isserlis): the moments up to fourth order of the standard Gaussian of `ℝ⁶`, in the form of the
  structure `WickMoments` of `CouplingMapDerivation`;
* `wick_scale`, `wick_map`: the moments transported by a coordinate rescaling and through the law of a random
  vector;
* `vac_wick`: under the free vacuum of the step each cell field `y_c` has the moments of a centred Gaussian with
  covariance `diag(cellVar)` (`cell_law`, `pi_gauss_eq_map`);
* `integral_vert`: the vacuum expectation of the vertex polynomial is the polynomial `vacPoly` of the expectations;
* `Vexp`, `Vexp_line`: the vacuum expectation `⟨0|V(u)|0⟩` at complex retained field `u` and its reading on a
  complex line through a real direction, the field «tree term» of `StepRealization`.
-/

@[expose] public section

namespace QEG.PaperVN.FastWick

open MeasureTheory ProbabilityTheory Matrix QEG.PaperVN.Blocking QEG.PaperVN.FastCell QEG.PaperVN.FastVertex
  QEG.PaperVN.FastSector QEG.PaperVN.EtaRemainder QEG.N.Gravity.QuarticBeta QEG.PaperVN.FastComplex
  QEG.PaperVN.FastFeshbach
open scoped NNReal

/-- **Isserlis' theorem for the standard Gaussian of `ℝ⁶` (cited)**: the coordinates have the moments
`E gᵢgⱼ = δᵢⱼ`, vanishing third moments and `E gᵢgⱼgₖgₗ = δᵢⱼδₖₗ + δᵢₖδⱼₗ + δᵢₗδⱼₖ`, the monomials of degree two to
four being integrable. -/
def StdWick : Prop := WickMoments stdCell (fun g => g) (1 : Matrix (Fin 6) (Fin 6) ℝ)

section General

variable {Ω : Type*} [MeasurableSpace Ω] {m : Type*} [Fintype m] [DecidableEq m] {P : Measure Ω}

/-- **Rescaled coordinates**: `aᵢ yᵢ` has covariance `aᵢaⱼKᵢⱼ`. -/
theorem wick_scale {y : Ω → m → ℝ} {K : Matrix m m ℝ} (hW : WickMoments P y K) (a : m → ℝ) :
    WickMoments P (fun ω i => a i * y ω i) (fun i j => a i * a j * K i j) where
  int2 i j := ((hW.int2 i j).const_mul (a i * a j)).congr (Filter.Eventually.of_forall fun ω => by ring)
  int3 i j k := ((hW.int3 i j k).const_mul (a i * a j * a k)).congr
    (Filter.Eventually.of_forall fun ω => by ring)
  int4 i j k l := ((hW.int4 i j k l).const_mul (a i * a j * a k * a l)).congr
    (Filter.Eventually.of_forall fun ω => by ring)
  m2 i j := by
    rw [show (fun ω => a i * y ω i * (a j * y ω j)) = fun ω => a i * a j * (y ω i * y ω j) from
      funext fun ω => by ring, integral_const_mul, hW.m2]
  m3 i j k := by
    rw [show (fun ω => a i * y ω i * (a j * y ω j) * (a k * y ω k)) =
      fun ω => a i * a j * a k * (y ω i * y ω j * y ω k) from funext fun ω => by ring,
      integral_const_mul, hW.m3, mul_zero]
  m4 i j k l := by
    rw [show (fun ω => a i * y ω i * (a j * y ω j) * (a k * y ω k) * (a l * y ω l)) =
      fun ω => a i * a j * a k * a l * (y ω i * y ω j * y ω k * y ω l) from funext fun ω => by ring,
      integral_const_mul, hW.m4]
    ring

/-- **Through the law of a random vector**: the moments of `f` under `P` are those of the coordinates under the law
`P ∘ f⁻¹`. -/
theorem wick_map {f : Ω → m → ℝ} (hf : Measurable f) {K : Matrix m m ℝ}
    (hW : WickMoments (P.map f) (fun x => x) K) : WickMoments P f K where
  int2 i j := (integrable_map_measure (by fun_prop) hf.aemeasurable).mp (hW.int2 i j)
  int3 i j k := (integrable_map_measure (by fun_prop) hf.aemeasurable).mp (hW.int3 i j k)
  int4 i j k l := (integrable_map_measure (by fun_prop) hf.aemeasurable).mp (hW.int4 i j k l)
  m2 i j := by
    have := hW.m2 i j
    rwa [integral_map hf.aemeasurable (by fun_prop)] at this
  m3 i j k := by
    have := hW.m3 i j k
    rwa [integral_map hf.aemeasurable (by fun_prop)] at this
  m4 i j k l := by
    have := hW.m4 i j k l
    rwa [integral_map hf.aemeasurable (by fun_prop)] at this

/-- the converse transport: the moments of the coordinates under the law of `f` -/
theorem wick_of_map {f : Ω → m → ℝ} (hf : Measurable f) {K : Matrix m m ℝ}
    (hW : WickMoments P f K) : WickMoments (P.map f) (fun x => x) K where
  int2 i j := (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr (hW.int2 i j)
  int3 i j k := (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr (hW.int3 i j k)
  int4 i j k l := (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr (hW.int4 i j k l)
  m2 i j := by rw [integral_map hf.aemeasurable (by fun_prop)]; exact hW.m2 i j
  m3 i j k := by rw [integral_map hf.aemeasurable (by fun_prop)]; exact hW.m3 i j k
  m4 i j k l := by rw [integral_map hf.aemeasurable (by fun_prop)]; exact hW.m4 i j k l

/-- a measurable function with integrable square is integrable under a finite measure -/
theorem integrable_of_sq [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g)
    (h2 : Integrable (fun ω => g ω * g ω) P) : Integrable g P :=
  ((integrable_const 1).add h2).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    show |g ω| ≤ 1 + g ω * g ω
    nlinarith [abs_nonneg (g ω), sq_abs (g ω), sq_nonneg (|g ω| - 1)])

end General

/-! ## The cell fields under the vacuum of the step -/

/-- **The Gaussian moments of a cell field**: under the free vacuum of the step the six components of `y_c` have the
moments of a centred Gaussian with covariance `diag(cellVar)`. -/
theorem vac_wick (hW : StdWick) (μτ μS : ℝ) (c : Fin 8) :
    WickMoments (vac μτ μS) (fun z => fastEmb z c) (diagonal fun i => (cellVar μτ μS i : ℝ)) := by
  set a : Fin 6 → ℝ := fun i => Real.sqrt (cellVar μτ μS i)
  have hK : (fun i j => a i * a j * (1 : Matrix (Fin 6) (Fin 6) ℝ) i j) =
      diagonal fun i => (cellVar μτ μS i : ℝ) := by
    funext i j
    by_cases h : i = j
    · subst h; simp [a, Matrix.one_apply, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
    · simp [Matrix.one_apply, h]
  have hs := wick_scale hW a
  rw [hK] at hs
  have hsc : Measurable fun g : Fin 6 → ℝ => fun i => a i * g i := by fun_prop
  have hlaw := wick_of_map hsc hs
  rw [show (stdCell.map fun g i => a i * g i) = Measure.pi fun i => gaussianReal 0 (cellVar μτ μS i) from
    (pi_gauss_eq_map _).symm, ← cell_law μτ μS c] at hlaw
  exact wick_map (fastEmb_measurable c) hlaw

/-! ## The vacuum expectation of the vertex -/

section Vertex

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]

theorem int_T4_4 (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) {y : Ω → Fin 6 → ℝ}
    (h : ∀ i j k l, Integrable (fun ω => y ω i * y ω j * y ω k * y ω l) P) :
    Integrable (fun ω => T4 T (y ω) (y ω) (y ω) (y ω)) P := by
  unfold T4
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact ((h i j k l).const_mul (T i j k l)).congr (Filter.Eventually.of_forall fun ω => by ring)

theorem int_T4_3 (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) {y : Ω → Fin 6 → ℝ}
    (h : ∀ j k l, Integrable (fun ω => y ω j * y ω k * y ω l) P) :
    Integrable (fun ω => T4 T v (y ω) (y ω) (y ω)) P := by
  unfold T4
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact ((h j k l).const_mul (T i j k l * v i)).congr (Filter.Eventually.of_forall fun ω => by ring)

theorem int_T4_2 (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) {y : Ω → Fin 6 → ℝ}
    (h : ∀ k l, Integrable (fun ω => y ω k * y ω l) P) :
    Integrable (fun ω => T4 T v v (y ω) (y ω)) P := by
  unfold T4
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact ((h k l).const_mul (T i j k l * v i * v j)).congr (Filter.Eventually.of_forall fun ω => by ring)

theorem int_T4_1 (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) {y : Ω → Fin 6 → ℝ}
    (h : ∀ l, Integrable (fun ω => y ω l) P) :
    Integrable (fun ω => T4 T v v v (y ω)) P := by
  unfold T4
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact ((h l).const_mul (T i j k l * v i * v j * v k)).congr (Filter.Eventually.of_forall fun ω => by ring)

/-- the vertex polynomial with its five coefficients collected -/
theorem vert_collect (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (y : ι → Fin 6 → ℝ) (s : ℂ) :
    vert T v y s = ((∑ j, T4 T (y j) (y j) (y j) (y j) / 24 : ℝ) : ℂ) +
      ((∑ j, 4 * T4 T v (y j) (y j) (y j) / 24 : ℝ) : ℂ) * s +
      ((∑ j, 6 * T4 T v v (y j) (y j) / 24 : ℝ) : ℂ) * s ^ 2 +
      ((∑ j, 4 * T4 T v v v (y j) / 24 : ℝ) : ℂ) * s ^ 3 + ((∑ _j : ι, T4 T v v v v / 24 : ℝ) : ℂ) * s ^ 4 := by
  unfold vert
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_mul]

/-- **The vacuum expectation of the vertex** is the polynomial `vacPoly` of the expectations of its coefficients. -/
theorem integral_vert (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ) (Y : Ω → ι → Fin 6 → ℝ)
    (hY : ∀ j l, Measurable fun ω => Y ω j l) {K : ι → Matrix (Fin 6) (Fin 6) ℝ}
    (hW : ∀ j, WickMoments P (fun ω => Y ω j) (K j)) (s : ℂ) :
    ∫ ω, vert T v (Y ω) s ∂P = vacPoly P T v Y s := by
  have h1 : ∀ j l, Integrable (fun ω => Y ω j l) P := fun j l =>
    integrable_of_sq (hY j l) ((hW j).int2 l l)
  have i4 : Integrable (fun ω => ∑ j, T4 T (Y ω j) (Y ω j) (Y ω j) (Y ω j) / 24) P :=
    integrable_finsetSum _ fun j _ => (int_T4_4 T (hW j).int4).div_const _
  have i3 : Integrable (fun ω => ∑ j, 4 * T4 T v (Y ω j) (Y ω j) (Y ω j) / 24) P :=
    integrable_finsetSum _ fun j _ => ((int_T4_3 T v (hW j).int3).const_mul 4).div_const _
  have i2 : Integrable (fun ω => ∑ j, 6 * T4 T v v (Y ω j) (Y ω j) / 24) P :=
    integrable_finsetSum _ fun j _ => ((int_T4_2 T v (hW j).int2).const_mul 6).div_const _
  have i1 : Integrable (fun ω => ∑ j, 4 * T4 T v v v (Y ω j) / 24) P :=
    integrable_finsetSum _ fun j _ => ((int_T4_1 T v (h1 j)).const_mul 4).div_const _
  have i0 : Integrable (fun _ω : Ω => ∑ _j : ι, T4 T v v v v / 24) P := integrable_const _
  simp_rw [vert_collect]
  have c4 := i4.ofReal (𝕜 := ℂ)
  have c3 := (i3.ofReal (𝕜 := ℂ)).mul_const s
  have c2 := (i2.ofReal (𝕜 := ℂ)).mul_const (s ^ 2)
  have c1 := (i1.ofReal (𝕜 := ℂ)).mul_const (s ^ 3)
  have c0 := (i0.ofReal (𝕜 := ℂ)).mul_const (s ^ 4)
  rw [integral_add, integral_add, integral_add, integral_add, integral_mul_const, integral_mul_const,
    integral_mul_const, integral_mul_const]
  · simp only [integral_complex_ofReal]; rfl
  all_goals first
    | exact c4 | exact c3 | exact c2 | exact c1 | exact c0 | exact c4.add c3 | exact (c4.add c3).add c2
    | exact ((c4.add c3).add c2).add c1

end Vertex

/-! ## The tree term of the concrete block -/

/-- **The vacuum expectation of the vertex at complex retained field `u`**: `⟨0|V(u)|0⟩ = ∫ V(u) dvac`, with the
complex vertex `vertC` of the step chart tensor at the collective field `u/√8`. -/
noncomputable def Vexp (u0 u1 u2 μτ μS : ℝ) (z : Fin 6 → ℂ) : ℂ :=
  ∫ y, vertC (Lam u0 u1 u2) (wz z) y ∂vac μτ μS

theorem wz_line (X : Fin 6 → ℝ) (s : ℂ) : wz (s • cpx X) = s • cpx ((1 / Real.sqrt 8) • X) := by
  funext a
  simp only [wz, cpx, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- **The tree-term field of `StepRealization` on the concrete block.** On the complex line through a real
direction `X`, the vacuum expectation of the vertex is the vacuum polynomial of the cell fields of the free vacuum
along `X/√8`; the cell fields sum to zero and have Gaussian moments. -/
theorem Vexp_line (hW : StdWick) (u0 u1 u2 μτ μS : ℝ) :
    (∀ z, ∑ c, fastEmb z c = 0) ∧
      (∀ c, ∃ K, WickMoments (vac μτ μS) (fun z => fastEmb z c) K) ∧
      ∀ X (s : ℂ), Vexp u0 u1 u2 μτ μS (s • cpx X) =
        vacPoly (vac μτ μS) (Lam u0 u1 u2) ((1 / Real.sqrt 8) • X) fastEmb s := by
  refine ⟨fun z => funext fun e => by
      simpa using QEG.PaperVN.FastSecond.cell_sum_zero z e,
    fun c => ⟨_, vac_wick hW μτ μS c⟩, fun X s => ?_⟩
  unfold Vexp
  simp_rw [wz_line, vertC_line]
  exact integral_vert _ _ fastEmb (fun c l => (fastEmb_measurable c).eval) (fun c => vac_wick hW μτ μS c) s

end QEG.PaperVN.FastWick
