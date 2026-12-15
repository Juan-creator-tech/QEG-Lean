module

public import QEG.Unification.DirectionalComparison

@[expose] public section

/-!
# Gravity and electromagnetism: the fourth moment of the unit directions

Let `σ` be the surface measure on the unit sphere of `ℝ³` (Mathlib's `toSphere` of the
Lebesgue measure). Only its invariance under the linear isometries of `ℝ³` is used.

* `integral_isometry`: `∫ f (L n) dσ = ∫ f n dσ` for every linear isometry `L`.
* `sphere_moment`: `∫ n_i n_j n_k n_l dσ = σ(S²) · (δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk) / 15`.
  Sign reflections kill the odd moments, coordinate permutations equate the remaining ones
  pattern by pattern, `|n|⁴ = 1` gives `3A + 6B = σ(S²)`, and the rotation by `π/4` in a
  coordinate plane gives `A = 3B`.
* `comparison_sphere`: the directional comparison of `DirectionalComparison` is the mean
  square of the null record over the unit directions,
  `C(S) = (1/σ(S²)) ∫ ⟨n, S n⟩² dσ`.
-/

namespace QEG.Unification

open MeasureTheory Metric
open scoped Pointwise

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Surface measure of the unit sphere. -/
noncomputable abbrev σ : Measure S2 := (volume : Measure E3).toSphere

/-- A linear isometry restricted to the unit sphere. -/
noncomputable def sphereMap (L : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ₜ S2 :=
  L.toHomeomorph.subtype (fun x => by simp)

theorem sphereMap_apply (L : E3 ≃ₗᵢ[ℝ] E3) (n : S2) : ((sphereMap L n : S2) : E3) = L n := rfl

theorem preimage_cone (L : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap L ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨t, ht, y, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨t, ht, L n, ⟨sphereMap L n, hn, rfl⟩, by simp⟩
  · rintro ⟨t, ht, y, ⟨m, hm, rfl⟩, hx⟩
    refine ⟨t, ht, L.symm m, ⟨⟨L.symm m, by simp⟩, ?_, rfl⟩, ?_⟩
    · have : sphereMap L ⟨L.symm m, by simp⟩ = m := Subtype.ext (by simp [sphereMap_apply])
      simpa [this] using hm
    · apply L.injective
      simp [hx]

theorem measurePreserving_sphereMap (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphereMap L) σ σ := by
  refine ⟨(sphereMap L).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereMap L).measurable hs, σ,
    Measure.toSphere_apply' _ ((sphereMap L).measurable hs), Measure.toSphere_apply' _ hs,
    preimage_cone,
    L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]

theorem integral_isometry (L : E3 ≃ₗᵢ[ℝ] E3) (f : S2 → ℝ) :
    ∫ n, f (sphereMap L n) ∂σ = ∫ n, f n ∂σ :=
  (measurePreserving_sphereMap L).integral_comp' (f := (sphereMap L).toMeasurableEquiv) f

/-- Coordinate `i` of a unit direction. -/
noncomputable def co (i : Fin 3) (n : S2) : ℝ := (n : E3) i

theorem continuous_co (i : Fin 3) : Continuous (co i) := by
  unfold co; fun_prop

/-- Fourth moment integrand. -/
noncomputable def f4 (i j k l : Fin 3) (n : S2) : ℝ := co i n * co j n * co k n * co l n

/-- Fourth moment. -/
noncomputable def I4 (i j k l : Fin 3) : ℝ := ∫ n, f4 i j k l n ∂σ

theorem integrable_cont {g : S2 → ℝ} (hg : Continuous g) : Integrable g σ :=
  integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)

theorem integrable_f4 (i j k l : Fin 3) : Integrable (f4 i j k l) σ := by
  have := continuous_co i; have := continuous_co j; have := continuous_co k
  have := continuous_co l
  exact integrable_cont (by unfold f4; fun_prop)

/-- Sign of the reflection of coordinate `m` on coordinate `i`. -/
def sgn (m i : Fin 3) : ℝ := if i = m then -1 else 1

/-- Reflection of coordinate `m`. -/
noncomputable def coordRefl (m : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if i = m then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem co_refl (m i : Fin 3) (n : S2) : co i (sphereMap (coordRefl m) n) = sgn m i * co i n := by
  simp only [co, sphereMap_apply, coordRefl, LinearIsometryEquiv.piLpCongrRight_apply, sgn]
  split_ifs <;> simp

theorem I4_refl (m i j k l : Fin 3) :
    I4 i j k l = sgn m i * sgn m j * sgn m k * sgn m l * I4 i j k l := by
  unfold I4
  rw [← integral_const_mul, ← integral_isometry (coordRefl m)]
  congr 1; funext n
  simp only [f4, co_refl]; ring

theorem I4_odd {m i j k l : Fin 3} (h : sgn m i * sgn m j * sgn m k * sgn m l = -1) :
    I4 i j k l = 0 := by
  have := I4_refl m i j k l
  rw [h] at this; linarith

/-- Permutation of the coordinates. -/
noncomputable def coordPerm (e : Equiv.Perm (Fin 3)) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

theorem co_perm (e : Equiv.Perm (Fin 3)) (i : Fin 3) (n : S2) :
    co i (sphereMap (coordPerm e) n) = co (e.symm i) n := by
  simp [co, sphereMap_apply, coordPerm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]

theorem I4_perm (e : Equiv.Perm (Fin 3)) (i j k l : Fin 3) :
    I4 (e.symm i) (e.symm j) (e.symm k) (e.symm l) = I4 i j k l := by
  unfold I4
  conv_rhs => rw [← integral_isometry (coordPerm e)]
  simp only [f4, co_perm]

theorem I4_pairs (i j : Fin 3) : I4 i i j j = I4 j j i i := by
  simp only [I4, f4]; congr 1; funext n; ring

theorem sum_sq_co (n : S2) : co 0 n ^ 2 + co 1 n ^ 2 + co 2 n ^ 2 = 1 := by
  have h := n.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at h
  have h2 : (∑ i, ‖(n : E3).ofLp i‖ ^ 2) = 1 := by
    have := congrArg (· ^ 2) h
    simp only [one_pow] at this
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)] at this
  simpa [co, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h2

/-- Total weight of the sphere. -/
noncomputable abbrev σu : ℝ := σ.real Set.univ

theorem unit_constraint : ∑ i, ∑ j, I4 i i j j = σu := by
  have hint : ∀ i j : Fin 3, Integrable (f4 i i j j) σ := fun i j => integrable_f4 i i j j
  simp only [I4]
  have hin : ∀ i, ∑ j, ∫ n, f4 i i j j n ∂σ = ∫ n, ∑ j, f4 i i j j n ∂σ := fun i =>
    (integral_finsetSum _ fun j _ => hint i j).symm
  simp_rw [hin]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have : ∀ n : S2, ∑ i, ∑ j, f4 i i j j n = 1 := fun n => by
    have h := sum_sq_co n
    simp only [f4, Fin.sum_univ_three]
    nlinarith [h]
  simp_rw [this]
  simp [σu]

/-- Unit vector of the diagonal of the first coordinate plane. -/
noncomputable def wdiag : E3 :=
  (Real.sqrt 2)⁻¹ • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

theorem norm_wdiag : ‖wdiag‖ = ‖(EuclideanSpace.single 0 1 : E3)‖ := by
  rw [wdiag, norm_smul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]
  rw [abs_of_pos (by positivity), show (1 : ℝ) + 1 = 2 by norm_num, inv_mul_cancel₀ (by positivity)]

/-- Reflection sending the first coordinate axis to the diagonal. -/
noncomputable def diagRefl : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ ((EuclideanSpace.single 0 1 : E3) - wdiag))ᗮ.reflection

theorem co_diagRefl (n : S2) : co 0 (sphereMap diagRefl n) = (co 0 n + co 1 n) / Real.sqrt 2 := by
  have h1 : diagRefl (EuclideanSpace.single 0 1) = wdiag :=
    Submodule.reflection_sub norm_wdiag.symm
  have key : co 0 (sphereMap diagRefl n) =
      inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : E3) (diagRefl (n : E3)) := by
    rw [EuclideanSpace.inner_single_left]; simp [co, sphereMap_apply]
  rw [key, ← diagRefl.inner_map_map, h1]
  have : diagRefl (diagRefl (n : E3)) = n := Submodule.reflection_reflection _ _
  rw [this, wdiag, inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp [co]
  ring

theorem I4_rot : I4 0 0 0 0 =
    (1 / 4) * (I4 0 0 0 0 + 4 * I4 0 0 0 1 + 6 * I4 0 0 1 1 + 4 * I4 0 1 1 1 + I4 1 1 1 1) := by
  have hs : (Real.sqrt 2) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hpt : ∀ n, f4 0 0 0 0 (sphereMap diagRefl n) = (1 / 4) * (f4 0 0 0 0 n + 4 * f4 0 0 0 1 n +
      6 * f4 0 0 1 1 n + 4 * f4 0 1 1 1 n + f4 1 1 1 1 n) := by
    intro n
    simp only [f4, co_diagRefl]
    field_simp
    rw [hs]; ring
  conv_lhs => rw [I4, ← integral_isometry diagRefl]
  simp_rw [hpt]
  have i := integrable_f4
  rw [integral_const_mul, integral_add (by fun_prop (disch := exact i _ _ _ _)) (i 1 1 1 1),
    integral_add (by fun_prop (disch := exact i _ _ _ _)) ((i 0 1 1 1).const_mul _),
    integral_add (by fun_prop (disch := exact i _ _ _ _)) ((i 0 0 1 1).const_mul _),
    integral_add (i 0 0 0 0) ((i 0 0 0 1).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

set_option linter.unusedTactic false in
/-- **The fourth moment of the unit directions.** -/
theorem sphere_moment (i j k l : Fin 3) : I4 i j k l = moment4 i j k l * σu := by
  have h1111 : I4 1 1 1 1 = I4 0 0 0 0 := by
    simpa using I4_perm (Equiv.swap 0 1) 0 0 0 0
  have h2222 : I4 2 2 2 2 = I4 0 0 0 0 := by
    simpa using I4_perm (Equiv.swap 0 2) 0 0 0 0
  have h0022 : I4 0 0 2 2 = I4 0 0 1 1 := by
    have := I4_perm (Equiv.swap 1 2) 0 0 1 1
    rwa [show (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 by decide,
      show (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 by decide] at this
  have h1122 : I4 1 1 2 2 = I4 0 0 1 1 := by
    have := I4_perm (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 0 0 1 1
    have e0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 := by decide
    have e1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 := by decide
    rwa [Equiv.symm_symm, e0, e1] at this
  have hodd1 : I4 0 0 0 1 = 0 := I4_odd (m := 1) (by norm_num [sgn])
  have hodd2 : I4 0 1 1 1 = 0 := I4_odd (m := 0) (by norm_num [sgn])
  have hrot := I4_rot
  have hcon := unit_constraint
  simp only [Fin.sum_univ_three] at hcon
  rw [I4_pairs 1 0, I4_pairs 2 0, I4_pairs 2 1, h1111, h2222, h0022, h1122] at hcon
  rw [hodd1, hodd2, h1111] at hrot
  have hBv : I4 0 0 1 1 = σu / 15 := by linarith
  have hAv : I4 0 0 0 0 = σu / 5 := by linarith
  have hA : ∀ a : Fin 3, I4 a a a a = σu / 5 := by
    intro a; fin_cases a
    · exact hAv
    · simpa [h1111] using hAv
    · simpa [h2222] using hAv
  have hB : ∀ a b : Fin 3, a < b → I4 a a b b = σu / 15 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab
    · exact hBv
    · simpa [h0022] using hBv
    · simpa [h1122] using hBv
  have h0000 : I4 0 0 0 0 = moment4 0 0 0 0 * σu := by
    rw [hA 0]; simp [moment4]; try ring
  have h0001 : I4 0 0 0 1 = moment4 0 0 0 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0002 : I4 0 0 0 2 = moment4 0 0 0 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0010 : I4 0 0 1 0 = moment4 0 0 1 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0011 : I4 0 0 1 1 = moment4 0 0 1 1 * σu := by
    rw [hB 0 1 (by decide)]; simp [moment4]; try ring
  have h0012 : I4 0 0 1 2 = moment4 0 0 1 2 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0020 : I4 0 0 2 0 = moment4 0 0 2 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0021 : I4 0 0 2 1 = moment4 0 0 2 1 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0022 : I4 0 0 2 2 = moment4 0 0 2 2 * σu := by
    rw [hB 0 2 (by decide)]; simp [moment4]; try ring
  have h0100 : I4 0 1 0 0 = moment4 0 1 0 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0101 : I4 0 1 0 1 = moment4 0 1 0 1 * σu := by
    rw [show I4 0 1 0 1 = I4 0 0 1 1 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 1 (by decide)]; simp [moment4]; try ring
  have h0102 : I4 0 1 0 2 = moment4 0 1 0 2 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0110 : I4 0 1 1 0 = moment4 0 1 1 0 * σu := by
    rw [show I4 0 1 1 0 = I4 0 0 1 1 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 1 (by decide)]; simp [moment4]; try ring
  have h0111 : I4 0 1 1 1 = moment4 0 1 1 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0112 : I4 0 1 1 2 = moment4 0 1 1 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0120 : I4 0 1 2 0 = moment4 0 1 2 0 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0121 : I4 0 1 2 1 = moment4 0 1 2 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0122 : I4 0 1 2 2 = moment4 0 1 2 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0200 : I4 0 2 0 0 = moment4 0 2 0 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0201 : I4 0 2 0 1 = moment4 0 2 0 1 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0202 : I4 0 2 0 2 = moment4 0 2 0 2 * σu := by
    rw [show I4 0 2 0 2 = I4 0 0 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 2 (by decide)]; simp [moment4]; try ring
  have h0210 : I4 0 2 1 0 = moment4 0 2 1 0 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0211 : I4 0 2 1 1 = moment4 0 2 1 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0212 : I4 0 2 1 2 = moment4 0 2 1 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0220 : I4 0 2 2 0 = moment4 0 2 2 0 * σu := by
    rw [show I4 0 2 2 0 = I4 0 0 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 2 (by decide)]; simp [moment4]; try ring
  have h0221 : I4 0 2 2 1 = moment4 0 2 2 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h0222 : I4 0 2 2 2 = moment4 0 2 2 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1000 : I4 1 0 0 0 = moment4 1 0 0 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1001 : I4 1 0 0 1 = moment4 1 0 0 1 * σu := by
    rw [show I4 1 0 0 1 = I4 0 0 1 1 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 1 (by decide)]; simp [moment4]; try ring
  have h1002 : I4 1 0 0 2 = moment4 1 0 0 2 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1010 : I4 1 0 1 0 = moment4 1 0 1 0 * σu := by
    rw [show I4 1 0 1 0 = I4 0 0 1 1 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 1 (by decide)]; simp [moment4]; try ring
  have h1011 : I4 1 0 1 1 = moment4 1 0 1 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1012 : I4 1 0 1 2 = moment4 1 0 1 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1020 : I4 1 0 2 0 = moment4 1 0 2 0 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1021 : I4 1 0 2 1 = moment4 1 0 2 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1022 : I4 1 0 2 2 = moment4 1 0 2 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1100 : I4 1 1 0 0 = moment4 1 1 0 0 * σu := by
    rw [show I4 1 1 0 0 = I4 0 0 1 1 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 1 (by decide)]; simp [moment4]; try ring
  have h1101 : I4 1 1 0 1 = moment4 1 1 0 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1102 : I4 1 1 0 2 = moment4 1 1 0 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1110 : I4 1 1 1 0 = moment4 1 1 1 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1111 : I4 1 1 1 1 = moment4 1 1 1 1 * σu := by
    rw [hA 1]; simp [moment4]; try ring
  have h1112 : I4 1 1 1 2 = moment4 1 1 1 2 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1120 : I4 1 1 2 0 = moment4 1 1 2 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1121 : I4 1 1 2 1 = moment4 1 1 2 1 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1122 : I4 1 1 2 2 = moment4 1 1 2 2 * σu := by
    rw [hB 1 2 (by decide)]; simp [moment4]; try ring
  have h1200 : I4 1 2 0 0 = moment4 1 2 0 0 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1201 : I4 1 2 0 1 = moment4 1 2 0 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1202 : I4 1 2 0 2 = moment4 1 2 0 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1210 : I4 1 2 1 0 = moment4 1 2 1 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1211 : I4 1 2 1 1 = moment4 1 2 1 1 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1212 : I4 1 2 1 2 = moment4 1 2 1 2 * σu := by
    rw [show I4 1 2 1 2 = I4 1 1 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 1 2 (by decide)]; simp [moment4]; try ring
  have h1220 : I4 1 2 2 0 = moment4 1 2 2 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h1221 : I4 1 2 2 1 = moment4 1 2 2 1 * σu := by
    rw [show I4 1 2 2 1 = I4 1 1 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 1 2 (by decide)]; simp [moment4]; try ring
  have h1222 : I4 1 2 2 2 = moment4 1 2 2 2 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2000 : I4 2 0 0 0 = moment4 2 0 0 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2001 : I4 2 0 0 1 = moment4 2 0 0 1 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2002 : I4 2 0 0 2 = moment4 2 0 0 2 * σu := by
    rw [show I4 2 0 0 2 = I4 0 0 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 2 (by decide)]; simp [moment4]; try ring
  have h2010 : I4 2 0 1 0 = moment4 2 0 1 0 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2011 : I4 2 0 1 1 = moment4 2 0 1 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2012 : I4 2 0 1 2 = moment4 2 0 1 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2020 : I4 2 0 2 0 = moment4 2 0 2 0 * σu := by
    rw [show I4 2 0 2 0 = I4 0 0 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 2 (by decide)]; simp [moment4]; try ring
  have h2021 : I4 2 0 2 1 = moment4 2 0 2 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2022 : I4 2 0 2 2 = moment4 2 0 2 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2100 : I4 2 1 0 0 = moment4 2 1 0 0 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2101 : I4 2 1 0 1 = moment4 2 1 0 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2102 : I4 2 1 0 2 = moment4 2 1 0 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2110 : I4 2 1 1 0 = moment4 2 1 1 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2111 : I4 2 1 1 1 = moment4 2 1 1 1 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2112 : I4 2 1 1 2 = moment4 2 1 1 2 * σu := by
    rw [show I4 2 1 1 2 = I4 1 1 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 1 2 (by decide)]; simp [moment4]; try ring
  have h2120 : I4 2 1 2 0 = moment4 2 1 2 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2121 : I4 2 1 2 1 = moment4 2 1 2 1 * σu := by
    rw [show I4 2 1 2 1 = I4 1 1 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 1 2 (by decide)]; simp [moment4]; try ring
  have h2122 : I4 2 1 2 2 = moment4 2 1 2 2 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2200 : I4 2 2 0 0 = moment4 2 2 0 0 * σu := by
    rw [show I4 2 2 0 0 = I4 0 0 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 0 2 (by decide)]; simp [moment4]; try ring
  have h2201 : I4 2 2 0 1 = moment4 2 2 0 1 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2202 : I4 2 2 0 2 = moment4 2 2 0 2 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2210 : I4 2 2 1 0 = moment4 2 2 1 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2211 : I4 2 2 1 1 = moment4 2 2 1 1 * σu := by
    rw [show I4 2 2 1 1 = I4 1 1 2 2 by simp only [I4, f4]; congr 1; funext n; ring, hB 1 2 (by decide)]; simp [moment4]; try ring
  have h2212 : I4 2 2 1 2 = moment4 2 2 1 2 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2220 : I4 2 2 2 0 = moment4 2 2 2 0 * σu := by
    rw [I4_odd (m := 0) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2221 : I4 2 2 2 1 = moment4 2 2 2 1 * σu := by
    rw [I4_odd (m := 1) (by norm_num [sgn])]; simp [moment4]; try ring
  have h2222 : I4 2 2 2 2 = moment4 2 2 2 2 * σu := by
    rw [hA 2]; simp [moment4]; try ring
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> assumption

theorem σu_pos : 0 < σu := by
  rw [σu, σ, Measure.toSphere_real_apply_univ]
  have : 0 < (volume : Measure E3).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  positivity

/-- **The directional comparison is the mean square of the null record over the unit
directions.** -/
theorem comparison_sphere (S : Matrix (Fin 3) (Fin 3) ℝ) :
    comparison S = (∫ n, (∑ i, ∑ j, S i j * co i n * co j n) ^ 2 ∂σ) / σu := by
  have hpt : ∀ n, (∑ i, ∑ j, S i j * co i n * co j n) ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l, S i j * S k l * f4 i j k l n := fun n => by
    simp only [f4, Fin.sum_univ_three]; ring
  simp_rw [hpt]
  have hi := integrable_f4
  have h4 : ∀ i j k, ∫ n, ∑ l, S i j * S k l * f4 i j k l n ∂σ =
      ∑ l, S i j * S k l * I4 i j k l := fun i j k => by
    rw [integral_finsetSum _ fun l _ => (hi i j k l).const_mul _]
    simp_rw [integral_const_mul, I4]
  have h3 : ∀ i j, ∫ n, ∑ k, ∑ l, S i j * S k l * f4 i j k l n ∂σ =
      ∑ k, ∑ l, S i j * S k l * I4 i j k l := fun i j => by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hi i j k l).const_mul _]
    simp_rw [h4]
  have h2 : ∀ i, ∫ n, ∑ j, ∑ k, ∑ l, S i j * S k l * f4 i j k l n ∂σ =
      ∑ j, ∑ k, ∑ l, S i j * S k l * I4 i j k l := fun i => by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => (hi i j k l).const_mul _]
    simp_rw [h3]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _
    fun k _ => integrable_finsetSum _ fun l _ => (hi i j k l).const_mul _]
  simp_rw [h2, sphere_moment]
  rw [eq_div_iff σu_pos.ne']
  simp only [comparison, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end QEG.Unification
