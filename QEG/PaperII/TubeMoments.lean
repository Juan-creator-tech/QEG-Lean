module

public import QEG.Moments
public import QEG.PaperII.Geodesic

@[expose] public section

/-!
# Paper II, Section 6: the moment laws of a small source from its conservation law

A source on a world tube has densities `T^{αβ}(t, x)` (the factor `√-G` included),
symmetric, `C¹` and supported in a fixed compact region `K ⊂ ℝ³`. Its covariant
conservation reads `∂_t T^{0ν} + ∂_j T^{jν} = -Γ^ν_{αβ} T^{αβ}`. At leading order in the size
of the tube the connection is its value `γ(t)` at the centre, and the dipole moments
`∫ (x^j - z^j) T^{αβ}` vanish. Then, with `M^{αβ} = ∫ T^{αβ}`:

* `monopole_law`: `d M^{0ν}/dt = -γ^ν_{αβ} M^{αβ}`;
* `dipole_law`: `d (z^j M^{0ν})/dt = M^{jν} - z^j γ^ν_{αβ} M^{αβ}`.

These are the two balance laws used by `geodesic_of_moments`; `geodesic_free_fall` chains
them: a small conserved source with nonzero monopole falls along a geodesic of the
connection at its centre.
-/

namespace QEG.PaperII

open MeasureTheory QEG.Moments

/-- A conserved source on a world tube, at leading order in the size of the tube. -/
structure TubeSource (K : Set (Fin 3 → ℝ)) (T : ℝ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (γ : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop where
  compact : IsCompact K
  smooth : ∀ α β, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => T p.1 p.2 α β)
  supp : ∀ t x α β, x ∉ K → T t x α β = 0
  /-- `∂_t T^{0ν} + ∂_j T^{jν} = -γ^ν_{αβ} T^{αβ}`. -/
  cons : ∀ t x ν, deriv (fun s => T s x 0 ν) t +
      ∑ j : Fin 3, fderiv ℝ (fun y => T t y j.succ ν) x (e j) =
    -∑ α, ∑ β, γ t ν α β * T t x α β

variable {K : Set (Fin 3 → ℝ)} {T : ℝ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℝ}
  {γ : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ}

theorem TubeSource.slice (src : TubeSource K T γ) (t : ℝ) (α β : Fin 4) :
    ContDiff ℝ 1 (fun y => T t y α β) :=
  slice_smooth (h := fun p : ℝ × (Fin 3 → ℝ) => T p.1 p.2 α β) (src.smooth α β) t

theorem TubeSource.hcs (src : TubeSource K T γ) (t : ℝ) (α β : Fin 4) :
    HasCompactSupport (fun y => T t y α β) :=
  hasCompactSupport_of_subset src.compact (fun x hx => src.supp t x α β hx)

theorem TubeSource.integrable (src : TubeSource K T γ) (t : ℝ) (α β : Fin 4) :
    Integrable (fun y => T t y α β) :=
  (src.slice t α β).continuous.integrable_of_hasCompactSupport (src.hcs t α β)

theorem TubeSource.integrable_coord (src : TubeSource K T γ) (t : ℝ) (α β : Fin 4) (j : Fin 3) :
    Integrable (fun y : Fin 3 → ℝ => y j * T t y α β) :=
  ((continuous_apply j).mul (src.slice t α β).continuous).integrable_of_hasCompactSupport
    (src.hcs t α β).mul_left

theorem TubeSource.integrable_fderiv (src : TubeSource K T γ) (t : ℝ) (α β : Fin 4) (j : Fin 3) :
    Integrable (fun y => fderiv ℝ (fun y => T t y α β) y (e j)) :=
  (((src.slice t α β).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    |>.integrable_of_hasCompactSupport ((src.hcs t α β).fderiv_apply (𝕜 := ℝ) (e j))

theorem TubeSource.integral_source (src : TubeSource K T γ) (t : ℝ) (ν : Fin 4)
    (w : (Fin 3 → ℝ) → ℝ) (hw : Continuous w) :
    ∫ x, w x * (-∑ α, ∑ β, γ t ν α β * T t x α β) =
      -∑ α, ∑ β, γ t ν α β * ∫ x, w x * T t x α β := by
  have hint : ∀ α β, Integrable (fun x => w x * T t x α β) := fun α β =>
    (hw.mul (src.slice t α β).continuous).integrable_of_hasCompactSupport (src.hcs t α β).mul_left
  simp only [mul_neg, Finset.mul_sum]
  rw [integral_neg, integral_finsetSum _ (fun α _ => integrable_finsetSum _
    (fun β _ => ((hint α β).const_mul (γ t ν α β)).congr (by
      filter_upwards with x; ring)))]
  congr 1; refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ (fun β _ => ((hint α β).const_mul (γ t ν α β)).congr (by
      filter_upwards with x; ring))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← integral_const_mul]; congr 1; funext x; ring

/-- **The monopole law.** -/
theorem monopole_law (src : TubeSource K T γ) (t : ℝ) (ν : Fin 4) :
    HasDerivAt (fun s => ∫ x, T s x 0 ν)
      (-∑ α, ∑ β, γ t ν α β * ∫ x, T t x α β) t := by
  have h := hasDerivAt_integral (g := fun s x => T s x 0 ν) src.compact (src.smooth 0 ν)
    (fun s x hx => src.supp s x 0 ν hx) t
  convert h using 1
  have hd : ∀ x, deriv (fun s => T s x 0 ν) t =
      (-∑ α, ∑ β, γ t ν α β * T t x α β) -
        ∑ j : Fin 3, fderiv ℝ (fun y => T t y j.succ ν) x (e j) := by
    intro x; have := src.cons t x ν; linarith
  simp only [hd]
  rw [integral_sub _ (integrable_finsetSum _ fun j _ => src.integrable_fderiv t j.succ ν j)]
  · rw [integral_finsetSum _ (fun j _ => src.integrable_fderiv t j.succ ν j)]
    simp only [integral_fderiv_eq_zero (src.slice t _ ν) (src.hcs t _ ν), Finset.sum_const_zero,
      sub_zero]
    have := src.integral_source t ν (fun _ => 1) continuous_const
    simp only [one_mul] at this
    exact this.symm
  · have := src.integral_source t ν (fun _ => 1) continuous_const
    have hi : Integrable (fun x => -∑ α, ∑ β, γ t ν α β * T t x α β) := by
      refine (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
        (src.integrable t α β).const_mul _).neg
    exact hi

/-- The centre of the tube: the dipole moments vanish. -/
def Centred (T : ℝ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℝ) (z : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ s α β j, ∫ x, (x j - z s j) * T s x α β = 0

theorem TubeSource.coord_moment (src : TubeSource K T γ) {z : ℝ → Fin 3 → ℝ} (hz : Centred T z)
    (s : ℝ) (α β : Fin 4) (j : Fin 3) :
    ∫ x, x j * T s x α β = z s j * ∫ x, T s x α β := by
  have h := hz s α β j
  simp only [sub_mul] at h
  rw [integral_sub (src.integrable_coord s α β j) ((src.integrable s α β).const_mul _),
    integral_const_mul] at h
  linarith

/-- **The dipole law.** -/
theorem dipole_law (src : TubeSource K T γ) {z : ℝ → Fin 3 → ℝ} (hz : Centred T z)
    (t : ℝ) (j : Fin 3) (ν : Fin 4) :
    HasDerivAt (fun s => z s j * ∫ x, T s x 0 ν)
      ((∫ x, T t x j.succ ν) - z t j * ∑ α, ∑ β, γ t ν α β * ∫ x, T t x α β) t := by
  have hfun : (fun s => z s j * ∫ x, T s x 0 ν) = fun s => ∫ x, x j * T s x 0 ν := by
    funext s; rw [src.coord_moment hz s 0 ν j]
  rw [hfun]
  have hsm : ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => p.2 j * T p.1 p.2 0 ν) :=
    (show ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => p.2 j) by fun_prop).mul (src.smooth 0 ν)
  have h := hasDerivAt_integral (g := fun s x => x j * T s x 0 ν) src.compact hsm
    (fun s x hx => by simp [src.supp s x 0 ν hx]) t
  convert h using 1
  have hd : ∀ x, deriv (fun s => x j * T s x 0 ν) t =
      x j * (-∑ α, ∑ β, γ t ν α β * T t x α β) -
        ∑ k : Fin 3, x j * fderiv ℝ (fun y => T t y k.succ ν) x (e k) := by
    intro x
    rw [deriv_const_mul_field']
    show x j * deriv (fun s => T s x 0 ν) t = _
    rw [← Finset.mul_sum, ← mul_sub]
    congr 1; have := src.cons t x ν; linarith
  simp only [hd]
  have hsrc : Integrable (fun x : Fin 3 → ℝ => x j * (-∑ α, ∑ β, γ t ν α β * T t x α β)) := by
    have : (fun x : Fin 3 → ℝ => x j * (-∑ α, ∑ β, γ t ν α β * T t x α β)) =
        fun x => -∑ α, ∑ β, γ t ν α β * (x j * T t x α β) := by
      funext x; simp only [mul_neg, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_; ring
    rw [this]
    exact (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
      (src.integrable_coord t α β j).const_mul _).neg
  have hk : ∀ k : Fin 3, Integrable (fun x : Fin 3 → ℝ =>
      x j * fderiv ℝ (fun y => T t y k.succ ν) x (e k)) := fun k =>
    ((continuous_apply j).mul (((src.slice t k.succ ν).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      ((src.hcs t k.succ ν).fderiv_apply (𝕜 := ℝ) (e k)).mul_left
  rw [integral_sub hsrc (integrable_finsetSum _ fun k _ => hk k), integral_finsetSum _ (fun k _ => hk k)]
  simp only [integral_coord_mul_fderiv (src.slice t _ ν) (src.hcs t _ ν)]
  rw [src.integral_source t ν (fun x => x j) (continuous_apply j)]
  simp only [src.coord_moment hz t _ _ j]
  have he : ∀ k : Fin 3, e k j = if k = j then 1 else 0 := by
    intro k; simp [e, Pi.single_apply, eq_comm]
  simp only [he, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  have : ∀ α, z t j * ∑ β, γ t ν α β * ∫ x, T t x α β =
      ∑ β, γ t ν α β * (z t j * ∫ x, T t x α β) := by
    intro α; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_; ring
  simp only [this]
  ring

/-- The centre as a spacetime point, `z⁰ = t`. -/
def centre4 (z : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 4 → ℝ := Fin.cons s (z s)

/-- **Geodesic free fall of a small source, from its conservation law.** -/
theorem geodesic_free_fall (src : TubeSource K T γ) (hT : ∀ s x a b, T s x a b = T s x b a)
    {z : ℝ → Fin 3 → ℝ} (hz : Centred T z) (v acc : ℝ → Fin 4 → ℝ)
    (hzv : ∀ s ν, HasDerivAt (fun r => centre4 z r ν) (v s ν) s)
    (hva : ∀ s ν, HasDerivAt (fun r => v r ν) (acc s ν) s)
    (t : ℝ) (hM0 : ∫ x, T t x 0 0 ≠ 0) (ν : Fin 4) :
    acc t ν + ∑ α, ∑ β, γ t ν α β * v t α * v t β
      - v t ν * ∑ α, ∑ β, γ t 0 α β * v t α * v t β = 0 := by
  refine geodesic_of_moments (centre4 z) v acc (fun s a b => ∫ x, T s x a b)
    (fun s n => -∑ α, ∑ β, γ s n α β * ∫ x, T s x α β) γ (fun s => rfl) hzv hva
    (fun s a b => by simp only [hT s _ a b]) (fun s n => monopole_law src s n) (fun s n => rfl)
    ?_ t hM0 ν
  intro s l n
  refine Fin.cases ?_ (fun j => ?_) l
  · have h := (hasDerivAt_id s).mul (monopole_law src s n)
    simp only [id] at h
    convert h using 1 <;>
      first | (funext r; simp [centre4]) | (simp [centre4]; ring) | simp [centre4]
  · have h := dipole_law src hz s j n
    convert h using 1 <;> first | (funext r; simp [centre4]) | simp [centre4]

end QEG.PaperII
