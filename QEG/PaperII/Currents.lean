module

public import QEG.PaperII.PhaseDivergence

@[expose] public section

/-!
# Paper II: conserved phase current and the one Hilbert source

* `curv_gauge`: the curvature `f = da` is unchanged by a local phase change `a ↦ a + dϑ`
  (`ϑ` of class `C²`); it is the covariant quantity of the phase sector.
* `current_conservation`: on the Maxwell equations `k ∂_μ f^{μν} = j^ν` with `f`
  antisymmetric, the source is conserved, `∂_ν j^ν = 0` (Proposition 5.x, phase current).
* `universal_coupling`: the populated sectors are restrictions of one functional of the
  single metric variable; along `G = ḡ + κ h` their total linear coupling is
  `κ ∑ᵢ Lᵢ h`, with the same `κ` for every sector and additive sources (Proposition 6.10).
-/

namespace QEG.PaperII

theorem dd_neg {u : (Fin 4 → ℝ) → ℝ} {μ : Fin 4} {x : Fin 4 → ℝ} :
    dd (fun y => -u y) μ x = -dd u μ x := by
  simp [dd, fderiv_fun_neg]

theorem dd_sum {g : Fin 4 → (Fin 4 → ℝ) → ℝ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    dd (fun y => ∑ i, g i y) μ x = ∑ i, dd (g i) μ x := by
  unfold dd
  rw [fderiv_fun_sum (fun i _ => hg i)]
  simp

/-- **Gauge invariance of the curvature.** -/
theorem curv_gauge (a : Fin 4 → (Fin 4 → ℝ) → ℝ) (ha : ∀ i, Differentiable ℝ (a i))
    (ϑ : (Fin 4 → ℝ) → ℝ) (hϑ : ContDiff ℝ 2 ϑ) (m n : Fin 4) (y : Fin 4 → ℝ) :
    curv (fun i z => a i z + dd ϑ i z) m n y = curv a m n y := by
  unfold curv
  rw [dd_add (ha n y) ((dd_differentiable hϑ n) y), dd_add (ha m y) ((dd_differentiable hϑ m) y),
    dd_comm hϑ y n m]
  ring

/-- **Maxwell's equations conserve their source.** -/
theorem current_conservation (F : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hF : ∀ μ ν, ContDiff ℝ 2 (F μ ν)) (hanti : ∀ μ ν y, F μ ν y = -F ν μ y)
    (k : ℝ) (j : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hj : ∀ ν y, j ν y = k * ∑ μ, dd (F μ ν) μ y) (x : Fin 4 → ℝ) :
    ∑ ν, dd (j ν) ν x = 0 := by
  have hdiff : ∀ μ ν, Differentiable ℝ (fun y => dd (F μ ν) μ y) :=
    fun μ ν => dd_differentiable (hF μ ν) μ
  have hjf : ∀ ν, j ν = fun y => k * ∑ μ, dd (F μ ν) μ y := fun ν => funext (hj ν)
  have hstep : ∀ ν, dd (j ν) ν x = k * ∑ μ, dd (dd (F μ ν) μ) ν x := by
    intro ν
    rw [hjf ν, dd_cmul k (Differentiable.differentiableAt
      (Differentiable.fun_sum (fun μ _ => hdiff μ ν))), dd_sum (fun μ => (hdiff μ ν) x)]
  set S := ∑ ν, ∑ μ, dd (dd (F μ ν) μ) ν x with hS
  have hflip : ∀ μ ν, dd (dd (F μ ν) μ) ν x = -dd (dd (F ν μ) ν) μ x := by
    intro μ ν
    rw [dd_comm (hF μ ν) x μ ν]
    have hFμν : F μ ν = fun y => -F ν μ y := funext (hanti μ ν)
    have hin : dd (F μ ν) ν = fun z => -dd (F ν μ) ν z := by
      funext z; rw [hFμν, dd_neg]
    rw [hin, dd_neg]
  have hSneg : S = -S := by
    calc S = ∑ ν, ∑ μ, -dd (dd (F ν μ) ν) μ x := by
            rw [hS]; exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => hflip μ ν
      _ = -∑ ν, ∑ μ, dd (dd (F ν μ) ν) μ x := by simp [Finset.sum_neg_distrib]
      _ = -S := by rw [hS, Finset.sum_comm]
  have hS0 : S = 0 := by linarith
  calc ∑ ν, dd (j ν) ν x = k * S := by
        rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => hstep ν
    _ = 0 := by rw [hS0, mul_zero]

section Universal

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] {ι : Type*}

/-- **One carrier, one Hilbert source.** Restrictions `Sᵢ` of one functional of the single
metric variable, expanded along `ḡ + κ h`, couple linearly through the same `κ`, and the
total source is the sum of the sector sources. -/
theorem universal_coupling (s : Finset ι) (S : ι → C → ℝ) (L : ι → C →L[ℝ] ℝ) (g h : C)
    (hS : ∀ i ∈ s, HasFDerivAt (S i) (L i) g) :
    HasDerivAt (fun κ : ℝ => ∑ i ∈ s, S i (g + κ • h)) (∑ i ∈ s, L i h) 0 := by
  have htot : HasFDerivAt (fun G => ∑ i ∈ s, S i G) (∑ i ∈ s, L i) g :=
    HasFDerivAt.fun_sum hS
  have hline : HasDerivAt (fun κ : ℝ => g + κ • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add g
  have hg : g = g + (0 : ℝ) • h := by simp
  have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) htot hline hg
  have e : (fun κ : ℝ => ∑ i ∈ s, S i (g + κ • h)) =
      ((fun G => ∑ i ∈ s, S i G) ∘ fun κ : ℝ => g + κ • h) := rfl
  rw [e]
  convert this using 1
  simp [ContinuousLinearMap.coe_sum', Finset.sum_apply]

end Universal

end QEG.PaperII
