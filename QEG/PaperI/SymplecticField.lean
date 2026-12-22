module

public import QEG.PaperI.CovariantSymplectic
public import QEG.PaperI.ChargeConservation

/-!
# Paper I, Proposition «Covariant symplectic structure», on fields

For smooth fields `h₁, h₂ : ℝ × ℝ³ → ℝᵐ`, the symplectic current
`ω^μ = Θ^μ(h₁; h₂) − Θ^μ(h₂; h₁)`, `Θ^μ(h; k) = Σ C^{μν}_{ab} ∂_νh^b k^a`, has divergence
`divCurrent` of the values and first and second derivatives (`div_curr`, Leibniz rule); on solutions
of the linearized equation it is conserved (`curr_closed`), and for spatially compactly supported
solutions its charge `Ω(h₁, h₂) = ∫_Σ ω⁰` does not depend on the slice `Σ_t`
(`omega_slice_independent`, by `charge_conserved`).
-/

@[expose] public section

namespace QEG.PaperI.Symplectic

open MeasureTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Spacetime of the carrier chart. -/
abbrev ST : Type := ℝ × E3

/-- The coordinate directions: `∂₀ = ∂_t`, `∂_{i+1} = ∂_{x^i}`. -/
noncomputable def dirv : Fin 4 → ST :=
  Fin.cases ((1 : ℝ), (0 : E3)) fun i => ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))

variable {m : ℕ}

/-- First derivatives `∂_ν h`. -/
noncomputable def d1 (h : ST → Fin m → ℝ) (ν : Fin 4) (p : ST) : Fin m → ℝ :=
  fderiv ℝ h p (dirv ν)

/-- Second derivatives `∂_μ∂_ν h`. -/
noncomputable def d2 (h : ST → Fin m → ℝ) (μ ν : Fin 4) (p : ST) : Fin m → ℝ :=
  fderiv ℝ (fun q => fderiv ℝ h q (dirv ν)) p (dirv μ)

/-- `Θ^μ(h; k) = Σ C^{μν}_{ab} ∂_νh^b k^a`. -/
noncomputable def theta (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ) (h k : ST → Fin m → ℝ)
    (μ : Fin 4) (p : ST) : ℝ :=
  ∑ ν, ∑ a, ∑ b, C μ ν a b * (d1 h ν p b * k p a)

/-- The symplectic current. -/
noncomputable def curr (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ) (h₁ h₂ : ST → Fin m → ℝ)
    (μ : Fin 4) (p : ST) : ℝ :=
  theta C h₁ h₂ μ p - theta C h₂ h₁ μ p

/-- The `a`-th component. -/
noncomputable abbrev pr (a : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a

variable (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ)

theorem hasFDerivAt_d1_comp {h : ST → Fin m → ℝ} (hh : ContDiff ℝ 2 h) (ν : Fin 4) (b : Fin m)
    (p : ST) : HasFDerivAt (fun q => d1 h ν q b)
      ((pr b).comp (fderiv ℝ (fun q => fderiv ℝ h q (dirv ν)) p)) p := by
  have hd : Differentiable ℝ (fun q => fderiv ℝ h q (dirv ν)) := by
    have : ContDiff ℝ 1 (fun q => fderiv ℝ h q) := hh.fderiv_right (by norm_num)
    exact (this.clm_apply contDiff_const).differentiable (by norm_num)
  exact (pr b).hasFDerivAt.comp p (hd p).hasFDerivAt

theorem hasFDerivAt_comp {k : ST → Fin m → ℝ} (hk : Differentiable ℝ k) (a : Fin m) (p : ST) :
    HasFDerivAt (fun q => k q a) ((pr a).comp (fderiv ℝ k p)) p :=
  (pr a).hasFDerivAt.comp p (hk p).hasFDerivAt

/-- **The Leibniz rule for `Θ`**: `∂_μ Θ^μ(h; k) = Σ C (∂_μ∂_νh^b k^a + ∂_νh^b ∂_μk^a)`. -/
theorem theta_deriv {h k : ST → Fin m → ℝ} (hh : ContDiff ℝ 2 h) (hk : ContDiff ℝ 2 k)
    (μ : Fin 4) (p : ST) :
    HasFDerivAt (theta C h k μ) (∑ ν, ∑ a, ∑ b, C μ ν a b •
      (d1 h ν p b • (pr a).comp (fderiv ℝ k p) +
        k p a • (pr b).comp
          (fderiv ℝ (fun q => fderiv ℝ h q (dirv ν)) p))) p := by
  have hkd : Differentiable ℝ k := hk.differentiable (by norm_num)
  unfold theta
  refine HasFDerivAt.fun_sum fun ν _ => HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
  exact ((hasFDerivAt_d1_comp hh ν b p).mul (hasFDerivAt_comp hkd a p)).const_mul (C μ ν a b)

/-- **The divergence of the symplectic current, on fields.** -/
theorem div_curr {h₁ h₂ : ST → Fin m → ℝ} (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂)
    (p : ST) :
    ∑ μ, fderiv ℝ (curr C h₁ h₂ μ) p (dirv μ) =
      divCurrent C (h₁ p) (h₂ p) (fun μ => d1 h₁ μ p) (fun μ => d1 h₂ μ p)
        (fun μ ν => d2 h₁ μ ν p) (fun μ ν => d2 h₂ μ ν p) := by
  have hc : ∀ μ, fderiv ℝ (curr C h₁ h₂ μ) p (dirv μ) =
      ∑ ν, ∑ a, ∑ b, (C μ ν a b * (d2 h₁ μ ν p b * h₂ p a + d1 h₁ ν p b * d1 h₂ μ p a) -
        C μ ν a b * (d2 h₂ μ ν p b * h₁ p a + d1 h₂ ν p b * d1 h₁ μ p a)) := by
    intro μ
    have h1 := theta_deriv C hh₁ hh₂ μ p
    have h2 := theta_deriv C hh₂ hh₁ μ p
    have hd := (h1.sub h2).fderiv
    unfold curr
    rw [show (fun q => theta C h₁ h₂ μ q - theta C h₂ h₁ μ q) =
      theta C h₁ h₂ μ - theta C h₂ h₁ μ from rfl, hd]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.proj_apply, pr,
      smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    simp only [d1, d2]
    ring
  simp only [hc, divCurrent]

/-- **The symplectic current is conserved on solutions of the linearized equation.** -/
theorem curr_closed (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a) {h₁ h₂ : ST → Fin m → ℝ}
    (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂)
    (hs₁ : ∀ p a, euler C (fun μ ν => d2 h₁ μ ν p) a = 0)
    (hs₂ : ∀ p a, euler C (fun μ ν => d2 h₂ μ ν p) a = 0) (p : ST) :
    ∑ μ, fderiv ℝ (curr C h₁ h₂ μ) p (dirv μ) = 0 := by
  rw [div_curr C hh₁ hh₂ p]
  exact symplectic_current_closed C hC _ _ _ _ _ _ (hs₁ p) (hs₂ p)

theorem d1_contDiff {h : ST → Fin m → ℝ} (hh : ContDiff ℝ 2 h) (ν : Fin 4) (b : Fin m) :
    ContDiff ℝ 1 fun q => d1 h ν q b := by
  have : ContDiff ℝ 1 (fun q => fderiv ℝ h q) := hh.fderiv_right (by norm_num)
  exact contDiff_pi.1 (this.clm_apply contDiff_const) b

theorem curr_contDiff {h₁ h₂ : ST → Fin m → ℝ} (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂)
    (μ : Fin 4) : ContDiff ℝ 1 (curr C h₁ h₂ μ) := by
  have hth : ∀ {h k : ST → Fin m → ℝ}, ContDiff ℝ 2 h → ContDiff ℝ 2 k →
      ContDiff ℝ 1 (theta C h k μ) := by
    intro h k hh hk
    unfold theta
    refine ContDiff.sum fun ν _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
    exact contDiff_const.mul ((d1_contDiff hh ν b).mul
      (contDiff_pi.1 (hk.of_le (by norm_num)) a))
  exact (hth hh₁ hh₂).sub (hth hh₂ hh₁)

/-- **`Ω(h₁, h₂) = ∫_{Σ_t} ω⁰` does not depend on the slice** for spatially compactly supported
solutions of the linearized equation (Lee–Wald; `charge_conserved`): on every interval `|t| ≤ τ` the support is in a compact `K τ`. -/
theorem omega_slice_independent (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a)
    {h₁ h₂ : ST → Fin m → ℝ} (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂)
    (hs₁ : ∀ p a, euler C (fun μ ν => d2 h₁ μ ν p) a = 0)
    (hs₂ : ∀ p a, euler C (fun μ ν => d2 h₂ μ ν p) a = 0) (K : ℝ → Set E3) (hK : ∀ τ, IsCompact (K τ))
    (hK₁ : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h₁ (t, x) = 0) (hK₂ : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h₂ (t, x) = 0) :
    ∀ t, ∫ x, curr C h₁ h₂ 0 (t, x) = ∫ x, curr C h₁ h₂ 0 (0, x) := by
  have hcd : ∀ μ, ContDiff ℝ 1 (curr C h₁ h₂ μ) := curr_contDiff C hh₁ hh₂
  have hdiff : ∀ μ, Differentiable ℝ (curr C h₁ h₂ μ) := fun μ =>
    (hcd μ).differentiable (by norm_num)
  have hvan : ∀ μ τ t x, |t| ≤ τ → x ∉ K τ → curr C h₁ h₂ μ (t, x) = 0 := by
    intro μ τ t x hτ hx
    simp [curr, theta, hK₁ τ t x hτ hx, hK₂ τ t x hτ hx]
  have hslice : ∀ μ (t : ℝ), ContDiff ℝ 1 (fun x : E3 => curr C h₁ h₂ μ (t, x)) := fun μ t =>
    (hcd μ).comp (contDiff_const.prodMk contDiff_id)
  have hsl_d : ∀ μ (t : ℝ) (x v : E3),
      fderiv ℝ (fun y : E3 => curr C h₁ h₂ μ (t, y)) x v = fderiv ℝ (curr C h₁ h₂ μ) (t, x) (0, v) := by
    intro μ t x v
    have hin : HasFDerivAt (fun y : E3 => ((t, y) : ST)) (ContinuousLinearMap.inr ℝ ℝ E3) x :=
      hasFDerivAt_prodMk_right t x
    have := ((hdiff μ (t, x)).hasFDerivAt.comp x hin).fderiv
    exact congrArg (fun L => L v) this
  refine charge_conserved K hK (fun t x => curr C h₁ h₂ 0 (t, x)) ?_ (hvan 0)
    (fun i => EuclideanSpace.single i (1 : ℝ)) (fun i t x => curr C h₁ h₂ i.succ (t, x))
    (fun i t => hslice i.succ t) (fun i => hvan i.succ) ?_ ?_
  · exact (hcd 0).continuous.comp continuous_id
  · intro i
    have hc : Continuous fun p : ST => fderiv ℝ (curr C h₁ h₂ i.succ) p (0, EuclideanSpace.single i 1) :=
      ((hcd i.succ).continuous_fderiv (by norm_num)).clm_apply continuous_const
    refine hc.congr fun p => ?_
    rw [hsl_d]
  · intro t x
    have hcl := curr_closed C hC hh₁ hh₂ hs₁ hs₂ (t, x)
    rw [Fin.sum_univ_succ] at hcl
    have htime : HasDerivAt (fun s => curr C h₁ h₂ 0 (s, x))
        (fderiv ℝ (curr C h₁ h₂ 0) (t, x) (dirv 0)) t := by
      have hin : HasDerivAt (fun s : ℝ => ((s, x) : ST)) ((1 : ℝ), (0 : E3)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have := (hdiff 0 (t, x)).hasFDerivAt.comp_hasDerivAt t hin
      exact this
    convert htime using 1
    have hsp : ∀ i : Fin 3, fderiv ℝ (fun y : E3 => curr C h₁ h₂ i.succ (t, y)) x
        (EuclideanSpace.single i 1) = fderiv ℝ (curr C h₁ h₂ i.succ) (t, x) (dirv i.succ) := by
      intro i; rw [hsl_d]; rfl
    simp only [hsp]
    linarith

/-- **Solutions that vanish at late times are degeneracy directions of `Ω`** (Lee–Wald). If `h_g`
solves the linearized equation, is spatially compact and vanishes for all `t ≥ T`, then
`Ω(h, h_g) = 0` on every slice, for every spatially compact solution `h`: the slice integral is
constant and vanishes at late times. -/
theorem omega_late_vanishing (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a)
    {h hg : ST → Fin m → ℝ} (hh : ContDiff ℝ 2 h) (hhg : ContDiff ℝ 2 hg)
    (hs : ∀ p a, euler C (fun μ ν => d2 h μ ν p) a = 0)
    (hsg : ∀ p a, euler C (fun μ ν => d2 hg μ ν p) a = 0) (K : ℝ → Set E3) (hK : ∀ τ, IsCompact (K τ))
    (hKh : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h (t, x) = 0) (hKg : ∀ τ t x, |t| ≤ τ → x ∉ K τ → hg (t, x) = 0) (T : ℝ)
    (hT : ∀ t x, T ≤ t → hg (t, x) = 0) :
    ∀ t, ∫ x, curr C h hg 0 (t, x) = 0 := by
  have hconst := omega_slice_independent C hC hh hhg hs hsg K hK hKh hKg
  -- at a late slice the current vanishes pointwise
  have hlate : ∫ x, curr C h hg 0 (T + 1, x) = 0 := by
    have hz : ∀ x, curr C h hg 0 (T + 1, x) = 0 := by
      intro x
      have hv : hg (T + 1, x) = 0 := hT _ x (by linarith)
      have hd : ∀ ν, d1 hg ν (T + 1, x) = 0 := by
        intro ν
        have hev : hg =ᶠ[nhds ((T + 1, x) : ST)] fun _ => 0 := by
          have hopen : IsOpen {q : ST | T < q.1} := isOpen_lt continuous_const continuous_fst
          filter_upwards [hopen.mem_nhds (show T < (T + 1, x).1 by simp)] with q hq
          exact hT q.1 q.2 hq.le
        simp only [d1, hev.fderiv_eq]
        simp
      simp [curr, theta, hv, hd]
    simp [hz]
  intro t
  rw [hconst t, ← hconst (T + 1), hlate]

end QEG.PaperI.Symplectic
