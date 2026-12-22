module

public import QEG.PaperI.SmallCompletions2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Paper I, Proposition «The two canonical gradings», (ii) (l. 906-945): the factor property

A symbol with zeros `zs` is `∏ (z − a)`, `z = −∂²` on the histories. The homogeneous histories annihilated by a subproduct of its factors are histories of the symbol, they are closed
under evolution (`hist_invariant`), and the whole symbol has more (`factor_property`): there is one for every lower grade (`contains_every_grade`). `unique_grade`: a finite-pole
response determines its zeros, hence its grade. Complex and repeated zeros are included, and nothing is cited. The analytic unit `U` of the symbol is left out of `hist`: the text takes the grades modulo such units.
-/

@[expose] public section

namespace QEG.PaperI.SpectralFactor

open Polynomial

/-- smooth complex histories -/
def Smooth : Submodule ℂ (ℝ → ℂ) where
  carrier := {u | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u}
  add_mem' := fun {u v} h k => by
    show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun s => u s + v s
    exact ContDiff.add (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u from h) (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v from k)
  zero_mem' := by
    show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun _ => (0 : ℂ)
    exact contDiff_const
  smul_mem' := fun c u h => by
    show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun s => c * u s
    exact (contDiff_const (c := c)).mul h

theorem mem_smooth {u : ℝ → ℂ} : u ∈ Smooth ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := Iff.rfl

theorem smooth_diff (u : Smooth) : Differentiable ℝ u.1 := (mem_smooth.1 u.2).differentiable (by simp)

/-- the derivative along the history -/
noncomputable def D : Smooth →ₗ[ℂ] Smooth where
  toFun u := ⟨deriv u.1, (contDiff_infty_iff_deriv.1 (mem_smooth.1 u.2)).2⟩
  map_add' u v := Subtype.ext (funext fun s => deriv_add (smooth_diff u s) (smooth_diff v s))
  map_smul' c u := Subtype.ext (funext fun s => deriv_const_mul_field c)

/-- the symbol with zeros `zs`, as a polynomial in `∂`: `∏ (−∂² − a)` -/
noncomputable def sym (zs : Multiset ℂ) : ℂ[X] := (zs.map fun a => -X ^ 2 - C a).prod

/-- the homogeneous histories of the symbol -/
noncomputable def hist (zs : Multiset ℂ) : Submodule ℂ Smooth := LinearMap.ker (aeval D (sym zs))

theorem sym_add (a b : Multiset ℂ) : sym (a + b) = sym b * sym a := by simp [sym, mul_comm]

/-- the histories of a subproduct are carried to themselves by the evolution -/
theorem hist_invariant (zs : Multiset ℂ) (u : Smooth) (hu : u ∈ hist zs) : D u ∈ hist zs := by
  have h : aeval D (sym zs) (D u) = D (aeval D (sym zs) u) := by
    have h1 := congrArg (fun p => aeval D p u) (mul_comm (sym zs) X)
    simpa [mul_apply_eq_comp] using h1
  rw [hist, LinearMap.mem_ker] at hu ⊢
  rw [h, hu, map_zero]

theorem hist_mono (a b : Multiset ℂ) : hist a ≤ hist (a + b) := fun u hu => by
  rw [hist, LinearMap.mem_ker] at hu ⊢
  rw [sym_add, map_mul, mul_apply_eq_comp, hu, map_zero]

/-- `s^k e^{μ s}` -/
noncomputable def mono (μ : ℂ) (k : ℕ) : Smooth := ⟨fun s => (s : ℂ) ^ k * Complex.exp (μ * s), by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun s : ℝ => (s : ℂ) := Complex.ofRealCLM.contDiff
  exact mem_smooth.2 ((h.pow k).mul ((contDiff_const (c := μ)).mul h).cexp)⟩

theorem D_mono (μ : ℂ) (k : ℕ) : D (mono μ k) = (k : ℂ) • mono μ (k - 1) + μ • mono μ k := by
  refine Subtype.ext (funext fun s => ?_)
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ k) ((k : ℂ) * (s : ℂ) ^ (k - 1)) s := by simpa using (hasDerivAt_pow k s).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (μ * s)) (Complex.exp (μ * s) * μ) s := by simpa using (h.const_mul μ).cexp
  refine (h1.mul h2).deriv.trans ?_
  show _ = (k : ℂ) * ((s : ℂ) ^ (k - 1) * Complex.exp (μ * s)) + μ * ((s : ℂ) ^ k * Complex.exp (μ * s))
  ring

theorem shift_mono (μ : ℂ) (k : ℕ) : aeval D (X - C μ) (mono μ k) = (k : ℂ) • mono μ (k - 1) := by
  simp [D_mono, Module.algebraMap_end_apply]

theorem shift_pow (μ : ℂ) (k : ℕ) : aeval D ((X - C μ) ^ k) (mono μ k) = (k.factorial : ℂ) • mono μ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, mul_apply_eq_comp, shift_mono, map_smul, Nat.add_sub_cancel, ih, smul_smul, Nat.factorial_succ]
    push_cast; rfl

theorem aeval_exp (p : ℂ[X]) (μ : ℂ) : aeval D p (mono μ 0) = p.eval μ • mono μ 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial k a =>
    have h : ∀ k : ℕ, (D ^ k) (mono μ 0) = μ ^ k • mono μ 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, D_mono]; simp [smul_smul, pow_succ]
    rw [aeval_monomial, mul_apply_eq_comp, h, Module.algebraMap_end_apply, smul_smul, eval_monomial]

theorem mono_ne (μ : ℂ) : mono μ 0 ≠ 0 := fun h => by
  have := congrFun (congrArg Subtype.val h) 0
  simp [mono] at this

theorem factor_ne (a : ℂ) : (-X ^ 2 - C a : ℂ[X]) ≠ 0 := fun h => by
  have h1 := congrArg (fun p : ℂ[X] => p.eval 0 - p.eval 1) h
  simp at h1
  exact one_ne_zero (by linear_combination h1 : (1 : ℂ) = 0)

theorem sym_ne (zs : Multiset ℂ) : sym zs ≠ 0 := Multiset.prod_ne_zero fun h => by
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
  exact factor_ne a ha

/-- **The whole symbol has histories that a proper subproduct does not have** -/
theorem hist_strict (js : Multiset ℂ) (a : ℂ) (ks : Multiset ℂ) : hist js < hist (js + a ::ₘ ks) := by
  refine lt_of_le_of_ne (hist_mono _ _) fun he => ?_
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (n := 2) (by norm_num)
  obtain ⟨g, hg, hgd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (sym js) (sym_ne js) μ
  set m := (sym js).rootMultiplicity μ
  have hg0 : g.eval μ ≠ 0 := fun h => hgd (dvd_iff_isRoot.2 h)
  -- the history `s^m e^{μ s}` is not annihilated by the subproduct …
  have h1 : aeval D (sym js) (mono μ m) = ((m.factorial : ℂ) * g.eval μ) • mono μ 0 := by
    rw [hg, mul_comm, map_mul, mul_apply_eq_comp, shift_pow, map_smul, aeval_exp, smul_smul]
  -- … and it is annihilated by the symbol, whose next factor vanishes at `μ`
  have h2 : mono μ m ∈ hist (js + a ::ₘ ks) := by
    rw [hist, LinearMap.mem_ker, sym_add, map_mul, mul_apply_eq_comp, h1, map_smul, aeval_exp]
    have h3 : (sym (a ::ₘ ks)).eval μ = 0 := by simp [sym, hμ]
    rw [h3, zero_smul, smul_zero]
  rw [← he, hist, LinearMap.mem_ker, h1] at h2
  exact (smul_ne_zero (mul_ne_zero (by exact_mod_cast m.factorial_ne_zero) hg0) (mono_ne μ)) h2

/-- **Factor property**: a proper subproduct of the factors is a closed subresponse, and the whole symbol adds histories -/
theorem factor_property {js zs : Multiset ℂ} (h : js < zs) : hist js < hist zs ∧ ∀ u ∈ hist js, D u ∈ hist js := by
  obtain ⟨a, h1⟩ := Multiset.lt_iff_cons_le.1 h
  obtain ⟨ks, rfl⟩ := Multiset.le_iff_exists_add.1 h1
  have e : a ::ₘ js + ks = js + a ::ₘ ks := by rw [Multiset.cons_add, Multiset.add_cons]
  exact ⟨e ▸ hist_strict js a ks, hist_invariant js⟩

/-- **every candidate of grade `k` contains, as a closed subresponse, a candidate of every grade `j < k`** -/
theorem contains_every_grade (zs : Multiset ℂ) (j : ℕ) (hj : j < Multiset.card zs) :
    ∃ js, js < zs ∧ Multiset.card js = j ∧ hist js < hist zs ∧ ∀ u ∈ hist js, D u ∈ hist js := by
  obtain ⟨js, h0⟩ : ∃ js, js ∈ Multiset.powersetCard j zs := Multiset.card_pos_iff_exists_mem.1 (by rw [Multiset.card_powersetCard]; exact Nat.choose_pos hj.le)
  obtain ⟨h1, h2⟩ := Multiset.mem_powersetCard.1 h0
  have h3 : js < zs := lt_of_le_of_ne h1 fun e => by rw [← h2, e] at hj; exact lt_irrefl _ hj
  exact ⟨js, h3, h2, factor_property h3⟩

/-- **every finite-pole response has a unique grade**: `∏ (z − a) U(z)`, `U` an analytic unit, determines its zeros with their multiplicities -/
theorem unique_grade (zs ws : Multiset ℂ) (U V : ℂ → ℂ) (hU : ∀ z, AnalyticAt ℂ U z) (hV : ∀ z, AnalyticAt ℂ V z) (hU0 : ∀ z, U z ≠ 0) (hV0 : ∀ z, V z ≠ 0)
    (h : (fun x => (zs.map fun a => x - a).prod * U x) = fun x => (ws.map fun a => x - a).prod * V x) : zs = ws := by
  classical
  ext z
  have h1 := (dressed_grade_complex zs U hU hU0).1 z
  have h2 := (dressed_grade_complex ws V hV hV0).1 z
  rw [h, h2] at h1
  exact_mod_cast h1.symm

end QEG.PaperI.SpectralFactor
