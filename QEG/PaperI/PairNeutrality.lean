module

public import Mathlib

/-!
# Paper I, Supplement, Theorem «Pair neutrality is exactly quadratic response»

A continuous `F` with `F(0) = 0` satisfying the parallelogram identity
`F(u+v) + F(u−v) = 2F(u) + 2F(v)` is the diagonal of the unique continuous symmetric bilinear form
`B_F(u,v) = ¼[F(u+v) − F(u−v)]`; conversely every quadratic form satisfies the identity
(Jordan–von Neumann; the proof is carried out here).
-/

@[expose] public section

namespace QEG.PaperI.Pair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The polarization `B_F(u,v) = ¼[F(u+v) − F(u−v)]`. -/
noncomputable def polar (F : V → ℝ) (u v : V) : ℝ := (F (u + v) - F (u - v)) / 4

/-- **Theorem «Pair neutrality is exactly quadratic response».** -/
theorem pair_neutral_quadratic (F : V → ℝ) (hc : Continuous F) (h0 : F 0 = 0)
    (hP : ∀ u v, F (u + v) + F (u - v) = 2 * F u + 2 * F v) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, B u v = polar F u v) ∧ (∀ u v, B u v = B v u) ∧
      (∀ v, F v = B v v) ∧
      ∀ B' : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, B' u v = B' v u) → (∀ v, F v = B' v v) → B' = B := by
  have heven : ∀ v, F (-v) = F v := fun v => by
    have := hP 0 v; simp only [zero_add, zero_sub, h0] at this; linarith
  have htwo : ∀ v, F ((2 : ℝ) • v) = 4 * F v := fun v => by
    have := hP v v; rw [sub_self, h0, ← two_smul ℝ v] at this; linarith
  have hsymm : ∀ u v, polar F u v = polar F v u := fun u v => by
    simp only [polar, add_comm u v, show v - u = -(u - v) by abel, heven]
  have hjensen : ∀ x y z, polar F (x + y) z + polar F (x - y) z = 2 * polar F x z := by
    intro x y z
    have h1 := hP (x + z) y
    have h2 := hP (x - z) y
    simp only [polar]
    have e1 : x + y + z = x + z + y := by abel
    have e2 : x + y - z = x - z + y := by abel
    have e3 : x - y + z = x + z - y := by abel
    have e4 : x - y - z = x - z - y := by abel
    rw [e1, e2, e3, e4]
    linarith
  have hzero : ∀ z, polar F 0 z = 0 := fun z => by
    simp only [polar, zero_add, zero_sub, heven, sub_self, zero_div]
  have hadd : ∀ a b z, polar F (a + b) z = polar F a z + polar F b z := by
    intro a b z
    set m : V := (1 / 2 : ℝ) • (a + b)
    set d : V := (1 / 2 : ℝ) • (a - b)
    have hma : m + d = a := by simp only [m, d]; rw [← smul_add]; simp [two_smul]; module
    have hmb : m - d = b := by simp only [m, d]; rw [← smul_sub]; module
    have hmm : m + m = a + b := by simp only [m]; module
    have j1 := hjensen m d z
    have j2 := hjensen m m z
    rw [hma, hmb] at j1
    rw [hmm, sub_self, hzero, add_zero] at j2
    linarith
  -- linear in the first argument, by additivity and continuity
  have hcont : ∀ z, Continuous fun u => polar F u z := fun z => by
    unfold polar; fun_prop
  let L : V → V →ₗ[ℝ] ℝ := fun z =>
    (AddMonoidHom.mk' (fun u => polar F u z) fun a b => hadd a b z).toRealLinearMap (hcont z)
  have hL : ∀ z u, L z u = polar F u z := fun z u => rfl
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => polar F u v)
    (fun a b v => by rw [← hL, ← hL, ← hL, map_add])
    (fun c u v => by rw [← hL, ← hL, map_smul, smul_eq_mul])
    (fun u a b => by rw [hsymm, hsymm u a, hsymm u b, ← hL, ← hL, ← hL, map_add])
    (fun c u v => by rw [hsymm, hsymm u v, ← hL, ← hL, map_smul, smul_eq_mul])
  have hBdiag : ∀ v, F v = B v v := fun v => by
    show F v = polar F v v
    simp only [polar, sub_self, h0, sub_zero, ← two_smul ℝ v, htwo]; ring
  refine ⟨B, fun u v => rfl, fun u v => hsymm u v, hBdiag, fun B' hB's hB'd => ?_⟩
  ext u v
  show B' u v = polar F u v
  simp only [polar, hB'd, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB's v u]
  ring

/-- **Converse**: every quadratic form satisfies the parallelogram identity. -/
theorem quadratic_parallelogram (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) (u v : V) :
    B (u + v) (u + v) + B (u - v) (u - v) = 2 * B u u + 2 * B v v := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB v u]; ring

end QEG.PaperI.Pair
