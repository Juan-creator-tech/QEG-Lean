module

public import QEG.PaperI.OnePostulate

/-!
# Paper I, Proposition «Covariant symplectic structure» (l. 3796), pole-preserving dressings

A statement about the spectral class, not a step of the chain: on the chain the symbol is a homogeneous polynomial
(`K_poly`, clause (c)) of degree one in `q_G`, so the dressing factor is constant and, normalized, `F_E ≡ 1`.

* `dressing_no_real_zero`: a pole-preserving dressing `P = z F(q) q` with `F(0) = 1` has `F` without real zero (a
  real zero `q₀ ≠ 0` of `F` would be a further pole of `P`).
* `dressing_modes`: hence, mode by mode on the Fourier side, `P φ = 0` exactly when `q φ = 0`: the solutions of `P`
  are those of `□` (`F(□)` is the tempered multiplier of `1/F`, which is of polynomial growth by the statement).
* `response_past_compact`: the response to a source vanishes before the support of the source, from the postulate, the
  reading `causalWorld` being a part of the world (the source is not yet a recorded datum, so the response there is that to no source).

The existence and uniqueness of the past- and future-compact solutions (Green operators) and the equality of the
Peierls bracket with the Poisson bracket of `Ω_red` are standard theory, cited in `CITED.md`.
-/

@[expose] public section

namespace QEG.PaperI

/-- **A pole-preserving dressing has no real zero of its factor.** `hpole` is the definition of «pole-preserving» in
the statement (no zero of `P` besides the primitive pole `q = 0`); on the primitive block it is what minimal spectral
closure gives (`minimal_spectral_closure_general`: one simple real zero, no further one). -/
theorem dressing_no_real_zero {z : ℝ} (hz : z ≠ 0) {F : ℝ → ℝ} (hF0 : F 0 = 1)
    (hpole : ∀ q, z * F q * q = 0 → q = 0) : ∀ q, F q ≠ 0 := by
  intro q hq
  by_cases h0 : q = 0
  · rw [h0, hF0] at hq; exact one_ne_zero hq
  · exact h0 (hpole q (by rw [hq]; ring))

/-- **The solutions of a pole-preserving dressing are those of the undressed operator**, mode by mode. -/
theorem dressing_modes {K : Type*} {z : ℝ} (hz : z ≠ 0) {F : ℝ → ℝ} (hF0 : F 0 = 1)
    (hpole : ∀ q, z * F q * q = 0 → q = 0) (q : K → ℝ) (φ : K → ℂ) :
    (∀ k, ((z * F (q k) * q k : ℝ) : ℂ) * φ k = 0) ↔ ∀ k, ((q k : ℝ) : ℂ) * φ k = 0 := by
  have hF := dressing_no_real_zero hz hF0 hpole
  refine forall_congr' fun k => ?_
  have hc : ((z * F (q k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hz (hF (q k))
  constructor
  · intro h
    have : ((z * F (q k) : ℝ) : ℂ) * (((q k : ℝ) : ℂ) * φ k) = 0 := by
      rw [← h]; push_cast; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  · intro h; push_cast; rw [mul_assoc, show ((q k : ℝ) : ℂ) * φ k = 0 from h, mul_zero]

/-- The reading of the response before the support of the source: at each position before it, the response to the
source and the response to no source, with no recorded datum distinguishing them (the source is not yet recorded).
`u` is the sourced response minus the free one (the response with no source is that carried by the free return, the
reference, whence the value `0`). -/
noncomputable def causalWorld (Bearer : Type) {P : Type} (before : P → Prop) (u : P → ℝ) : World where
  B := Bearer
  ι := {p : P // before p}
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O p sourced := if sourced then u p.1 else 0

/-- **The response vanishes before the support of its source**, from the postulate. -/
theorem response_past_compact {W : World} (hW : W.SingleSubstrate) {Bearer P : Type} {before : P → Prop}
    {u : P → ℝ} (r : (causalWorld Bearer before u).Part W) : ∀ p, before p → u p = 0 := by
  intro p hp
  have h := r.single hW
  have h1 := World.no_uncaused_difference h ⟨p, hp⟩ (x := true) (y := false) rfl
  simpa [causalWorld] using h1

/-- **The reading is consistent**: a response vanishing before the support of its source satisfies the postulate. -/
theorem causal_single {Bearer P : Type} {before : P → Prop} {u : P → ℝ} (hB : ∃ b : Bearer, ∀ a, a = b)
    (hu : ∀ p, before p → u p = 0) : (causalWorld Bearer before u).SingleSubstrate := by
  refine World.singleSubstrate_iff.2 ⟨hB, fun j x y _ => ?_⟩
  have hc : ∀ r : Bool, (causalWorld Bearer before u).O j r = 0 := fun r => by
    cases r
    · rfl
    · exact hu j.1 j.2
  exact (hc x).trans (hc y).symm

end QEG.PaperI
