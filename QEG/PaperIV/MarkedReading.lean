module

public import Mathlib

/-!
# Paper IV: reading rules of a marked construction

Lemma `lem:qegIVmeasureroles` and the reading rules (P3)–(P5) of Proposition
`prop:naturalreading`, with the traversal factor (C3) of Proposition `prop:chargedfactors`:

* `sequential_composition`: composing the generator over the pieces of an orbit gives
  `exp(γ μ(O))`, the full measure;
* `normalized_mean_invariant`, `single_insertion_weight`: the normalized mean over equivalent
  orientations and the weight `1/(NV)` of a single insertion;
* `primitive_ladder` (P3): `r^q` is the product of `|q|` primitive characters `r^{±1}`;
* `polarity` (P4): `g^{1/2} g^{-1/2} = 1`;
* `traversal_selected` (C3): the traversed orbit gives `e^α`; the orientation average `e^{α/3}`
  is excluded for `α ≠ 0`;
* `cayley`, `hasDerivAt_sqrt_cayley`, `node_impedance` (C2): the one-way amplitude `f(z)^{1/2}` of
  the radial node has first-order term `1 - z`, so matching the first-order reciprocal amplitude
  `1 - α/5` of the radial channel gives `z_Σ = α/5`.
-/

@[expose] public section

namespace QEG.PaperIV.MarkedReading


/-- **Sequential composition along an orbit** (Lemma `lem:qegIVmeasureroles`): composing the
generator over the pieces `θ_i` of the orbit gives `exp(γ Σθ_i)`, so a traversed orbit accumulates
its full measure. -/
theorem sequential_composition {ι : Type*} (s : Finset ι) (γ : ℝ) (θ : ι → ℝ) :
    ∏ i ∈ s, Real.exp (γ * θ i) = Real.exp (γ * ∑ i ∈ s, θ i) := by
  rw [← Real.exp_sum, Finset.mul_sum]

/-- **Averaged orientations**: the normalized mean over `N` equivalent orientations of an
observable invariant under them is its value, and a single insertion shared by `N` incidences
enters with weight `1/N`. -/
theorem normalized_mean_invariant {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (c : ℝ)
    (hf : ∀ i, f i = c) : (1 / (N : ℝ)) * ∑ i, f i = c := by
  simp [hf, Finset.sum_const, Finset.card_univ]
  field_simp

theorem single_insertion_weight {N V : ℝ} (hN : 0 < N) (hV : 0 < V) (x : ℝ) :
    x / (N * V) * (N * V) = x := by field_simp

/-- **The traversal factor is selected** ((C3) of Prop. `prop:chargedfactors`): among the
traversal characters `exp(α m)` with accumulated measure `m`, the reading rule of a traversed
orbit (full measure, `m = tr Π_∥ = 1` for the unit-normalized rank-one projector) gives `e^α`;
the orientation average `m = 1/3` would give `e^{α/3} ≠ e^α` for `α ≠ 0`. -/
theorem traversal_selected {α : ℝ} (hα : α ≠ 0) :
    Real.exp (α * 1) = Real.exp α ∧ Real.exp (α * (1 / 3)) ≠ Real.exp α := by
  refine ⟨by rw [mul_one], fun h => ?_⟩
  have := Real.exp_injective h
  apply hα; linarith

/-- **Primitive traversal** (P3): a character `r^q` on an integer-graded ladder is the product of
`|q|` primitive characters `r^{±1}`. -/
theorem primitive_ladder (r : ℝ) (q : ℤ) :
    r ^ q = (r ^ (Int.sign q)) ^ q.natAbs := by
  rw [← zpow_natCast, ← _root_.zpow_mul, Int.sign_mul_natAbs]

/-- **Polarity** (P4): the direct branch `g^{1/2}` and the reciprocal branch `g^{-1/2}` compose to
the identity, and the reciprocal of a square-root amplitude is the square root of the reciprocal. -/
theorem polarity {g : ℝ} (hg : 0 < g) : g ^ ((1 : ℝ) / 2) * g ^ (-(1 : ℝ) / 2) = 1 := by
  rw [← Real.rpow_add hg]; norm_num


/-- The Cayley transfer of a rank-one node of impedance `z`. -/
noncomputable def cayley (z : ℝ) : ℝ := (1 - z) / (1 + z)

theorem hasDerivAt_cayley : HasDerivAt cayley (-2) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_sub 1).div ((hasDerivAt_id (0 : ℝ)).const_add 1)
    (by norm_num)
  convert h using 1
  · funext z; simp [cayley]
  · simp; norm_num

/-- **One-way amplitude of the radial node** ((C2) of Prop. `prop:chargedfactors`): the reciprocal
branch carries `f(z)^{1/2}`, whose first-order term is `1 - z`, while the full transfer `f(z)` has
first-order term `1 - 2z`. -/
theorem hasDerivAt_sqrt_cayley : HasDerivAt (fun z => Real.sqrt (cayley z)) (-1) 0 := by
  have h1 : cayley 0 = 1 := by simp [cayley]
  have h := (hasDerivAt_cayley).sqrt (by rw [h1]; norm_num)
  convert h using 1
  rw [h1]; simp

/-- **The node impedance is `α/5`**: if the impedance is linear in the gate, `z = kα`, and the
first-order term of the one-way amplitude `f(z)^{1/2}` is the first-order reciprocal amplitude of
the radial cochain channel, `-α/5`, then `k = 1/5`. The full transfer would give `k = 1/10`,
excluded by the polarity rule (P4). -/
theorem node_impedance {k : ℝ}
    (h : HasDerivAt (fun α => Real.sqrt (cayley (k * α))) (-(1 / 5)) 0) : k = 1 / 5 := by
  have h2 : HasDerivAt (fun α => Real.sqrt (cayley (k * α))) (-1 * k) 0 := by
    have hk : HasDerivAt (fun α : ℝ => k * α) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    have h0 : HasDerivAt (fun z => Real.sqrt (cayley z)) (-1) (k * 0) := by
      rw [mul_zero]; exact hasDerivAt_sqrt_cayley
    have := h0.comp (0 : ℝ) hk
    convert this using 1
    rfl
  have := h.unique h2
  linarith

end QEG.PaperIV.MarkedReading
