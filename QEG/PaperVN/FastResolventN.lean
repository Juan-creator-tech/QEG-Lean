module

public import QEG.PaperVN.FastWickN
public import QEG.PaperVN.FastREN

/-!
# The interacting resolvent of the fast block and the Feshbach term (Paper V, Supplement, Lemma S1.44, steps
«Numerical range», «Rank-one Feshbach map», «Holomorphy»)

* `FeshbachFamily` (cited: Kato's theory of m-sectorial forms and holomorphic families of type (B), Feshbach–Schur
  isospectrality, the variational principle, the analytic dependence of a fixed point): given a pointwise lower bound
  `Re V(u) ≥ −c` of the vertex (derived: `re_vertC_lower`), the resolvent `G(u, E) = Q(QH(u)Q − E)⁻¹Q` of the fast
  block exists for `|u| ≤ 1`, `|E| ≤ 1/4`, with the numerical-range bound, the two resolvent identities, the
  holomorphy of the Feshbach term along a fixed point, and the identification of the fixed point at real `u` with
  the variational ground energy `Egs`;
* `REs`: the free resolvent `R_E` at `|E| ≤ 1/4` (`FastREN`);
* `num_norm`: a numerical-range bound gives an operator-norm bound; `G_norm`: `‖G(u,E)‖ ≤ 1.67`;
* `Efix`, `Efix_spec`: the Feshbach fixed point `E(u)` (unique in the disc, `feshbach_fixed`); `Tf`: the Feshbach
  term `⟨ψ(u), G(u, E(u)) φ(u)⟩`.
-/

@[expose] public section

namespace QEG.PaperVN.FastResolvent

open MeasureTheory QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite QEG.PaperVN.FastCell
  QEG.PaperVN.FastMult QEG.PaperVN.FastComplex QEG.PaperVN.FastComplexBound QEG.PaperVN.FastVertex
  QEG.N.Gravity.QuarticBeta QEG.PaperVN.EtaRemainder QEG.PaperVN.FastFeshbach QEG.PaperVN.FastRE
  QEG.PaperVN.FastVariational

variable {μτ μS : ℝ}

/-- the free resolvent `R_E = Q(h₀ − E)⁻¹Q` at `|E| ≤ 1/4` -/
noncomputable def REs (hμ : -(1 / 4) ≤ min μτ μS) (E : ℂ) (hE : ‖E‖ ≤ 1 / 4) : Fock →L[ℂ] Fock :=
  RE (sqrt_pos_of_mass hμ) (freq_min μτ μS) (E := E)
    (lt_of_le_of_lt hE (by have := QEG.UnifN.flow_gap hμ; linarith))

theorem conj_le {E : ℂ} (hE : ‖E‖ ≤ 1 / 4) : ‖(starRingEnd ℂ) E‖ ≤ 1 / 4 := by rwa [Complex.norm_conj]

variable (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS) (hr : Rec b)
  (u0 u1 u2 : ℝ)

/-- the Feshbach term of a family `G` along a function `Ef` of the retained field -/
noncomputable def Tof (G : (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock) (Ef : (Fin 6 → ℂ) → ℂ) (z : Fin 6 → ℂ) : ℂ :=
  inner ℂ (psi b hb0 hr u0 u1 u2 z) (G z (Ef z) (phi b hb0 hr u0 u1 u2 z))

/-- the fixed-point property of `Ef` on the closed unit ball -/
def IsFix (G : (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock) (Ef : (Fin 6 → ℂ) → ℂ) : Prop :=
  ∀ z, nc z ≤ 1 → ‖Ef z‖ ≤ 1 / 4 ∧ Ef z = v0 b hb0 hr u0 u1 u2 z - Tof b hb0 hr u0 u1 u2 G Ef z

/-- **The interacting resolvent of the fast block (cited).** If the vertex has real part at least `−c` on the closed
unit ball of retained fields, there is a family `G(u, E)` (the resolvent `Q(QH(u)Q − E)⁻¹Q` of the m-sectorial
operator of the closed form `h₀ + V(u)` on `QL²`) with: the numerical range `Re ≥ √(1 + min μ) − c − |E|`
(Kato V.3.2, VI.3.4); the first resolvent identity; the second resolvent identity
`⟨ψ, Gφ⟩ = ⟨ψ, R_Eφ⟩ − ⟨QV(u)†R_Ē ψ, Gφ⟩` along complex lines through real directions, `V(u)†` acting by
multiplication with `V(ū)`; the holomorphy on the open ball and the continuity on the closed ball of the Feshbach term
along a fixed point of the Feshbach map (holomorphic family of type (B), Kato VII.4, and the analytic dependence of a
fixed point); and at a real retained field the fixed point is the variational ground energy (Feshbach–Schur
isospectrality and the variational principle). -/
def FeshbachFamily (hμ : -(1 / 4) ≤ min μτ μS) (c : ℝ) : Prop :=
  (∀ z, nc z ≤ 1 → ∀ y, -c ≤ (vertC (Lam u0 u1 u2) (wz z) y).re) →
  ∃ G : (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock,
    (∀ z, nc z ≤ 1 → ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ∀ y,
      (Real.sqrt (1 + min μτ μS) - c - ‖E‖) * ‖G z E y‖ ^ 2 ≤ (inner ℂ (G z E y) y).re) ∧
    (∀ z, nc z ≤ 1 → ∀ E E' : ℂ, ‖E‖ ≤ 1 / 4 → ‖E'‖ ≤ 1 / 4 →
      G z E - G z E' = (E - E') • (G z E).comp (G z E')) ∧
    (∀ (X : Fin 6 → ℝ) (s : ℂ), nc (s • cpx X) ≤ 1 → ∀ (E : ℂ) (hE : ‖E‖ ≤ 1 / 4) (c' χ : Fock),
      (∀ᵐ y ∂vac μτ μS, vfun u0 u1 u2 ((1 / Real.sqrt 8) • X) ((starRingEnd ℂ) s) y *
          (b.repr.symm (REs hμ ((starRingEnd ℂ) E) (conj_le hE) (psi b hb0 hr u0 u1 u2 (s • cpx X))) :
            (Fin 42 → ℝ) → ℂ) y = (b.repr.symm c' : (Fin 42 → ℝ) → ℂ) y) →
      χ = Qop c' →
      inner ℂ (psi b hb0 hr u0 u1 u2 (s • cpx X)) (G (s • cpx X) E (phi b hb0 hr u0 u1 u2 (s • cpx X))) =
        inner ℂ (psi b hb0 hr u0 u1 u2 (s • cpx X)) (REs hμ E hE (phi b hb0 hr u0 u1 u2 (s • cpx X))) -
          inner ℂ χ (G (s • cpx X) E (phi b hb0 hr u0 u1 u2 (s • cpx X)))) ∧
    (∀ Ef, IsFix b hb0 hr u0 u1 u2 G Ef →
      (∀ z, nc z < 1 → AnalyticAt ℂ (Tof b hb0 hr u0 u1 u2 G Ef) z) ∧
        ContinuousOn (Tof b hb0 hr u0 u1 u2 G Ef) {z | nc z ≤ 1}) ∧
    (∀ Ef, IsFix b hb0 hr u0 u1 u2 G Ef → ∀ X : Fin 6 → ℝ, nc (cpx X) ≤ 1 →
      Ef (cpx X) = (Egs b u0 u1 u2 X : ℂ))

/-- **A numerical-range bound gives a norm bound**: `m‖Gy‖² ≤ Re⟨Gy, y⟩` with `m > 0` gives `‖G‖ ≤ 1/m`. -/
theorem num_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (G : H →L[ℂ] H) {m : ℝ}
    (hm : 0 < m) (h : ∀ y, m * ‖G y‖ ^ 2 ≤ (inner ℂ (G y) y).re) : ‖G‖ ≤ 1 / m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h1 : m * ‖G y‖ ^ 2 ≤ ‖G y‖ * ‖y‖ :=
    (h y).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  rcases (norm_nonneg (G y)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]
    nlinarith

/-- **The interacting resolvent is bounded by `1.67`** on the disc `|E| ≤ 1/4`. -/
theorem G_norm (hμ : -(1 / 4) ≤ min μτ μS) {c : ℝ} (hc : c ≤ 0.01) (G : Fock →L[ℂ] Fock) {E : ℂ}
    (hE : ‖E‖ ≤ 1 / 4) (h : ∀ y, (Real.sqrt (1 + min μτ μS) - c - ‖E‖) * ‖G y‖ ^ 2 ≤ (inner ℂ (G y) y).re) :
    ‖G‖ ≤ 1.67 := by
  have hg := QEG.UnifN.flow_gap hμ
  have hm : 0.6 ≤ Real.sqrt (1 + min μτ μS) - c - ‖E‖ := by linarith
  calc ‖G‖ ≤ 1 / (Real.sqrt (1 + min μτ μS) - c - ‖E‖) := num_norm G (by linarith) h
    _ ≤ 1 / 0.6 := one_div_le_one_div_of_le (by norm_num) hm
    _ ≤ 1.67 := by norm_num

/-- **The Feshbach fixed point** `E(u)`: the solution of `E = v₀(u) − ⟨ψ(u), G(u, E)φ(u)⟩` in the disc, wherever it
exists (it is unique there, `feshbach_fixed`). -/
noncomputable def Efix (G : (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock) (z : Fin 6 → ℂ) : ℂ :=
  Classical.epsilon fun E : ℂ => ‖E‖ ≤ 1 / 4 ∧
    E = v0 b hb0 hr u0 u1 u2 z - inner ℂ (psi b hb0 hr u0 u1 u2 z) (G z E (phi b hb0 hr u0 u1 u2 z))

/-- **The fixed point exists and is `Efix`** on the closed unit ball, in the window `a ≤ 3·10³γ`. -/
theorem Efix_spec (hμ : -(1 / 4) ≤ min μτ μS) (hχ : ChiSq6) {γ g c : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96)
    (hg : 0 ≤ g) (h0 : |u0| ≤ 9 * g) (h1 : |u1| ≤ 6 * g) (h2 : |u2| ≤ g) (ha : aconst μτ μS g ≤ 3e3 * γ)
    (hc : c ≤ 0.01) (G : (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (hnum : ∀ z, nc z ≤ 1 → ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ∀ y,
      (Real.sqrt (1 + min μτ μS) - c - ‖E‖) * ‖G z E y‖ ^ 2 ≤ (inner ℂ (G z E y) y).re)
    (hres : ∀ z, nc z ≤ 1 → ∀ E E' : ℂ, ‖E‖ ≤ 1 / 4 → ‖E'‖ ≤ 1 / 4 →
      G z E - G z E' = (E - E') • (G z E).comp (G z E')) :
    IsFix b hb0 hr u0 u1 u2 G (Efix b hb0 hr u0 u1 u2 G) := by
  intro z hz
  obtain ⟨hψ, hφ, hv, -⟩ := vac_bounds b hb0 hr u0 u1 u2 hμ hχ hg h0 h1 h2 hz
  have ha0 : 0 ≤ aconst μτ μS g := Real.sqrt_nonneg _
  obtain ⟨E, hE, -⟩ := feshbach_fixed γ (aconst μτ μS g) hγ hγ1 ha0 ha _ _ _ hψ hφ hv (G z)
    (fun E hE => G_norm hμ hc (G z E) hE (hnum z hz E hE)) (hres z hz)
  exact Classical.epsilon_spec (p := fun E : ℂ => ‖E‖ ≤ 1 / 4 ∧
    E = v0 b hb0 hr u0 u1 u2 z - inner ℂ (psi b hb0 hr u0 u1 u2 z) (G z E (phi b hb0 hr u0 u1 u2 z))) ⟨E, hE⟩

end QEG.PaperVN.FastResolvent
