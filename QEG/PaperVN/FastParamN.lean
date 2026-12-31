module

public import QEG.PaperVN.FastComplexFreqN

/-!
# The fast block at complex block parameters (Paper V, Supplement, Lemma S1.44, step «Dependence on the block
parameters», eighth part)

The five block parameters `p = (u_ττ, u_τS, u_SS, μτ, μS) ∈ ℂ⁵` act on the vacuum of a real reference mass
`μ₀ = (m₀τ, m₀S)`: the chart coordinates through the vertex `V(u)`, the masses through the mode amplitudes
`κ_j(p) = exp(−¼(log a_j(μ) − log a_j(μ₀)))` relative to `μ₀` and the complex frequencies `ω_j(p) = exp(½ log a_j(μ))`,
`a_j(μ) = S_j + M_j(μ)` (`FastStdN`, `FastComplexFreqN`). This module defines the vectors, the free resolvents and the
variational ground energy of this family, and states the cited interacting resolvent with parameters:

* `aC`, `a0`, `kapP`, `omgP`, `uP`, `vertP`: the data at `p`;
* `VlP`, `v0P`, `psiP`, `phiP`: the vacuum vector, its vacuum component and the Feshbach vectors;
* `REP`, `REPa`: the reduced free resolvent and its adjoint (complex frequencies);
* `TofP`, `S2P`, `IsFixP`: the Feshbach term along a fixed point, the free second term, the fixed-point property;
* `EgsP`: the variational ground energy at real parameters;
* `FeshbachFamilyP` (cited: Kato's holomorphic families of type (A)/(B) in several complex variables, Feshbach–Schur,
  the variational principle).
-/

@[expose] public section

namespace QEG.PaperVN.FastParam

open MeasureTheory Complex QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastHermite
  QEG.PaperVN.FastCell QEG.PaperVN.FastMult QEG.PaperVN.FastPoly QEG.PaperVN.FastComplex
  QEG.PaperVN.FastComplexBound QEG.PaperVN.FastFeshbach QEG.PaperVN.FastRE QEG.PaperVN.FastComplexS
  QEG.PaperVN.FastComplexChi QEG.PaperVN.FastComplexRE QEG.PaperVN.FastComplexFreq
  QEG.Unification.Chain QEG.PaperVN.FastSecond QEG.PaperVN.EtaRemainder QEG.PaperVN.FastVertex

/-- the complex squared frequency of mode `j` at the masses of `p` -/
noncomputable def aC (p : Fin 5 → ℂ) (j : Fin 42) : ℂ :=
  (fastS j : ℂ) + (if (fastIndex j).2 = 0 then p 3 else p 4)

/-- the squared frequency of mode `j` at the reference masses -/
noncomputable def a0 (m0τ m0S : ℝ) (j : Fin 42) : ℝ := fastS j + QEG.UnifN.fastM m0τ m0S j

/-- the mode amplitudes relative to the reference masses -/
noncomputable def kapP (m0τ m0S : ℝ) (p : Fin 5 → ℂ) (j : Fin 42) : ℂ :=
  exp (-(log (aC p j) - log (a0 m0τ m0S j : ℂ)) / 4)

/-- the complex frequencies -/
noncomputable def omgP (p : Fin 5 → ℂ) (j : Fin 42) : ℂ := omegaC (aC p j)

/-- the chart coordinates of `p` -/
def uP (p : Fin 5 → ℂ) : Fin 3 → ℂ := ![p 0, p 1, p 2]

/-- **The vertex at the block parameters `p`**, as a function of the mode coordinates of the reference vacuum. -/
noncomputable def vertP (m0τ m0S : ℝ) (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : (Fin 42 → ℝ) → ℂ :=
  vertS (uP p) (fun j => (kapP m0τ m0S p j).re) (fun j => (kapP m0τ m0S p j).im) (wz z)

variable {m0τ m0S : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ m0S)) (hb0 : b 0 = vacOne m0τ m0S)
  (hr : Rec b)

include hb0 hr in
theorem memLp_vertP (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : MemLp (vertP m0τ m0S p z) 2 (vac m0τ m0S) := by
  obtain ⟨c, -, hc⟩ := rep_of_raises b hb0 (raises_vertS b hr _ _ _ _)
  have h : (b.repr.symm c : (Fin 42 → ℝ) → ℂ) =ᵐ[vac m0τ m0S] vertP m0τ m0S p z := by
    filter_upwards [hc] with y hy using hy.symm
  exact (Lp.memLp _).ae_eq h

/-- the vacuum vector `V(p, z)|0⟩` -/
noncomputable def VlP (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : L2vac m0τ m0S :=
  (memLp_vertP b hb0 hr p z).toLp _

/-- its vacuum component -/
noncomputable def v0P (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : ℂ := inner ℂ (vacOne m0τ m0S) (VlP b hb0 hr p z)

/-- the Feshbach vector `ψ = V(p, z)†|0⟩` in the occupation basis -/
noncomputable def psiP (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : Fock :=
  b.repr ((memLp_conj (memLp_vertP b hb0 hr p z)).toLp _)

/-- the Feshbach vector `φ = Q V(p, z)|0⟩` -/
noncomputable def phiP (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : Fock :=
  b.repr (VlP b hb0 hr p z - v0P b hb0 hr p z • vacOne m0τ m0S)

/-- the reduced free resolvent at complex frequencies, on the region `Re ω ≥ 0.86`, `|E| < 0.86` -/
noncomputable def REP (p : Fin 5 → ℂ) (E : ℂ) : Fock →L[ℂ] Fock :=
  if h : (∀ j, (0.86 : ℝ) ≤ (omgP p j).re) ∧ ‖E‖ < 0.86 then REc (by norm_num) h.1 h.2 else 0

/-- its adjoint (conjugate frequencies) -/
noncomputable def REPa (p : Fin 5 → ℂ) (E : ℂ) : Fock →L[ℂ] Fock :=
  if h : (∀ j, (0.86 : ℝ) ≤ ((starRingEnd ℂ) (omgP p j)).re) ∧ ‖E‖ < 0.86 then
    REc (ω := fun j => (starRingEnd ℂ) (omgP p j)) (by norm_num) h.1 h.2 else 0

/-- the Feshbach term of a family `G` along a function `Ef` -/
noncomputable def TofP (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (Ef : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ) (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : ℂ :=
  inner ℂ (psiP b hb0 hr p z) (G p z (Ef p z) (phiP b hb0 hr p z))

/-- the free second term `⟨ψ, R₀φ⟩` -/
noncomputable def S2P (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : ℂ :=
  inner ℂ (psiP b hb0 hr p z) (REP p 0 (phiP b hb0 hr p z))

/-- the fixed-point property on a set of parameters -/
def IsFixP (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock) (Ef : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ)
    (U : Set (Fin 5 → ℂ)) : Prop :=
  ∀ p ∈ U, ∀ z, nc z ≤ 1 → ‖Ef p z‖ ≤ 1 / 4 ∧ Ef p z = v0P b hb0 hr p z - TofP b hb0 hr G Ef p z

/-- the quadratic form of the fast block at real parameters `x` -/
noncomputable def EformP (x : Fin 5 → ℝ) (X : Fin 6 → ℝ) (y : Fock) : ℝ :=
  QEG.PaperVN.FastVariational.lvl (x 3) (x 4) y +
    ∫ g, (vertP m0τ m0S (fun k => (x k : ℂ)) (cpx X) g).re * ‖(b.repr.symm y : (Fin 42 → ℝ) → ℂ) g‖ ^ 2
      ∂vac m0τ m0S

/-- **The variational ground energy** at real parameters `x`, in the representation of `μ₀` -/
noncomputable def EgsP (x : Fin 5 → ℝ) (X : Fin 6 → ℝ) : ℝ :=
  sInf {e | ∃ (M : ℕ) (y : Fock), HasDeg M y ∧ ‖y‖ = 1 ∧ e = EformP b x X y}

/-- the conclusions of the cited family for a given resolvent family `G` -/
def FeshbachOut (U : Set (Fin 5 → ℂ)) (c : ℝ) (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock) : Prop :=
    (∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ∀ y,
      (0.86 - c - ‖E‖) * ‖G p z E y‖ ^ 2 ≤ (inner ℂ (G p z E y) y).re) ∧
    (∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ E E' : ℂ, ‖E‖ ≤ 1 / 4 → ‖E'‖ ≤ 1 / 4 →
      G p z E - G p z E' = (E - E') • (G p z E).comp (G p z E')) ∧
    (∀ p ∈ U, ∀ (X : Fin 6 → ℝ) (s : ℂ), nc (s • cpx X) ≤ 1 → ∀ (E : ℂ), ‖E‖ ≤ 1 / 4 → ∀ (c' χ : Fock),
      (∀ᵐ y ∂vac m0τ m0S, (starRingEnd ℂ) (vertP m0τ m0S p (s • cpx X) y) *
          (b.repr.symm (REPa p ((starRingEnd ℂ) E) (psiP b hb0 hr p (s • cpx X))) : (Fin 42 → ℝ) → ℂ) y =
          (b.repr.symm c' : (Fin 42 → ℝ) → ℂ) y) →
      χ = Qop c' →
      inner ℂ (psiP b hb0 hr p (s • cpx X)) (G p (s • cpx X) E (phiP b hb0 hr p (s • cpx X))) =
        inner ℂ (psiP b hb0 hr p (s • cpx X)) (REP p E (phiP b hb0 hr p (s • cpx X))) -
          inner ℂ χ (G p (s • cpx X) E (phiP b hb0 hr p (s • cpx X)))) ∧
    (∀ Ef, IsFixP b hb0 hr G Ef U → ∀ X : Fin 6 → ℝ,
      AnalyticOnNhd ℂ (fun ps : (Fin 5 → ℂ) × ℂ => TofP b hb0 hr G Ef ps.1 (ps.2 • cpx X))
        {ps | ps.1 ∈ U ∧ ‖ps.2‖ < 1}) ∧
    (∀ X : Fin 6 → ℝ, AnalyticOnNhd ℂ (fun ps : (Fin 5 → ℂ) × ℂ => S2P b hb0 hr ps.1 (ps.2 • cpx X))
        {ps | ps.1 ∈ U ∧ ‖ps.2‖ < 1}) ∧
    (∀ Ef, IsFixP b hb0 hr G Ef U → ∀ x : Fin 5 → ℝ, (fun k => (x k : ℂ)) ∈ U → ∀ X : Fin 6 → ℝ,
      nc (cpx X) ≤ 1 → Ef (fun k => (x k : ℂ)) (cpx X) = (EgsP b x X : ℂ))

/-- **The interacting resolvent of the fast block at complex block parameters (cited).** On an open set `U` of block
parameters where the vertex has real part at least `−c` on the closed unit ball of retained fields and every
frequency has real part at least `0.86`, the m-sectorial operators of the closed forms `h₀(p) + V(p)` on `QL²`
form a holomorphic family of type (B) in the five parameters (Kato VII.4, in several variables), with resolvents
`G(p, z, E)` obeying the numerical-range bound `Re ≥ 0.86 − c − |E|` (Kato V.3.2, VI.3.4), the first resolvent identity, and the second identity
`⟨ψ, Gφ⟩ = ⟨ψ, R_Eφ⟩ − ⟨QV(p)†R_E†ψ, Gφ⟩` with `V(p)†` the multiplication by the conjugate vertex; along any fixed point
of the Feshbach map the matrix element `⟨ψ, Gφ⟩`, and the free one `⟨ψ, R₀φ⟩`, are jointly holomorphic in the
parameters and the coordinate `s` of every complex line `s·X` through a real direction (holomorphy of the resolvent
of a holomorphic family and of the fixed point of a holomorphic contraction); and at real parameters the fixed point is
the variational ground energy (Feshbach–Schur isospectrality and the variational principle). -/
def FeshbachFamilyP (U : Set (Fin 5 → ℂ)) (c : ℝ) : Prop :=
  (∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ y, -c ≤ (vertP m0τ m0S p z y).re) →
  (∀ p ∈ U, ∀ j, (0.86 : ℝ) ≤ (omgP p j).re) →
  ∃ G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock, FeshbachOut b hb0 hr U c G

theorem FeshbachOut_of {U : Set (Fin 5 → ℂ)} {c : ℝ} (h : FeshbachFamilyP b hb0 hr U c)
    (h1 : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ y, -c ≤ (vertP m0τ m0S p z y).re)
    (h2 : ∀ p ∈ U, ∀ j, (0.86 : ℝ) ≤ (omgP p j).re) :
    ∃ G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock, FeshbachOut b hb0 hr U c G := h h1 h2

end QEG.PaperVN.FastParam
