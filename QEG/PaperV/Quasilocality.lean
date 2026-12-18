module

public import Mathlib
public import QEG.Cited.QuantumLattice

/-!
# Paper V: uniform causal locality and the thermodynamic real-time limit

The fixed-connectivity QEG Hamiltonian on its spectral window is a finite-range interaction: every
term is supported on a cell, edge or plaquette of diameter `≤ R` with at most `k` sites, its norm
on the window is `≤ M`, and at most `N` terms meet each site. Hence it is uniformly quasilocal with
`J_μ = NkMe^{μR}` (`uniformlyQuasilocal_of_finiteRange`), and the cited theorems apply:

* `uniform_causal_locality` (Thm. `qeguvLR`): the Lieb–Robinson bound with constants independent
  of the region;
* `thermodynamic_real_time_limit` (Prop. `qeguvthermodynamiclimit`): the unique quasilocal limit
  of the finite-region evolutions, a strongly continuous group of `*`-automorphisms.
-/

@[expose] public section

open Filter Topology QEG.Cited

namespace QEG.PaperV

variable {S A : Type} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]
  [StarModule ℂ A] [CompleteSpace A]

/-- Finite-range data of a fixed-connectivity interaction on its window. -/
structure FiniteRange (Q : QLS S A) (R M : ℝ) (k N : ℕ) : Prop where
  diam_le : ∀ X, Q.Φ X ≠ 0 → Q.diam X ≤ R
  card_le : ∀ X, Q.Φ X ≠ 0 → X.card ≤ k
  norm_le : ∀ X, ‖Q.Φ X‖ ≤ M
  mult_le : ∀ (x : S) (F : Finset (Finset S)), (∀ X ∈ F, x ∈ X ∧ Q.Φ X ≠ 0) → F.card ≤ N

/-- **Uniform causal locality of the fixed-connectivity QEG dynamics** (Paper V, Thm. `qeguvLR`):
on the window the interaction is uniformly quasilocal, and the cited Lieb–Robinson theorem gives
`‖[τ_t^Λ(A_X), B_Y]‖ ≤ C‖A_X‖‖B_Y‖|X||Y| e^{-μ(d(X,Y) - v_LR|t|)}` with `C = 2` and
`v_LR = 2NkMe^{μR}/μ`, independent of the region `Λ`. -/
theorem uniform_causal_locality (hLR : LiebRobinson) (Q : QLS S A) {μ R M : ℝ} {k N : ℕ}
    (hμ : 0 < μ) (hF : FiniteRange Q R M k N) (Λ X Y : Finset S) (a b : A) (t d : ℝ)
    (hXY : Disjoint X Y) (ha : a ∈ Q.loc X) (hb : b ∈ Q.loc Y) (hY : Y.Nonempty)
    (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ Q.dist x y) :
    ‖Q.τ Λ t a * b - b * Q.τ Λ t a‖ ≤
      2 * ‖a‖ * ‖b‖ * X.card * Y.card *
        Real.exp (-μ * (d - 2 * (N * k * M * Real.exp (μ * R)) / μ * |t|)) := by
  have hJ := Q.uniformlyQuasilocal_of_finiteRange hμ.le hF.diam_le hF.card_le hF.norm_le hF.mult_le
  have h := hLR S A Q μ _ hμ hJ Λ X Y a b t d hXY ha hb hd
  refine h.trans ?_
  have hY1 : (1 : ℝ) ≤ Y.card := by exact_mod_cast hY.card_pos
  have h0 : 0 ≤ 2 * ‖a‖ * ‖b‖ * X.card * Real.exp (-μ * (d - 2 * (N * k * M *
      Real.exp (μ * R)) / μ * |t|)) := by positivity
  nlinarith

/-- **Thermodynamic real-time limit** (Paper V, Prop. `qeguvthermodynamiclimit`, and Supp. Lemma
`qegsuppquasilocalthermodynamicinput`): applying the cited thermodynamic-limit theorem to the
uniformly quasilocal fixed-connectivity interaction, the finite-region Heisenberg evolutions of
every local observable converge uniformly on compact time intervals to a strongly continuous
one-parameter group of isometric `*`-automorphisms of the quasilocal algebra. -/
theorem thermodynamic_real_time_limit (hTL : ThermodynamicLimit) (Q : QLS S A) {μ R M C : ℝ}
    {k N : ℕ} (hμ : 0 < μ) (hF : FiniteRange Q R M k N) (hS : Q.ExpSummable μ C)
    (hD : Dense (⋃ X, (Q.loc X : Set A))) :
    ∃ τinf : ℝ → (A ≃⋆ₐ[ℂ] A),
      (∀ s t a, τinf (s + t) a = τinf s (τinf t a)) ∧ (∀ a, τinf 0 a = a) ∧
      (∀ t a, ‖τinf t a‖ = ‖a‖) ∧ (∀ a, Continuous fun t => τinf t a) ∧
      ∀ (X : Finset S) (a : A), a ∈ Q.loc X → ∀ T : ℝ,
        TendstoUniformlyOn (fun Λ t => Q.τ Λ t a) (fun t => τinf t a) atTop (Set.Icc (-T) T) :=
  hTL S A Q μ _ C hμ
    (Q.uniformlyQuasilocal_of_finiteRange hμ.le hF.diam_le hF.card_le hF.norm_le hF.mult_le) hS hD

end QEG.PaperV
