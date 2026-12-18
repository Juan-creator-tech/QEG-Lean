module

public import Mathlib
public import QEG.Principle.SelectedInstances

/-!
# Paper IV: the primitive one-generation census and the spinorial lepton block

* `pairing_square` (Prop. `prop:qegIVgenerationcensus`): a Dirac pairing of full rank in both
  directions is square, so `n_u = n_d = n_Q` and `n_e = n_L`;
* `Census`, `Admissible`, `rank`, `census_minimal`: among the modules with a quark and a lepton
  doublet and an even number of left-handed doublets, `n_Q = n_L = 1` is `MinimallyForced` (clause (c)
  of the principle, order of changes) at every stage;
* `lepton_block`, `odd_physical_zero`, `rotation_on_vertex`, `no_mixed_vertex` (Lemma
  `lem:qegIVleptonblock`): the response `κ tr 1₂ = 2κ` of the spinorial block, and no physical
  quadratic vertex between the spinorial block and a strain block (the `2π` rotation acts on it
  by `-1`).
-/

@[expose] public section
namespace QEG.PaperIV.GenerationCensus
open Matrix QEG.Principle QEG.Readings

/-- **A pairing of full rank in both directions is square** (Prop. `prop:qegIVgenerationcensus`):
a Dirac pairing from `b` right-handed to `a` left-handed components that gives every field a
nonzero mass is injective on both sides, so `a = b`. -/
theorem pairing_square {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (hr : Function.Injective M.mulVec) (hl : Function.Injective M.vecMul) : a = b := by
  have h1 : b ≤ a := by
    have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin M) hr
    simpa using this
  have h2 : a ≤ b := by
    have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.vecMulLinear M) hl
    simpa using this
  omega

/-- The multiplicities `(n_Q, n_L)` of the quark and lepton doublets, after the pairings have
fixed `n_u = n_d = n_Q` and `n_e = n_L`. Relabellings of presentations do not act on them. -/
@[ext] structure Census where
  nQ : ℕ
  nL : ℕ

instance {G : Type*} [Group G] : MulAction G Census where
  smul _ c := c
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Admissible modules: they contain a quark and a lepton doublet, and the number `3n_Q + n_L` of
left-handed doublets is even (global `SU(2)` anomaly). -/
def Admissible (c : Census) : Prop := 1 ≤ c.nQ ∧ 1 ≤ c.nL ∧ Even (3 * c.nQ + c.nL)

/-- Total rank of the charged fields with positive weights per quark and lepton generation. -/
def rank (wQ wL : ℕ) (c : Census) : ℕ := wQ * c.nQ + wL * c.nL

/-- **Primitive one-generation census** (Prop. `prop:qegIVgenerationcensus`): at every stage, the
one-generation module `n_Q = n_L = 1` is minimally forced (clause (c), order of changes) among the
admissible modules, for any positive weights of the charged ranks (`12` and `3` for the quark and
lepton generations). -/
theorem census_minimal {G : Type*} [Group G] (S : QEG.Stage G) (wQ wL : ℕ) (hQ : 1 ≤ wQ)
    (hL : 1 ≤ wL) : MinimallyForced S Admissible (rank wQ wL) ⟨1, 1⟩ := by
  refine ⟨fun _ _ => rfl, ⟨le_rfl, le_rfl, ⟨2, by norm_num⟩⟩, ?_⟩
  rintro ⟨q, l⟩ - ⟨h1, h2, -⟩
  simp only [rank] at *
  refine ⟨by nlinarith, fun h => ?_⟩
  have hq : q = 1 := by nlinarith
  have hl : l = 1 := by nlinarith
  rw [hq, hl]

/-! ### Spinorial block of the lepton charge (Lemma `lem:qegIVleptonblock`) -/

/-- The static response of a unit lepton source on the defining module `𝟐`: `κ tr 1₂ = 2κ`. -/
theorem lepton_block (κ : ℝ) : κ * (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * κ := by
  simp [Matrix.trace_one]; ring

/-- A physical object on which an automorphism of the stage acts by `-1` is zero. -/
theorem odd_physical_zero {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] [MulAction G V]
    {S : QEG.Stage G} {g : G} (hg : g ∈ S.Aut) {v : V} (hneg : g • v = -v)
    (hv : QEG.Physical S v) : v = 0 := by
  have h := hv g hg
  rw [hneg] at h
  have : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel v
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- The `2π` rotation acts by `-1` on the spinorial block and by `+1` on a strain block, so on a
quadratic vertex `B(s, t)` between them it acts as `B ↦ B(-·, ·) = -B`. -/
theorem rotation_on_vertex {Sp T : Type*} [AddCommGroup Sp] [Module ℝ Sp] [AddCommGroup T]
    [Module ℝ T] (B : Sp →ₗ[ℝ] T →ₗ[ℝ] ℝ) : B.comp (-LinearMap.id) = -B := by
  ext s t; simp

/-- **No mixed vertex between the spinorial block and a strain block** (Lemma
`lem:qegIVleptonblock`): a physical vertex on which the `2π` rotation, an automorphism of the
stage, acts by `-1` vanishes. -/
theorem no_mixed_vertex {G Sp T : Type*} [Group G] [AddCommGroup Sp] [Module ℝ Sp]
    [AddCommGroup T] [Module ℝ T] [MulAction G (Sp →ₗ[ℝ] T →ₗ[ℝ] ℝ)] {S : QEG.Stage G} {g : G}
    (hg : g ∈ S.Aut) (hact : ∀ B : Sp →ₗ[ℝ] T →ₗ[ℝ] ℝ, g • B = B.comp (-LinearMap.id))
    {B : Sp →ₗ[ℝ] T →ₗ[ℝ] ℝ} (hB : QEG.Physical S B) : B = 0 :=
  odd_physical_zero hg (by rw [hact, rotation_on_vertex]) hB

end QEG.PaperIV.GenerationCensus
