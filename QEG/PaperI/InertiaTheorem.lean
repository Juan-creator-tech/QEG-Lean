module

public import QEG.PaperI.Geometry
public import QEG.PaperI.Rigidity
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Paper I, Lemma «Moduli rigidity of grade two», (i) (l. 1157): open orbits and labels

* `inertia_open`: the congruence class of a nondegenerate symmetric form contains every symmetric form close to it. The statement `Cited.InertiaOpen` is a theorem: nothing is cited.
* `orbit_labels`: two real quadratic forms are related by a change of chart exactly when their positive and negative indices agree (rank and signature).
-/

@[expose] public section

namespace QEG.PaperI

open Matrix Topology

section
open scoped Matrix.Norms.Operator

/-- `Cited.InertiaOpen` is a theorem: `X ↦ XᵀG₀X + (G₀X − XᵀG₀)` has derivative `2G₀X` at `1` -/
theorem inertia_open : Cited.InertiaOpen := by
  intro n G₀ hs hd
  let M := Matrix (Fin n) (Fin n) ℝ
  let τ : M →L[ℝ] M := LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap
  have hτ : ∀ X : M, τ X = Xᵀ := fun X => rfl
  let F : M → M := fun X => τ X * G₀ * X + (G₀ * X - τ X * G₀)
  have ht : HasStrictFDerivAt (fun X : M => τ X * G₀) ((ContinuousLinearMap.mul ℝ M).flip G₀ ∘L τ) 1 :=
    ((ContinuousLinearMap.mul ℝ M).flip G₀ ∘L τ).hasStrictFDerivAt
  have hl : HasStrictFDerivAt (fun X : M => G₀ * X) (ContinuousLinearMap.mul ℝ M G₀) 1 := (ContinuousLinearMap.mul ℝ M G₀).hasStrictFDerivAt
  have hF := (ht.mul' (hasStrictFDerivAt_id (1 : M))).add (hl.sub ht)
  have hsurj := hF.map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]
    intro Z
    refine ⟨(1 / 2 : ℝ) • (G₀⁻¹ * Z), ?_⟩
    have hu : IsUnit G₀.det := isUnit_iff_ne_zero.2 hd
    have h1 : G₀ * (G₀⁻¹ * Z) = Z := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
    generalize hY : (1 / 2 : ℝ) • (G₀⁻¹ * Z) = Y
    show ((1 : M)ᵀ * G₀) * Y + (Yᵀ * G₀) * 1 + (G₀ * Y - Yᵀ * G₀) = Z
    have h2 : G₀ * Y = (1 / 2 : ℝ) • Z := by rw [← hY, Matrix.mul_smul, h1]
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, h2, add_add_sub_cancel, ← add_smul]; norm_num)
  have hF1 : F 1 = G₀ := by simp [F, hτ]
  have hdet : ∀ᶠ X : M in 𝓝 1, X.det ≠ 0 := (continuous_id.matrix_det.continuousAt (x := (1 : M))).eventually_ne (by simp)
  have hev : ∀ᶠ G : M in 𝓝 G₀, ∃ X : M, X.det ≠ 0 ∧ F X = G := by
    rw [← hF1]
    change ∀ᶠ G in 𝓝 (F 1), _
    have : 𝓝 (F 1) = Filter.map F (𝓝 1) := hsurj.symm
    rw [this, Filter.eventually_map]
    exact hdet.mono fun X hX => ⟨X, hX, rfl⟩
  refine hev.mono fun G ⟨X, hX, hG⟩ hGs => ?_
  have h2 : (F X)ᵀ = F X := by rw [hG, hGs]
  have h3 : G₀ * X = Xᵀ * G₀ := by
    have h4 : (F X)ᵀ = Xᵀ * G₀ * X + (Xᵀ * G₀ - G₀ * X) := by
      show (Xᵀ * G₀ * X + (G₀ * X - Xᵀ * G₀))ᵀ = _
      rw [transpose_add, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
    rw [h4] at h2
    have h5 : Xᵀ * G₀ - G₀ * X = G₀ * X - Xᵀ * G₀ := add_left_cancel h2
    have h6 : (2 : ℝ) • (G₀ * X - Xᵀ * G₀) = 0 := by rw [two_smul]; nth_rewrite 1 [← h5]; abel
    exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_left two_ne_zero)
  have h7 : G = Xᵀ * G₀ * X := by
    rw [← hG]; show Xᵀ * G₀ * X + (G₀ * X - Xᵀ * G₀) = _; rw [h3, sub_self, add_zero]
  first | exact ⟨X, hX, h7⟩ | exact ⟨X, hX, h7.symm⟩

end

section
open QuadraticMap QuadraticForm
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
theorem weighted_perm {n : ℕ} (w w' : Fin n → SignType) (σ : Equiv.Perm (Fin n)) (h : ∀ i, w (σ i) = w' i) :
    Equivalent (weightedSumSquares ℝ fun i => ((w i : SignType) : ℝ)) (weightedSumSquares ℝ fun i => ((w' i : SignType) : ℝ)) :=
  ⟨{ LinearEquiv.funCongrLeft ℝ ℝ σ with
     map_app' := fun x => by
      show weightedSumSquares ℝ (fun i => ((w' i : SignType) : ℝ)) (fun i => x (σ i)) = _
      rw [weightedSumSquares_apply, weightedSumSquares_apply]
      simp only [← h]
      exact Equiv.sum_comp σ fun i => ((w i : SignType) : ℝ) • (x i * x i) }⟩
/-- the orbits are labelled by rank and signature: two real quadratic forms are related by a change of chart iff their inertia indices agree -/
theorem orbit_labels (Q Q' : QuadraticForm ℝ V) : Equivalent Q Q' ↔ sigPos Q = sigPos Q' ∧ sigNeg Q = sigNeg Q' := by
  classical
  refine ⟨fun h => ⟨h.sigPos_eq, h.sigNeg_eq⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨w, hw⟩ := Q.equivalent_signType_weighted_sum_squared
  obtain ⟨w', hw'⟩ := Q'.equivalent_signType_weighted_sum_squared
  rw [sigPos_of_equiv_weightedSumSquares hw, sigPos_of_equiv_weightedSumSquares hw'] at h1
  rw [sigNeg_of_equiv_weightedSumSquares hw, sigNeg_of_equiv_weightedSumSquares hw'] at h2
  have c1 : ∀ s : SignType, Fintype.card {i // w i = s} = Fintype.card {i // w' i = s} := by
    have a1 : ∀ u : Fin (Module.finrank ℝ V) → SignType, {i | 0 < ((u i : SignType) : ℝ)}.ncard = Fintype.card {i // u i = 1} := fun u => by
      rw [Set.ncard_eq_toFinset_card', Fintype.card_subtype]; congr 1; ext i
      simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases u i <;> simp
    have a2 : ∀ u : Fin (Module.finrank ℝ V) → SignType, {i | ((u i : SignType) : ℝ) < 0}.ncard = Fintype.card {i // u i = -1} := fun u => by
      rw [Set.ncard_eq_toFinset_card', Fintype.card_subtype]; congr 1; ext i
      simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases u i <;> simp
    have a3 : ∀ u : Fin (Module.finrank ℝ V) → SignType, Fintype.card {i // u i = 0} + Fintype.card {i // u i = 1} + Fintype.card {i // u i = -1} = Module.finrank ℝ V := fun u => by
      have h := Fintype.card_congr (Equiv.sigmaFiberEquiv u)
      rw [Fintype.card_sigma, Fintype.card_fin] at h
      have hu : (Finset.univ : Finset SignType) = {0, 1, -1} := by decide
      rw [hu] at h
      simpa [Finset.sum_insert, add_assoc] using h
    rw [a1, a1] at h1
    rw [a2, a2] at h2
    intro s
    have b := a3 w
    have b' := a3 w'
    rcases s with _ | _ | _
    · show Fintype.card {i // w i = 0} = Fintype.card {i // w' i = 0}; omega
    · exact h2
    · exact h1
  let σ : Equiv.Perm (Fin (Module.finrank ℝ V)) := (Equiv.sigmaFiberEquiv w').symm.trans ((Equiv.sigmaCongrRight fun s => (Fintype.equivOfCardEq (c1 s)).symm).trans (Equiv.sigmaFiberEquiv w))
  exact hw.trans ((weighted_perm w w' σ fun i => ((Fintype.equivOfCardEq (c1 (w' i))).symm ⟨i, rfl⟩).2).trans hw'.symm)

end

open Matrix in
/-- **Lemma «Configuration space», (i): same signature in a neighbourhood.** A configuration close
to a nondegenerate one is nondegenerate with the same signature (`inertia_open`, proved): along every
tangent line `G + ε h`, `h` symmetric, the values near `ε = 0` are congruent to `G`. -/
theorem tangent_same_signature (G h : Matrix (Fin n) (Fin n) ℝ)
    (hGs : Gᵀ = G) (hhs : hᵀ = h) (hG : G.det ≠ 0) :
    ∀ᶠ ε in nhds (0 : ℝ), (G + ε • h).det ≠ 0 ∧ PaperI.Congr (G + ε • h) G := by
  have hc : Continuous fun ε : ℝ => G + ε • h := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (fun ε : ℝ => G + ε • h) 0 = G := by simp
  have hloc := (hc.tendsto 0).eventually (h0 ▸ inertia_open n G hGs hG)
  filter_upwards [PaperI.tangent_nondegenerate G h hG, hloc] with ε h1 h2
  have h3 := h2 (by rw [transpose_add, transpose_smul, hGs, hhs])
  rw [zero_smul, add_zero] at h3
  exact ⟨h1, h3⟩

end QEG.PaperI
