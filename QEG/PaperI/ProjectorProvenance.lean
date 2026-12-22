module

public import Mathlib

/-!
# Supplement, Corollary «Projector provenance»: quotient and marked projectors

The spectral case is `natural_is_spectral`. Here the other two cases: when the recorded data at a
stage are a subspace `N` (a null or constraint distribution, or the span of a marked source,
momentum or state label) together with the carrier inner product, a linear map natural under
every automorphism of these data (every isometry preserving `N`) is `a P_N + b P_{N⊥}`; a projector
among them is one of `0`, `P_N`, `P_{N⊥}`, `1`: an orthogonal projector of constructed data.
-/

@[expose] public section

namespace QEG.PaperI.Provenance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Submodule

/-- The reflection in `(ℝ ∙ v)ᗮ` is `x ↦ x − 2⟨v,x⟩/‖v‖² v`. -/
theorem refl_perp_apply (v x : V) :
    (ℝ ∙ v)ᗮ.reflection x = x - 2 • ((inner ℝ v x / ‖v‖ ^ 2) • v) := by
  rw [reflection_orthogonal_apply, reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  abel

theorem refl_perp_preserves (N : Submodule ℝ V) {v : V} (hv : v ∈ N ∨ v ∈ Nᗮ) :
    ∀ x ∈ N, (ℝ ∙ v)ᗮ.reflection x ∈ N := by
  intro x hx
  rw [refl_perp_apply]
  rcases hv with hv | hv
  · exact N.sub_mem hx (N.nsmul_mem (N.smul_mem _ hv) 2)
  · have : inner ℝ v x = 0 := Submodule.inner_left_of_mem_orthogonal hx hv
    simp [this, hx]

/-- A vector negated by the reflection in `K` lies in `Kᗮ`. -/
theorem mem_orth_of_refl_neg (K : Submodule ℝ V) {y : V} (h : K.reflection y = -y) : y ∈ Kᗮ := by
  rw [← reflection_eq_self_iff, reflection_orthogonal_apply, h, neg_neg]

/-- **Corollary «Projector provenance», quotient and marked cases.** A linear map commuting with
every isometry that preserves `N` is `a P_N + b P_{N⊥}`. -/
theorem natural_map_subspace (N : Submodule ℝ V) (P : V →ₗ[ℝ] V)
    (hc : ∀ g : V ≃ₗᵢ[ℝ] V, (∀ x ∈ N, g x ∈ N) → ∀ x, P (g x) = g (P x)) :
    ∃ a b : ℝ, ∀ x, P x = a • N.starProjection x + b • Nᗮ.starProjection x := by
  -- `P` preserves `N` and `Nᗮ` (reflection in `N`)
  have hgN : ∀ x ∈ N, N.reflection x ∈ N := fun x hx => by
    rw [reflection_mem_subspace_eq_self hx]; exact hx
  have hPN : ∀ x ∈ N, P x ∈ N := fun x hx => by
    rw [← reflection_eq_self_iff, ← hc _ hgN, reflection_mem_subspace_eq_self hx]
  have hPN' : ∀ x ∈ Nᗮ, P x ∈ Nᗮ := fun x hx => by
    apply mem_orth_of_refl_neg
    rw [← hc _ hgN, reflection_mem_subspace_orthogonalComplement_eq_neg hx, map_neg]
  -- every vector of `N` or `Nᗮ` is an eigenvector
  have heig : ∀ v, (v ∈ N ∨ v ∈ Nᗮ) → P v ∈ ℝ ∙ v := by
    intro v hv
    have h := hc _ (refl_perp_preserves N hv) v
    rw [reflection_orthogonalComplement_singleton_eq_neg, map_neg] at h
    have := mem_orth_of_refl_neg (ℝ ∙ v)ᗮ h.symm
    rwa [orthogonal_orthogonal] at this
  -- scalar on each piece
  have hsc : ∀ K : Submodule ℝ V, (∀ x ∈ K, P x ∈ K) → (∀ v ∈ K, P v ∈ ℝ ∙ v) →
      ∃ a : ℝ, ∀ x ∈ K, P x = a • x := by
    intro K hK hv
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := P.restrict hK) (fun w hli => by
        obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp (hv w.1 w.2)
        have hw : (P.restrict hK) w = c • w := Subtype.ext (by simp [LinearMap.restrict_apply, hc'])
        have := LinearIndependent.pair_iff.mp hli c (-1) (by rw [hw]; simp)
        norm_num at this)
    exact ⟨a, fun x hx => by
      have := congrArg (fun F => (F ⟨x, hx⟩ : K).1) ha
      simpa [LinearMap.restrict_apply] using this⟩
  obtain ⟨a, ha⟩ := hsc N hPN fun v hv => heig v (Or.inl hv)
  obtain ⟨b, hb⟩ := hsc Nᗮ hPN' fun v hv => heig v (Or.inr hv)
  refine ⟨a, b, fun x => ?_⟩
  conv_lhs => rw [← starProjection_add_starProjection_orthogonal (K := N) x]
  rw [map_add, ha _ (N.starProjection_apply_mem x), hb _ (Nᗮ.starProjection_apply_mem x)]

/-- **A natural projector is an orthogonal projector of the data**: `0`, `P_N`, `P_{N⊥}` or `1`. -/
theorem natural_projector_subspace (N : Submodule ℝ V) (hN : N ≠ ⊥) (hN' : N ≠ ⊤)
    (P : V →ₗ[ℝ] V) (hP : ∀ x, P (P x) = P x)
    (hc : ∀ g : V ≃ₗᵢ[ℝ] V, (∀ x ∈ N, g x ∈ N) → ∀ x, P (g x) = g (P x)) :
    ∃ a b : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
      ∀ x, P x = a • N.starProjection x + b • Nᗮ.starProjection x := by
  obtain ⟨a, b, hab⟩ := natural_map_subspace N P hc
  have idem : ∀ c : ℝ, ∀ K : Submodule ℝ V, K ≠ ⊥ → (∀ x ∈ K, P x = c • x) → c = 0 ∨ c = 1 := by
    intro c K hK hPK
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have e := hP x
    rw [hPK x hx, map_smul, hPK x hx, smul_smul] at e
    have : (c * c - c) • x = 0 := by rw [sub_smul, e, sub_self]
    have := (smul_eq_zero.mp this).resolve_right hx0
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨a, b, idem a N hN fun x hx => ?_, idem b Nᗮ ?_ fun x hx => ?_, hab⟩
  · rw [hab, starProjection_eq_self_iff.mpr hx,
      starProjection_orthogonal_apply_eq_zero hx]; simp
  · intro h; exact hN' (by rw [← orthogonal_orthogonal N, h, Submodule.bot_orthogonal_eq_top])
  · rw [hab, (starProjection_apply_eq_zero_iff N).mpr hx, starProjection_eq_self_iff.mpr hx]; simp

end QEG.PaperI.Provenance
