module

public import QEG.Unification.StaticReadings

/-!
# Unit-source interactions: a force reads a compliance, a prescribed flux a stiffness

Paper III, Lemma on unit-source interactions and Theorem 10.29 (static modal reciprocity). A block
of stiffness `k` with symmetric Green form `L` answers a source in one of two ways.

* Force-type source (a linear coupling `-⟨J, u⟩` to the potential, energy `(k/2)⟨u, L u⟩`): the
  stationary cross energy of two sources is `-(1/k)⟨J₁, L⁻¹ J₂⟩` (`force_cross_term`), so the
  coefficient of the attractive law is the compliance `1/k` (`force_coefficient`).
* Prescribed flux (energy `(k/2)⟨D, D⟩`): the cross energy is `k ⟨D₁, D₂⟩` (`flux_cross_term`), so
  the coefficient of the repulsive law is the stiffness `k` (`flux_coefficient`).

The energy monopole couples linearly to the metric through the Hilbert source (a force), and the
integer charge fixes its flux through the Gauss constraint (a prescribed flux). With the Hooke
readings of the two static blocks, the Newton coefficient is the inverse volume stiffness and the
Coulomb coefficient the shear stiffness: `𝒢 K_E = 1` is derived (`static_readings_derived`).
-/

@[expose] public section

namespace QEG.Unification

open Matrix

section UnitSource

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Energy of a force-type block: `(k/2)⟨u, L u⟩ - ⟨J, u⟩`. -/
noncomputable def forceEnergy (k : ℝ) (L : V →ₗ[ℝ] V) (J u : V) : ℝ :=
  k / 2 * inner ℝ u (L u) - inner ℝ J u

/-- Energy of a prescribed flux: `(k/2)⟨D, D⟩`. -/
noncomputable def fluxEnergy (k : ℝ) (D : V) : ℝ := k / 2 * inner ℝ D D

/-- **Cross energy of two force-type sources.** At stationarity (`k L uᵢ = Jᵢ`) the interaction
energy is `-(1/k)⟨J₁, w₂⟩`, with `L w₂ = J₂` the unit-stiffness Green field of the second source. -/
theorem force_cross_term {k : ℝ} (hk : k ≠ 0) (L : V →ₗ[ℝ] V)
    (hL : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y)) {u₁ u₂ J₁ J₂ w₂ : V}
    (h₁ : k • L u₁ = J₁) (h₂ : k • L u₂ = J₂) (hw : L w₂ = J₂) :
    forceEnergy k L (J₁ + J₂) (u₁ + u₂) - forceEnergy k L J₁ u₁ - forceEnergy k L J₂ u₂ =
      -(1 / k) * inner ℝ J₁ w₂ := by
  have a1 : inner ℝ u₁ (L u₂) = inner ℝ u₁ J₂ / k := by
    rw [← h₂, inner_smul_right]; field_simp
  have a2 : inner ℝ u₂ (L u₁) = inner ℝ u₁ J₂ / k := by
    rw [← hL, real_inner_comm, a1]
  have b1 : inner ℝ J₁ u₂ = inner ℝ u₁ J₂ := by
    rw [← h₁, inner_smul_left, hL, ← h₂, inner_smul_right]; simp
  have b2 : inner ℝ J₂ u₁ = inner ℝ u₁ J₂ := real_inner_comm _ _
  have c : inner ℝ J₁ w₂ = k * inner ℝ u₁ J₂ := by
    rw [← h₁, inner_smul_left, hL, hw]; simp
  simp only [forceEnergy, inner_add_left, inner_add_right, map_add]
  rw [a1, a2, b1, b2, c]
  field_simp
  ring

/-- **Cross energy of two prescribed fluxes**: `k ⟨D₁, D₂⟩`. -/
theorem flux_cross_term (k : ℝ) (D₁ D₂ : V) :
    fluxEnergy k (D₁ + D₂) - fluxEnergy k D₁ - fluxEnergy k D₂ = k * inner ℝ D₁ D₂ := by
  simp only [fluxEnergy, inner_add_left, inner_add_right, real_inner_comm D₂ D₁]
  ring

/-- **A force reads a compliance.** If the cross energy of every stationary pair of force-type
sources is `-𝒢` times their unit-stiffness Green pairing, and the Green form is not identically
zero, then `𝒢 = 1/k`. -/
theorem force_coefficient {k : ℝ} (hk : k ≠ 0) (L : V →ₗ[ℝ] V)
    (hL : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y)) (hne : ∃ w, inner ℝ (L w) w ≠ 0) (𝒢 : ℝ)
    (hlaw : ∀ u₁ u₂ J₁ J₂ w₂ : V, k • L u₁ = J₁ → k • L u₂ = J₂ → L w₂ = J₂ →
      forceEnergy k L (J₁ + J₂) (u₁ + u₂) - forceEnergy k L J₁ u₁ - forceEnergy k L J₂ u₂ =
        -𝒢 * inner ℝ J₁ w₂) :
    𝒢 * k = 1 := by
  obtain ⟨w, hw⟩ := hne
  have hu : k • L ((1 / k) • w) = L w := by
    rw [map_smul, smul_smul]; field_simp; simp
  have e := hlaw _ _ _ _ w hu hu rfl
  rw [force_cross_term hk L hL hu hu rfl] at e
  have : (𝒢 - 1 / k) * inner ℝ (L w) w = 0 := by linarith
  have h := (mul_eq_zero.mp this).resolve_right hw
  field_simp at h ⊢; linarith

/-- **A prescribed flux reads a stiffness.** -/
theorem flux_coefficient (k : ℝ) (hne : ∃ D : V, D ≠ 0) (K : ℝ)
    (hlaw : ∀ D₁ D₂ : V, fluxEnergy k (D₁ + D₂) - fluxEnergy k D₁ - fluxEnergy k D₂ =
      K * inner ℝ D₁ D₂) :
    K = k := by
  obtain ⟨D, hD⟩ := hne
  have e := hlaw D D
  rw [flux_cross_term] at e
  have hDD : inner ℝ D D ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hD)
  exact (mul_right_cancel₀ hDD e).symm

/-- **A prescribed flux reads a stiffness, against the same Green pairing (Gauss).** The flux of
a source `J = L w` is `D = Gr w`, with `⟨Gr x, Gr y⟩ = ⟨x, L y⟩` (the flux energy at unit
stiffness is the Green energy). If the cross energy of two prescribed fluxes is `K_c` times the
unit-stiffness Green pairing of their sources, then `K_c = k`. -/
theorem flux_coefficient_gauss {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (k : ℝ) (L : V →ₗ[ℝ] V) (hL : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y))
    (hne : ∃ w, inner ℝ (L w) w ≠ 0) (Gr : V →ₗ[ℝ] W)
    (hGr : ∀ x y, inner ℝ (Gr x) (Gr y) = inner ℝ x (L y)) (K : ℝ)
    (hlaw : ∀ w₁ w₂ J₁ J₂ : V, L w₁ = J₁ → L w₂ = J₂ →
      fluxEnergy k (Gr w₁ + Gr w₂) - fluxEnergy k (Gr w₁) - fluxEnergy k (Gr w₂) =
        K * inner ℝ J₁ w₂) :
    K = k := by
  obtain ⟨w, hw⟩ := hne
  have e := hlaw w w _ _ rfl rfl
  rw [flux_cross_term, hGr, ← hL] at e
  exact (mul_right_cancel₀ hw e).symm

end UnitSource

/-- **Static readings with the Newton reading derived (Theorem 10.29).** The compressive block
has the Hooke stiffness `K_E` and answers the energy monopole as a force; the transverse block has
the Hooke stiffness `K_e` and answers the charge as a prescribed flux, whose field is fixed by Gauss
(`D = Gr w`, `L w = J`). Both laws are read against the same unit-stiffness Green pairing
`⟨J₁, L⁻¹J₂⟩`, the common `1/r`. Then the Coulomb coefficient is `K_e = κ/15`, the Newton
coefficient is `𝒢 = 1/K_E = 9/κ`, and `𝒢 K_e = 3/5`. -/
theorem static_readings_derived {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : ℝ} (hκ : κ ≠ 0)
    (Ssh Svol : Matrix (Fin 3) (Fin 3) ℝ)
    (hsh : Sshᵀ = Ssh ∧ trace Ssh = 0 ∧ trace (Ssh * Ssh) = 1 / 2)
    (hvol : Svolᵀ = Svol ∧ traceFree Svol = 0 ∧ trace Svol = 1) (Ke KE : ℝ)
    (hKe : ∀ q : ℝ, κ * comparison (q • Ssh) = Ke * q ^ 2)
    (hKE : ∀ q : ℝ, κ * comparison (q • Svol) = KE * q ^ 2)
    (L : V →ₗ[ℝ] V) (hL : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y))
    (hne : ∃ w, inner ℝ (L w) w ≠ 0) (𝒢 : ℝ)
    (hnewton : ∀ u₁ u₂ J₁ J₂ w₂ : V, KE • L u₁ = J₁ → KE • L u₂ = J₂ → L w₂ = J₂ →
      forceEnergy KE L (J₁ + J₂) (u₁ + u₂) - forceEnergy KE L J₁ u₁ - forceEnergy KE L J₂ u₂ =
        -𝒢 * inner ℝ J₁ w₂)
    (Gr : V →ₗ[ℝ] W) (hGr : ∀ x y, inner ℝ (Gr x) (Gr y) = inner ℝ x (L y)) (Kc : ℝ)
    (hcoulomb : ∀ w₁ w₂ J₁ J₂ : V, L w₁ = J₁ → L w₂ = J₂ →
      fluxEnergy Ke (Gr w₁ + Gr w₂) - fluxEnergy Ke (Gr w₁) - fluxEnergy Ke (Gr w₂) =
        Kc * inner ℝ J₁ w₂) :
    Kc = κ / 15 ∧ 𝒢 = 9 / κ ∧ 𝒢 * Kc = 3 / 5 := by
  have h1 := (stiffness_reading κ Ssh Ke).mp hKe
  have h2 := (stiffness_reading κ Svol KE).mp hKE
  rw [comparison_unit_shear Ssh hsh.1 hsh.2.1 hsh.2.2] at h1
  rw [comparison_unit_volume Svol hvol.1 hvol.2.1 hvol.2.2] at h2
  have hKE0 : KE ≠ 0 := by rw [h2]; exact mul_ne_zero hκ (by norm_num)
  have hG := force_coefficient hKE0 L hL hne 𝒢 hnewton
  have hc := flux_coefficient_gauss Ke L hL hne Gr hGr Kc hcoulomb
  exact (static_readings_intrinsic hκ Ssh Svol hsh hvol Ke KE 𝒢 hKe hKE hG).imp
    (fun h => hc ▸ h) (fun h => ⟨h.1, by rw [hc]; exact h.2⟩)

end QEG.Unification
