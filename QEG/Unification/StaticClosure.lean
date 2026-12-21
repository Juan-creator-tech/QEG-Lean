module

public import QEG.Unification.StaticReadings
public import QEG.PaperIII.ClosureAssembly

/-!
# The static readings on Paper III's closure (Lemma 10.28, Theorem 10.29)

The two readings of a static source are those of Paper III, Lemma 10.28, on the lattice Green
operator `L = BᵀB` (`B` the discrete gradient):

* the compressive block answers the energy monopole as a force: the energy
  `(K_E/2)⟨u, Lu⟩ - ⟨J, u⟩` is minimized at `u = K_E⁻¹L⁻¹J`, with minimum `-(1/2K_E)⟨J, L⁻¹J⟩`
  (`PaperIII.force_energy`);
* the transverse block answers the charge as a prescribed flux: among the fields with
  `BᵀD = J` (Gauss) the energy `(K_e/2)|D|²` is minimized by `D = BL⁻¹J`, with minimum
  `(K_e/2)⟨J, L⁻¹J⟩` (`PaperIII.flux_energy`).

The cross terms of the two minima are `-γ/K_E` and `K_e γ`, `γ = ⟨J₁, L⁻¹J₂⟩` the common Green
pairing (`PaperIII.interaction_energies`). Reading Newton's law `-𝒢 γ` and Coulomb's law `K_c γ`
against the same pairing gives `𝒢 = 1/K_E`, `K_c = K_e` (`PaperIII.interaction_coefficients`),
and with the stiffnesses of the unit shear and the unit volume change
(`static_readings_intrinsic`), `K_c = κ/15`, `𝒢 = 9/κ`, `𝒢 K_c = 3/5`.
-/

@[expose] public section

namespace QEG.Unification

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The minimum of the force energy, `-(1/2k)⟨J, L⁻¹J⟩` (Paper III, Lemma 10.28(ii)). -/
noncomputable def forceMin (L : Matrix n n ℝ) (k : ℝ) (J : n → ℝ) : ℝ :=
  -(1 / (2 * k)) * (J ⬝ᵥ L⁻¹ *ᵥ J)

/-- The minimum of the flux energy under Gauss's constraint, `(k/2)⟨J, L⁻¹J⟩`. -/
noncomputable def fluxMin (L : Matrix n n ℝ) (k : ℝ) (J : n → ℝ) : ℝ :=
  k / 2 * (J ⬝ᵥ L⁻¹ *ᵥ J)

/-- **The static readings on Paper III's closure (Theorem 10.29).** With `L = BᵀB` positive
definite, the force reading of the compressive block (stiffness `K_E > 0`) and the flux reading of
the transverse block (stiffness `K_e`) have the minima of Lemma 10.28, attained at
`u = K_E⁻¹L⁻¹J` and at `D = BL⁻¹J` (which satisfies Gauss's constraint); when Newton's and Coulomb's
laws are the cross terms of these minima against the Green pairing, `K_c = κ/15`, `𝒢 = 9/κ`,
`𝒢 K_c = 3/5`. -/
theorem static_readings_closure [Nonempty n] {κ : ℝ} (hκ : κ ≠ 0)
    (Ssh Svol : Matrix (Fin 3) (Fin 3) ℝ)
    (hsh : Sshᵀ = Ssh ∧ trace Ssh = 0 ∧ trace (Ssh * Ssh) = 1 / 2)
    (hvol : Svolᵀ = Svol ∧ traceFree Svol = 0 ∧ trace Svol = 1) (Ke KE : ℝ)
    (hKe : ∀ q : ℝ, κ * comparison (q • Ssh) = Ke * q ^ 2)
    (hKE : ∀ q : ℝ, κ * comparison (q • Svol) = KE * q ^ 2) (hKE0 : 0 < KE)
    (B : Matrix m n ℝ) (hL : (Bᵀ * B).PosDef) (𝒢 Kc : ℝ)
    (hnewton : ∀ J₁ J₂ : n → ℝ, forceMin (Bᵀ * B) KE (J₁ + J₂) - forceMin (Bᵀ * B) KE J₁ -
      forceMin (Bᵀ * B) KE J₂ = -𝒢 * (J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂))
    (hcoulomb : ∀ J₁ J₂ : n → ℝ, fluxMin (Bᵀ * B) Ke (J₁ + J₂) - fluxMin (Bᵀ * B) Ke J₁ -
      fluxMin (Bᵀ * B) Ke J₂ = Kc * (J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂)) :
    (∀ J u : n → ℝ, forceMin (Bᵀ * B) KE J ≤ KE / 2 * (u ⬝ᵥ (Bᵀ * B) *ᵥ u) - J ⬝ᵥ u) ∧
    (∀ J : n → ℝ, KE / 2 * ((KE⁻¹ • ((Bᵀ * B)⁻¹ *ᵥ J)) ⬝ᵥ (Bᵀ * B) *ᵥ (KE⁻¹ • ((Bᵀ * B)⁻¹ *ᵥ J))) -
      J ⬝ᵥ (KE⁻¹ • ((Bᵀ * B)⁻¹ *ᵥ J)) = forceMin (Bᵀ * B) KE J) ∧
    (∀ J : n → ℝ, Bᵀ *ᵥ (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ J)) = J ∧
      Ke / 2 * ((B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ J)) ⬝ᵥ (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ J))) = fluxMin (Bᵀ * B) Ke J) ∧
    (0 ≤ Ke → ∀ (J : n → ℝ) (D : m → ℝ), Bᵀ *ᵥ D = J → fluxMin (Bᵀ * B) Ke J ≤ Ke / 2 * (D ⬝ᵥ D)) ∧
    Kc = κ / 15 ∧ 𝒢 = 9 / κ ∧ 𝒢 * Kc = 3 / 5 := by
  set L := Bᵀ * B with hLdef
  have hs : Lᵀ = L := PaperIII.posDef_symm hL
  -- a source with nonzero Green pairing
  have hLi : L⁻¹.PosDef := hL.inv
  obtain ⟨J, hJ⟩ : ∃ J : n → ℝ, J ⬝ᵥ L⁻¹ *ᵥ J ≠ 0 := by
    refine ⟨fun _ => 1, ?_⟩
    have hne : (fun _ => (1 : ℝ)) ≠ (0 : n → ℝ) := by
      intro h; have := congrFun h (Classical.arbitrary n); simp at this
    have := (Matrix.posDef_iff_dotProduct_mulVec.mp hLi).2 hne
    exact this.ne'
  obtain ⟨-, hf, hx⟩ := PaperIII.interaction_energies L hs J J KE
  obtain ⟨-, -, hx'⟩ := PaperIII.interaction_energies L hs J J Ke
  have hN := hnewton J J
  have hC := hcoulomb J J
  unfold forceMin at hN
  unfold fluxMin at hC
  have hG : 𝒢 * KE = 1 := by
    have e : -(J ⬝ᵥ L⁻¹ *ᵥ J) / KE = -𝒢 * (J ⬝ᵥ L⁻¹ *ᵥ J) := by
      rw [← hN, ← hf]; ring
    rw [div_eq_iff hKE0.ne'] at e
    have e2 : (𝒢 * KE - 1) * (J ⬝ᵥ L⁻¹ *ᵥ J) = 0 := by linear_combination e
    rcases mul_eq_zero.mp e2 with h | h
    · linarith
    · exact absurd h hJ
  have hKc : Kc = Ke := by
    have e : Ke * (J ⬝ᵥ L⁻¹ *ᵥ J) = Kc * (J ⬝ᵥ L⁻¹ *ᵥ J) := by rw [← hC, ← hx']; ring
    exact (mul_right_cancel₀ hJ e).symm
  have hst := static_readings_intrinsic hκ Ssh Svol hsh hvol Ke KE 𝒢 hKe hKE hG
  have hdet : IsUnit (Bᵀ * B).det := (isUnit_iff_isUnit_det L).mp hL.isUnit
  refine ⟨fun J u => (PaperIII.force_energy L hL KE hKE0 J).1 u,
    fun J => (PaperIII.force_energy L hL KE hKE0 J).2,
    fun J => ⟨(PaperIII.flux_energy B hdet J).1, by
      unfold fluxMin; rw [(PaperIII.flux_energy B hdet J).2.1]⟩,
    fun hk J' D hD => ?_, hKc ▸ hst.1, hst.2.1, hKc ▸ hst.2.2⟩
  have h3 := (PaperIII.flux_energy B hdet J').2.2 D hD
  unfold fluxMin
  exact mul_le_mul_of_nonneg_left h3 (by linarith)

end QEG.Unification
