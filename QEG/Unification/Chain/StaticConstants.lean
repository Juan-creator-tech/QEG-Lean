module

public import QEG.Unification.Chain.PhaseFast
public import QEG.Unification.StaticClosure

/-!
# The two static constants (Paper III, Theorem 10.29) and the number `α`

**Starting points**: the postulate (`one_factor`), the fourth moment of the directions (`comparison_sphere`), the two minima of Lemma 10.28 (`static_readings_closure`), the return of the phase line (`PhaseFast`).

* `static_modulus`: a homogeneous strain `S` of the cell is recorded by its null data `n ↦ ⟨n, S n⟩`, one for each direction; no recorded datum distinguishes the directions, so its energy is
  `κ C(S)`, with one modulus `κ` for every strain.
* `static_product`: with Newton's law read on the unit volume change as a force and Coulomb's law on the unit shear as a flux, `K_e = κ/15`, `𝒢 = 9/κ`, `𝒢 K_e = 3/5`.
* `alpha_value`: the phase constant of the joint response and the return of the phase line are one coefficient of one line; its inverse is in `[137.035998, 137.036]`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperI

/-- **The homogeneous cell of the world `𝒲`**: the weight of the null record in each direction. -/
structure StaticCell (𝒲 : World) where
  weight : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ
  positive : ∀ n, 0 < weight n
  /-- no recorded datum distinguishes the directions -/
  directions : (factorWorld 𝒲.B weight).Part 𝒲

/-- the energy of a homogeneous strain, from its null record -/
noncomputable def StaticCell.energy {𝒲 : World} (S : StaticCell 𝒲) (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∫ n, S.weight n * (∑ i, ∑ j, E i j * co i n * co j n) ^ 2 ∂σ

/-- **One modulus for every strain**, from the postulate. -/
theorem static_modulus {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StaticCell 𝒲) : ∃ κ : ℝ, 0 < κ ∧ ∀ E, S.energy E = κ * comparison E := by
  let n₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hw : ∀ n, S.weight n = S.weight n₀ := fun n => one_factor (S.directions.single h𝒲) n n₀
  have hσ : 0 < σu := by
    have h := comparison_sphere SE
    rw [comparison_SE] at h
    have h0 : 0 ≤ σu := measureReal_nonneg
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, div_zero] at h; norm_num at h
  refine ⟨S.weight n₀ * σu, mul_pos (S.positive _) hσ, fun E => ?_⟩
  unfold StaticCell.energy
  simp_rw [hw]
  rw [integral_const_mul, comparison_sphere]
  field_simp

/-- the static laws: Newton's is the cross term of the minimum of the force reading, `−𝒢` times the Green pairing, and Coulomb's that of the flux reading, `K_c` times it -/
def StaticLaws {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℝ) (KE Ke 𝒢 Kc : ℝ) : Prop :=
  (∀ J₁ J₂ : n → ℝ, forceMin (Bᵀ * B) KE (J₁ + J₂) - forceMin (Bᵀ * B) KE J₁ - forceMin (Bᵀ * B) KE J₂ = -𝒢 * (J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂)) ∧
    ∀ J₁ J₂ : n → ℝ, fluxMin (Bᵀ * B) Ke (J₁ + J₂) - fluxMin (Bᵀ * B) Ke J₁ - fluxMin (Bᵀ * B) Ke J₂ = Kc * (J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂)

/-- **The static constants** (Theorem 10.29), from the postulate. For the stiffnesses `K_e`, `K_E` of any unit shear and any unit volume change and any gradient `B`, `forceMin` and `fluxMin` are the least energies of the two
readings, and the laws of Newton and Coulomb hold with exactly one pair of constants, `𝒢 = 9/κ` and `K_c = κ/15`; their product is `3/5`. -/
theorem static_product {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StaticCell 𝒲) : ∃ κ : ℝ, 0 < κ ∧ (∀ E, S.energy E = κ * comparison E) ∧ 9 / κ * (κ / 15) = 3 / 5 ∧
    ∀ (Ssh Svol : Matrix (Fin 3) (Fin 3) ℝ), (Sshᵀ = Ssh ∧ trace Ssh = 0 ∧ trace (Ssh * Ssh) = 1 / 2) → (Svolᵀ = Svol ∧ traceFree Svol = 0 ∧ trace Svol = 1) →
      ∀ Ke KE : ℝ, (∀ q : ℝ, S.energy (q • Ssh) = Ke * q ^ 2) → (∀ q : ℝ, S.energy (q • Svol) = KE * q ^ 2) →
        ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (B : Matrix m n ℝ), (Bᵀ * B).PosDef →
          (∀ J : n → ℝ, IsLeast (Set.range fun u : n → ℝ => KE / 2 * (u ⬝ᵥ (Bᵀ * B) *ᵥ u) - J ⬝ᵥ u) (forceMin (Bᵀ * B) KE J)) ∧
          (∀ J : n → ℝ, IsLeast ((fun D : m → ℝ => Ke / 2 * (D ⬝ᵥ D)) '' {D | Bᵀ *ᵥ D = J}) (fluxMin (Bᵀ * B) Ke J)) ∧
          ∀ 𝒢 Kc : ℝ, StaticLaws B KE Ke 𝒢 Kc ↔ 𝒢 = 9 / κ ∧ Kc = κ / 15 := by
  obtain ⟨κ, hκ, hE⟩ := static_modulus h𝒲 S
  refine ⟨κ, hκ, hE, by field_simp; norm_num, fun Ssh Svol hsh hvol Ke KE h1 h2 m n _ _ _ _ B hB => ?_⟩
  have h1' : ∀ q : ℝ, κ * comparison (q • Ssh) = Ke * q ^ 2 := fun q => by rw [← hE]; exact h1 q
  have h2' : ∀ q : ℝ, κ * comparison (q • Svol) = KE * q ^ 2 := fun q => by rw [← hE]; exact h2 q
  have hKe : Ke = κ / 15 := by have := (stiffness_reading κ Ssh Ke).1 h1'; rw [this, comparison_unit_shear Ssh hsh.1 hsh.2.1 hsh.2.2]; ring
  have hKE : KE = κ / 9 := by have := (stiffness_reading κ Svol KE).1 h2'; rw [this, comparison_unit_volume Svol hvol.1 hvol.2.1 hvol.2.2]; ring
  have hKE0 : 0 < KE := by rw [hKE]; positivity
  have hKe0 : 0 < Ke := by rw [hKe]; positivity
  have hs : (Bᵀ * B)ᵀ = Bᵀ * B := PaperIII.posDef_symm hB
  have hlaw : StaticLaws B KE Ke (9 / κ) (κ / 15) := by
    constructor
    · intro J₁ J₂
      obtain ⟨-, hf, -⟩ := PaperIII.interaction_energies (Bᵀ * B) hs J₁ J₂ KE
      unfold forceMin
      have e : -(9 / κ) * (J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂) = -(J₁ ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ J₂) / KE := by rw [hKE]; field_simp
      rw [e, ← hf]; ring
    · intro J₁ J₂
      obtain ⟨-, -, hx⟩ := PaperIII.interaction_energies (Bᵀ * B) hs J₁ J₂ Ke
      unfold fluxMin
      rw [← hKe, ← hx]; ring
  obtain ⟨a1, a2, a3, a4, -⟩ := static_readings_closure hκ.ne' Ssh Svol hsh hvol Ke KE h1' h2' hKE0 B hB _ _ hlaw.1 hlaw.2
  refine ⟨fun J => ⟨⟨_, a2 J⟩, ?_⟩, fun J => ⟨⟨_, (a3 J).1, (a3 J).2⟩, ?_⟩, fun 𝒢 Kc => ⟨fun h => ?_, fun h => by rw [h.1, h.2]; exact hlaw⟩⟩
  · rintro _ ⟨u, rfl⟩; exact a1 J u
  · rintro _ ⟨D, hD, rfl⟩; exact a4 hKe0.le J D hD
  · obtain ⟨-, -, -, -, b1, b2, -⟩ := static_readings_closure hκ.ne' Ssh Svol hsh hvol Ke KE h1' h2' hKE0 B hB 𝒢 Kc h.1 h.2
    exact ⟨b2, b1⟩

/-- **The value of `α`**, from the postulate: the coefficient of the phase in the joint response (`true`) and the return of the phase line (`false`) are read of one line, with no recorded datum behind a difference. -/
theorem alpha_value {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) {α : ℝ} (hα : (factorWorld 𝒲.B fun b : Bool => if b then α else P.returned).Part 𝒲) :
    α = P.returned ∧ 1 / α = 1 / P.z - 1 + 2 * P.z / (1 + P.z * (1 + 86 / 9 * bubbleR (4 * Real.pi ^ 2 * (1 - Real.exp (-P.z))))) ∧ 137.035998 ≤ 1 / α ∧ 1 / α ≤ 137.036 := by
  have h : α = P.returned := by simpa using one_factor (hα.single h𝒲) true false
  exact ⟨h, by rw [h]; exact P.phase_return h𝒲, by rw [h]; exact (P.return_window h𝒲).1, by rw [h]; exact (P.return_window h𝒲).2.1⟩

/-- the return of the phase line is the number `QEG.Principle.alphaQEG` of Papers III–V -/
theorem returned_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) : P.returned = QEG.Principle.alphaQEG := by
  have h1 := P.phase_return h𝒲
  have hz : P.z = QEG.Principle.alphaPrim := (P.z_eq h𝒲).trans QEG.Principle.alphaPrim_eq.symm
  have h2 : 1 / P.returned = QEG.PaperIV.alphaInvRet := by
    rw [h1, hz]
    unfold QEG.PaperIV.alphaInvRet
    simp only [QEG.Principle.cayley_moment_eq, QEG.Gravity.Alpha.history_load]
    rfl
  rw [QEG.Principle.alphaQEG, ← h2, one_div_one_div]

end QEG.Unification.Chain
