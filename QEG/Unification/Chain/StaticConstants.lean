module

public import QEG.Unification.Chain.PhaseFast
public import QEG.Unification.StaticClosure

/-!
# The two static constants (Paper III, Theorem 10.29) and the number `α`

**Starting points**: the postulate (`one_factor`), the fourth moment of the directions (`comparison_sphere`), the two minima of Lemma 10.28 (`static_readings_closure`), the return of the phase line (`PhaseFast`).

* `static_modulus`: a homogeneous strain `S` of the cell is recorded by its null data `n ↦ ⟨n, S n⟩`, one for each direction; no recorded datum distinguishes the directions, so its energy is
  `κ C(S)`, with one modulus `κ` for every strain.
* `static_product`: with Newton's law read on the unit volume change as a force and Coulomb's law on the unit shear as a flux, `K_e = κ/15`, `𝒢 = 9/κ`, `𝒢 K_e = 3/5`.
* `em_identification`: the stiffness of the phase in the joint action is the Schur reduction of the block of the phase line; the undressed entries fix the scale between its chart and that of the return.
* `alpha_value`: the inverse of the phase constant of the joint action is in `[137.035998, 137.036]`.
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

/-- **The Maxwell chart of the phase line** (Paper III, dressed electromagnetic identification): the quadratic block of the phase line in the coordinates of the connection, for the stiffness `Z` of the
joint action and the unit of action `ħ`. -/
structure MaxwellChart (𝒲 : World) (A : PhaseCarrier 𝒲) (Z ħ : ℝ) where
  /-- the complement of the phase line, and the block -/
  V : Type
  Q : ℝ → V → ℝ
  /-- the stiffness of the joint action is that of the block with the complement eliminated -/
  reduced : ∀ a, IsLeast (Set.range (Q a)) (4 * Real.pi * Z / ħ * a ^ 2)
  /-- the chart of the return describes the same block: the phase line up to a scale, the complement up to a bijection -/
  s : ℝ
  toRet : ℝ → V ≃ RetSp
  chart : ∀ a q, Q a q = A.block (s * a) (toRet a q)
  /-- the stiffness without the return, in the same two charts -/
  Z₀ : ℝ
  chart₀ : ∀ a, 4 * Real.pi * Z₀ / ħ * a ^ 2 = 1 / A.z * (s * a) ^ 2
  /-- the one-pass element of the line is one number, read in either chart -/
  onePass : (factorWorld 𝒲.B fun b : Bool => if b then 4 * Real.pi * Z₀ / ħ else 1 / A.z).Part 𝒲

/-- **The stiffness of the joint action is the return** (Paper III, `α_ph = α_ret`): the undressed entries fix the scale of the chart, `s² = 1`, and the Schur reduction is the same in both charts. -/
theorem em_identification {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {Z ħ : ℝ} (C : MaxwellChart 𝒲 A Z ħ) : 4 * Real.pi * Z / ħ = 1 / A.returned := by
  have h0 : 4 * Real.pi * C.Z₀ / ħ = 1 / A.z := by simpa using one_factor (C.onePass.single h𝒲) true false
  have hz : 1 / A.z ≠ 0 := (one_div_pos.2 (A.z_bounds h𝒲).1).ne'
  have hs : C.s ^ 2 = 1 := by
    have h1 := C.chart₀ 1
    rw [h0] at h1
    exact mul_left_cancel₀ hz (by linear_combination -h1)
  have h2 := A.block_least h𝒲 (C.s * 1)
  have h3 : Set.range (C.Q 1) = Set.range (A.block (C.s * 1)) := by
    rw [show C.Q 1 = A.block (C.s * 1) ∘ C.toRet 1 from funext fun q => C.chart 1 q, Set.range_comp, (C.toRet 1).surjective.range_eq, Set.image_univ]
  have h4 := C.reduced 1
  rw [h3] at h4
  have h5 := h4.unique h2
  rw [mul_one, one_pow, mul_one, hs, mul_one] at h5
  exact h5

/-- **What the Maxwell chart assumes.** When the one-pass element is read in `𝒲`, a Maxwell chart for the stiffness `Z` and the unit `ħ` exists exactly when `4πZ/ħ` is the inverse of the return. The chart is therefore a
premise as strong as the identification: `em_identification` gives it the form of the argument of Paper III and does not derive it from the joint action. -/
theorem chart_iff {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) {Z ħ : ℝ} (hħ : ħ ≠ 0) (P : (factorWorld 𝒲.B fun b : Bool => if b then 1 / A.z else 1 / A.z).Part 𝒲) :
    Nonempty (MaxwellChart 𝒲 A Z ħ) ↔ 4 * Real.pi * Z / ħ = 1 / A.returned := by
  refine ⟨fun ⟨C⟩ => em_identification h𝒲 C, fun h => ?_⟩
  have hz := (A.z_bounds h𝒲).1
  have h2 : 4 * Real.pi * (ħ / (4 * Real.pi * A.z)) / ħ = 1 / A.z := by have := Real.pi_pos; field_simp
  exact ⟨{ V := RetSp, Q := A.block, reduced := fun a => by rw [h]; exact A.block_least h𝒲 a, s := 1, toRet := fun _ => Equiv.refl _, chart := fun a q => by rw [one_mul]; rfl
           Z₀ := ħ / (4 * Real.pi * A.z), chart₀ := fun a => by rw [h2, one_mul], onePass := by rw [h2]; exact P }⟩

/-- **The value of `α`** of the joint action: with the stiffness `Z = −4z` in the Maxwell chart of the phase line. -/
theorem alpha_value {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) {z ħ : ℝ} (C : MaxwellChart 𝒲 A (-4 * z) ħ) :
    1 / alphaPh z ħ = 1 / A.z - 1 + 2 * A.z / (1 + A.z * (1 + 86 / 9 * bubbleR (4 * Real.pi ^ 2 * (1 - Real.exp (-A.z))))) ∧ A.z = 1 / (16 * Real.pi) * Real.sqrt (5 / (12 * Real.pi)) ∧
      137.035998 ≤ 1 / alphaPh z ħ ∧ 1 / alphaPh z ħ ≤ 137.036 := by
  have h : 1 / alphaPh z ħ = 1 / A.returned := by
    rw [← em_identification h𝒲 C]; unfold alphaPh
    rw [one_div_div]
    rw [div_neg, ← neg_div]; congr 1; ring
  exact ⟨h.trans (A.phase_return h𝒲), A.z_eq h𝒲, by rw [h]; exact (A.return_window h𝒲).1, by rw [h]; exact (A.return_window h𝒲).2.1⟩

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
