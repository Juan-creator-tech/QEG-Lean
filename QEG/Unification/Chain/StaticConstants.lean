module

public import QEG.Unification.Chain.PhaseFast
public import QEG.Unification.Chain.StaticField
public import QEG.Unification.StaticClosure

/-!
# The two static constants (Paper III, Theorem 10.29) and the number `α`

**Starting points**: the postulate (`one_factor`), the fourth moment of the directions (`comparison_sphere`), the two minima of Lemma 10.28 (`static_readings_closure`), the return of the phase line (`PhaseFast`).

* `static_modulus`: a homogeneous strain `S` of the cell is recorded by its null data `n ↦ ⟨n, S n⟩`, one for each direction; no recorded datum distinguishes the directions, so its energy is
  `κ C(S)`, with one modulus `κ` for every strain.
* `static_product`: with Newton's law read on the unit volume change as a force and Coulomb's law on the unit shear as a flux, `K_e = κ/15`, `𝒢 = 9/κ`, `𝒢 K_e = 3/5`.
* `action_stiffness`: the joint action is the form of the phase line after the elimination of its complement (`LineElimination`), so its stiffness is the one before any return minus the first return;
  `em_identification`: hence its constant is the return; `unit_source`: the unit source of the line is the `ħ` of the central character of Paper I.
* `alpha_value`: the inverse of the phase constant of the joint action is in `[137.035998, 137.036]`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperI QEG.PaperII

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

/-- **The phase line in the joint action** (Paper III, Theorem 7.22). `z` is the coefficient of `f²` in the selected action, so `4πZ/q`, with `Z = −4z`, is the stiffness of the line in units of its source `q`: the inverse of
the residue of its static field (`static_response`). The line is coupled to its fast complement by one quadratic form, whose entry on the line is the stiffness before any return, `4πZ₀`; the first return is the excursion
of the line through the complement; and the action is the form that is left when the complement is eliminated. -/
structure LineElimination {𝒲 : World} (A : PhaseCarrier 𝒲) (z q : ℝ) where
  /-- the coordinates of the complement, its positive form, and its coupling to the line -/
  κ : Type
  [ft : Fintype κ]
  [dc : DecidableEq κ]
  H : Matrix κ κ ℝ
  pos : H.PosDef
  B : κ → ℝ
  /-- the first return is the excursion through the complement -/
  excursion : A.first = B ⬝ᵥ H⁻¹ *ᵥ B
  /-- the form of the line in the action is the least value over the complement, at a fixed amplitude `a` of the line -/
  eliminated : ∀ a : ℝ, IsLeast (Set.range fun x : κ → ℝ => 4 * Real.pi * A.Z₀ * a ^ 2 + 2 * a * (B ⬝ᵥ x) + x ⬝ᵥ H *ᵥ x) (4 * Real.pi * (-4 * z) / q * a ^ 2)

attribute [instance] LineElimination.ft LineElimination.dc

/-- the elimination of the complement: the least value of the form is its Schur complement -/
theorem least_schur {κ : Type} [Fintype κ] [DecidableEq κ] {H : Matrix κ κ ℝ} (hH : H.PosDef) (B : κ → ℝ) (k a : ℝ) :
    IsLeast (Set.range fun x : κ → ℝ => k * a ^ 2 + 2 * a * (B ⬝ᵥ x) + x ⬝ᵥ H *ᵥ x) ((k - B ⬝ᵥ H⁻¹ *ᵥ B) * a ^ 2) := by
  have hs : Hᵀ = H := PaperIII.posDef_symm hH
  have hu : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).1 hH.isUnit)
  have key : ∀ x : κ → ℝ, k * a ^ 2 + 2 * a * (B ⬝ᵥ x) + x ⬝ᵥ H *ᵥ x = (k - B ⬝ᵥ H⁻¹ *ᵥ B) * a ^ 2 + (x + a • H⁻¹ *ᵥ B) ⬝ᵥ H *ᵥ (x + a • H⁻¹ *ᵥ B) := fun x => by
    have h1 : H *ᵥ (H⁻¹ *ᵥ B) = B := by rw [mulVec_mulVec, hu, one_mulVec]
    have h2 : (H⁻¹ *ᵥ B) ⬝ᵥ H *ᵥ x = B ⬝ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, h1]
    simp only [mulVec_add, mulVec_smul, h1, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h2]
    rw [dotProduct_comm x B, dotProduct_comm (H⁻¹ *ᵥ B) B]; ring
  refine ⟨⟨-(a • H⁻¹ *ᵥ B), ?_⟩, ?_⟩
  · refine (key _).trans ?_
    simp
  · rintro _ ⟨x, rfl⟩
    refine le_of_le_of_eq ?_ (key x).symm
    have := hH.posSemidef.dotProduct_mulVec_nonneg (x + a • H⁻¹ *ᵥ B)
    simp only [star_trivial] at this
    linarith

/-- **The stiffness of the joint action** (Paper III, Theorem 7.22): `4πZ/q = 4πZ₀ − u`, the stiffness before any return minus the first return. Only the elimination is used. -/
theorem action_stiffness {𝒲 : World} {A : PhaseCarrier 𝒲} {z q : ℝ} (C : LineElimination A z q) : 4 * Real.pi * (-4 * z) / q = 4 * Real.pi * A.Z₀ - A.first := by
  have h := (C.eliminated 1).unique (least_schur C.pos C.B (4 * Real.pi * A.Z₀) 1)
  rw [C.excursion]; simpa using h

/-- **The constant of the joint action is the return** (Paper III, `α_ph = α_ret`): the stiffness before any return is `1/z` (`bare_stiffness`), the elimination subtracts the first return, and `1/α_ret` is that difference
(`dressed_stiffness`). -/
theorem em_identification {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {z q : ℝ} (C : LineElimination A z q) : alphaPh z q = A.returned := by
  have h := action_stiffness C
  rw [← A.dressed_stiffness h𝒲] at h
  rw [← static_alpha, ← one_div_div, h, one_div_one_div]

/-- **What the elimination states about the value.** In a world with the postulate, the action is the form of the line after the elimination of its complement exactly when its constant is the return. -/
theorem response_iff {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) {z q : ℝ} : Nonempty (LineElimination A z q) ↔ alphaPh z q = A.returned := by
  refine ⟨fun ⟨C⟩ => em_identification h𝒲 C, fun he => ?_⟩
  have hP : (1 : Matrix Unit Unit ℝ).PosDef := Matrix.PosDef.one
  have hu := (A.returned_sum h𝒲).1
  have h1 : A.first = (fun _ : Unit => √A.first) ⬝ᵥ (1 : Matrix Unit Unit ℝ)⁻¹ *ᵥ fun _ => √A.first := by simp [dotProduct, Real.mul_self_sqrt hu]
  have h2 : 4 * Real.pi * (-4 * z) / q = 4 * Real.pi * A.Z₀ - A.first := by rw [← A.dressed_stiffness h𝒲, ← he, ← static_alpha, one_div_div]
  refine ⟨⟨Unit, 1, hP, fun _ => √A.first, h1, fun a => ?_⟩⟩
  have h3 := least_schur hP (fun _ : Unit => √A.first) (4 * Real.pi * A.Z₀) a
  rwa [← h1, ← h2] at h3

/-- **The value of `α`** of the joint action, from the postulate. -/
theorem alpha_value {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) {z ħ : ℝ} (C : LineElimination A z ħ) :
    1 / alphaPh z ħ = 1 / A.z - 1 + 2 * A.z / (1 + A.z * (1 + 86 / 9 * bubbleR (4 * Real.pi ^ 2 * (1 - Real.exp (-A.z))))) ∧ A.z = 1 / (16 * Real.pi) * Real.sqrt (5 / (12 * Real.pi)) ∧
      137.035998 ≤ 1 / alphaPh z ħ ∧ 1 / alphaPh z ħ ≤ 137.036 := by
  rw [em_identification h𝒲 C]
  exact ⟨A.phase_return h𝒲, A.z_eq h𝒲, (A.return_window h𝒲).1, (A.return_window h𝒲).2.1⟩

/-- **The unit source.** A source `q` whose action turns the phase of the line by the unit character, `χ(qθ) = e^{iθ}`, is the quantum of action of the central character `χ(A) = e^{iA/ħ}`. -/
theorem unit_source {χ : ℝ → ℂ} {ħ q : ℝ} (h0 : ħ ≠ 0) (hχ : ∀ A, χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) (hq : ∀ t : ℝ, χ (q * t) = Complex.exp (Complex.I * t)) : q = ħ := by
  by_contra hne
  have hd : q / ħ - 1 ≠ 0 := fun h => hne (by rw [sub_eq_zero, div_eq_one_iff_eq h0] at h; exact h)
  have h1 := hq (Real.pi / (q / ħ - 1))
  rw [hχ] at h1
  have h2 : Complex.exp (Complex.I * ((q * (Real.pi / (q / ħ - 1)) / ħ : ℝ) : ℂ)) = Complex.exp (Complex.I * ((Real.pi / (q / ħ - 1) : ℝ) : ℂ)) * Complex.exp (Real.pi * Complex.I) := by
    rw [← Complex.exp_add]; congr 1
    have : q * (Real.pi / (q / ħ - 1)) / ħ = Real.pi / (q / ħ - 1) + Real.pi := by
      have h3 : q * (Real.pi / (q / ħ - 1)) / ħ = q / ħ * (Real.pi / (q / ħ - 1)) := by ring
      have h4 : (q / ħ - 1) * (Real.pi / (q / ħ - 1)) = Real.pi := mul_div_cancel₀ _ hd
      rw [h3]; linear_combination h4
    rw [this]; push_cast; ring
  rw [h2, Complex.exp_pi_mul_I, mul_neg, mul_one] at h1
  have h5 := Complex.exp_ne_zero (Complex.I * ((Real.pi / (q / ħ - 1) : ℝ) : ℂ))
  exact h5 (by linear_combination (-(1 / 2 : ℂ)) * h1)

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
