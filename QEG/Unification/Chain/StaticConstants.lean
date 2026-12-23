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
* `em_identification`: the static field of the joint action for a source of the phase line and the field of all the passes of the line are one response (from the postulate), so the constant of the action is the return;
  `response_iff` states what that reading contains; `unit_source`: the unit source of the line is the `ħ` of the central character of Paper I.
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

/-- **The response of the phase line to its unit source, at each distance**: `true` is the static field of the joint action, `false` the field of all the passes of the line. One line and one source: no recorded datum
distinguishes the two. -/
def responseWorld (Bearer : Type) {ι : Type} (act pass : ι → ℝ) : World where
  B := Bearer
  ι := ι
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O i b := if b then act i else pass i

/-- **The response of the phase line to the source `q`** in the world `𝒲`: a static connection, stationary for the joint action `𝓛` on `s η` with a charge at rest of total `q`, and its reading (Paper III, dressed
electromagnetic identification: the static response of the joint action to a unit character source and the return are the complete static response of the one phase line). -/
structure LineResponse (𝒲 : World) (A : PhaseCarrier 𝒲) {N : ℕ} (𝓛 : JPt N → ℝ) (s q : ℝ) where
  /-- the potential, as a function of the square of the distance, and the density of the charge -/
  Ψ : ℝ → ℝ
  σ : ℝ → ℝ
  r₀ : ℝ
  smooth : ContDiff ℝ 2 Ψ
  cont : Continuous σ
  pos : 0 < r₀
  outside : ∀ r, r₀ ≤ r → σ (r ^ 2) = 0
  total : ∫ r in (0 : ℝ)..r₀, 4 * Real.pi * r ^ 2 * σ (r ^ 2) = 1
  decay : Filter.Tendsto Ψ Filter.atTop (nhds 0)
  stationary : ∀ φ : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 (fun _ => s • eta) (staticJ q σ) (staticA Ψ) φ) 0 = 0
  one : (responseWorld 𝒲.B (ι := {r : ℝ // r₀ ≤ r}) (fun r => Ψ (r.1 ^ 2)) fun r => A.field r.1).Part 𝒲

/-- **The constant of the joint action is the return** (Paper III, `α_ph = α_ret`): the static field of the action is `q/(4πZ) · 1/r` (`static_response`), that of the passes `α_ret/r`, and the postulate gives one response. -/
theorem em_identification {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ q : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) (C : LineResponse 𝒲 A 𝓛 s q) :
    alphaPh z q = A.returned := by
  have h1 := static_response h hs hz C.smooth C.cont q C.pos C.outside C.total C.decay C.stationary C.r₀ le_rfl
  have h2 : C.Ψ (C.r₀ ^ 2) = A.field C.r₀ := by simpa [responseWorld] using World.no_uncaused_difference (C.one.single h𝒲) ⟨C.r₀, le_rfl⟩ (x := true) (y := false) rfl
  rw [h1, A.field_eq C.pos, static_alpha] at h2
  exact (div_left_inj₀ C.pos.ne').1 h2

/-- **What the reading states.** For the static fields of the joint action, the reading satisfies the postulate exactly when the constant of the action is the return. The hypotheses on the joint action alone leave its two
constants free, so no conclusion about the value of `α` can be drawn from them without a reading of this kind. -/
theorem response_iff {B : Type} (hB : ∃ b : B, ∀ a, a = b) {𝒲 : World} (A : PhaseCarrier 𝒲) {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ q r₀ : ℝ} {Ψ σ : ℝ → ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0)
    (hΨ : ContDiff ℝ 2 Ψ) (hσ : Continuous σ) (h0 : 0 < r₀) (hout : ∀ r, r₀ ≤ r → σ (r ^ 2) = 0) (htot : ∫ r in (0 : ℝ)..r₀, 4 * Real.pi * r ^ 2 * σ (r ^ 2) = 1) (hdec : Filter.Tendsto Ψ Filter.atTop (nhds 0))
    (hst : ∀ φ : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 (fun _ => s • eta) (staticJ q σ) (staticA Ψ) φ) 0 = 0) :
    (responseWorld B (ι := {r : ℝ // r₀ ≤ r}) (fun r => Ψ (r.1 ^ 2)) fun r => A.field r.1).SingleSubstrate ↔ alphaPh z q = A.returned := by
  have h1 := static_response h hs hz hΨ hσ q h0 hout htot hdec hst
  constructor
  · intro hW
    have h2 : Ψ (r₀ ^ 2) = A.field r₀ := by simpa [responseWorld] using World.no_uncaused_difference hW ⟨r₀, le_rfl⟩ (x := true) (y := false) rfl
    rw [h1 r₀ le_rfl, A.field_eq h0, static_alpha] at h2
    exact (div_left_inj₀ h0.ne').1 h2
  · intro he
    have h2 : ∀ r : {r : ℝ // r₀ ≤ r}, Ψ (r.1 ^ 2) = A.field r.1 := fun r => by rw [h1 r.1 r.2, A.field_eq (h0.trans_le r.2), static_alpha, he]
    refine World.singleSubstrate_iff.2 ⟨hB, fun (i : {r : ℝ // r₀ ≤ r}) (x y : Bool) _ => ?_⟩
    show (if x then Ψ (i.1 ^ 2) else A.field i.1) = if y then Ψ (i.1 ^ 2) else A.field i.1
    rw [h2]; cases x <;> cases y <;> rfl

/-- **The value of `α`** of the joint action, from the postulate. -/
theorem alpha_value {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ ħ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) (C : LineResponse 𝒲 A 𝓛 s ħ) :
    1 / alphaPh z ħ = 1 / A.z - 1 + 2 * A.z / (1 + A.z * (1 + 86 / 9 * bubbleR (4 * Real.pi ^ 2 * (1 - Real.exp (-A.z))))) ∧ A.z = 1 / (16 * Real.pi) * Real.sqrt (5 / (12 * Real.pi)) ∧
      137.035998 ≤ 1 / alphaPh z ħ ∧ 1 / alphaPh z ħ ≤ 137.036 := by
  rw [em_identification h𝒲 h hs hz C]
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
