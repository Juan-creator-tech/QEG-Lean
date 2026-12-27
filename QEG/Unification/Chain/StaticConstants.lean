module

public import QEG.Principle.AlphaChains
public import QEG.Unification.Chain.PhaseFast
public import QEG.Unification.Chain.StaticField
public import QEG.Unification.StaticClosure

/-!
# The two static constants (Paper III, Theorem 10.29) and the number `α`

**Starting points**: the postulate (`one_factor`), the fourth moment of the directions (`comparison_sphere`), the two minima of Lemma 10.28 (`static_readings_closure`), the return of the phase line (`PhaseFast`).

* `static_modulus`: a homogeneous strain `S` of the cell is recorded by its null data `n ↦ ⟨n, S n⟩`, one for each direction; no recorded datum distinguishes the directions, so its energy is
  `κ C(S)`, with one modulus `κ` for every strain.
* `static_product`: with Newton's law read on the unit volume change as a force and Coulomb's law on the unit shear as a flux, `K_e = κ/15`, `𝒢 = 9/κ`, `𝒢 K_e = 3/5`.
* `action_renewal`: what is still to come of the response of the line is determined by the source before it, so after the first return it is the response to the returned amplitude (from the postulate, `restWorld`);
  `em_identification`: hence the constant of the action is the return; `rest_iff`: with any other constant the reading contradicts the postulate; `action_stiffness`: the stiffness before any return minus the first return; `unit_source`: the unit source of the line is the `ħ` of the central character of Paper I.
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

/-- **The response of a line that is still to come, described by the source that the line has before it.** A presentation is an amount `x` of source and a stage: at the start, the source is `x`; after the first return, the source is
the amplitude that has been returned, `u z x`. Nothing else is recorded of the line: a return gives the datum back to the same line (Paper I, Proposition 3.2 (e)). What is read, at each distance, is the response still to come:
at the start, the whole response `resp x`; after the first return, the whole response without the field of the first pass. It has the form of the reading of the histories of Paper I (`continuationWorld`). The pass, and the returned fraction `u z`, are those
of the phase line (Paper III, Theorems 6.20 and 6.23). -/
def restWorld (Bearer : Type) {ι : Type} (z u : ℝ) (pass : ι → ℝ) (resp : ℝ → ι → ℝ) : World where
  B := Bearer
  ι := ι
  X _ := ℝ × Bool
  D _ := ℝ
  desc _ p := if p.2 then u * z * p.1 else p.1
  O i p := if p.2 then resp p.1 i - p.1 * pass i else resp p.1 i

/-- **The phase line of the joint action** `𝓛` in the world `𝒲`: its static fields on `s η`, stationary for `𝓛` with a charge at rest of total `x ħ`, for every amount `x` of the unit source; and the reading of the response still
to come. No equation between the constant of the action and the passes is stated. -/
structure ActionLine (𝒲 : World) (A : PhaseCarrier 𝒲) {N : ℕ} (𝓛 : JPt N → ℝ) (s ħ : ℝ) where
  /-- the potential for the amount `x`, as a function of the square of the distance, and the density of the charge -/
  Ψ : ℝ → ℝ → ℝ
  σ : ℝ → ℝ
  r₀ : ℝ
  smooth : ∀ x, ContDiff ℝ 2 (Ψ x)
  cont : Continuous σ
  pos : 0 < r₀
  outside : ∀ r, r₀ ≤ r → σ (r ^ 2) = 0
  total : ∫ r in (0 : ℝ)..r₀, 4 * Real.pi * r ^ 2 * σ (r ^ 2) = 1
  decay : ∀ x, Filter.Tendsto (Ψ x) Filter.atTop (nhds 0)
  stationary : ∀ x, ∀ φ : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar 𝓛 (fun _ => s • eta) (staticJ (x * ħ) σ) (staticA (Ψ x)) φ) 0 = 0
  rest : (restWorld 𝒲.B A.z A.first (fun r : {r : ℝ // r₀ ≤ r} => A.passField r.1) fun x r => Ψ x (r.1 ^ 2)).Part 𝒲

/-- **One continuation gives the renewal.** If the response still to come is determined by the source before the line, a response `x ↦ a x/r` proportional to the source has `a = z + u z a`. -/
theorem rest_renewal {B : Type} {z u a r₀ : ℝ} (h0 : 0 < r₀) {resp : ℝ → {r : ℝ // r₀ ≤ r} → ℝ} (hr : ∀ x r, resp x r = x * a / r.1)
    (h : (restWorld B z u (fun r : {r : ℝ // r₀ ≤ r} => z / r.1) resp).SingleSubstrate) : a = z + u * z * a := by
  have h1 := World.no_uncaused_difference h ⟨r₀, le_rfl⟩ (x := ((1 : ℝ), true)) (y := (u * z, false)) (by simp [restWorld])
  simp only [restWorld, ite_true, Bool.false_eq_true, ite_false, hr] at h1
  have := h0.ne'
  field_simp at h1
  linarith

/-- a response proportional to the source with `a = z + u z a` satisfies the postulate -/
theorem rest_single {B : Type} (hB : ∃ b : B, ∀ c, c = b) {z u a r₀ : ℝ} (h0 : 0 < r₀) (h1 : a = z + u * z * a) :
    (restWorld B z u (fun r : {r : ℝ // r₀ ≤ r} => z / r.1) fun x r => x * a / r.1).SingleSubstrate := by
  refine World.singleSubstrate_iff.2 ⟨hB, ?_⟩
  rintro r ⟨x, b⟩ ⟨y, b'⟩ hd
  have hr0 : r.1 ≠ 0 := (h0.trans_le r.2).ne'
  have key : ∀ x : ℝ, x * a / r.1 - x * (z / r.1) = (u * z * x) * a / r.1 := fun x => by
    field_simp; linear_combination x * h1
  cases b <;> cases b' <;> simp only [restWorld, ite_true, Bool.false_eq_true, ite_false] at hd ⊢ <;> simp only [key, hd]

/-- **The renewal of the line of the joint action**, from the postulate: `α = z + u z α`. -/
theorem action_renewal {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ ħ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) (C : ActionLine 𝒲 A 𝓛 s ħ) :
    alphaPh z ħ = A.z + A.first * A.z * alphaPh z ħ := by
  have h1 := C.rest.single h𝒲
  have h2 : (fun r : {r : ℝ // C.r₀ ≤ r} => A.passField r.1) = fun r => A.z / r.1 := funext fun r => A.passField_eq (C.pos.trans_le r.2)
  rw [h2] at h1
  refine rest_renewal C.pos (fun x r => ?_) h1
  rw [static_response h hs hz (C.smooth x) C.cont (x * ħ) C.pos C.outside C.total (C.decay x) (C.stationary x) r.1 r.2, ← static_alpha]
  ring

/-- **The constant of the joint action is the return** (Paper III, `α_ph = α_ret`), from the postulate: both are the one solution of the renewal. -/
theorem em_identification {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ ħ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) (C : ActionLine 𝒲 A 𝓛 s ħ) :
    alphaPh z ħ = A.returned := by
  obtain ⟨-, ha, hr⟩ := A.returned_sum h𝒲
  have h1 := action_renewal h𝒲 h hs hz C
  have h2 : 1 - A.z * A.first ≠ 0 := by have := (abs_lt.1 ha).2; linarith
  rw [hr, eq_div_iff h2]; linarith

/-- **The stiffness of the joint action** (Paper III, Theorem 7.22): `4πZ/ħ = 4πZ₀ − u`, the stiffness before any return minus the first return. -/
theorem action_stiffness {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ ħ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) (C : ActionLine 𝒲 A 𝓛 s ħ) :
    4 * Real.pi * (-4 * z) / ħ = 4 * Real.pi * A.Z₀ - A.first := by
  rw [← A.dressed_stiffness h𝒲, ← em_identification h𝒲 h hs hz C, ← static_alpha, one_div_div]

/-- **By contradiction.** With any other constant `a` the same source before the line would have two responses, and the reading would not satisfy the postulate; with the return it does. -/
theorem rest_iff {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) {a r₀ : ℝ} (h0 : 0 < r₀) :
    (restWorld 𝒲.B A.z A.first (fun r : {r : ℝ // r₀ ≤ r} => A.z / r.1) fun x r => x * a / r.1).SingleSubstrate ↔ a = A.returned := by
  obtain ⟨-, ha, hr⟩ := A.returned_sum h𝒲
  have h2 : 1 - A.z * A.first ≠ 0 := by have := (abs_lt.1 ha).2; linarith
  constructor
  · intro h
    have h1 := rest_renewal h0 (fun _ _ => rfl) h
    rw [hr, eq_div_iff h2]; linarith
  · intro he
    have h1 : a = A.z + A.first * A.z * a := by rw [he, hr]; field_simp; ring
    exact rest_single (World.singleSubstrate_iff.1 h𝒲).1 h0 h1

/-- **The value of `α`** of the joint action, from the postulate. -/
theorem alpha_value {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ ħ : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hz : z ≠ 0) (C : ActionLine 𝒲 A 𝓛 s ħ) :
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
