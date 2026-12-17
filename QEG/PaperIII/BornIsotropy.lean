module

public import QEG.PaperIII.RecordsBorn

/-!
# Paper III, Thm. 5.5: the Born rule from isotropy of the prepared ray

The prepared record quotient carries no mark beyond the preparation, so a scalarization of it is
natural under the stabilizer of the prepared ray. This module derives the Born weight from that
naturality, finite orthogonal additivity, preparation certainty and positivity, on a resolved
sector of dimension at least three. Gleason's theorem is not used.

* `additive_nonneg_linear`: an additive nonnegative `f` on `[0, 1]` with `f(1) = 1` is `f(t) = t`.
* `exists_orthonormal_triple`, `unit_with_overlap`, `pair_with_overlaps`: orthonormal records with
  any prescribed prepared overlaps `a`, `b`, `a + b ≤ 1`, inside a three-dimensional sector.
* `projector_split`: one orthogonal split gives `p(P) = p(P_φ)` with prepared overlap `‖Pψ‖`.
* `overlap_determines`: by `stabilizer_transitive`, the weight of a rank-one record depends only
  on its prepared overlap `t = |⟨ψ, φ⟩|²`.
* `born_from_isotropy`: the weight function satisfies `f(a) + f(b) = f(a + b)`, hence `f(t) = t`,
  and every resolved projector has `p(P) = ⟨ψ, Pψ⟩`.
* `trace_mul_rankOne`, `prepared_mixture` (Cor. 5.6): a finite mixture of preparations
  `Σ wᵢ p_{ψᵢ}` is `Tr(Pρ)` with `ρ = Σ wᵢ P_{ψᵢ}`, `Tr ρ = 1`, and `ρ` is the unique operator with
  these diagonal values (complex polarization).
-/

@[expose] public section

open ContinuousLinearMap InnerProductSpace Module

namespace QEG.PaperIII

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem norm_one_of_inner {e : E} (h : inner ℂ e e = (1 : ℂ)) : ‖e‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have h' : ((‖e‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
  have : ‖e‖ ^ 2 = 1 := by exact_mod_cast h'
  nlinarith [norm_nonneg e]

theorem exists_orthonormal_triple (ψ : E) (hψ : ‖ψ‖ = 1) (hdim : 3 ≤ finrank ℂ E) :
    ∃ η ζ : E, ‖η‖ = 1 ∧ ‖ζ‖ = 1 ∧ inner ℂ ψ η = 0 ∧ inner ℂ ψ ζ = 0 ∧ inner ℂ η ζ = 0 := by
  set d := finrank ℂ E
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have hv : Orthonormal ℂ (({i0} : Set (Fin d)).domRestrict (fun _ => ψ)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hψ]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [d])
  have hb0 : b i0 = ψ := hb i0 rfl
  have ho := b.orthonormal
  refine ⟨b i1, b i2, ho.1 i1, ho.1 i2, ?_, ?_, ?_⟩
  · rw [← hb0]; exact ho.2 (by simp [i0, i1, Fin.ext_iff])
  · rw [← hb0]; exact ho.2 (by simp [i0, i2, Fin.ext_iff])
  · exact ho.2 (by simp [i1, i2, Fin.ext_iff])

omit [FiniteDimensional ℂ E] in
theorem unit_with_overlap (ψ η : E) (hψ : ‖ψ‖ = 1) (hη : ‖η‖ = 1) (o : inner ℂ ψ η = 0)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖((Real.sqrt a : ℂ)) • ψ + ((Real.sqrt (1 - a) : ℂ)) • η‖ = 1 ∧
      inner ℂ ψ (((Real.sqrt a : ℂ)) • ψ + ((Real.sqrt (1 - a) : ℂ)) • η) = (Real.sqrt a : ℂ) := by
  have o' : inner ℂ η ψ = 0 := by rw [← inner_conj_symm, o, map_zero]
  have hψψ : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]; simp
  have hηη : inner ℂ η η = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hη]; simp
  constructor
  · apply norm_one_of_inner
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hψψ, hηη, o,
      o', Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
    norm_cast
    rw [Real.mul_self_sqrt ha, Real.mul_self_sqrt (by linarith)]; ring
  · rw [inner_add_right, inner_smul_right, inner_smul_right, hψψ, o]; ring

omit [FiniteDimensional ℂ E] in
/-- A second unit vector orthogonal to the first, with prescribed prepared overlap `b`. -/
theorem pair_with_overlaps (ψ η ζ : E) (hψ : ‖ψ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (o₁ : inner ℂ ψ η = 0) (o₂ : inner ℂ ψ ζ = 0) (o₃ : inner ℂ η ζ = 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (ha1 : a < 1) (e₁ e₂ : E)
    (he₁ : e₁ = ((Real.sqrt a : ℂ)) • ψ + ((Real.sqrt (1 - a) : ℂ)) • η)
    (he₂ : e₂ = ((Real.sqrt b : ℂ)) • ψ +
      ((-(Real.sqrt a * Real.sqrt b / Real.sqrt (1 - a)) : ℝ) : ℂ) • η +
      ((Real.sqrt ((1 - a - b) / (1 - a)) : ℝ) : ℂ) • ζ) :
    ‖e₂‖ = 1 ∧ inner ℂ e₁ e₂ = 0 ∧ inner ℂ ψ e₂ = (Real.sqrt b : ℂ) := by
  subst he₁ he₂
  have o₁' : inner ℂ η ψ = 0 := by rw [← inner_conj_symm, o₁, map_zero]
  have o₂' : inner ℂ ζ ψ = 0 := by rw [← inner_conj_symm, o₂, map_zero]
  have o₃' : inner ℂ ζ η = 0 := by rw [← inner_conj_symm, o₃, map_zero]
  have hψψ : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]; simp
  have hηη : inner ℂ η η = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hη]; simp
  have hζζ : inner ℂ ζ ζ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hζ]; simp
  have h1a : 0 < 1 - a := by linarith
  have hsc : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr h1a
  have sa := Real.mul_self_sqrt ha
  have sb := Real.mul_self_sqrt hb
  have sc := Real.mul_self_sqrt h1a.le
  have sz := Real.mul_self_sqrt (div_nonneg (by linarith : 0 ≤ 1 - a - b) h1a.le)
  refine ⟨?_, ?_, ?_⟩
  · apply norm_one_of_inner
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hψψ, hηη,
      hζζ, o₁, o₂, o₃, o₁', o₂', o₃', Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
    norm_cast
    rw [sb, sz]
    have : (-(√a * √b / √(1 - a))) * (-(√a * √b / √(1 - a))) = a * b / (1 - a) := by
      field_simp; rw [show √a ^ 2 = a by nlinarith, show √b ^ 2 = b by nlinarith,
        show √(1 - a) ^ 2 = 1 - a by nlinarith]; ring
    rw [this]; field_simp; ring
  · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hψψ,
      hηη, o₁, o₂, o₃, o₁', Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
    norm_cast
    field_simp
    ring
  · simp only [inner_add_right, inner_smul_right, hψψ, o₁, o₂, mul_zero, add_zero, mul_one]

/-- One orthogonal split: a resolved projector `P` with `Pψ ≠ 0` has the weight of the rank-one
record of the normalized ray `Pψ/‖Pψ‖`, whose prepared overlap is `‖Pψ‖`. -/
theorem projector_split (p : (E →L[ℂ] E) → ℝ) (ψ : E) (hψ : ‖ψ‖ = 1)
    (hnn : ∀ P, IsStarProjection P → 0 ≤ p P)
    (hadd : ∀ P Q, IsStarProjection P → IsStarProjection Q → P * Q = 0 → p (P + Q) = p P + p Q)
    (h1 : p 1 = 1) (hψ1 : p (rankOne ℂ ψ ψ) = 1) (P : E →L[ℂ] E) (hP : IsStarProjection P)
    (h0 : P ψ ≠ 0) :
    ∃ φ : E, ‖φ‖ = 1 ∧ ‖inner ℂ ψ φ‖ = ‖P ψ‖ ∧ p P = p (rankOne ℂ φ φ) := by
  have hsa : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y) := fun x y =>
    (isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) x y
  have hidem : ∀ x, P (P x) = P x := fun x => by
    have := congrArg (fun T : E →L[ℂ] E => T x) hP.isIdempotentElem.eq
    simpa [mul_def] using this
  have e : inner ℂ ψ (P ψ) = inner ℂ (P ψ) (P ψ) := by
    conv_lhs => rw [← hidem ψ]
    exact (hsa ψ (P ψ)).symm
  have e' : inner ℂ (P ψ) ψ = inner ℂ (P ψ) (P ψ) := (hsa ψ ψ).trans e
  have hn : 0 < ‖P ψ‖ := norm_pos_iff.mpr h0
  set φ : E := ((‖P ψ‖ : ℂ)⁻¹) • P ψ with hφdef
  have hφ : ‖φ‖ = 1 := by
    rw [hφdef, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
      inv_mul_cancel₀ hn.ne']
  have hPφ : P φ = φ := by rw [hφdef, map_smul, hidem]
  have hφψ : inner ℂ φ ψ = (‖P ψ‖ : ℂ) := by
    rw [hφdef, inner_smul_left, e', inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [map_inv₀, Complex.conj_ofReal]
    have : (‖P ψ‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    norm_cast
  have hψφ : inner ℂ ψ φ = (‖P ψ‖ : ℂ) := by
    rw [← inner_conj_symm, hφψ, Complex.conj_ofReal]
  obtain ⟨hl, hr⟩ := rankOne_absorb hP hφ hPφ
  have hPφ1 := isStarProjection_rankOne_self (𝕜 := ℂ) hφ
  have hQ := hPφ1.sub_of_mul_eq_left hP hr
  have hQψ : (P - rankOne ℂ φ φ) ψ = 0 := by
    rw [sub_apply, rankOne_apply, hφψ, hφdef, smul_smul]
    rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul, sub_self]
  have hz := (prepared_record_laws p ψ hψ hnn hadd h1 hψ1).2.1 _ hQ hQψ
  have horth : rankOne ℂ φ φ * (P - rankOne ℂ φ φ) = 0 := by
    rw [mul_sub, hr, hPφ1.isIdempotentElem.eq, sub_self]
  have := hadd _ _ hPφ1 hQ horth
  rw [add_sub_cancel, hz, add_zero] at this
  refine ⟨φ, hφ, ?_, this⟩
  rw [hψφ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]

/-- Naturality under the prepared stabilizer: two rank-one records of equal prepared overlap have
equal weight. -/
theorem overlap_determines (p : (E →L[ℂ] E) → ℝ) (ψ : E) (hψ : ‖ψ‖ = 1)
    (hinv : ∀ U : E ≃ₗᵢ[ℂ] E, U ψ = ψ → ∀ P, p (conjU U P) = p P)
    (φ₁ φ₂ : E) (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) (heq : ‖inner ℂ ψ φ₁‖ = ‖inner ℂ ψ φ₂‖) :
    p (rankOne ℂ φ₁ φ₁) = p (rankOne ℂ φ₂ φ₂) := by
  obtain ⟨U, hU, hc⟩ := stabilizer_transitive ψ φ₁ φ₂ hψ h₁ h₂ heq
  rw [← hc, hinv U hU]


/-- An additive, nonnegative function on `[0, 1]` with `f(1) = 1` is the identity. -/
theorem additive_nonneg_linear (f : ℝ → ℝ) (hnn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f t)
    (hadd : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → f (a + b) = f a + f b) (h1 : f 1 = 1) :
    ∀ t, 0 ≤ t → t ≤ 1 → f t = t := by
  have h0 : f 0 = 0 := by have := hadd 0 0 le_rfl le_rfl (by norm_num); simp at this; linarith
  have mono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → f s ≤ f t := by
    intro s t hs hst ht
    have := hadd s (t - s) hs (by linarith) (by linarith)
    rw [add_sub_cancel] at this
    linarith [hnn (t - s) (by linarith) (by linarith)]
  have hk : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ n → f (k / n) = k * f (1 / n) := by
    intro n hn k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hkn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hkn' : ((k : ℝ) + 1) / n ≤ 1 := by
        rw [div_le_one hnpos]; exact_mod_cast hkn
      have := hadd (k / n) (1 / n) (by positivity) (by positivity)
        (by rw [← add_div]; exact hkn')
      rw [← add_div] at this
      push_cast
      rw [this, ih (by omega)]; ring
  have hunit : ∀ n : ℕ, 1 ≤ n → f (1 / n) = 1 / n := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have := hk n hn n le_rfl
    rw [div_self hnpos.ne', h1] at this
    field_simp; linarith
  have lower : ∀ t, 0 ≤ t → t ≤ 1 → ∀ n : ℕ, 1 ≤ n → t - 1 / n ≤ f t := by
    intro t ht0 ht1 n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    set k := ⌊(n : ℝ) * t⌋₊
    have hk1 : (k : ℝ) ≤ n * t := Nat.floor_le (by positivity)
    have hk2 : (n : ℝ) * t < k + 1 := Nat.lt_floor_add_one _
    have hkn : k ≤ n := by
      have : (k : ℝ) ≤ n := le_trans hk1 (by nlinarith)
      exact_mod_cast this
    have hkt : (k : ℝ) / n ≤ t := by rw [div_le_iff₀ hnpos]; linarith
    have := mono (k / n) t (by positivity) hkt ht1
    rw [hk n hn k hkn, hunit n hn] at this
    have : t - 1 / n ≤ k * (1 / n) := by
      rw [sub_le_iff_le_add, mul_one_div, ← add_div, le_div_iff₀ hnpos]; linarith
    linarith
  intro t ht0 ht1
  have upper : ∀ n : ℕ, 1 ≤ n → f t ≤ t + 1 / n := by
    intro n hn
    have := hadd t (1 - t) ht0 (by linarith) (by linarith)
    rw [add_sub_cancel, h1] at this
    have := lower (1 - t) (by linarith) (by linarith) n hn
    linarith
  by_contra hne
  have hpos : 0 < |f t - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have h1n : 1 ≤ n + 1 := by omega
  have l := lower t ht0 ht1 (n + 1) h1n
  have u := upper (n + 1) h1n
  push_cast at l u
  have : |f t - t| ≤ 1 / ((n : ℝ) + 1) := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- **Born rule from isotropy** (Thm. 5.5 by the QEG route): on a resolved sector of dimension at
least three, a positive normalized scalarization of the prepared record quotient that is natural
under the stabilizer of the prepared ray (no record is marked beyond the preparation) is the Born
weight `p(P) = ⟨ψ, Pψ⟩`. Gleason's theorem is not used. -/
theorem born_from_isotropy (p : (E →L[ℂ] E) → ℝ) (ψ : E) (hψ : ‖ψ‖ = 1)
    (hdim : 3 ≤ finrank ℂ E)
    (hnn : ∀ P, IsStarProjection P → 0 ≤ p P)
    (hadd : ∀ P Q, IsStarProjection P → IsStarProjection Q → P * Q = 0 → p (P + Q) = p P + p Q)
    (h1 : p 1 = 1) (hψ1 : p (rankOne ℂ ψ ψ) = 1)
    (hinv : ∀ U : E ≃ₗᵢ[ℂ] E, U ψ = ψ → ∀ P, p (conjU U P) = p P) :
    ∀ P, IsStarProjection P → p P = (inner ℂ ψ (P ψ)).re := by
  obtain ⟨η, ζ, hη, hζ, o₁, o₂, o₃⟩ := exists_orthonormal_triple ψ hψ hdim
  let φt : ℝ → E := fun t => ((Real.sqrt t : ℂ)) • ψ + ((Real.sqrt (1 - t) : ℂ)) • η
  let f : ℝ → ℝ := fun t => p (rankOne ℂ (φt t) (φt t))
  -- the weight of a rank-one record depends only on its prepared overlap
  have value : ∀ φ : E, ‖φ‖ = 1 → p (rankOne ℂ φ φ) = f (‖inner ℂ ψ φ‖ ^ 2) := by
    intro φ hφ
    have hle : ‖inner ℂ ψ φ‖ ≤ 1 := by
      have := norm_inner_le_norm (𝕜 := ℂ) ψ φ; rw [hψ, hφ, one_mul] at this; exact this
    have ht0 : 0 ≤ ‖inner ℂ ψ φ‖ ^ 2 := by positivity
    have ht1 : ‖inner ℂ ψ φ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (inner ℂ ψ φ)]
    obtain ⟨hn, hin⟩ := unit_with_overlap ψ η hψ hη o₁ _ ht0 ht1
    apply overlap_determines p ψ hψ hinv φ _ hφ hn
    rw [hin, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have laws := prepared_record_laws p ψ hψ hnn hadd h1 hψ1
  have f0 : f 0 = 0 := by
    have hη0 : ‖inner ℂ ψ η‖ ^ 2 = 0 := by rw [o₁]; simp
    have hp : p (rankOne ℂ η η) = 0 := laws.2.1 _ (isStarProjection_rankOne_self hη)
      (by rw [rankOne_apply, ← inner_conj_symm, o₁, map_zero, zero_smul])
    calc f 0 = f (‖inner ℂ ψ η‖ ^ 2) := by rw [hη0]
      _ = p (rankOne ℂ η η) := (value η hη).symm
      _ = 0 := hp
  have f1 : f 1 = 1 := by
    have hψψ : inner ℂ ψ ψ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]; simp
    have : ‖inner ℂ ψ ψ‖ ^ 2 = 1 := by rw [hψψ]; simp
    calc f 1 = f (‖inner ℂ ψ ψ‖ ^ 2) := by rw [this]
      _ = p (rankOne ℂ ψ ψ) := (value ψ hψ).symm
      _ = 1 := hψ1
  have fnn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f t := by
    intro t ht0 ht1
    exact hnn _ (isStarProjection_rankOne_self (unit_with_overlap ψ η hψ hη o₁ t ht0 ht1).1)
  have fadd : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → f (a + b) = f a + f b := by
    intro a b ha hb hab
    rcases (show a ≤ 1 by linarith).lt_or_eq with ha1 | ha1
    · set e₁ : E := ((Real.sqrt a : ℂ)) • ψ + ((Real.sqrt (1 - a) : ℂ)) • η with he₁
      set e₂ : E := ((Real.sqrt b : ℂ)) • ψ +
        ((-(Real.sqrt a * Real.sqrt b / Real.sqrt (1 - a)) : ℝ) : ℂ) • η +
        ((Real.sqrt ((1 - a - b) / (1 - a)) : ℝ) : ℂ) • ζ with he₂
      obtain ⟨hn₁, hin₁⟩ := unit_with_overlap ψ η hψ hη o₁ a ha ha1.le
      rw [← he₁] at hn₁ hin₁
      obtain ⟨hn₂, ho₁₂, hin₂⟩ :=
        pair_with_overlaps ψ η ζ hψ hη hζ o₁ o₂ o₃ a b ha hb hab ha1 e₁ e₂ he₁ he₂
      have hP₁ := isStarProjection_rankOne_self (𝕜 := ℂ) hn₁
      have hP₂ := isStarProjection_rankOne_self (𝕜 := ℂ) hn₂
      have horth : rankOne ℂ e₁ e₁ * rankOne ℂ e₂ e₂ = 0 := by
        rw [mul_def, rankOne_comp_rankOne, ho₁₂, zero_smul]
      have hQ := hP₁.add hP₂ horth
      have hsum := hadd _ _ hP₁ hP₂ horth
      have va : f a = p (rankOne ℂ e₁ e₁) := by
        rw [value e₁ hn₁, hin₁, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha]
      have vb : f b = p (rankOne ℂ e₂ e₂) := by
        rw [value e₂ hn₂, hin₂, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hb]
      -- `‖Qψ‖² = a + b`
      have hQψ : (rankOne ℂ e₁ e₁ + rankOne ℂ e₂ e₂) ψ =
          ((Real.sqrt a : ℂ)) • e₁ + ((Real.sqrt b : ℂ)) • e₂ := by
        rw [add_apply, rankOne_apply, rankOne_apply, ← inner_conj_symm e₁ ψ, hin₁,
          ← inner_conj_symm e₂ ψ, hin₂, Complex.conj_ofReal, Complex.conj_ofReal]
      have hnorm : ‖(rankOne ℂ e₁ e₁ + rankOne ℂ e₂ e₂) ψ‖ ^ 2 = a + b := by
        have h11 : inner ℂ e₁ e₁ = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hn₁]; simp
        have h22 : inner ℂ e₂ e₂ = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hn₂]; simp
        have h21 : inner ℂ e₂ e₁ = 0 := by rw [← inner_conj_symm, ho₁₂, map_zero]
        have key : inner ℂ ((Real.sqrt a : ℂ) • e₁ + (Real.sqrt b : ℂ) • e₂)
            ((Real.sqrt a : ℂ) • e₁ + (Real.sqrt b : ℂ) • e₂) = ((a + b : ℝ) : ℂ) := by
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h11, h22,
            ho₁₂, h21, Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
          norm_cast
          rw [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
        rw [hQψ]
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at key
        have k2 : (((‖(Real.sqrt a : ℂ) • e₁ + (Real.sqrt b : ℂ) • e₂‖ ^ 2 : ℝ)) : ℂ) =
            ((a + b : ℝ) : ℂ) := by rw [Complex.ofReal_pow]; exact key
        exact_mod_cast k2
      by_cases hz : (rankOne ℂ e₁ e₁ + rankOne ℂ e₂ e₂) ψ = 0
      · rw [hz, norm_zero] at hnorm
        have hab0 : a + b = 0 := by linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
        have hp0 := laws.2.1 _ hQ hz
        rw [hab0, f0, va, vb, ← hsum, hp0]
      · obtain ⟨φ, hφ, hov, hsplit⟩ := projector_split p ψ hψ hnn hadd h1 hψ1 _ hQ hz
        rw [va, vb, ← hsum, hsplit, value φ hφ, hov, hnorm]
    · subst ha1
      have hb0 : b = 0 := by linarith
      subst hb0
      rw [add_zero, f0, add_zero]
  have hlin := additive_nonneg_linear f fnn fadd f1
  have hrank : ∀ φ : E, ‖φ‖ = 1 → p (rankOne ℂ φ φ) = ‖inner ℂ φ ψ‖ ^ 2 := by
    intro φ hφ
    have hle : ‖inner ℂ ψ φ‖ ≤ 1 := by
      have := norm_inner_le_norm (𝕜 := ℂ) ψ φ; rw [hψ, hφ, one_mul] at this; exact this
    rw [value φ hφ, hlin _ (by positivity) (by nlinarith [norm_nonneg (inner ℂ ψ φ)]),
      norm_inner_symm]
  intro P hP
  obtain ⟨h, h'⟩ := born_extension p ψ hψ hnn hadd h1 hψ1 hrank P hP
  rw [h, h']

/-! ## Cor. 5.6: density operators of prepared mixtures -/

theorem trace_mul_rankOne (P : E →L[ℂ] E) (ψ : E) :
    LinearMap.trace ℂ E ((P * rankOne ℂ ψ ψ : E →L[ℂ] E) : E →ₗ[ℂ] E) = inner ℂ ψ (P ψ) := by
  rw [mul_def, comp_rankOne, toLinearMap_rankOne, LinearMap.trace_smulRight]
  rfl

/-- Cor. 5.6 for prepared mixtures: `p = Σ wᵢ p_{ψᵢ}` is `Tr(P ρ)` with `ρ = Σ wᵢ P_{ψᵢ}`,
`Tr ρ = Σ wᵢ = 1`, and `ρ` is the unique operator with these rank-one values. -/
theorem prepared_mixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (ψ : ι → E)
    (hψ : ∀ i, ‖ψ i‖ = 1) (hw : ∑ i, w i = 1) (P : E →L[ℂ] E) :
    let ρ : E →L[ℂ] E := ∑ i, (w i : ℂ) • rankOne ℂ (ψ i) (ψ i)
    LinearMap.trace ℂ E ((P * ρ : E →L[ℂ] E) : E →ₗ[ℂ] E) =
        ∑ i, (w i : ℂ) * inner ℂ (ψ i) (P (ψ i)) ∧
      LinearMap.trace ℂ E ((ρ : E →L[ℂ] E) : E →ₗ[ℂ] E) = 1 ∧
      ∀ σ : E →L[ℂ] E, (∀ φ : E, inner ℂ (σ φ) φ = inner ℂ (ρ φ) φ) → σ = ρ := by
  intro ρ
  refine ⟨?_, ?_, fun σ h => ?_⟩
  · simp only [ρ, Finset.mul_sum, mul_smul_comm, toLinearMap_sum, toLinearMap_smul, map_sum,
      map_smul,
      trace_mul_rankOne, smul_eq_mul]
  · have := trace_mul_rankOne (1 : E →L[ℂ] E)
    simp only [ρ, toLinearMap_sum, toLinearMap_smul, map_sum, map_smul, smul_eq_mul]
    have h1 : ∀ i,
        LinearMap.trace ℂ E ((rankOne ℂ (ψ i) (ψ i) : E →L[ℂ] E) : E →ₗ[ℂ] E) = 1 := by
      intro i
      have := trace_mul_rankOne (1 : E →L[ℂ] E) (ψ i)
      rw [one_mul] at this
      rw [this, one_apply_eq_self, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ i]; simp
    simp only [h1, mul_one]
    exact_mod_cast hw
  · have := (ext_inner_map (σ : E →ₗ[ℂ] E) (ρ : E →ₗ[ℂ] E)).mp h
    exact ContinuousLinearMap.coe_injective this

end QEG.PaperIII
