module

public import Mathlib

/-!
# Paper V, Section 12: low-strain regime, protected fast quanta and the cogenesis

* Props. 12.1–12.2 (low-strain threshold and acceleration): `aLow`, `lowStrain_certificates`,
  `lowStrain_acceleration`, `lowStrain_value`.
* Thm. 12.3 (coherent-factor bound and deep low-strain shear target): `coherent_bound`,
  `deep_shear_mass`, `deep_shear_density`.
* Thm. 12.4 (protected fast quanta), items (ii)–(iii): `wt_add_le`, `wt_sum_le`, `sqrt_sum_le`,
  `sector_threshold`, `level_counts`, `parity_selection`.
* Lemma 12.6 (light characters): `light_charge_equal`.
* Prop. 12.7 (primitive Green readout): `character_sums`, `light_readout`.
* Prop. 12.8 (dark-to-baryon density ratio): `dark_baryon_ratio`.
* Prop. 12.9 (pair structure): `pair_structure`.
* Prop. 12.10 (connectivity rate): `connectivity_rate`.
* Cor. 12.12 (transfer strength): `transfer_strength`.
* Prop. 12.13 (cell quantum and defect scale): `cell_quantum_coupling`, `edge_energy_bound`,
  `defect_scale`.
* Lemma 12.14 (oriented-area port), items (i)–(ii): `diagLap_walsh`, `face_area`.
* Thm. 12.15 (geometric partition): `partition_ratio`, `lepton_partition`, `lepton_ratio`.
* Prop. 12.16 (single-record anomalous channel): `axial_reading`, `trace_line_cost`,
  `channel_threshold`.
* Prop. 12.17 (thermal partition): `neutrality`, `visible_ratio_zero`, `partition_at_closing`,
  `partition_limit`.
-/

@[expose] public section

open Real Filter Topology

namespace QEG.PaperV

/-! ## Props. 12.1–12.2: the low-strain threshold and acceleration -/

/-- The low-strain threshold `a_low = 1/(8π c L_cell)`. -/
noncomputable def aLow (c L : ℝ) : ℝ := 1 / (8 * π * c * L)

/-- **Two certificates (Prop. 12.1).** With `16π G c = 1`, `a_low = 2G/L_cell`; with
`ρ_vac = 1/(2π c L²)`, `a_low² = ½ G ρ_vac`. -/
theorem lowStrain_certificates (c L G ρ : ℝ) (hc : c ≠ 0) (hL : L ≠ 0)
    (hG : 16 * π * G * c = 1) (hρ : ρ = 1 / (2 * π * c * L ^ 2)) :
    aLow c L = 2 * G / L ∧ aLow c L ^ 2 = 1 / 2 * G * ρ := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hGv : G = 1 / (16 * π * c) := by field_simp; linarith
  subst hρ; subst hGv
  constructor <;> simp only [aLow] <;> field_simp <;> try ring

/-- **Low-strain acceleration (Prop. 12.2).** `a_low² = ρ_vac/(32π c) = c³Λ/(256π² G)` with
`Λ = 8πGρ_vac/c⁴`. -/
theorem lowStrain_acceleration (c L G : ℝ) (hc : c ≠ 0) (hL : L ≠ 0) (hG : G ≠ 0) :
    let ρ := 1 / (2 * π * c * L ^ 2)
    let Λ := 8 * π * G * ρ / c ^ 4
    aLow c L ^ 2 = ρ / (32 * π * c) ∧ ρ / (32 * π * c) = c ^ 3 * Λ / (256 * π ^ 2 * G) := by
  intro ρ Λ
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [ρ, Λ, aLow]
  constructor <;> field_simp <;> try ring

/-- **The value in the chart `L_ref = 1 m`**: `1/(8π c) = 1.3272… × 10⁻¹⁰`. -/
theorem lowStrain_value :
    1.3272e-10 < aLow 299792458 1 ∧ aLow 299792458 1 < 1.3273e-10 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold aLow
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Thm. 12.3: coherent-factor bound and the deep low-strain shear target -/

/-- (i) **Without shear mass the coherent factor keeps the `r⁻²` law.** -/
theorem coherent_bound (G M r μ g : ℝ) (hGM : 0 ≤ G * M) (hr : 0 < r) (hμ1 : 5 / 6 ≤ μ)
    (hμ2 : μ ≤ 1) (hflux : r ^ 2 * μ * g = G * M) :
    G * M / r ^ 2 ≤ g ∧ g ≤ 6 / 5 * (G * M / r ^ 2) := by
  have hμ0 : 0 < μ := by linarith
  have hg : g = G * M / r ^ 2 / μ := by field_simp; linarith
  have hq : 0 ≤ G * M / r ^ 2 := by positivity
  rw [hg]
  constructor
  · rw [le_div_iff₀ hμ0]; nlinarith
  · rw [div_le_iff₀ hμ0]; nlinarith

/-- (ii) **The shear mass of the deep low-strain profile.** -/
theorem deep_shear_mass (G M a r μ Msh : ℝ) (hG : 0 < G) (hM : 0 ≤ M) (ha : 0 ≤ a) (hr : 0 < r)
    (hμ : 0 < μ) :
    r ^ 2 * μ * (Real.sqrt (G * M * a) / r) = G * (M + Msh) ↔
      Msh = μ * r * Real.sqrt (M * a / G) - M := by
  have hs : Real.sqrt (G * M * a) = G * Real.sqrt (M * a / G) := by
    rw [show G * M * a = G ^ 2 * (M * a / G) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hG.le]
  rw [hs]
  constructor
  · intro h
    have : G * (μ * r * Real.sqrt (M * a / G)) = G * (M + Msh) := by
      rw [← h]; field_simp
    have := mul_left_cancel₀ hG.ne' this
    linarith
  · intro h; rw [h]; field_simp; ring

/-- (ii) **Its density**: `ρ_sh = (1/(4π r²)) √(M a/G) (μ + r μ')`. -/
theorem deep_shear_density (G M a : ℝ) (μ : ℝ → ℝ) (r μ' : ℝ) (hμ : HasDerivAt μ μ' r) (hr : r ≠ 0) :
    HasDerivAt (fun s => μ s * s * Real.sqrt (M * a / G) - M)
      (4 * π * r ^ 2 * (1 / (4 * π * r ^ 2) * Real.sqrt (M * a / G) * (μ r + r * μ'))) r := by
  have h := ((hμ.mul (hasDerivAt_id r)).mul_const (Real.sqrt (M * a / G))).sub_const M
  have hpi : π ≠ 0 := Real.pi_ne_zero
  convert h using 1
  · funext s; simp [mul_comm]
  · simp only [id]; field_simp; ring

/-! ## Thm. 12.4: protected fast quanta of the cube block -/

/-- The Hamming weight of a Walsh character of the cube. -/
def wt (s : Fin 3 → ZMod 2) : ℕ := (Finset.univ.filter fun j => s j ≠ 0).card

theorem wt_add_le (a b : Fin 3 → ZMod 2) : wt (a + b) ≤ wt a + wt b := by
  unfold wt
  calc (Finset.univ.filter fun j => (a + b) j ≠ 0).card
      ≤ ((Finset.univ.filter fun j => a j ≠ 0) ∪ (Finset.univ.filter fun j => b j ≠ 0)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Pi.add_apply] at hj ⊢
        by_contra hc
        push_neg at hc
        exact hj (by rw [hc.1, hc.2, add_zero])
    _ ≤ _ := Finset.card_union_le _ _

/-- The carrier parity of a Fock state is the sum of the characters of its quanta. -/
theorem wt_sum_le (l : List (Fin 3 → ZMod 2)) : wt l.sum ≤ (l.map wt).sum := by
  induction l with
  | nil => simp [wt]
  | cons a l ih => simp only [List.sum_cons, List.map_cons]; exact (wt_add_le _ _).trans (by omega)

theorem sqrt_sum_le (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) :
    Real.sqrt l.sum ≤ (l.map Real.sqrt).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    have ha : 0 ≤ a := hl a (by simp)
    have hrest : ∀ x ∈ l, 0 ≤ x := fun x hx => hl x (by simp [hx])
    have hs : 0 ≤ l.sum := List.sum_nonneg hrest
    have hsub : Real.sqrt (a + l.sum) ≤ Real.sqrt a + Real.sqrt l.sum := by
      have hpos : 0 ≤ Real.sqrt a + Real.sqrt l.sum := by positivity
      rw [← Real.sqrt_sq hpos]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hs, Real.sqrt_nonneg a, Real.sqrt_nonneg l.sum,
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg l.sum)]
    linarith [ih hrest]

/-- **Thresholds of the parity sectors (ii).** A Fock state of the carrier factor whose quanta
have characters `σ₁, …, σₙ` lies in the sector `s = ∑ σₖ` and has energy
`∑ √|σₖ| E_* ≥ √|s| E_*`. -/
theorem sector_threshold (l : List (Fin 3 → ZMod 2)) :
    Real.sqrt (wt l.sum) ≤ (l.map fun σ => Real.sqrt (wt σ)).sum := by
  have h1 : Real.sqrt (wt l.sum) ≤ Real.sqrt ((l.map wt).sum : ℕ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast wt_sum_le l)
  have e : (((l.map wt).sum : ℕ) : ℝ) = (l.map fun σ => (wt σ : ℝ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  have h2 := sqrt_sum_le (l.map fun σ => (wt σ : ℝ)) (by simp)
  rw [List.map_map] at h2
  calc Real.sqrt (wt l.sum) ≤ Real.sqrt ((l.map wt).sum : ℕ) := h1
    _ = Real.sqrt (l.map fun σ => (wt σ : ℝ)).sum := by rw [e]
    _ ≤ _ := h2

/-- **Level content.** Three characters of weight one, three of weight two, one of weight
three. -/
theorem level_counts :
    (Finset.univ.filter fun s : Fin 3 → ZMod 2 => wt s = 1).card = 3 ∧
    (Finset.univ.filter fun s : Fin 3 → ZMod 2 => wt s = 2).card = 3 ∧
    (Finset.univ.filter fun s : Fin 3 → ZMod 2 => wt s = 3).card = 1 := by
  decide

/-- **Parity selection (iii).** An observable commuting with a self-adjoint parity has
vanishing matrix elements between its even and odd sectors. -/
theorem parity_selection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P O : E →ₗ[ℂ] E) (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) (hc : O ∘ₗ P = P ∘ₗ O)
    {ψ φ : E} (hψ : P ψ = ψ) (hφ : P φ = -φ) : inner ℂ φ (O ψ) = 0 := by
  have h : inner ℂ φ (O ψ) = -inner ℂ φ (O ψ) := by
    calc inner ℂ φ (O ψ) = inner ℂ φ (O (P ψ)) := by rw [hψ]
      _ = inner ℂ φ (P (O ψ)) := by rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply]
      _ = inner ℂ (P φ) (O ψ) := (hP _ _).symm
      _ = -inner ℂ φ (O ψ) := by rw [hφ, inner_neg_left]
  have : (2 : ℂ) * inner ℂ φ (O ψ) = 0 := by linear_combination h
  simpa using this

/-- The Hamming weight of a Walsh character of the cube. -/
def wt' (s : Fin 3 → ZMod 2) : ℕ := (Finset.univ.filter fun j => s j ≠ 0).card

/-! ## Lemma 12.6: light characters of the retained dark charge -/

/-- The cube rotations permute the coordinate axes; they act on characters by relabelling. -/
def permChar (τ : Equiv.Perm (Fin 3)) (s : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := s ∘ τ.symm

/-- **The light characters carry one common charge.** A retained charge per baryon invariant under
the permutations of the axes takes the same value on the three light characters. -/
theorem light_charge_equal (r : (Fin 3 → ZMod 2) → ℝ)
    (hinv : ∀ τ s, r (permChar τ s) = r s) (i j : Fin 3) :
    r (Pi.single i 1) = r (Pi.single j 1) := by
  have : permChar (Equiv.swap i j) (Pi.single i 1) = Pi.single j 1 := by
    funext k
    simp only [permChar, Function.comp, Equiv.symm_swap]
    by_cases hk : k = j
    · subst hk; simp [Equiv.swap_apply_right]
    · by_cases hki : k = i
      · subst hki; simp [Equiv.swap_apply_left, Pi.single_apply, hk, Ne.symm hk]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hk, Pi.single_apply, hki, hk]
  rw [← this, hinv]

/-! ## Prop. 12.7: the character group and the primitive readout -/

/-- The heavier characters are sums of light ones, and the weight-two characters sum to zero. -/
theorem character_sums :
    (![1, 1, 0] : Fin 3 → ZMod 2) = ![1, 0, 0] + ![0, 1, 0] ∧
    (![1, 1, 1] : Fin 3 → ZMod 2) = ![1, 0, 0] + ![0, 1, 0] + ![0, 0, 1] ∧
    (![1, 1, 0] : Fin 3 → ZMod 2) + ![1, 0, 1] + ![0, 1, 1] = 0 := by
  decide

/-- **The primitive readout of the three light characters**, `3 N_Δ = 3/(4π)`. -/
theorem light_readout : 3 * (1 / (4 * π)) = 3 / (4 * π) := by ring

/-! ## Prop. 12.8: dark-to-baryon density ratio -/

/-- **Dark-matter energy per baryon.** With `E_* = 2π ρ_vac L³`,
`3 N_Δ E_* = (3/2) ρ_vac L³`; with `E_* = 2π² S (1 - 7α²) m_{N,0} c²`,
`3 N_Δ E_*/(m̄_b c²) = (3π/2) S (1 - 7α²) m_{N,0}/m̄_b`. -/
theorem dark_baryon_ratio (ρ L S α mN0c2 mbc2 : ℝ) (hmb : mbc2 ≠ 0) :
    3 * (1 / (4 * π)) * (2 * π * ρ * L ^ 3) = 3 / 2 * ρ * L ^ 3 ∧
    3 * (1 / (4 * π)) * (2 * π ^ 2 * S * (1 - 7 * α ^ 2) * mN0c2) / mbc2 =
      3 * π / 2 * S * (1 - 7 * α ^ 2) * (mN0c2 / mbc2) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  constructor <;> field_simp <;> ring

/-! ## Prop. 12.9: pair structure of cavity transitions -/

/-- **Pair structure.** If the fermion number changes by `ΔB + ΔL` modulo two, a local observable
(even under `(-1)^F`) conserving `L` and `Q = B + q` changes `B` and `q` by even integers. -/
theorem pair_structure (ΔB Δq ΔL ΔF : ℤ) (hF : ΔF % 2 = (ΔB + ΔL) % 2) (heven : ΔF % 2 = 0)
    (hL : ΔL = 0) (hQ : ΔB + Δq = 0) : ΔB % 2 = 0 ∧ Δq % 2 = 0 ∧ ΔB = -Δq := by
  subst hL; omega

/-! ## Prop. 12.10: connectivity rate of the expanding complex -/

/-- **Connectivity rate.** If the number of cells is `k a(t)³`, it changes at the rate `3H` per
cell, `H = da/a`. -/
theorem connectivity_rate (k : ℝ) (a : ℝ → ℝ) (t da : ℝ) (ha : HasDerivAt a da t) (hk : k ≠ 0)
    (ha0 : a t ≠ 0) :
    HasDerivAt (fun s => k * a s ^ 3) (3 * (da / a t) * (k * a t ^ 3)) t := by
  have h := (ha.pow 3).const_mul k
  convert h using 1
  field_simp
  push_cast
  ring

/-! ## Cor. 12.12: strength of the transfer vertex -/

/-- **Primitive transfer strength** `8π α³ N_Δ² = α³/(2π)`. -/
theorem transfer_strength (α : ℝ) : 8 * π * α ^ 3 * (1 / (4 * π)) ^ 2 = α ^ 3 / (2 * π) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-! ## Prop. 12.13: gravitational coupling of a cell quantum and cost of a carrier defect -/

/-- (i) **The gravitational coupling is the strength of one cell quantum.** With
`L_cell²/ħ = c⁴ = ζ`, `G = c³/(16πζ)`, `E_* = ħ c/ℓ` and `ħ = ℓ²`:
`2/ζ = 2ħ/L_cell² = 32π G E_*²/(ħ c⁵)`. -/
theorem cell_quantum_coupling (c ℓ : ℝ) (hc : c ≠ 0) (hℓ : ℓ ≠ 0) :
    let ζ := c ^ 4
    let ħ := ℓ ^ 2
    let L := c ^ 2 * ℓ
    let G := c ^ 3 / (16 * π * ζ)
    let E := ħ * c / ℓ
    2 / ζ = 2 * ħ / L ^ 2 ∧ 2 / ζ = 32 * π * G * E ^ 2 / (ħ * c ^ 5) ∧ ħ * c / E = ℓ := by
  intro ζ ħ L G E
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [ζ, ħ, L, G, E]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- (ii) **Edge-energy bound.** Along a path of `ℓ` edges from `X₀ = 0` to `X_ℓ`, the edge
energy is at least `‖X_ℓ‖²/ℓ`. -/
theorem edge_energy_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → E) (hX : X 0 = 0) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ‖X ℓ‖ ^ 2 / ℓ ≤ ∑ k ∈ Finset.range ℓ, ‖X (k + 1) - X k‖ ^ 2 := by
  have htri : ‖X ℓ‖ ≤ ∑ k ∈ Finset.range ℓ, ‖X (k + 1) - X k‖ := by
    have : X ℓ = ∑ k ∈ Finset.range ℓ, (X (k + 1) - X k) := by
      rw [Finset.sum_range_sub, hX, sub_zero]
    rw [this]; exact norm_sum_le _ _
  have hcs : (∑ k ∈ Finset.range ℓ, ‖X (k + 1) - X k‖) ^ 2 ≤
      ℓ * ∑ k ∈ Finset.range ℓ, ‖X (k + 1) - X k‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range ℓ) (f := fun k => ‖X (k + 1) - X k‖)
    simpa using this
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [div_le_iff₀ hℓ']
  calc ‖X ℓ‖ ^ 2 ≤ (∑ k ∈ Finset.range ℓ, ‖X (k + 1) - X k‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ _ := by linarith

/-- (iii) **The defect scale.** `E_*/κ_g² = ζ E_*/2 = M_S c²/(16π)` with `2 G M_S/c² = ℓ_ap`. -/
theorem defect_scale (c ℓ : ℝ) (hc : c ≠ 0) (hℓ : ℓ ≠ 0) :
    let ζ := c ^ 4
    let ħ := ℓ ^ 2
    let G := c ^ 3 / (16 * π * ζ)
    let E := ħ * c / ℓ
    let MS := ℓ * c ^ 2 / (2 * G)
    E / (2 / ζ) = ζ * E / 2 ∧ ζ * E / 2 = 1 / (16 * π) * (MS * c ^ 2) := by
  intro ζ ħ G E MS
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [ζ, ħ, G, E, MS]
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-! ## Lemma 12.14: the oriented-area port of the cube block -/

/-- The Walsh character `χ_s(c) = (-1)^{s·c}` of the cube. -/
def walsh (s c : Fin 3 → ZMod 2) : ℤ := (-1) ^ (∑ j, s j * c j).val

/-- The face-diagonal Laplacian: every cell lies on one diagonal of each coordinate pair `k < l`,
`(D*D z)_c = ∑_{k<l} (z_c - z_{c + e_k + e_l})`. -/
def diagLap (z : (Fin 3 → ZMod 2) → ℤ) (c : Fin 3 → ZMod 2) : ℤ :=
  (z c - z (c + ![1, 1, 0])) + (z c - z (c + ![1, 0, 1])) + (z c - z (c + ![0, 1, 1]))

/-- The weight of a character. -/
def wtc (s : Fin 3 → ZMod 2) : ℕ := (Finset.univ.filter fun j => s j ≠ 0).card

/-- **(i) The face-diagonal Laplacian is four times the projector on the six active
characters.** Each character is an eigenvector, with eigenvalue `4` exactly when its weight is one
or two, and `0` for `000` and `111`. -/
theorem diagLap_walsh (s c : Fin 3 → ZMod 2) :
    diagLap (walsh s) c = (if wtc s = 1 ∨ wtc s = 2 then 4 else 0) * walsh s c := by
  revert s c
  decide

/-- **(ii) Oriented area of a face** from its two diagonals: the shoelace area of the quadrilateral
`p₀ p₁ p₂ p₃` equals `½ Im(conj(p₂ - p₀)(p₃ - p₁))`. -/
theorem face_area (p0 p1 p2 p3 : ℂ) :
    (((starRingEnd ℂ) p0 * p1).im + ((starRingEnd ℂ) p1 * p2).im + ((starRingEnd ℂ) p2 * p3).im +
      ((starRingEnd ℂ) p3 * p0).im) / 2 =
    ((starRingEnd ℂ) (p2 - p0) * (p3 - p1)).im / 2 := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    map_sub]
  ring

/-! ## Thm. 12.15: geometric partition of the conserved charge -/

/-- **(i) Partition.** In the equilibrium `μ_Q + μ_L = 0` of the anomalous processes,
`-L/Q = (K_LL - K_QL)/(K_QQ - K_QL)`. -/
theorem partition_ratio (KQQ KQL KLL μ : ℝ) (hQ : KQQ - KQL ≠ 0) (hμ : μ ≠ 0) :
    let Q := KQQ * μ + KQL * (-μ)
    let L := KQL * μ + KLL * (-μ)
    (-L) / Q = (KLL - KQL) / (KQQ - KQL) := by
  intro Q L
  simp only [Q, L]
  rw [show KQQ * μ + KQL * -μ = (KQQ - KQL) * μ by ring,
    show -(KQL * μ + KLL * -μ) = (KLL - KQL) * μ by ring, mul_div_mul_right _ _ hμ]

/-- **(iii) The lepton partition `x = 2/5`**, for every carrier modulus `κ ≠ 0` and every common
trace response `τ`. -/
theorem lepton_partition (κ τ : ℝ) (hκ : κ ≠ 0) :
    let KQQ := 5 * κ + τ
    let KQL := τ
    let KLL := 2 * κ + τ
    (KLL - KQL) / (KQQ - KQL) = 2 / 5 := by
  intro KQQ KQL KLL
  simp only [KQQ, KQL, KLL]
  field_simp
  ring

/-- `L/(B + q) = -2/5`. -/
theorem lepton_ratio (L Q : ℝ) (hQ : Q ≠ 0) (hx : -L / Q = 2 / 5) : L / Q = -2 / 5 := by
  rw [neg_div] at hx; linarith

/-! ## Prop. 12.16: the single-record anomalous channel -/

/-- **The axial reading.** With six unit-weight rank-one incidences summing to `2·1`, the winding
reads a datum `h` as `(1/6) ∑ ⟨P_a, h⟩ = (1/3) tr h`. -/
theorem axial_reading (h : Matrix (Fin 3) (Fin 3) ℝ) :
    1 / 6 * (((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * h).trace = 1 / 3 * h.trace := by
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]; ring

/-- **The cost on the trace line.** The unit datum of the trace line is `b_Θ = 1/√3 · 1`; its
axial reading at amplitude `v` is `v/√3`. -/
theorem trace_line_cost (v : ℝ) :
    1 / 3 * (v • ((1 / Real.sqrt 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).trace = v / Real.sqrt 3 := by
  simp [Matrix.trace_smul, Matrix.trace_one]
  field_simp

/-- **The closing of the channel.** The record energy `(√3/2) k_B T` covers the cost `v/√3`
exactly while `v/(k_B T) ≤ 3/2`. -/
theorem channel_threshold (v kT : ℝ) (hT : 0 < kT) :
    v / Real.sqrt 3 ≤ Real.sqrt 3 / 2 * kT ↔ v / kT ≤ 3 / 2 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [div_le_iff₀ h3, div_le_iff₀ hT]
  constructor <;> intro h <;> nlinarith

/-! ## Prop. 12.17: thermal determination of the partition -/

/-- The neutrality solution `u = μ_Y/μ_B`. -/
noncomputable def uY (a c : ℝ) : ℝ := -(4 / 3) * (a + c) / (a * (a + 2 * c))

/-- **Neutrality.** `u` and `w = c u/(a + c)` solve `4/3 + (a+c) u - c w = 0` and
`(a+c) w - c u = 0`. -/
theorem neutrality (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    let u := uY a c
    let w := c * u / (a + c)
    4 / 3 + (a + c) * u - c * w = 0 ∧ (a + c) * w - c * u = 0 := by
  intro u w
  have h1 : a + c ≠ 0 := by positivity
  have h2 : a + 2 * c ≠ 0 := by positivity
  simp only [u, w, uY]
  constructor <;> field_simp <;> ring

/-- **The visible ratio without condensate**: `-L/B = 51/28`. -/
theorem visible_ratio_zero :
    (3 / 2 + uY (11 / 6) 0) / (2 / 3 + uY (11 / 6) 0 / 3) = 51 / 28 := by
  norm_num [uY]

/-- **At the closing `h = 3/2`**: `B = 1102/2343`, `-L = 1423/1562`. -/
theorem partition_at_closing :
    2 / 3 + uY (11 / 6) ((3 / 2) ^ 2 / 4) / 3 = 1102 / 2343 ∧
    3 / 2 + uY (11 / 6) ((3 / 2) ^ 2 / 4) = 1423 / 1562 := by
  norm_num [uY]

/-- **The formal limit `h → ∞`**: `u → -4/11`, and the visible ratio tends to `25/12`. -/
theorem partition_limit :
    Tendsto (fun c => uY (11 / 6) c) atTop (𝓝 (-4 / 11)) ∧
    (3 / 2 + (-4 / 11 : ℝ)) / (2 / 3 + (-4 / 11) / 3) = 25 / 12 := by
  refine ⟨?_, by norm_num⟩
  have h : ∀ c : ℝ, 0 < c → uY (11 / 6) c =
      -(4 / 3) * (11 / 6 * c⁻¹ + 1) / (11 / 6 * (11 / 6 * c⁻¹ + 2)) := by
    intro c hc
    simp only [uY]
    field_simp
  have hlim : Tendsto (fun c : ℝ => -(4 / 3) * (11 / 6 * c⁻¹ + 1) / (11 / 6 * (11 / 6 * c⁻¹ + 2)))
      atTop (𝓝 (-(4 / 3) * (11 / 6 * 0 + 1) / (11 / 6 * (11 / 6 * 0 + 2)))) := by
    apply Tendsto.div
    · exact tendsto_const_nhds.mul ((tendsto_inv_atTop_zero.const_mul _).add_const _)
    · exact tendsto_const_nhds.mul (((tendsto_inv_atTop_zero.const_mul _).add_const _))
    · norm_num
  have hv : (-(4 / 3) * (11 / 6 * 0 + 1) / (11 / 6 * (11 / 6 * 0 + 2)) : ℝ) = -4 / 11 := by norm_num
  rw [hv] at hlim
  exact hlim.congr' (by filter_upwards [eventually_gt_atTop 0] with c hc using (h c hc).symm)

end QEG.PaperV
