module

public import QEG.Flat
public import QEG.Readings

@[expose] public section

/-!
# QEG, Paper I, Section 6.2: isotropy and homogeneity of the stationary curvature

* `isotropic_const_curv`: a curvature tensor `R_{abcd}` (antisymmetric in each pair)
  invariant under every transformation that preserves a nondegenerate comparison
  `g = diag(ε)`, `ε_i = ±1` (an orthonormal frame, Sylvester), has constant sectional
  type: `R_{abcd} = K (g_{ac} g_{bd} - g_{ad} g_{bc})`. Only three families of
  transformations are used: the reflections of one axis, the rotations of a plane of
  equal signs and the boosts of a plane of opposite signs.
* `constCurv_of_lowered`: the same statement for `R^ρ_{σμν} = g^{ρα} R_{ασμν}`.
* `stationary_flat_unmarked`: the flatness theorem of `Flat` with homogeneity derived:
  if the stationary data distinguish no position (every point is carried to every other
  by a relabelling that keeps the data), the scalar curvature is the same at every point.
-/

namespace QEG.Connection

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The action of a linear map on a `(0,4)` tensor. -/
def act4 (A : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  ∑ p, ∑ q, ∑ r, ∑ s, A p a * A q b * A r c * A s d * R p q r s

/-- `R` is isotropic for `g`: every transformation preserving `g` preserves `R`. -/
def Isotropic (g : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : Prop :=
  ∀ A : Matrix ι ι ℝ, Aᵀ * g * A = g → ∀ a b c d, act4 A R a b c d = R a b c d

/-- Antisymmetry in each pair of indices. -/
def PairAntisymm (R : ι → ι → ι → ι → ℝ) : Prop :=
  (∀ a b c d, R b a c d = - R a b c d) ∧ (∀ a b c d, R a b d c = - R a b c d)

variable (ε : ι → ℝ)

/-- The reflection of the axis `x`. -/
def refl (x : ι) : Matrix ι ι ℝ := diagonal fun r => if r = x then -1 else 1

theorem refl_preserves (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : ι) :
    (refl x)ᵀ * diagonal ε * refl x = diagonal ε := by
  simp only [refl, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; funext r
  split_ifs <;> ring

theorem act4_refl (R : ι → ι → ι → ι → ℝ) (x a b c d : ι) :
    act4 (refl x) R a b c d =
      (if a = x then -1 else 1) * (if b = x then -1 else 1) *
        (if c = x then -1 else 1) * (if d = x then -1 else 1) * R a b c d := by
  simp only [act4, refl, diagonal_apply]
  simp [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A component in which some index occurs an odd number of times vanishes. -/
theorem odd_vanish (hε : ∀ i, ε i = 1 ∨ ε i = -1) (R : ι → ι → ι → ι → ℝ)
    (hR : Isotropic (diagonal ε) R) (x a b c d : ι)
    (hodd : (if a = x then -1 else 1) * (if b = x then -1 else 1) *
        (if c = x then -1 else (1 : ℝ)) * (if d = x then -1 else 1) = -1) :
    R a b c d = 0 := by
  have h := hR (refl x) (refl_preserves ε hε x) a b c d
  rw [act4_refl, hodd] at h
  linarith

/-- The rotation (`e = 1`) or boost (`e = -1`) of the plane `(j, k)`:
`A e_j = c e_j + s e_k`, `A e_k = -e s e_j + c e_k`, other axes fixed. -/
def planeMap (j k : ι) (c s e : ℝ) : Matrix ι ι ℝ := fun p q =>
  if q = j then (if p = j then c else if p = k then s else 0)
  else if q = k then (if p = j then -e * s else if p = k then c else 0)
  else if p = q then 1 else 0

theorem planeMap_preserves (hε : ∀ i, ε i = 1 ∨ ε i = -1) {j k : ι} (hjk : j ≠ k)
    (c s : ℝ) (hcs : c ^ 2 + ε j * ε k * s ^ 2 = 1) :
    (planeMap j k c s (ε j * ε k))ᵀ * diagonal ε * planeMap j k c s (ε j * ε k) = diagonal ε := by
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply, planeMap]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hkj : k ≠ j := hjk.symm
  by_cases hpj : p = j <;> by_cases hpk : p = k <;> by_cases hqj : q = j <;> by_cases hqk : q = k <;>
    simp_all [Finset.sum_ite_eq', Finset.sum_add_distrib, Finset.sum_ite, Finset.filter_eq',
      Finset.filter_ne'] <;>
    first
    | linear_combination (ε j) * hcs - ε k * s ^ 2 * hsq j
    | linear_combination (-(c * s * ε k)) * hsq j
    | linear_combination ε k * hcs + ε j * ε k ^ 2 * s ^ 2 * hsq j
    | (intro h; subst h; simp_all)
    | (split_ifs <;> subst_vars <;> simp_all)

theorem planeMap_col_other {j k i : ι} (hij : i ≠ j) (hik : i ≠ k) (c s e : ℝ) (p : ι) :
    planeMap j k c s e p i = if p = i then 1 else 0 := by
  simp [planeMap, hij, hik, eq_comm]

theorem planeMap_col_j {j k : ι} (hjk : j ≠ k) (c s e : ℝ) (p : ι) :
    planeMap j k c s e p j = (if p = j then c else 0) + (if p = k then s else 0) := by
  simp only [planeMap, if_true]
  by_cases hpj : p = j
  · subst hpj; simp [hjk]
  · by_cases hpk : p = k <;> simp [hpj, hpk, Ne.symm hjk]

/-- The plane map acting on the component `R_{ijij}`. -/
theorem act4_planeMap {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c s e : ℝ)
    (R : ι → ι → ι → ι → ℝ) :
    act4 (planeMap j k c s e) R i j i j =
      c ^ 2 * R i j i j + s ^ 2 * R i k i k + c * s * (R i j i k + R i k i j) := by
  simp only [act4, planeMap_col_other hij hik, planeMap_col_j hjk]
  simp only [add_mul, mul_add, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **Isotropy forces constant sectional type.** In an orthonormal frame `g = diag(ε)`,
a curvature tensor antisymmetric in each pair and invariant under every transformation
preserving `g` is `R_{abcd} = K (g_{ac} g_{bd} - g_{ad} g_{bc})`. -/
theorem isotropic_const_curv (hε : ∀ i, ε i = 1 ∨ ε i = -1) (R : ι → ι → ι → ι → ℝ)
    (hA : PairAntisymm R) (hR : Isotropic (diagonal ε) R) :
    ∃ K : ℝ, ∀ a b c d, R a b c d =
      K * (diagonal ε a c * diagonal ε b d - diagonal ε a d * diagonal ε b c) := by
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  -- components `R_{ijik}`, `j ≠ k`, vanish: `k` occurs once
  have hcross : ∀ i j k, i ≠ k → j ≠ k → R i j i k = 0 := by
    intro i j k hik hjk
    apply odd_vanish ε hε R hR k
    simp [hik, hjk]
  -- sectional numbers
  set Kp : ι → ι → ℝ := fun i j => ε i * ε j * R i j i j with hKp
  have hsymK : ∀ i j, Kp i j = Kp j i := by
    intro i j
    simp only [hKp]
    rw [hA.1 i j j i, hA.2 i j i j]; ring
  -- a plane map in `(j, k)` gives `Kp i j = Kp i k`
  have hstep : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Kp i j = Kp i k := by
    intro i j k hij hik hjk
    have he : ε j * ε k = 1 ∨ ε j * ε k = -1 := by
      rcases hε j with h1 | h1 <;> rcases hε k with h2 | h2 <;> rw [h1, h2] <;> norm_num
    -- choose `c, s` with `c² + e s² = 1`, `s ≠ 0`
    obtain ⟨c, s, hcs, hs⟩ : ∃ c s : ℝ, c ^ 2 + ε j * ε k * s ^ 2 = 1 ∧ s ≠ 0 := by
      rcases he with h | h
      · exact ⟨3 / 5, 4 / 5, by rw [h]; norm_num, by norm_num⟩
      · exact ⟨5 / 4, 3 / 4, by rw [h]; norm_num, by norm_num⟩
    have hinv := hR _ (planeMap_preserves ε hε hjk c s hcs) i j i j
    rw [act4_planeMap hij hik hjk, hcross i j k hik hjk,
      show R i k i j = 0 from hcross i k j hij hjk.symm] at hinv
    -- `s² R_{ikik} = (1 - c²) R_{ijij} = e s² R_{ijij}`
    have h1 : s ^ 2 * (R i k i k - ε j * ε k * R i j i j) = 0 := by
      linear_combination hinv - R i j i j * hcs
    have h2 : R i k i k = ε j * ε k * R i j i j := by
      have := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hs)
      linarith
    show ε i * ε j * R i j i j = ε i * ε k * R i k i k
    rw [h2]
    linear_combination (-(ε i * ε j * R i j i j)) * hsq k
  -- all sectional numbers are equal
  by_cases hn : ∃ a₀ b₀ : ι, a₀ ≠ b₀
  · obtain ⟨a₀, b₀, hab₀⟩ := hn
    have hall : ∀ a b, a ≠ b → Kp a b = Kp a₀ b₀ := by
      -- `Kp a b = Kp c d` for any two pairs
      have hpair : ∀ a b c d, a ≠ b → c ≠ d → Kp a b = Kp c d := by
        intro a b c d hab hcd
        by_cases hda : d = a
        · subst hda
          have : Kp d b = Kp d c := by
            by_cases hcb : c = b
            · rw [hcb]
            · exact hstep d b c hab (Ne.symm hcd) (Ne.symm hcb)
          rw [this, hsymK]
        · have e1 : Kp a b = Kp a d := by
            by_cases hdb : d = b
            · rw [hdb]
            · exact hstep a b d hab (Ne.symm hda) (Ne.symm hdb)
          have e2 : Kp d a = Kp d c := by
            by_cases hca : c = a
            · rw [hca]
            · exact hstep d a c hda (Ne.symm hcd) (Ne.symm hca)
          rw [e1, hsymK a d, e2, hsymK]
      exact fun a b hab => hpair a b a₀ b₀ hab hab₀
    refine ⟨Kp a₀ b₀, fun a b c d => ?_⟩
    by_cases hab : a = b
    · subst hab
      have : R a a c d = 0 := by have := hA.1 a a c d; linarith
      rw [this]; simp only [diagonal_apply]; split_ifs <;> simp_all
    by_cases hcd : c = d
    · subst hcd
      have : R a b c c = 0 := by have := hA.2 a b c c; linarith
      rw [this]; simp only [diagonal_apply]; split_ifs <;> simp_all
    by_cases h1 : c = a ∧ d = b
    · obtain ⟨hc, hd⟩ := h1
      rw [hc, hd]
      have := hall a b hab
      have hK : ε a * ε b * R a b a b = Kp a₀ b₀ := this
      simp only [diagonal_apply, if_true, hab, Ne.symm hab, if_false, mul_zero, sub_zero]
      have ha := hsq a; have hb := hsq b
      calc R a b a b = (ε a * ε a) * (ε b * ε b) * R a b a b := by rw [ha, hb]; ring
        _ = ε a * ε b * (ε a * ε b * R a b a b) := by ring
        _ = Kp a₀ b₀ * (ε a * ε b) := by rw [hK]; ring
    by_cases h2 : c = b ∧ d = a
    · obtain ⟨hc, hd⟩ := h2
      rw [hc, hd]
      have := hall a b hab
      have hK : ε a * ε b * R a b a b = Kp a₀ b₀ := this
      simp only [diagonal_apply, if_true, hab, Ne.symm hab, if_false, mul_zero, zero_sub]
      have ha := hsq a; have hb := hsq b
      rw [hA.2 a b a b]
      calc -R a b a b = -((ε a * ε a) * (ε b * ε b) * R a b a b) := by rw [ha, hb]; ring
        _ = -(ε a * ε b * (ε a * ε b * R a b a b)) := by ring
        _ = -(Kp a₀ b₀ * (ε a * ε b)) := by rw [hK]; ring
        _ = Kp a₀ b₀ * -(ε a * ε b) := by ring
    -- otherwise some index occurs once
    have hz : R a b c d = 0 := by
      by_cases hc : c = a ∨ c = b
      · -- then `d ∉ {a, b}` or `d = c`
        have hd : d ≠ a ∧ d ≠ b := by
          rcases hc with rfl | rfl
          · exact ⟨fun h => hcd h.symm, fun h => h1 ⟨rfl, h⟩⟩
          · exact ⟨fun h => h2 ⟨rfl, h⟩, fun h => hcd h.symm⟩
        apply odd_vanish ε hε R hR d
        simp [hd.1, hd.2, hcd, Ne.symm hd.1, Ne.symm hd.2, Ne.symm hcd]
      · push Not at hc
        apply odd_vanish ε hε R hR c
        simp [hc.1, hc.2, hcd, Ne.symm hc.1, Ne.symm hc.2, Ne.symm hcd]
    rw [hz]
    simp only [diagonal_apply]
    split_ifs <;> simp_all
  · push Not at hn
    refine ⟨0, fun a b c d => ?_⟩
    have : a = b := hn a b
    subst this
    have : R a a c d = 0 := by have := hA.1 a a c d; linarith
    rw [this]; ring

/-- **The raised form.** If `R_{ασμν} = K (g_{αμ} g_{σν} - g_{αν} g_{σμ})` and `g` is
invertible, then `R^ρ_{σμν} = g^{ρα} R_{ασμν}` has constant sectional type `K`. -/
theorem constCurv_of_lowered (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) (K : ℝ)
    (Rl : ι → ι → ι → ι → ℝ)
    (hRl : ∀ a b c d, Rl a b c d = K * (g a c * g b d - g a d * g b c)) :
    ConstCurv g K (fun ρ σ μ ν => ∑ α, g⁻¹ ρ α * Rl α σ μ ν) := by
  have hinv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit hg)
  intro ρ σ μ ν
  have e : ∀ x, ∑ α, g⁻¹ ρ α * g α x = if ρ = x then 1 else 0 := by
    intro x
    have := congrFun (congrFun hinv ρ) x
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  simp only [hRl]
  have : ∀ α, g⁻¹ ρ α * (K * (g α μ * g σ ν - g α ν * g σ μ)) =
      K * (g⁻¹ ρ α * g α μ * g σ ν - g⁻¹ ρ α * g α ν * g σ μ) := fun α => by ring
  simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, e]

/-! ## Homogeneity from an unmarked stationary state -/

/-- **Flatness with homogeneity derived.** The scalar curvature is a scalar under
relabellings that keep the data (`hiso`, pointwise, standard), and the stationary data
distinguish no position: every point is carried to every other by such a relabelling.
Then the scalar curvature is the same at every point, and the conclusion of
`stationary_flat` follows. -/
theorem stationary_flat_unmarked (G : (ι → ℝ) → Matrix ι ι ℝ) (hG : ∀ x, (G x).det ≠ 0)
    (hsym : ∀ x, (G x)ᵀ = G x)
    (Rel : ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → (ι → ℝ)) → Prop)
    (hiso : ∀ G₁ G₂ φ, Rel G₁ G₂ φ → ∀ x, scalar G₂ (φ x) = scalar G₁ x)
    (hunmarked : ∀ x y, ∃ φ, Rel G G φ ∧ φ x = y)
    (hfree : ∀ c : ℝ, 0 < c → ∃ φ, Rel G (fun y => c • G y) φ)
    (hcc : ∀ x, ∃ K, ConstCurv (G x) K (riemann G x)) (hn : 2 ≤ Fintype.card ι)
    (x : ι → ℝ) : riemann G x = 0 := by
  have hhom : ∀ x y, scalar G x = scalar G y := by
    intro x y
    obtain ⟨φ, hφ, hxy⟩ := hunmarked x y
    rw [← hxy, hiso G G φ hφ x]
  exact stationary_flat G hG hsym (fun G₁ G₂ => ∃ φ, Rel G₁ G₂ φ)
    (fun G₁ G₂ ⟨φ, hφ⟩ x => ⟨φ x, hiso G₁ G₂ φ hφ x⟩) hhom
    (fun c hc => hfree c hc) hcc hn x

end QEG.Connection
