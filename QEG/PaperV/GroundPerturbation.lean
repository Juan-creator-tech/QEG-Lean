module

public import Mathlib

/-!
# Paper V: perturbation of a gapped ground state, derived (first piece of the module that replaces the cited
second-order estimate of row V-rem)

Abstract setting, valid for the dressed fast block of the cell: a real inner product space `E`, a symmetric operator
`H₀` (no continuity is assumed: the operators of the fast block are unbounded) with a unit ground vector `Ω₀`,
`H₀Ω₀ = e₀Ω₀`, gapped by `Δ` on the orthogonal complement; a symmetric positive perturbation `V`
(the quartic storage); and a unit ground vector `Ω` of `H = H₀ + V`, minimal among unit vectors.

* `ground_energy_window`: `e₀ ≤ E ≤ e₀ + ⟨Ω₀, VΩ₀⟩`.
* `first_order`, `first_order_eq`, `second_order`, `second_order_bound` (structure `Taylor`): Hellmann–Feynman, the
  second-order formula `E₂ = ⟨Ω,BΩ⟩ − 2⟨Ω₁,(H − E)Ω₁⟩` and `0 ≤ ⟨Ω₁,(H − E)Ω₁⟩ ≤ ‖(A − E₁)Ω‖²/Δ′`, from the Taylor
  data of an isolated ground state (analyticity: Kato, cited).
* `ground_closeness`: the component of `Ω` orthogonal to `Ω₀` has norm at most `‖VΩ₀‖ / (Δ − ⟨Ω₀,VΩ₀⟩)`;
  with `⟨Ω₀,VΩ₀⟩ ≤ Δ/2` this is at most `2‖VΩ₀‖/Δ` (Paper V: `‖Ω − |0⟩‖ ≤ 4‖V|0⟩‖/Δ₂`).
-/

@[expose] public section

namespace QEG.PaperV.GroundPerturbation

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A gapped ground state**: `H₀` symmetric, `Ω₀` a unit eigenvector of eigenvalue `e₀`, and
`⟨ψ, H₀ψ⟩ ≥ (e₀ + Δ)‖ψ‖²` on the orthogonal complement of `Ω₀`. -/
structure Gapped (H₀ : E →ₗ[ℝ] E) (Ω₀ : E) (e₀ Δ : ℝ) : Prop where
  symm : ∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫
  unit : ‖Ω₀‖ = 1
  eigen : H₀ Ω₀ = e₀ • Ω₀
  gap : ∀ ψ, ⟪ψ, Ω₀⟫ = 0 → (e₀ + Δ) * ‖ψ‖ ^ 2 ≤ ⟪ψ, H₀ ψ⟫

/-- **The ground vector of the perturbed operator**: `V` symmetric and positive, `Ω` a unit eigenvector of
`H₀ + V` of eigenvalue `Eg`, and `Eg` the least value of the quadratic form on unit vectors. -/
structure Ground (H₀ V : E →ₗ[ℝ] E) (Ω : E) (Eg : ℝ) : Prop where
  symmV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫
  pos : ∀ x, 0 ≤ ⟪x, V x⟫
  unit : ‖Ω‖ = 1
  eigen : H₀ Ω + V Ω = Eg • Ω
  least : ∀ ψ, ‖ψ‖ = 1 → Eg ≤ ⟪ψ, H₀ ψ⟫ + ⟪ψ, V ψ⟫

variable {H₀ V : E →ₗ[ℝ] E} {Ω₀ Ω : E} {e₀ Δ Eg : ℝ}

/-- the decomposition `Ω = cΩ₀ + φ` with `φ ⊥ Ω₀` -/
theorem decomp (G : Gapped H₀ Ω₀ e₀ Δ) (x : E) : ⟪x - ⟪Ω₀, x⟫ • Ω₀, Ω₀⟫ = 0 := by
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, G.unit, real_inner_comm]
  simp

/-- the quadratic form of `H₀` on `cΩ₀ + φ` -/
theorem form_split (G : Gapped H₀ Ω₀ e₀ Δ) (c : ℝ) (φ : E) (hφ : ⟪φ, Ω₀⟫ = 0) :
    ⟪c • Ω₀ + φ, H₀ (c • Ω₀ + φ)⟫ = c ^ 2 * e₀ + ⟪φ, H₀ φ⟫ := by
  have h1 : ⟪Ω₀, H₀ φ⟫ = 0 := by
    rw [← G.symm, G.eigen, inner_smul_left, real_inner_comm, hφ]; simp
  have h2 : ⟪φ, H₀ Ω₀⟫ = 0 := by rw [G.eigen, inner_smul_right, hφ, mul_zero]
  have h3 : ⟪Ω₀, H₀ Ω₀⟫ = e₀ := by
    rw [G.eigen, inner_smul_right, real_inner_self_eq_norm_sq, G.unit]; ring
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2, h3,
    RCLike.conj_to_real]
  ring

/-- **The ground energy window**: `e₀ ≤ Eg ≤ e₀ + ⟨Ω₀, VΩ₀⟩` (for `Δ ≥ 0`). -/
theorem ground_energy_window (G : Gapped H₀ Ω₀ e₀ Δ) (hΔ : 0 ≤ Δ) (R : Ground H₀ V Ω Eg) :
    e₀ ≤ Eg ∧ Eg ≤ e₀ + ⟪Ω₀, V Ω₀⟫ := by
  refine ⟨?_, ?_⟩
  · set c := ⟪Ω₀, Ω⟫
    set φ := Ω - c • Ω₀
    have hφ : ⟪φ, Ω₀⟫ = 0 := decomp G Ω
    have hΩ : Ω = c • Ω₀ + φ := by simp [φ]
    have hn : c ^ 2 + ‖φ‖ ^ 2 = 1 := by
      have := R.unit
      have e : ‖Ω‖ ^ 2 = c ^ 2 + ‖φ‖ ^ 2 := by
        rw [hΩ, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, G.unit, hφ]
        have hφ' : ⟪Ω₀, φ⟫ = 0 := by rw [real_inner_comm]; exact hφ
        rw [hφ']; ring
      rw [this] at e; linarith
    have hq : Eg = ⟪Ω, H₀ Ω⟫ + ⟪Ω, V Ω⟫ := by
      have := congrArg (fun x => ⟪Ω, x⟫) R.eigen
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, R.unit] at this
      linarith
    have hs : ⟪Ω, H₀ Ω⟫ = c ^ 2 * e₀ + ⟪φ, H₀ φ⟫ := by
      have := form_split G c φ hφ
      rwa [← hΩ] at this
    have hg := G.gap φ hφ
    have hv := R.pos Ω
    have he : e₀ * (c ^ 2 + ‖φ‖ ^ 2) = e₀ := by rw [hn, mul_one]
    nlinarith [mul_nonneg hΔ (sq_nonneg ‖φ‖)]
  · have := R.least Ω₀ G.unit
    have h3 : ⟪Ω₀, H₀ Ω₀⟫ = e₀ := by
      rw [G.eigen, inner_smul_right, real_inner_self_eq_norm_sq, G.unit]; ring
    linarith

/-- **Closeness of the ground vectors** (Paper V, step «Higher-order parts»): writing `Ω = cΩ₀ + φ` with `φ ⊥ Ω₀`,
`(Δ − ⟨Ω₀,VΩ₀⟩)‖φ‖ ≤ ‖VΩ₀‖`. -/
theorem ground_closeness (G : Gapped H₀ Ω₀ e₀ Δ) (hΔ : 0 ≤ Δ) (R : Ground H₀ V Ω Eg) :
    (Δ - ⟪Ω₀, V Ω₀⟫) * ‖Ω - ⟪Ω₀, Ω⟫ • Ω₀‖ ≤ ‖V Ω₀‖ := by
  set c := ⟪Ω₀, Ω⟫
  set φ := Ω - c • Ω₀
  have hφ : ⟪φ, Ω₀⟫ = 0 := decomp G Ω
  have hΩ : Ω = c • Ω₀ + φ := by simp [φ]
  have hc : |c| ≤ 1 := by
    have := abs_real_inner_le_norm Ω₀ Ω
    rw [G.unit, R.unit, one_mul] at this; exact this
  -- project the eigenvalue equation on `φ`
  have heq : ⟪φ, H₀ Ω⟫ + ⟪φ, V Ω⟫ = Eg * ‖φ‖ ^ 2 := by
    have := congrArg (fun x => ⟪φ, x⟫) R.eigen
    simp only [inner_add_right, inner_smul_right] at this
    rw [this, hΩ, inner_add_right, inner_smul_right, hφ, real_inner_self_eq_norm_sq]; ring
  have hH : ⟪φ, H₀ Ω⟫ = ⟪φ, H₀ φ⟫ := by
    rw [hΩ, map_add, map_smul, inner_add_right, inner_smul_right, G.eigen, inner_smul_right, hφ]; ring
  have hV : ⟪φ, V Ω⟫ = c * ⟪φ, V Ω₀⟫ + ⟪φ, V φ⟫ := by
    rw [hΩ, map_add, map_smul, inner_add_right, inner_smul_right]
  have hg := G.gap φ hφ
  have hp := R.pos φ
  have hw := (ground_energy_window G hΔ R).2
  have hcs : |⟪φ, V Ω₀⟫| ≤ ‖φ‖ * ‖V Ω₀‖ := abs_real_inner_le_norm _ _
  have hcV : c * ⟪φ, V Ω₀⟫ ≥ -(‖φ‖ * ‖V Ω₀‖) := by
    have := abs_mul c ⟪φ, V Ω₀⟫
    have h1 : |c * ⟪φ, V Ω₀⟫| ≤ ‖φ‖ * ‖V Ω₀‖ := by
      rw [this]
      have := abs_nonneg ⟪φ, V Ω₀⟫
      have := abs_nonneg c
      nlinarith
    linarith [neg_abs_le (c * ⟪φ, V Ω₀⟫)]
  -- `(e₀ + Δ − Eg)‖φ‖² ≤ ⟨φ,(H₀−Eg)φ⟩ + ⟨φ,Vφ⟩ = −c⟨φ,VΩ₀⟩ ≤ ‖φ‖‖VΩ₀‖`
  have key : (Δ - ⟪Ω₀, V Ω₀⟫) * ‖φ‖ ^ 2 ≤ ‖φ‖ * ‖V Ω₀‖ := by nlinarith [sq_nonneg ‖φ‖]
  rcases (norm_nonneg φ).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have : (Δ - ⟪Ω₀, V Ω₀⟫) * ‖φ‖ * ‖φ‖ ≤ ‖V Ω₀‖ * ‖φ‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

end QEG.PaperV.GroundPerturbation

namespace QEG.PaperV.GroundPerturbation

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The Taylor data of an isolated ground state of a family** `H(X) = H + X A + (X²/2) B + O(X³)`: the coefficients
`Ω₁, Ω₂` of the unit ground vector and `E₁, E₂` of the ground energy, `Ω(X) = Ω + XΩ₁ + X²Ω₂ + O(X³)`,
`E(X) = Eg + XE₁ + (X²/2)E₂ + O(X³)`, satisfy the eigenvalue equation and the normalization at orders one and two.
(That they exist is the analyticity of an isolated eigenvalue and of its eigenvector: Kato, cited.) -/
structure Taylor (H A B : E →ₗ[ℝ] E) (Ω : E) (Eg : ℝ) (Ω₁ Ω₂ : E) (E₁ E₂ : ℝ) : Prop where
  symmH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  symmA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫
  unit : ‖Ω‖ = 1
  eigen : H Ω = Eg • Ω
  order1 : H Ω₁ + A Ω = Eg • Ω₁ + E₁ • Ω
  order2 : H Ω₂ + A Ω₁ + (1 / 2 : ℝ) • B Ω = Eg • Ω₂ + E₁ • Ω₁ + (E₂ / 2) • Ω
  norm1 : ⟪Ω, Ω₁⟫ = 0

variable {H A B : E →ₗ[ℝ] E} {Ω Ω₁ Ω₂ : E} {Eg E₁ E₂ : ℝ}

/-- **Hellmann–Feynman**: `E₁ = ⟨Ω, AΩ⟩`. -/
theorem first_order (T : Taylor H A B Ω Eg Ω₁ Ω₂ E₁ E₂) : E₁ = ⟪Ω, A Ω⟫ := by
  have h := congrArg (fun x => ⟪Ω, x⟫) T.order1
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, T.unit, T.norm1] at h
  have hH : ⟪Ω, H Ω₁⟫ = 0 := by rw [← T.symmH, T.eigen, inner_smul_left, T.norm1]; simp
  rw [hH] at h; linarith

/-- the first-order equation on the complement: `(H − Eg)Ω₁ = −(A − E₁)Ω` -/
theorem first_order_eq (T : Taylor H A B Ω Eg Ω₁ Ω₂ E₁ E₂) : H Ω₁ - Eg • Ω₁ = -(A Ω - E₁ • Ω) := by
  have := T.order1
  rw [← sub_eq_zero] at this ⊢
  rw [← this]; abel

/-- **The second-order formula**: `E₂ = ⟨Ω, BΩ⟩ − 2⟨Ω₁, (H − Eg)Ω₁⟩`. -/
theorem second_order (T : Taylor H A B Ω Eg Ω₁ Ω₂ E₁ E₂) :
    E₂ = ⟪Ω, B Ω⟫ - 2 * ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ := by
  have h := congrArg (fun x => ⟪Ω, x⟫) T.order2
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, T.unit, T.norm1] at h
  have hH : ⟪Ω, H Ω₂⟫ = Eg * ⟪Ω, Ω₂⟫ := by rw [← T.symmH, T.eigen, inner_smul_left]; simp
  have hA : ⟪Ω, A Ω₁⟫ = -⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ := by
    rw [← T.symmA, real_inner_comm]
    have e := congrArg (fun x => ⟪Ω₁, x⟫) (first_order_eq T)
    simp only [inner_neg_right, inner_sub_right, inner_smul_right] at e
    have h01 : ⟪Ω₁, Ω⟫ = 0 := by rw [real_inner_comm]; exact T.norm1
    rw [h01, mul_zero, sub_zero] at e
    rw [inner_sub_right, inner_smul_right]; linarith
  rw [hH, hA] at h
  linarith

/-- **The second-order correction is bounded by the gap**: if `(H − Eg)` is at least `Δ'` on the complement of `Ω`,
then `0 ≤ ⟨Ω₁,(H − Eg)Ω₁⟩ ≤ ‖(A − E₁)Ω‖²/Δ'`. -/
theorem second_order_bound (T : Taylor H A B Ω Eg Ω₁ Ω₂ E₁ E₂) {Δ' : ℝ} (hΔ' : 0 < Δ')
    (hgap : ∀ ψ, ⟪ψ, Ω⟫ = 0 → Δ' * ‖ψ‖ ^ 2 ≤ ⟪ψ, H ψ - Eg • ψ⟫) :
    0 ≤ ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ ∧ ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ ≤ ‖A Ω - E₁ • Ω‖ ^ 2 / Δ' := by
  have h1 : ⟪Ω₁, Ω⟫ = 0 := by rw [real_inner_comm]; exact T.norm1
  have hg := hgap Ω₁ h1
  have hq : ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ = -⟪Ω₁, A Ω - E₁ • Ω⟫ := by rw [first_order_eq T, inner_neg_right]
  have hcs : |⟪Ω₁, A Ω - E₁ • Ω⟫| ≤ ‖Ω₁‖ * ‖A Ω - E₁ • Ω‖ := abs_real_inner_le_norm _ _
  have hn := norm_nonneg Ω₁
  have hw := norm_nonneg (A Ω - E₁ • Ω)
  refine ⟨by nlinarith [sq_nonneg ‖Ω₁‖], ?_⟩
  rw [le_div_iff₀ hΔ']
  -- `Δ'‖Ω₁‖² ≤ ‖Ω₁‖‖w‖`, so `Δ'‖Ω₁‖ ≤ ‖w‖`, and the form is at most `‖Ω₁‖‖w‖ ≤ ‖w‖²/Δ'`
  have hb : Δ' * ‖Ω₁‖ ≤ ‖A Ω - E₁ • Ω‖ := by
    rcases hn.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact hw
    · have : Δ' * ‖Ω₁‖ * ‖Ω₁‖ ≤ ‖A Ω - E₁ • Ω‖ * ‖Ω₁‖ := by nlinarith [abs_le.1 hcs]
      exact le_of_mul_le_mul_right this hpos
  nlinarith [abs_le.1 hcs]

end QEG.PaperV.GroundPerturbation

namespace QEG.PaperV.GroundPerturbation

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H₀ V A B : E →ₗ[ℝ] E} {Ω₀ Ω Ω₁ Ω₂ : E} {e₀ Δ Eg E₁ E₂ : ℝ}

/-- `(A − E₁)Ω` is the part of `AΩ` orthogonal to `Ω`, so its norm is at most `‖AΩ‖` -/
theorem centred_le {A : E →ₗ[ℝ] E} {Ω : E} (hΩ : ‖Ω‖ = 1) :
    ‖A Ω - ⟪Ω, A Ω⟫ • Ω‖ ≤ ‖A Ω‖ := by
  have h : ‖A Ω - ⟪Ω, A Ω⟫ • Ω‖ ^ 2 = ‖A Ω‖ ^ 2 - ⟪Ω, A Ω⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hΩ, real_inner_comm (A Ω) Ω]
    ring
  have : ‖A Ω - ⟪Ω, A Ω⟫ • Ω‖ ^ 2 ≤ ‖A Ω‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ⟪Ω, A Ω⟫]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

/-- **The second-order coefficient in the dressed vacuum** (Paper V, step «Higher-order parts», with the norms taken
in the dressed fast vacuum `Ω`, as in Lemma S-dressed of the companion paper): for the free gapped block `H₀` with
vacuum `Ω₀`, the positive quartic `V`, the dressed vacuum `Ω` of `H₀ + V` (gap `Δ'` above it) and the Taylor data of the
family `H₀ + V + XA + (X²/2)B`, if the moment comparison gives `‖AΩ‖² ≤ M_A` and `‖BΩ‖ ≤ ‖BΩ₀‖`, then
`|E₂ − ⟨Ω₀,BΩ₀⟩| ≤ 2M_A/Δ' + (4 + ‖φ‖)‖φ‖‖BΩ₀‖`, with `φ` the component of `Ω` orthogonal to `Ω₀`. -/
theorem dressed_second_order (G : Gapped H₀ Ω₀ e₀ Δ) (R : Ground H₀ V Ω Eg)
    (T : Taylor (H₀ + V) A B Ω Eg Ω₁ Ω₂ E₁ E₂) (hsymB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    {Δ' : ℝ} (hΔ' : 0 < Δ') (hgap : ∀ ψ, ⟪ψ, Ω⟫ = 0 → Δ' * ‖ψ‖ ^ 2 ≤ ⟪ψ, (H₀ + V) ψ - Eg • ψ⟫)
    {MA : ℝ} (hA : ‖A Ω‖ ^ 2 ≤ MA) (hB : ‖B Ω‖ ≤ ‖B Ω₀‖) :
    |E₂ - ⟪Ω₀, B Ω₀⟫| ≤ 2 * MA / Δ' +
      (4 + ‖Ω - ⟪Ω₀, Ω⟫ • Ω₀‖) * ‖Ω - ⟪Ω₀, Ω⟫ • Ω₀‖ * ‖B Ω₀‖ := by
  set c := ⟪Ω₀, Ω⟫
  set φ := Ω - c • Ω₀
  have hφ : ⟪φ, Ω₀⟫ = 0 := decomp G Ω
  have hφ' : ⟪Ω₀, φ⟫ = 0 := by rw [real_inner_comm]; exact hφ
  have hΩ : Ω = c • Ω₀ + φ := by simp [φ]
  have hn : c ^ 2 + ‖φ‖ ^ 2 = 1 := by
    have e : ‖Ω‖ ^ 2 = c ^ 2 + ‖φ‖ ^ 2 := by
      rw [hΩ, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, G.unit, hφ, hφ']
      ring
    rw [R.unit] at e; linarith
  have hc : |c| ≤ 1 := by
    have := abs_real_inner_le_norm Ω₀ Ω
    rw [G.unit, R.unit, one_mul] at this; exact this
  -- the expectation of `B` in the two vacua
  have hdiff : ⟪Ω, B Ω⟫ - ⟪Ω₀, B Ω₀⟫ = -‖φ‖ ^ 2 * ⟪Ω₀, B Ω₀⟫ + 2 * c * ⟪φ, B Ω₀⟫ + ⟪φ, B φ⟫ := by
    have hs : ⟪Ω₀, B φ⟫ = ⟪φ, B Ω₀⟫ := by rw [← hsymB, real_inner_comm]
    rw [hΩ]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hs]
    have : c ^ 2 = 1 - ‖φ‖ ^ 2 := by linarith
    linear_combination ⟪Ω₀, B Ω₀⟫ * this
  have hBφ : ‖B φ‖ ≤ 2 * ‖B Ω₀‖ := by
    have : B φ = B Ω - c • B Ω₀ := by simp [φ, map_sub, map_smul]
    rw [this]
    calc ‖B Ω - c • B Ω₀‖ ≤ ‖B Ω‖ + ‖c • B Ω₀‖ := norm_sub_le _ _
      _ ≤ ‖B Ω₀‖ + ‖B Ω₀‖ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs]
          calc |c| * ‖B Ω₀‖ ≤ 1 * ‖B Ω₀‖ := by gcongr
            _ = _ := one_mul _
      _ = 2 * ‖B Ω₀‖ := by ring
  have t1 : |⟪φ, B φ⟫| ≤ ‖φ‖ * (2 * ‖B Ω₀‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hBφ (norm_nonneg _))
  have t2 : |⟪φ, B Ω₀⟫| ≤ ‖φ‖ * ‖B Ω₀‖ := abs_real_inner_le_norm _ _
  have t3 : |⟪Ω₀, B Ω₀⟫| ≤ ‖B Ω₀‖ := by
    have := abs_real_inner_le_norm Ω₀ (B Ω₀); rwa [G.unit, one_mul] at this
  have hpn := norm_nonneg φ
  have hbn := norm_nonneg (B Ω₀)
  have hexp : |⟪Ω, B Ω⟫ - ⟪Ω₀, B Ω₀⟫| ≤ (4 + ‖φ‖) * ‖φ‖ * ‖B Ω₀‖ := by
    rw [hdiff]
    have a1 : |-‖φ‖ ^ 2 * ⟪Ω₀, B Ω₀⟫| ≤ ‖φ‖ ^ 2 * ‖B Ω₀‖ := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left t3 (sq_nonneg _)
    have a2 : |2 * c * ⟪φ, B Ω₀⟫| ≤ 2 * (‖φ‖ * ‖B Ω₀‖) := by
      rw [abs_mul, abs_mul, abs_two]
      have := abs_nonneg c
      have := abs_nonneg ⟪φ, B Ω₀⟫
      nlinarith
    calc |-‖φ‖ ^ 2 * ⟪Ω₀, B Ω₀⟫ + 2 * c * ⟪φ, B Ω₀⟫ + ⟪φ, B φ⟫|
        ≤ |-‖φ‖ ^ 2 * ⟪Ω₀, B Ω₀⟫| + |2 * c * ⟪φ, B Ω₀⟫| + |⟪φ, B φ⟫| := abs_add_three _ _ _
      _ ≤ ‖φ‖ ^ 2 * ‖B Ω₀‖ + 2 * (‖φ‖ * ‖B Ω₀‖) + ‖φ‖ * (2 * ‖B Ω₀‖) := by gcongr
      _ = (4 + ‖φ‖) * ‖φ‖ * ‖B Ω₀‖ := by ring
  -- the second-order correction
  have hE1 := first_order T
  have hb := second_order_bound T hΔ' hgap
  have hw : ‖A Ω - E₁ • Ω‖ ^ 2 ≤ MA := by
    rw [hE1]
    exact (pow_le_pow_left₀ (norm_nonneg _) (centred_le T.unit) 2).trans hA
  have hcorr : 2 * ⟪Ω₁, (H₀ + V) Ω₁ - Eg • Ω₁⟫ ≤ 2 * MA / Δ' := by
    have := hb.2.trans (div_le_div_of_nonneg_right hw hΔ'.le)
    rw [mul_div_assoc]; linarith
  have hso := second_order T
  rw [hso]
  have h0 := hb.1
  calc |⟪Ω, B Ω⟫ - 2 * ⟪Ω₁, (H₀ + V) Ω₁ - Eg • Ω₁⟫ - ⟪Ω₀, B Ω₀⟫|
      = |(⟪Ω, B Ω⟫ - ⟪Ω₀, B Ω₀⟫) - 2 * ⟪Ω₁, (H₀ + V) Ω₁ - Eg • Ω₁⟫| := by ring_nf
    _ ≤ |⟪Ω, B Ω⟫ - ⟪Ω₀, B Ω₀⟫| + |2 * ⟪Ω₁, (H₀ + V) Ω₁ - Eg • Ω₁⟫| := abs_sub _ _
    _ ≤ (4 + ‖φ‖) * ‖φ‖ * ‖B Ω₀‖ + 2 * MA / Δ' := by
        gcongr
        rw [abs_of_nonneg (by linarith)]; exact hcorr
    _ = _ := by ring

end QEG.PaperV.GroundPerturbation
