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
