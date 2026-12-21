module

public import QEG.Helicity

/-!
# Paper I, Proposition «Frequency complex structure and the two helicity planes»: the remaining
items

In a `g₀`-orthonormal basis of `W` with Darboux coordinates (`QEG.Helicity`):

* `helicity_graph`: `Γ_± = {p = ± M_A ω_A I₊ q}`;
* `omega_on_helicity`: `Ω_A|_{Γ_±} = ± 2 ω_⊥` with `ω_⊥(u,v) = M_A ω_A det(u,v)` the area form of
  `(W, g_J)`, `g_J = M_A ω_A g₀`;
* `quarter_turn_unique`: `I₊` is the unique endomorphism with `ω_⊥(u,v) = g_J(I₊u, v)`.
-/

@[expose] public section

namespace QEG.Helicity

variable {m ω : ℝ}

/-- **The helicity planes are the graphs `p = ± M_A ω_A I₊ q`.** -/
theorem helicity_graph (hm : m ≠ 0) (hω : ω ≠ 0) (x : Z) :
    (x ∈ Γp m ω ↔ x 2 = -(m * ω) * x 1 ∧ x 3 = (m * ω) * x 0) ∧
    (x ∈ Γm m ω ↔ x 2 = (m * ω) * x 1 ∧ x 3 = -(m * ω) * x 0) := by
  have hmω : m * ω ≠ 0 := mul_ne_zero hm hω
  constructor
  · constructor
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [Kp, Jf] at h0 h1
      field_simp at h0 h1
      constructor <;> linarith
    · rintro ⟨h2, h3⟩
      funext i; fin_cases i <;> simp [Kp, Jf, h2, h3] <;> field_simp <;> ring
  · constructor
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [Kp, Jf] at h0 h1
      field_simp at h0 h1
      constructor <;> linarith
    · rintro ⟨h2, h3⟩
      funext i; fin_cases i <;> simp [Kp, Jf, h2, h3] <;> field_simp <;> ring

/-- The area form of `(W, g_J)`, `g_J = M_A ω_A g₀`, on configuration components. -/
def areaJ (m ω : ℝ) (u v : Fin 2 → ℝ) : ℝ := m * ω * (u 0 * v 1 - u 1 * v 0)

/-- **`Ω_A|_{Γ_±} = ± 2 ω_⊥`.** -/
theorem omega_on_helicity (hm : m ≠ 0) (hω : ω ≠ 0) (x y : Z) :
    (x ∈ Γp m ω → y ∈ Γp m ω → Ω x y = 2 * areaJ m ω ![x 0, x 1] ![y 0, y 1]) ∧
    (x ∈ Γm m ω → y ∈ Γm m ω → Ω x y = -2 * areaJ m ω ![x 0, x 1] ![y 0, y 1]) := by
  refine ⟨fun hx hy => ?_, fun hx hy => ?_⟩
  · obtain ⟨hx2, hx3⟩ := ((helicity_graph hm hω x).1).mp hx
    obtain ⟨hy2, hy3⟩ := ((helicity_graph hm hω y).1).mp hy
    simp only [Ω, areaJ, hx2, hx3, hy2, hy3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring
  · obtain ⟨hx2, hx3⟩ := ((helicity_graph hm hω x).2).mp hx
    obtain ⟨hy2, hy3⟩ := ((helicity_graph hm hω y).2).mp hy
    simp only [Ω, areaJ, hx2, hx3, hy2, hy3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring

/-- **The positive quarter-turn is unique.** An endomorphism `J` of the oriented Euclidean plane
`(W, g_J)` with `ω_⊥(u,v) = g_J(J u, v)` for all `u, v` is `I₊ (v₁, v₂) = (−v₂, v₁)`. -/
theorem quarter_turn_unique (hm : m ≠ 0) (hω : ω ≠ 0) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (hJ : ∀ u v : Fin 2 → ℝ, areaJ m ω u v = m * ω * ∑ i, (Matrix.mulVec J u) i * v i) :
    J = !![0, -1; 1, 0] := by
  have hmω : m * ω ≠ 0 := mul_ne_zero hm hω
  have hent : ∀ i j, areaJ m ω (Pi.single j 1) (Pi.single i 1) = m * ω * J i j := by
    intro i j
    rw [hJ]
    congr 1
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  ext i j
  have h := hent i j
  fin_cases i <;> fin_cases j <;> simp [areaJ, Pi.single_apply] at h ⊢ <;>
    first
    | tauto
    | (have := mul_left_cancel₀ hmω (h.symm.trans (by ring : m * ω = m * ω * 1)); linarith)
    | (have := mul_left_cancel₀ hmω (h.symm.trans (by ring : -(m * ω) = m * ω * (-1))); linarith)

end QEG.Helicity
