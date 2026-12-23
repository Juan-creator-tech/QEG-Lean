module

public import QEG.PaperI.FirstCause
public import QEG.Unification.DerivativeGrading

/-!
# The joint response of the metric and the phase connection, read in the one world

**Starting point**: the postulate `World.SingleSubstrate` of Paper I and its schema of description
(`QEG.PaperI.ratioWorld`: a description omits the way of presenting the same recorded distinctions and a common
scale).

A local response of the configuration `(G, a)` at a point is a function `𝓛` of the metric, of the phase
connection and its first symmetrized derivative, and of the covariant derivatives `∇^k f` and `∇^k Riem`
(`JPt`). Two presentations record the same distinctions when they differ by a relabelling of the chart
(`JPt.relab`) or by a change of phase origin (`JPt.twist`); a refinement of the chart by a factor `t`
multiplies a quantity with `j` derivatives by `t^j` (`JPt.refine`, the canonical grade of Section 5.1).

From the postulate: the response is natural (`dens_natural`), it does not see the phase origin, so the
connection enters only through `f` (`dens_phase`), and its refinement ratios agree (`dens_ratio`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperI QEG.PaperII QEG.Unification.Grading

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Covariant tensors of rank `r`, in components. -/
abbrev Ten (r : ℕ) := (Fin r → Fin 4) → ℝ

/-- **The pullback of a covariant tensor** along the linear change of chart `B`. -/
def pb {r : ℕ} (B : M4) : Ten r →ₗ[ℝ] Ten r where
  toFun T := fun I => ∑ J : Fin r → Fin 4, (∏ i, B (J i) (I i)) * T J
  map_add' T S := by funext I; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    funext I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem pb_apply {r : ℕ} (B : M4) (T : Ten r) (I : Fin r → Fin 4) :
    pb B T I = ∑ J : Fin r → Fin 4, (∏ i, B (J i) (I i)) * T J := rfl

/-- The covariant jets of the curvatures: `∇^k f` and `∇^k Riem`, `k < N + 2`. -/
abbrev Jets (N : ℕ) := (∀ k : Fin (N + 2), Ten ((k : ℕ) + 2)) × (∀ k : Fin (N + 2), Ten ((k : ℕ) + 4))

/-- The pullback of the jets. -/
def pbJ {N : ℕ} (B : M4) (j : Jets N) : Jets N := (fun k => pb B (j.1 k), fun k => pb B (j.2 k))

/-- **The refinement of the jets**: `∇^k f` carries `k + 1` derivatives and `∇^k Riem` carries `k + 2`. -/
def wt {N : ℕ} (t : ℝ) (j : Jets N) : Jets N :=
  (fun k => t ^ ((k : ℕ) + 1) • j.1 k, fun k => t ^ ((k : ℕ) + 2) • j.2 k)

/-- Symmetric matrices, the values of the symmetrized derivative of the connection. -/
def SymM : Submodule ℝ M4 where
  carrier := {s | sᵀ = s}
  add_mem' := by intro a b ha hb; show (a + b)ᵀ = a + b; rw [transpose_add, ha, hb]
  zero_mem' := transpose_zero
  smul_mem' := by intro c a ha; show (c • a)ᵀ = c • a; rw [transpose_smul, ha]

/-- **A presentation of the joint configuration at a point**: the metric `G`, the phase connection `a`, its symmetrized
first derivative (the antisymmetric part is `f`), and the covariant jets of `f` and of the curvature. -/
structure JPt (N : ℕ) where
  g : M4
  pot : Fin 4 → ℝ
  sdp : SymM
  jets : Jets N

namespace JPt

variable {N : ℕ}

/-- A linear relabelling of the chart. -/
def relab (B : M4) (p : JPt N) : JPt N where
  g := Bᵀ * p.g * B
  pot := Bᵀ *ᵥ p.pot
  sdp := ⟨Bᵀ * p.sdp.1 * B, by
    have h : (p.sdp.1)ᵀ = p.sdp.1 := p.sdp.2
    show (Bᵀ * p.sdp.1 * B)ᵀ = _
    rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]⟩
  jets := pbJ B p.jets

/-- **A change of phase origin** `ϑ`: at the point `a ↦ a + dϑ`, and its symmetrized derivative changes by the Hessian of `ϑ`;
`f` and its derivatives do not change. -/
def twist (ξ : Fin 4 → ℝ) (σ : SymM) (p : JPt N) : JPt N := ⟨p.g, p.pot + ξ, p.sdp + σ, p.jets⟩

/-- A refinement of the chart. -/
def refine (t : ℝ) (p : JPt N) : JPt N := ⟨p.g, p.pot, t • p.sdp, wt t p.jets⟩

/-- **The presentations of the same recorded distinctions**: a relabelling that preserves the orientation, or a change of
phase origin. -/
inductive Same : JPt N → JPt N → Prop
  | relab (B : M4) (hB : 0 < B.det) (p : JPt N) : Same p (p.relab B)
  | twist (ξ : Fin 4 → ℝ) (σ : SymM) (p : JPt N) : Same p (p.twist ξ σ)

end JPt

/-- The joint response as a kind of reading of the carrier. -/
def jointKind {N : ℕ} (𝓛 : JPt N → ℝ) : Kind where
  P := JPt N
  val := 𝓛
  same := JPt.Same
  scaled t p q := q = p.refine t

/-- The world of the joint response. -/
noncomputable abbrev jointWorld (Bearer : Type) {N : ℕ} (𝓛 : JPt N → ℝ) : World :=
  ratioWorld Bearer fun _ : Unit => jointKind 𝓛

section

variable {Bearer : Type} {N : ℕ} {𝓛 : JPt N → ℝ} (h : (jointWorld Bearer 𝓛).SingleSubstrate)
include h

/-- **The joint response is natural**, from the postulate. -/
theorem dens_natural (B : M4) (hB : 0 < B.det) (p : JPt N) : 𝓛 (p.relab B) = 𝓛 p :=
  val_same h () (a := (p : (jointKind 𝓛).P)) (b := p.relab B) (JPt.Same.relab B hB p)

/-- **The phase origin is not read**, from the postulate: the connection enters only through `f` and its derivatives. -/
theorem dens_phase (p : JPt N) : 𝓛 p = 𝓛 ⟨p.g, 0, 0, p.jets⟩ := by
  have h1 := val_same h () (a := (p : (jointKind 𝓛).P)) (b := p.twist (-p.pot) (-p.sdp)) (JPt.Same.twist _ _ p)
  rw [show p.twist (-p.pot) (-p.sdp) = ⟨p.g, 0, 0, p.jets⟩ by simp [JPt.twist]] at h1
  exact h1.symm

/-- **The refinement ratios agree**, from the postulate: no grade is recorded besides that of the response itself. -/
theorem dens_ratio (t : ℝ) (ht : 0 < t) (p q : JPt N) : 𝓛 (p.refine t) * 𝓛 q = 𝓛 (q.refine t) * 𝓛 p :=
  val_scaled h () ht (a := (p : (jointKind 𝓛).P)) (a' := p.refine t) (b := (q : (jointKind 𝓛).P)) (b' := q.refine t) rfl rfl

/-- **The response has one refinement character**: a factor `χ(t)` common to the metric and the phase, from the postulate. -/
theorem dens_character (hne : ∃ p, 𝓛 p ≠ 0) : ∃ χ : ℝ → ℝ, ∀ t, 0 < t → ∀ p, 𝓛 (p.refine t) = χ t * 𝓛 p := by
  obtain ⟨q, hq⟩ := hne
  refine ⟨fun t => 𝓛 (q.refine t) / 𝓛 q, fun t ht p => ?_⟩
  have := dens_ratio h t ht p q
  field_simp
  linarith

end

/-! ### Sums over components -/

theorem sum_ten_succ {r : ℕ} (F : (Fin (r + 1) → Fin 4) → ℝ) :
    ∑ J, F J = ∑ a : Fin 4, ∑ J : Fin r → Fin 4, F (Fin.cons a J) := by
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => Fin 4).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_ten_zero (F : (Fin 0 → Fin 4) → ℝ) : ∑ J, F J = F ![] := by
  rw [Fintype.sum_unique]; exact congrArg F (Subsingleton.elim _ _)

theorem sum_ten_two (F : (Fin 2 → Fin 4) → ℝ) : ∑ J, F J = ∑ a, ∑ b, F ![a, b] := by
  simp only [sum_ten_succ, sum_ten_zero]; rfl

theorem sum_ten_three (F : (Fin 3 → Fin 4) → ℝ) : ∑ J, F J = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  simp only [sum_ten_succ, sum_ten_zero]; rfl

theorem sum_ten_four (F : (Fin 4 → Fin 4) → ℝ) : ∑ J, F J = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  simp only [sum_ten_succ, sum_ten_zero]; rfl

theorem pb_two (B : M4) (T : Ten 2) (i j : Fin 4) : pb B T ![i, j] = ∑ a, ∑ b, B a i * B b j * T ![a, b] := by
  rw [pb_apply, sum_ten_two]; simp [Fin.prod_univ_two]

theorem pb_three (B : M4) (T : Ten 3) (i j k : Fin 4) :
    pb B T ![i, j, k] = ∑ a, ∑ b, ∑ c, B a i * B b j * B c k * T ![a, b, c] := by
  rw [pb_apply, sum_ten_three]; simp [Fin.prod_univ_three]

theorem pb_four (B : M4) (T : Ten 4) (i j k l : Fin 4) :
    pb B T ![i, j, k, l] = ∑ a, ∑ b, ∑ c, ∑ d, B a i * B b j * B c k * B d l * T ![a, b, c, d] := by
  rw [pb_apply, sum_ten_four]; simp [Fin.prod_univ_four]

/-- Pullbacks compose. -/
theorem pb_mul {r : ℕ} (A B : M4) (T : Ten r) : pb (A * B) T = pb B (pb A T) := by
  funext I
  simp only [pb_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem pb_one {r : ℕ} (T : Ten r) : pb 1 T = T := by
  funext I
  rw [pb_apply, Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hJ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.one_apply_ne hi]), zero_mul]
  · simp

end QEG.Unification.Chain
