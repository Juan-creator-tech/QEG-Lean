module

public import QEG.Derived

@[expose] public section

/-!
# The Fierz–Pauli coefficients in any dimension and any symmetric metric

With `M = G⁻¹` symmetric, `H` a symmetric tensor, `k` a covector and the four
invariants `I₁ = k² tr(MHMH)`, `I₂ = (Hu)·M(Hu)`, `I₃ = (u·Hu) tr(MH)`,
`I₄ = k² tr(MH)²` (`u = Mk`), the relabelling `δH = k ⊗ ξ + ξ ⊗ k` changes
`a₁I₁ + a₂I₂ + a₃I₃ + a₄I₄` at first order by
`(4a₁+2a₂) k² (ξ·MHMk) + (2a₂+2a₃)(u·Hu)(ξ·u) + (2a₃+4a₄) k² tr(MH)(ξ·u)`
(`firstVar_general`), in any dimension. Hence the Fierz–Pauli combination
`(-1, 2, -2, 1)` is relabelling invariant for every metric (`fp_invariant_general`),
and in the null coordinates of Proposition 7.2, for every `D ≥ 3`, it is the only one
(`fp_unique_null`).
-/

namespace QEG.FPGeneral

open Matrix


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem vmv_mulVec (a b v : ι → ℝ) : vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  funext i; simp [vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring

theorem trace_mul_vmv (A : Matrix ι ι ℝ) (a b : ι → ℝ) : trace (A * vecMulVec a b) = b ⬝ᵥ (A *ᵥ a) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; simp only [vecMulVec_apply]; ring

theorem dot_sym (S : Matrix ι ι ℝ) (hS : Sᵀ = S) (u v : ι → ℝ) : u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]


variable (M : Matrix ι ι ℝ)

def k2 (k : ι → ℝ) : ℝ := k ⬝ᵥ (M *ᵥ k)
def I1 (k : ι → ℝ) (H : Matrix ι ι ℝ) : ℝ := k2 M k * trace (M * H * M * H)
def I2 (k : ι → ℝ) (H : Matrix ι ι ℝ) : ℝ := (H *ᵥ (M *ᵥ k)) ⬝ᵥ (M *ᵥ (H *ᵥ (M *ᵥ k)))
def I3 (k : ι → ℝ) (H : Matrix ι ι ℝ) : ℝ := ((M *ᵥ k) ⬝ᵥ (H *ᵥ (M *ᵥ k))) * trace (M * H)
def I4 (k : ι → ℝ) (H : Matrix ι ι ℝ) : ℝ := k2 M k * trace (M * H) ^ 2
def gaugeM (k ξ : ι → ℝ) : Matrix ι ι ℝ := vecMulVec k ξ + vecMulVec ξ k

variable {M}

theorem pol1 (hM : Mᵀ = M) (k ξ : ι → ℝ) (H : Matrix ι ι ℝ) (hH : Hᵀ = H) :
    I1 M k (H + gaugeM k ξ) - I1 M k H - I1 M k (gaugeM k ξ) =
      4 * k2 M k * (ξ ⬝ᵥ (M *ᵥ (H *ᵥ (M *ᵥ k)))) := by
  unfold I1
  have hc : trace (M * gaugeM k ξ * M * H) = trace (M * H * M * gaugeM k ξ) := by
    rw [show M * gaugeM k ξ * M * H = (M * gaugeM k ξ) * (M * H) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show M * H * (M * gaugeM k ξ) = M * H * M * gaugeM k ξ by
        simp [Matrix.mul_assoc]]
  have hP : trace (M * H * M * gaugeM k ξ) = 2 * (ξ ⬝ᵥ (M *ᵥ (H *ᵥ (M *ᵥ k)))) := by
    unfold gaugeM
    rw [Matrix.mul_add, Matrix.trace_add, trace_mul_vmv, trace_mul_vmv]
    have hsymP : (M * H * M)ᵀ = M * H * M := by
      simp [Matrix.transpose_mul, hM, hH, Matrix.mul_assoc]
    rw [dot_sym (M * H * M) hsymP k ξ]
    simp only [← Matrix.mulVec_mulVec]
    ring
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  rw [hc, hP]
  ring

theorem gauge_mulVec (k ξ v : ι → ℝ) : gaugeM k ξ *ᵥ v = (ξ ⬝ᵥ v) • k + (k ⬝ᵥ v) • ξ := by
  unfold gaugeM; rw [Matrix.add_mulVec, vmv_mulVec, vmv_mulVec]

theorem pol2 (hM : Mᵀ = M) (k ξ : ι → ℝ) (H : Matrix ι ι ℝ) :
    I2 M k (H + gaugeM k ξ) - I2 M k H - I2 M k (gaugeM k ξ) =
      2 * (ξ ⬝ᵥ (M *ᵥ k)) * ((M *ᵥ k) ⬝ᵥ (H *ᵥ (M *ᵥ k))) +
        2 * k2 M k * (ξ ⬝ᵥ (M *ᵥ (H *ᵥ (M *ᵥ k)))) := by
  unfold I2
  set u := M *ᵥ k
  set g := gaugeM k ξ
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  have hs : (g *ᵥ u) ⬝ᵥ (M *ᵥ (H *ᵥ u)) = (H *ᵥ u) ⬝ᵥ (M *ᵥ (g *ᵥ u)) := dot_sym M hM _ _
  rw [hs]
  have hgu : g *ᵥ u = (ξ ⬝ᵥ u) • k + (k ⬝ᵥ u) • ξ := gauge_mulVec k ξ u
  rw [hgu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : (H *ᵥ u) ⬝ᵥ (M *ᵥ k) = u ⬝ᵥ (H *ᵥ u) := by
    rw [show M *ᵥ k = u from rfl, dotProduct_comm]
  have h2 : (H *ᵥ u) ⬝ᵥ (M *ᵥ ξ) = ξ ⬝ᵥ (M *ᵥ (H *ᵥ u)) := dot_sym M hM _ _
  rw [h1, h2]
  unfold k2
  ring

theorem pol3 (k ξ : ι → ℝ) (H : Matrix ι ι ℝ) (hM : Mᵀ = M) :
    I3 M k (H + gaugeM k ξ) - I3 M k H - I3 M k (gaugeM k ξ) =
      2 * k2 M k * (ξ ⬝ᵥ (M *ᵥ k)) * trace (M * H) +
        2 * ((M *ᵥ k) ⬝ᵥ (H *ᵥ (M *ᵥ k))) * (ξ ⬝ᵥ (M *ᵥ k)) := by
  unfold I3
  set u := M *ᵥ k
  have hgu : gaugeM k ξ *ᵥ u = (ξ ⬝ᵥ u) • k + (k ⬝ᵥ u) • ξ := gauge_mulVec k ξ u
  have htr : trace (M * gaugeM k ξ) = 2 * (ξ ⬝ᵥ u) := by
    unfold gaugeM
    rw [Matrix.mul_add, Matrix.trace_add, trace_mul_vmv, trace_mul_vmv, dot_sym M hM k ξ]; ring
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.mul_add, Matrix.trace_add, hgu, htr,
    dotProduct_smul, smul_eq_mul]
  have h1 : u ⬝ᵥ k = k ⬝ᵥ u := dotProduct_comm _ _
  have h2 : u ⬝ᵥ ξ = ξ ⬝ᵥ u := dotProduct_comm _ _
  rw [h1, h2]
  unfold k2
  ring

theorem pol4 (k ξ : ι → ℝ) (H : Matrix ι ι ℝ) (hM : Mᵀ = M) :
    I4 M k (H + gaugeM k ξ) - I4 M k H - I4 M k (gaugeM k ξ) =
      4 * k2 M k * trace (M * H) * (ξ ⬝ᵥ (M *ᵥ k)) := by
  unfold I4
  have htr : trace (M * gaugeM k ξ) = 2 * (ξ ⬝ᵥ (M *ᵥ k)) := by
    unfold gaugeM
    rw [Matrix.mul_add, Matrix.trace_add, trace_mul_vmv, trace_mul_vmv, dot_sym M hM k ξ]; ring
  rw [Matrix.mul_add, Matrix.trace_add, htr]
  ring


/-- The general quadratic action. -/
def Lgen (a : Fin 4 → ℝ) (k : ι → ℝ) (H : Matrix ι ι ℝ) : ℝ :=
  a 0 * I1 M k H + a 1 * I2 M k H + a 2 * I3 M k H + a 3 * I4 M k H

/-- **The variation identity in any dimension.** -/
theorem firstVar_general (hM : Mᵀ = M) (a : Fin 4 → ℝ) (k ξ : ι → ℝ) (H : Matrix ι ι ℝ)
    (hH : Hᵀ = H) :
    Lgen (M := M) a k (H + gaugeM k ξ) - Lgen (M := M) a k H - Lgen (M := M) a k (gaugeM k ξ) =
      (4 * a 0 + 2 * a 1) * (k2 M k * (ξ ⬝ᵥ (M *ᵥ (H *ᵥ (M *ᵥ k))))) +
      (2 * a 1 + 2 * a 2) * (((M *ᵥ k) ⬝ᵥ (H *ᵥ (M *ᵥ k))) * (ξ ⬝ᵥ (M *ᵥ k))) +
      (2 * a 2 + 4 * a 3) * (k2 M k * trace (M * H) * (ξ ⬝ᵥ (M *ᵥ k))) := by
  have e1 := pol1 hM k ξ H hH
  have e2 := pol2 hM k ξ H
  have e3 := pol3 k ξ H hM
  have e4 := pol4 k ξ H hM
  unfold Lgen
  linear_combination a 0 * e1 + a 1 * e2 + a 2 * e3 + a 3 * e4

/-- **The Fierz–Pauli action is relabelling invariant for every symmetric metric, in
every dimension.** -/
theorem fp_invariant_general (hM : Mᵀ = M) (c : ℝ) (k ξ : ι → ℝ) (H : Matrix ι ι ℝ)
    (hH : Hᵀ = H) :
    Lgen (M := M) ![-c, 2 * c, -2 * c, c] k (H + gaugeM k ξ) =
      Lgen (M := M) ![-c, 2 * c, -2 * c, c] k H + Lgen (M := M) ![-c, 2 * c, -2 * c, c] k (gaugeM k ξ) := by
  have h0 : Lgen (M := M) ![-c, 2 * c, -2 * c, c] k (H + gaugeM k ξ) -
      Lgen (M := M) ![-c, 2 * c, -2 * c, c] k H -
      Lgen (M := M) ![-c, 2 * c, -2 * c, c] k (gaugeM k ξ) = 0 := by
    rw [firstVar_general hM _ k ξ H hH]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    ring
  linarith

end QEG.FPGeneral

namespace QEG.FPGeneral

open Matrix QEG.TT

variable {n : ℕ}

/-- The null-coordinate metric of Proposition 7.2 as a matrix. -/
def Gm (n : ℕ) : Matrix (Idx n) (Idx n) ℝ := Matrix.of G

theorem Gm_symm : (Gm n)ᵀ = Gm n := by
  ext μ ν
  rcases μ with a | A <;> rcases ν with b | B <;> simp [Gm, G, Matrix.transpose_apply, eq_comm]

/-- The unit covector or vector along a null-coordinate index. -/
def ev (μ : Idx n) : Idx n → ℝ := fun ν => if ν = μ then 1 else 0

/-- **Uniqueness of the Fierz–Pauli coefficients in null coordinates, any `D ≥ 3`.**
If the first variation vanishes for every symmetric `H`, every `k` and every `ξ`, then
`(a₁, a₂, a₃, a₄)` is a multiple of `(-1, 2, -2, 1)`. -/
theorem fp_unique_null (a : Fin 4 → ℝ)
    (h : ∀ (k ξ : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      Lgen (M := Gm n) a k (H + gaugeM k ξ) - Lgen (M := Gm n) a k H -
        Lgen (M := Gm n) a k (gaugeM k ξ) = 0) :
    a 0 = -a 3 ∧ a 1 = 2 * a 3 ∧ a 2 = -2 * a 3 := by
  classical
  have hM := (Gm_symm (n := n))
  let p : Idx n := .inl 0
  let m : Idx n := .inl 1
  -- test 1: k = dx⁺, ξ = e₋, H = e₋₋
  let H1 : Matrix (Idx n) (Idx n) ℝ := Matrix.of fun μ ν => ev m μ * ev m ν
  -- tests 2 and 3: k = dx⁺ + dx⁻, ξ = e₋, H = e₊₊ and H = e₊₋ + e₋₊
  let H2 : Matrix (Idx n) (Idx n) ℝ := Matrix.of fun μ ν => ev p μ * ev p ν
  let H3 : Matrix (Idx n) (Idx n) ℝ := Matrix.of fun μ ν => ev p μ * ev m ν + ev m μ * ev p ν
  have s1 : H1ᵀ = H1 := by ext μ ν; simp [H1, mul_comm]
  have s2 : H2ᵀ = H2 := by ext μ ν; simp [H2, mul_comm]
  have s3 : H3ᵀ = H3 := by ext μ ν; simp [H3]; ring
  have t1 := h (ev p) (ev m) H1 s1
  have t2 := h (fun μ => ev p μ + ev m μ) (ev m) H2 s2
  have t3 := h (fun μ => ev p μ + ev m μ) (ev m) H3 s3
  rw [firstVar_general hM a _ _ _ s1] at t1
  rw [firstVar_general hM a _ _ _ s2] at t2
  rw [firstVar_general hM a _ _ _ s3] at t3
  simp [k2, Gm, G, H1, H2, H3, ev, p, m, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two] at t1 t2 t3
  norm_num at t2 t3
  refine ⟨by linarith, by linarith, by linarith⟩

end QEG.FPGeneral

namespace QEG.FPGeneral

open Matrix QEG.TT

/-- **The action of Proposition 7.2 is the Fierz–Pauli action.** In null coordinates, the
general action with the unique invariant coefficients `(-1, 2, -2, 1)` (`fp_unique_null`)
is the action `LFP` whose variation gives the Euler symbol (`fp_polarization`). -/
theorem lgen_eq_LFP {n : ℕ} (κ : ℝ) (h : Idx n → Idx n → ℝ) (hs : Symm h) :
    Lgen (M := Gm n) ![-1, 2, -2, 1] (kl κ) (Matrix.of h) = LFP κ h := by
  rw [fp_null κ h hs]
  simp [Lgen, I1, I2, I3, I4, k2, Gm, G, kl, Matrix.mulVec, dotProduct, Matrix.trace,
    Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [hs (.inl 1) (.inl 0)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, sq]
  ring_nf
  have e1 : ∀ x, h (.inr x) (.inl 1) = h (.inl 1) (.inr x) := fun x => hs _ _
  simp only [e1, Finset.mul_sum]
  ring_nf

end QEG.FPGeneral
