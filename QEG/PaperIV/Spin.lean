module

public import Mathlib
public import QEG.PaperIV.ChargedPlane

/-!
# Paper IV, Section 6: spin, chirality and rotation characters

* Pauli algebra and the Clifford square root of the Lorentzian scalar symbol:
  `pauli_anticomm`, `clifford`, `symbol_square_general`, `symbol_square`, `dirac_factor`.
* Pauli square of the kinetic momentum and the gyromagnetic factor `g = 2`:
  `pauli_square`, `gyromagnetic`.
* Half-angle spinor rotation, its adjoint action and the `2π` sign:
  `spinU_add`, `spinU_zero`, `spinU_two_pi`, `spinU_adjoint`, `tensor_two_pi`.
* Gauge covariance, invariance of the bilinear density and the vector current:
  `gauge_covariance`, `gauge_bilinear`, `vector_current`.
-/

@[expose] public section

open Matrix Complex

namespace QEG.PaperIV

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -I; I, 0]
  | 2 => !![1, 0; 0, -1]

theorem pauli_anticomm (a b : Fin 3) :
    pauli a * pauli b + pauli b * pauli a = (if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> simp [I_sq] <;> norm_num

/-- Dirac matrices in block form on `ℂ² ⊕ ℂ²`. -/
def diracγ : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => fromBlocks 1 0 0 (-1)
  | 1 => fromBlocks 0 (pauli 0) (-pauli 0) 0
  | 2 => fromBlocks 0 (pauli 1) (-pauli 1) 0
  | 3 => fromBlocks 0 (pauli 2) (-pauli 2) 0

def minkη (μ ν : Fin 4) : ℂ := if μ = ν then (if μ = 0 then 1 else -1) else 0

theorem clifford (μ ν : Fin 4) :
    diracγ μ * diracγ ν + diracγ ν * diracγ μ = (2 * minkη μ ν) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  have hb : ∀ a b : Fin 3, fromBlocks 0 (pauli a) (-pauli a) 0 * fromBlocks 0 (pauli b) (-pauli b) 0
      + fromBlocks 0 (pauli b) (-pauli b) 0 * fromBlocks 0 (pauli a) (-pauli a) 0
      = fromBlocks (-(pauli a * pauli b + pauli b * pauli a)) 0 0 (-(pauli a * pauli b + pauli b * pauli a)) := by
    intro a b
    simp only [fromBlocks_multiply, fromBlocks_add]
    congr 1 <;> simp <;> abel
  have h0 : ∀ a : Fin 3, (fromBlocks 1 0 0 (-1) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks 0 (pauli a) (-pauli a) 0 + fromBlocks 0 (pauli a) (-pauli a) 0 * fromBlocks 1 0 0 (-1) = 0 := by
    intro a
    simp only [fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero]
    congr 1 <;> simp
  have hd : ∀ a b : Fin 3, a ≠ b → pauli a * pauli b + pauli b * pauli a = 0 := by
    intro a b h; rw [pauli_anticomm, if_neg h, zero_smul]
  have hs : ∀ a : Fin 3, pauli a * pauli a + pauli a * pauli a = (2 : ℂ) • 1 := by
    intro a; rw [pauli_anticomm, if_pos rfl]
  have hm : (-((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = (2 * -1 : ℂ) • 1 := by
    rw [mul_neg, mul_one, neg_smul]
  fin_cases μ <;> fin_cases ν <;> simp only [diracγ, minkη] <;>
    first
    | (rw [h0]; simp)
    | (rw [add_comm, h0]; simp)
    | (rw [hb, hd _ _ (by decide)]; simp)
    | (rw [hb, hs, hm, ← fromBlocks_one, fromBlocks_smul]; simp)
    | (rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_multiply, fromBlocks_add]; norm_num [two_smul])

theorem symbol_square_general {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} (g : Fin k → A)
    (e : Fin k → Fin k → ℂ)
    (hg : ∀ μ ν, g μ * g ν + g ν * g μ = (2 * e μ ν) • (1 : A)) (ξ : Fin k → ℂ) :
    (∑ μ, ξ μ • g μ) * (∑ μ, ξ μ • g μ) = (∑ μ, ∑ ν, e μ ν * ξ μ * ξ ν) • (1 : A) := by
  set S := (∑ μ, ξ μ • g μ) * (∑ μ, ξ μ • g μ)
  have hS : S = ∑ μ, ∑ ν, (ξ μ * ξ ν) • (g μ * g ν) := by
    simp only [S, Finset.sum_mul_sum, smul_mul_smul_comm]
  have hS' : S = ∑ μ, ∑ ν, (ξ μ * ξ ν) • (g ν * g μ) := by
    rw [hS, Finset.sum_comm]; simp only [mul_comm (ξ _) (ξ _)]
  have h2 : (2 : ℂ) • S = (2 : ℂ) • ((∑ μ, ∑ ν, e μ ν * ξ μ * ξ ν) • (1 : A)) := by
    rw [two_smul]
    conv_lhs => arg 1; rw [hS]
    conv_lhs => arg 2; rw [hS']
    rw [← Finset.sum_add_distrib, smul_smul, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← smul_add, hg, smul_smul]
    congr 1; ring
  exact smul_right_injective A (two_ne_zero : (2 : ℂ) ≠ 0) h2

def sdot {R : Type*} [Ring R] [Algebra ℂ R] (p : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![p 2, p 0 - I • p 1; p 0 + I • p 1, -p 2]

theorem pauli_square {R : Type*} [Ring R] [Algebra ℂ R] (p : Fin 3 → R) :
    sdot p * sdot p =
      diagonal (fun _ => p 0 * p 0 + p 1 * p 1 + p 2 * p 2) +
      sdot (fun k => I • (if k = 0 then p 1 * p 2 - p 2 * p 1
        else if k = 1 then p 2 * p 0 - p 0 * p 2 else p 0 * p 1 - p 1 * p 0)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sdot, diagonal, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul, mul_sub, sub_mul,
      smul_smul, smul_sub, smul_add] <;>
    module

/-- Gyromagnetic factor: with `[π_j, π_k] = I c B_l` (cyclic), the Pauli square has the
spin term `-c pauli·B`. -/
theorem gyromagnetic {R : Type*} [Ring R] [Algebra ℂ R] (p B : Fin 3 → R) (c : ℂ)
    (h12 : p 0 * p 1 - p 1 * p 0 = (I * c) • B 2) (h23 : p 1 * p 2 - p 2 * p 1 = (I * c) • B 0)
    (h31 : p 2 * p 0 - p 0 * p 2 = (I * c) • B 1) :
    sdot p * sdot p = diagonal (fun _ => p 0 * p 0 + p 1 * p 1 + p 2 * p 2) - c • sdot B := by
  have hf : (fun k : Fin 3 => I • (if k = 0 then p 1 * p 2 - p 2 * p 1
        else if k = 1 then p 2 * p 0 - p 0 * p 2 else p 0 * p 1 - p 1 * p 0)) = fun k => (-c) • B k := by
    funext k; fin_cases k <;> simp [h12, h23, h31, smul_smul, ← mul_assoc, I_mul_I]
  have hs : sdot (fun k => (-c) • B k) = -(c • sdot B) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sdot, smul_sub, smul_add, smul_smul, mul_comm] <;> module
  rw [pauli_square, hf, hs, sub_eq_add_neg]

theorem dirac_factor {A : Type*} [Ring A] [Algebra ℂ A] (D : A) (a : ℂ) :
    (D + a • 1) * (D - a • 1) = D * D - (a * a) • 1 := by
  simp [mul_sub, add_mul, smul_smul]; abel

/-- Spinor rotation about the third axis, `exp(-I φ σ₃ / 2)`. -/
noncomputable def spinU (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (φ / 2) : ℂ) - Real.sin (φ / 2) * I, 0; 0, (Real.cos (φ / 2) : ℂ) + Real.sin (φ / 2) * I]

theorem U_add (φ ψ : ℝ) : spinU (φ + ψ) = spinU φ * spinU ψ := by
  have hc : Real.cos ((φ + ψ) / 2) = Real.cos (φ / 2) * Real.cos (ψ / 2) - Real.sin (φ / 2) * Real.sin (ψ / 2) := by
    rw [add_div, Real.cos_add]
  have hs : Real.sin ((φ + ψ) / 2) = Real.sin (φ / 2) * Real.cos (ψ / 2) + Real.cos (φ / 2) * Real.sin (ψ / 2) := by
    rw [add_div, Real.sin_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinU, Matrix.mul_apply, Fin.sum_univ_two, hc, hs] <;> ring_nf <;> simp [I_sq] <;> ring

theorem U_two_pi : spinU (2 * Real.pi) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinU, mul_div_cancel_left₀]

theorem U_zero : spinU 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinU]

lemma U_adjoint_core (c s : ℝ) (hcs : c * c + s * s = 1) (x : Fin 3 → ℝ) :
    !![(c : ℂ) - s * I, 0; 0, (c : ℂ) + s * I] * sdot (fun k => (x k : ℂ)) *
      (!![(c : ℂ) - s * I, 0; 0, (c : ℂ) + s * I])ᴴ =
      sdot (fun k => ((![(c ^ 2 - s ^ 2) * x 0 - (2 * s * c) * x 1, (2 * s * c) * x 0 + (c ^ 2 - s ^ 2) * x 1,
        x 2] k : ℝ) : ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sdot, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.ext_iff, sq] <;>
    first | (constructor <;> ring1) | (constructor <;> linear_combination (x 2) * hcs) | (constructor <;> linear_combination (-(x 2)) * hcs) | exact ⟨by linear_combination (x 2) * hcs, by ring1⟩ | exact ⟨by linear_combination (-(x 2)) * hcs, by ring1⟩ | exact ⟨by linear_combination (x 2) * hcs, by linear_combination (x 2) * hcs⟩

/-- `spinU(φ)` rotates the Pauli vector by `φ` about the third axis. -/
theorem U_adjoint (φ : ℝ) (x : Fin 3 → ℝ) :
    spinU φ * sdot (fun k => (x k : ℂ)) * (spinU φ)ᴴ =
      sdot (fun k => ((![Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1,
        x 2] k : ℝ) : ℂ)) := by
  have hφ : 2 * (φ / 2) = φ := by ring
  have hcs := Real.cos_sq_add_sin_sq (φ / 2)
  have hcos : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    have h := Real.cos_two_mul (φ / 2); rw [hφ] at h; linear_combination h + hcs
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have h := Real.sin_two_mul (φ / 2); rw [hφ] at h; exact h
  rw [hcos, hsin]
  exact U_adjoint_core _ _ (by nlinarith [hcs]) x

/-- Gauge covariance of the minimal covariant derivative `D = d - I κ A`. -/
theorem gauge_covariance {ψ : ℝ → ℂ} {θ : ℝ → ℝ} {x : ℝ} {dψ : ℂ} {dθ : ℝ} (κ a : ℝ)
    (hψ : HasDerivAt ψ dψ x) (hθ : HasDerivAt θ dθ x) :
    ∃ d, HasDerivAt (fun y => exp (I * κ * θ y) * ψ y) d x ∧
      d - I * κ * (a + dθ) * (exp (I * κ * θ x) * ψ x) = exp (I * κ * θ x) * (dψ - I * κ * a * ψ x) := by
  have hθc : HasDerivAt (fun y => ((θ y : ℝ) : ℂ)) (dθ : ℂ) x := hθ.ofReal_comp
  have he : HasDerivAt (fun y => exp (I * κ * θ y)) (exp (I * κ * θ x) * (I * κ * dθ)) x :=
    (hθc.const_mul (I * κ)).cexp
  refine ⟨_, he.mul hψ, ?_⟩
  ring

lemma conj_exp_mul (t : ℝ) : (starRingEnd ℂ) (exp (I * t)) * exp (I * t) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]; simp

/-- The bilinear density `ψ̄ (D ψ)` is gauge invariant. -/
theorem gauge_bilinear (κ t : ℝ) (ψ Dψ : ℂ) :
    (starRingEnd ℂ) (exp (I * κ * t) * ψ) * (exp (I * κ * t) * Dψ) = (starRingEnd ℂ) ψ * Dψ := by
  have := conj_exp_mul (κ * t)
  rw [map_mul]; push_cast at this ⊢
  calc _ = ((starRingEnd ℂ) (exp (I * (κ * t))) * exp (I * (κ * t))) * ((starRingEnd ℂ) ψ * Dψ) := by
        rw [show I * κ * t = I * (κ * t) by ring]; ring
    _ = _ := by rw [this, one_mul]

/-- The current is the derivative of the action density with respect to the connection. -/
theorem vector_current (ħ q g m c : ℂ) (hħ : ħ ≠ 0) (ψbar ψ dψ : ℂ) (a : ℂ) :
    HasDerivAt (fun A : ℂ => ψbar * (I * ħ * g * (dψ - I * (q / ħ) * A * ψ) - m * c * ψ))
      (q * (ψbar * g * ψ)) a := by
  have h : HasDerivAt (fun A : ℂ => ψbar * (I * ħ * g * (dψ - I * (q / ħ) * A * ψ) - m * c * ψ))
      (ψbar * (I * ħ * g * (-(I * (q / ħ) * ψ)))) a := by
    have h1 : HasDerivAt (fun A : ℂ => I * (q / ħ) * A * ψ) (I * (q / ħ) * 1 * ψ) a :=
      (((hasDerivAt_id a).const_mul (I * (q / ħ))).mul_const ψ)
    simpa using (((h1.const_sub dψ).const_mul (I * ħ * g)).sub_const (m * c * ψ)).const_mul ψbar
  convert h using 1
  field_simp
  ring_nf; rw [I_sq]; ring

/-- The Lorentzian symbol squares to the metric. -/
theorem symbol_square (ξ : Fin 4 → ℂ) :
    (∑ μ, ξ μ • diracγ μ) * (∑ μ, ξ μ • diracγ μ)
      = (ξ 0 ^ 2 - ξ 1 ^ 2 - ξ 2 ^ 2 - ξ 3 ^ 2) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [symbol_square_general diracγ minkη clifford]
  congr 1
  simp [minkη, Fin.sum_univ_four]; ring

/-- A `2π` rotation acts trivially on tensors. -/
theorem tensor_two_pi : rotZ (2 * Real.pi) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ, Matrix.one_apply]

end QEG.PaperIV
